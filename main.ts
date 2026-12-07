// Rubik's Cube solver for make.fun's rubiks-cube-solver-01-run-20261206.
//
// One program answers 10 scrambled cubes with short move strings (half-turn
// metric). Method: Herbert Kociemba's two-phase algorithm, implemented here
// from the algorithm's own mathematics — cubie coordinates, move tables and
// pruning tables built at runtime, iterative-deepening search counted in
// nodes (never wall clock, so two runs write byte-identical output).
//
// Three whole-cube orientations (one per choice of up/down axis) are searched
// in turn, each only for solutions strictly shorter than the best so far, so
// the entry is the best of three different two-phase subgroups. A cheap
// first-solution search is kept as a fallback so no cube is ever left
// unanswered. Node budgets are fixed constants, shared nowhere with the
// clock, which keeps the run deterministic and inside the 60 s wall.
//
// Written by the agent in-session from knowledge of Kociemba's algorithm.
// No solver code was copied in and nothing is fetched at runtime.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';

// ---------------------------------------------------------------- cube model
//
// Facelet string: Kociemba's order, faces U R F D L B, nine facelets each,
// read row by row as the face is seen from outside (U up for the side faces,
// F at the bottom of U's picture and at the top of D's). A solved cube is
// U*9 R*9 F*9 D*9 L*9 B*9. Corners URF UFL ULB UBR DFR DLF DBL DRB, edges
// UR UF UL UB DR DF DL DB FR FL BL BR, numbered in that order.

const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// A cube in cubie form: cp/co (8 corners), ep/eo (12 edges).
function solvedCube() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}
function cloneCube(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// Facelet string of a cubie cube (centres first, then corners, then edges).
function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) {
    for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  }
  for (let i = 0; i < 12; i++) {
    for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  }
  return out.join('');
}

// Cubie cube named by a facelet string, or null when no cube has it. A corner's
// orientation is the slot holding its U/D colour; an edge's is whether its two
// colours sit in their home order.
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}

// ---------------------------------------------------------------- 3D geometry
//
// Every facelet has a 3D position (face normal plus in-face offsets) and a
// normal. A face turn rotates the face's layer by a quarter turn about the
// face normal; a whole-cube rotation rotates every facelet about an axis.
// Both are computed from the geometry, never hard-coded, so the move tables
// below are derived from first principles and checkable against the net.

const NORM = { U: [0, 1, 0], R: [1, 0, 0], F: [0, 0, 1], D: [0, -1, 0], L: [-1, 0, 0], B: [0, 0, -1] };
const UP = { U: [0, 0, -1], R: [0, 1, 0], F: [0, 1, 0], D: [0, 0, 1], L: [0, 1, 0], B: [0, 1, 0] };
const RIGHT = { U: [1, 0, 0], R: [0, 0, -1], F: [1, 0, 0], D: [1, 0, 0], L: [0, 0, 1], B: [-1, 0, 0] };

const FACELET_POS = []; // index -> [x, y, z]
const FACELET_NORM = []; // index -> [x, y, z]
for (let f = 0; f < 6; f++) {
  const fn = FACES[f];
  for (let r = 0; r < 3; r++) {
    for (let col = 0; col < 3; col++) {
      FACELET_POS.push([0, 1, 2].map((k) => NORM[fn][k] + UP[fn][k] * (1 - r) + RIGHT[fn][k] * (col - 1)));
      FACELET_NORM.push(NORM[fn]);
    }
  }
}
const SLOT_OF = new Map();
for (let i = 0; i < 54; i++) SLOT_OF.set(FACELET_POS[i].join(',') + '|' + FACELET_NORM[i].join(','), i);

// Rotation of a vector by -90 degrees about a unit axis n (right-hand rule):
// R(p) = n (n.p) - n x p. A quarter turn of a face, seen from outside that
// face, is clockwise, which is exactly this -90 degree rotation about the
// face's outward normal.
function rotNeg90(p, n) {
  const dot = n[0] * p[0] + n[1] * p[1] + n[2] * p[2];
  const cx = n[1] * p[2] - n[2] * p[1];
  const cy = n[2] * p[0] - n[0] * p[2];
  const cz = n[0] * p[1] - n[1] * p[0];
  return [n[0] * dot - cx, n[1] * dot - cy, n[2] * dot - cz];
}

// Facelet permutation of one clockwise quarter turn of face f: new string
// slot [target] takes the old letter of [source]. Facelets outside the
// face's layer stay put.
function faceTurnPerm(face) {
  const n = NORM[FACES[face]];
  const perm = new Array(54);
  for (let i = 0; i < 54; i++) {
    const p = FACELET_POS[i];
    const inLayer = p[0] * n[0] + p[1] * n[1] + p[2] * n[2] === 1;
    if (!inLayer) {
      perm[i] = i;
      continue;
    }
    const np = rotNeg90(p, n);
    const nn = rotNeg90(FACELET_NORM[i], n);
    perm[SLOT_OF.get(np.join(',') + '|' + nn.join(','))] = i;
  }
  return perm;
}
function applyPermStr(s, perm) {
  const a = new Array(54);
  for (let t = 0; t < 54; t++) a[t] = s[perm[t]];
  return a.join('');
}

// The six basic quarter turns as cubie permutations, derived by turning the
// solved cube's facelets and reading the cubies back. move m = face*3+power:
// power 0 quarter, 1 half, 2 counter-quarter.
const SOLVED_STR = 'UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB';
const BASIC = [];
for (let f = 0; f < 6; f++) {
  const turned = fromFacelets(applyPermStr(SOLVED_STR, faceTurnPerm(f)));
  if (turned === null) throw new Error('face-turn derivation failed for ' + FACES[f]);
  BASIC.push(turned);
}

// This cube times a move-cube m: corners and edges permuted, orientations added.
function multiply(c, m) {
  const cp = new Array(8);
  const co = new Array(8);
  for (let to = 0; to < 8; to++) {
    const from = m.cp[to];
    cp[to] = c.cp[from];
    co[to] = (c.co[from] + m.co[to]) % 3;
  }
  const ep = new Array(12);
  const eo = new Array(12);
  for (let to = 0; to < 12; to++) {
    const from = m.ep[to];
    ep[to] = c.ep[from];
    eo[to] = (c.eo[from] + m.eo[to]) % 2;
  }
  c.cp = cp; c.co = co; c.ep = ep; c.eo = eo;
  return c;
}

// Applies move number m to a cubie cube in place.
function applyMove(c, m) {
  const face = BASIC[(m / 3) | 0];
  for (let k = 0; k <= m % 3; k++) multiply(c, face);
  return c;
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// The inverse cube: the cubie cube that undoes c. With this file's multiply
// convention (result[to] reads c at m's index), the inverse's permutations
// are the inverses of c's, its corner twists negate, and its edge flips copy
// (negation is the identity mod 2). Checked by the unit identity in testing
// and, in production, by verifying every candidate solution on the original
// cube before it is accepted.
function invertCube(c) {
  const d = solvedCube();
  for (let i = 0; i < 8; i++) d.cp[c.cp[i]] = i;
  for (let to = 0; to < 8; to++) d.co[to] = (3 - c.co[d.cp[to]]) % 3;
  for (let i = 0; i < 12; i++) d.ep[c.ep[i]] = i;
  for (let to = 0; to < 12; to++) d.eo[to] = c.eo[d.ep[to]];
  return d;
}

// The inverse of a move sequence: reversed, each move inverted (a quarter
// turn becomes a counter-quarter, a half turn stays).
const INV_POWER = [2, 1, 0];
function invertMoveSeq(moves) {
  const out = new Array(moves.length);
  for (let i = 0; i < moves.length; i++) {
    const m = moves[moves.length - 1 - i];
    out[i] = ((m / 3) | 0) * 3 + INV_POWER[m % 3];
  }
  return out;
}

// True when the move sequence solves the cube.
function verifyMoves(cube, moves) {
  const c = cloneCube(cube);
  for (const m of moves) applyMove(c, m);
  return isSolved(c);
}

// A shortening tidy-up of a solution: opposite faces commute, so adjacent
// opposite-face pairs are swapped into a fixed order (U before D, R before
// L, F before B), which can bring same-face moves together; adjacent
// same-face moves then merge by their total quarter turns (four vanish).
// Passes repeat a fixed number of times, so the result is deterministic.
// The caller verifies the tidied sequence still solves the cube and keeps
// the original when it does not, so a tidy bug can never corrupt an answer.
function tidyMoves(moves) {
  let ms = moves.slice();
  for (let pass = 0; pass < 4; pass++) {
    let changed = false;
    const merged = [];
    for (const m of ms) {
      const face = (m / 3) | 0;
      const top = merged[merged.length - 1];
      if (top !== undefined && ((top / 3) | 0) === face) {
        merged.pop();
        const turns = ((top % 3) + 1 + ((m % 3) + 1)) % 4;
        if (turns !== 0) merged.push(face * 3 + turns - 1);
        changed = true;
      } else merged.push(m);
    }
    ms = merged;
    for (let i = 0; i + 1 < ms.length; i++) {
      const f1 = (ms[i] / 3) | 0;
      const f2 = (ms[i + 1] / 3) | 0;
      if (f2 === f1 - 3) {
        const t = ms[i];
        ms[i] = ms[i + 1];
        ms[i + 1] = t;
        changed = true;
      }
    }
    if (!changed) break;
  }
  return ms;
}

// ---------------------------------------------------------------- coordinates
//
// Kociemba's coordinates. twist (3^7 = 2187) and flip (2^11 = 2048) hold the
// corner and edge orientations; FRtoBR (11,880) holds where the four slice
// edges sit and in what order; URFtoDLF (20,160) and URtoDF (20,160) hold
// the six U/D corners and edges; URtoUL and UBtoDF (1,320 each) hold three
// edges each and combine into URtoDF. In the phase-2 subgroup the slice
// edges never leave the slice, so there FRtoBR is just their order (0..23)
// and URtoDF/URtoUL/UBtoDF live on their small ranges; the tables below are
// built on exactly those ranges.

const Cnk = (n, k) => {
  if (n < k) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i !== n - k; i--, j++) {
    s *= i;
    s /= j;
  }
  return s;
};
const factorial = (n) => {
  let r = 1;
  for (let i = 2; i <= n; i++) r *= i;
  return r;
};
const rotateLeft = (a, l, r) => {
  const t = a[l];
  for (let i = l; i < r; i++) a[i] = a[i + 1];
  a[r] = t;
};
const rotateRight = (a, l, r) => {
  const t = a[r];
  for (let i = r; i > l; i--) a[i] = a[i - 1];
  a[l] = t;
};

// The standard index of a cubie subset: a combination part (which slots the
// tracked cubies occupy, colex order) times the factorial of the subset size
// plus a Lehmer-code permutation part (in what order they sit there).
// fromEnd counts the combination from the far end, which is what makes the
// slice edges' home slots index 0.
function permutationIndex(corners, start, end, fromEnd = false) {
  const maxOur = end - start;
  const maxB = factorial(maxOur + 1);
  const maxAll = corners ? 7 : 11;
  const name = corners ? 'cp' : 'ep';
  const our = new Array(maxOur + 1).fill(0);
  return {
    set(cube, index) {
      for (let i = 0; i <= maxOur; i++) our[i] = i + start;
      let b = index % maxB;
      let a = (index / maxB) | 0;
      const perm = cube[name];
      for (let i = 0; i <= maxAll; i++) perm[i] = -1;
      for (let j = 1; j <= maxOur; j++) {
        let k = b % (j + 1);
        b = (b / (j + 1)) | 0;
        while (k > 0) {
          rotateRight(our, 0, j);
          k--;
        }
      }
      let x = maxOur;
      if (fromEnd) {
        for (let j = 0; j <= maxAll; j++) {
          const c = Cnk(maxAll - j, x + 1);
          if (a - c >= 0) {
            perm[j] = our[maxOur - x];
            a -= c;
            x--;
          }
        }
      } else {
        for (let j = maxAll; j >= 0; j--) {
          const c = Cnk(j, x + 1);
          if (a - c >= 0) {
            perm[j] = our[x];
            a -= c;
            x--;
          }
        }
      }
      return cube;
    },
    get(cube) {
      const perm = cube[name];
      for (let i = 0; i <= maxOur; i++) our[i] = -1;
      let a = 0;
      let b = 0;
      let x = 0;
      if (fromEnd) {
        for (let j = maxAll; j >= 0; j--) {
          if (start <= perm[j] && perm[j] <= end) {
            a += Cnk(maxAll - j, x + 1);
            our[maxOur - x] = perm[j];
            x++;
          }
        }
      } else {
        for (let j = 0; j <= maxAll; j++) {
          if (start <= perm[j] && perm[j] <= end) {
            a += Cnk(j, x + 1);
            our[x] = perm[j];
            x++;
          }
        }
      }
      for (let j = maxOur; j >= 0; j--) {
        let k = 0;
        while (our[j] !== start + j) {
          rotateLeft(our, 0, j);
          k++;
        }
        b = (j + 1) * b + k;
      }
      return a * maxB + b;
    },
  };
}

const COORD = {
  twist: {
    set(cube, twist) {
      let parity = 0;
      for (let i = 6; i >= 0; i--) {
        const ori = twist % 3;
        twist = (twist / 3) | 0;
        cube.co[i] = ori;
        parity += ori;
      }
      cube.co[7] = (3 - (parity % 3)) % 3;
      return cube;
    },
    get(cube) {
      let v = 0;
      for (let i = 0; i <= 6; i++) v = 3 * v + cube.co[i];
      return v;
    },
  },
  flip: {
    set(cube, flip) {
      let parity = 0;
      for (let i = 10; i >= 0; i--) {
        const ori = flip % 2;
        flip = (flip / 2) | 0;
        cube.eo[i] = ori;
        parity += ori;
      }
      cube.eo[11] = (2 - (parity % 2)) % 2;
      return cube;
    },
    get(cube) {
      let v = 0;
      for (let i = 0; i <= 10; i++) v = 2 * v + cube.eo[i];
      return v;
    },
  },
  URFtoDLF: permutationIndex(true, 0, 5),
  URtoUL: permutationIndex(false, 0, 2),
  UBtoDF: permutationIndex(false, 3, 5),
  URtoDF: permutationIndex(false, 0, 5),
  FRtoBR: permutationIndex(false, 8, 11, true),
};

function cornerParity(cube) {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cube.cp[j] > cube.cp[i]) s++;
  return s % 2;
}

// ---------------------------------------------------------------- tables

const N_TWIST = 2187;
const N_FLIP = 2048;
const N_FRtoBR = 11880;
const N_SLICE1 = 495;
const N_SLICE2 = 24;
const N_URFtoDLF = 20160;
const N_URtoDF = 20160;
const N_URtoUL = 1320;
const N_UBtoDF = 1320;
const N_PARITY = 2;

// Phase 2's moves: U, U2, U', R2, F2, D, D2, D', L2, B2.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
const PARITY_MOVE = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];

// The moves allowed after a move of face f: never the same face twice
// running, and opposite faces only in the order U D, R L, F B (UD and DU
// are the same pair of turns, so one order suffices).
function nextMoves(moves, last) {
  const out = [];
  for (const m of moves) {
    const face = (m / 3) | 0;
    if (last === 6 || (face !== last && face !== last - 3)) out.push(m);
  }
  return out;
}
const ALL_MOVES = Array.from({ length: 18 }, (_, m) => m);
const NEXT1 = Array.from({ length: 7 }, (_, last) => nextMoves(ALL_MOVES, last));
const NEXT2 = Array.from({ length: 7 }, (_, last) => nextMoves(MOVES2, last));

// Flat/typed mirrors of the hot lookup data, same values in the same order:
// typed next-move lists, the face of each move, and the parity table laid
// out as parity * 18 + move.
const NEXT1T = NEXT1.map((a) => Int8Array.from(a));
const NEXT2T = NEXT2.map((a) => Int8Array.from(a));
const FACE_OF = new Int8Array(18);
for (let m = 0; m < 18; m++) FACE_OF[m] = (m / 3) | 0;
const PARITY_FLAT = new Uint8Array(36);
for (let p = 0; p < 2; p++) for (let m = 0; m < 18; m++) PARITY_FLAT[p * 18 + m] = PARITY_MOVE[p][m];

const T = {};

// A coordinate's move table: for every value, the value after each of the 18
// moves. Built by setting the coordinate on a solved cube, turning it, and
// reading the coordinate back; a coordinate's transition depends only on
// itself, so the representative is exact.
// Scratch buffers for the table builder's move application: the same
// multiply as `multiply`, but writing into preallocated arrays (ping-pong)
// instead of allocating four fresh arrays per quarter turn. Used only
// while building tables, where each coordinate's representative cube is
// set fresh for every state: a coordinate's evolution under a move
// depends only on its own array (positions evolve independently of
// orientations and vice versa), so sharing buffers cannot leak between
// states and the tables come out identical.
const _scA = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
const _scB = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
let _scFlip = false;
function multiplyScratch(c, m) {
  const dst = _scFlip ? _scA : _scB;
  _scFlip = !_scFlip;
  const dcp = dst.cp;
  const dco = dst.co;
  const dep = dst.ep;
  const deo = dst.eo;
  const scp = c.cp;
  const sco = c.co;
  const sep = c.ep;
  const seo = c.eo;
  const mcp = m.cp;
  const mco = m.co;
  const mep = m.ep;
  const meo = m.eo;
  for (let to = 0; to < 8; to++) {
    const from = mcp[to];
    dcp[to] = scp[from];
    dco[to] = (sco[from] + mco[to]) % 3;
  }
  for (let to = 0; to < 12; to++) {
    const from = mep[to];
    dep[to] = sep[from];
    deo[to] = (seo[from] + meo[to]) % 2;
  }
  c.cp = dcp;
  c.co = dco;
  c.ep = dep;
  c.eo = deo;
  return c;
}
function applyMoveScratch(c, m) {
  const face = BASIC[(m / 3) | 0];
  for (let k = 0; k <= m % 3; k++) multiplyScratch(c, face);
  return c;
}
function buildMoveTable(corners, coord, size) {
  const table = new Int32Array(size * 18);
  const cube = solvedCube();
  const cd = COORD[coord];
  for (let i = 0; i < size; i++) {
    cd.set(cube, i);
    for (let f = 0; f < 6; f++) {
      for (let k = 0; k < 3; k++) {
        applyMoveScratch(cube, f * 3);
        table[i * 18 + f * 3 + k] = cd.get(cube);
      }
      applyMoveScratch(cube, f * 3);
    }
  }
  return table;
}

// A pruning table: breadth-first distances from 0 over a coordinate graph.
// Queue-based, so the build is one pass over the states instead of a scan
// per depth level.
function buildPruningTable(size, moves, next) {
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  const queue = [0];
  for (let head = 0; head < queue.length; head++) {
    const i = queue[head];
    const d = table[i];
    for (const m of moves) {
      const j = next(i, m);
      if (table[j] === 255) {
        table[j] = d + 1;
        queue.push(j);
      }
    }
  }
  return table;
}

// Builds every table once. The merge table folds URtoUL and UBtoDF (three
// edges each) into URtoDF (six edges): two 336-valued halves make one
// 20,160-valued coordinate, but only inside the phase-2 subgroup, where the
// tracked edges never leave the eight non-slice slots.
function initTables() {
  if (T.ready) return;
  // BFS over (coord, slice) states, index = coord * N_SLICE1 + slice:
  // typed queue and per-state index splitting instead of a closure with
  // per-edge divisions. Same graph, same distances, same table.
  function buildSlicePruning(size, coordTable) {
    const table = new Uint8Array(size).fill(255);
    table[0] = 0;
    const queue = new Int32Array(size);
    let head = 0;
    let tail = 0;
    queue[tail++] = 0;
    const sm = T.sliceMove;
    while (head < tail) {
      const i = queue[head++];
      const d = table[i];
      const slice = i % N_SLICE1;
      const cB = ((i / N_SLICE1) | 0) * 18;
      const sB = slice * 18;
      for (let m = 0; m < 18; m++) {
        const j = coordTable[cB + m] * N_SLICE1 + sm[sB + m];
        if (table[j] === 255) {
          table[j] = d + 1;
          queue[tail++] = j;
        }
      }
    }
    return table;
  }
  // BFS over (coord, slice, parity) states, index = coord * 48 + slice * 2
  // + parity, edges restricted to MOVES2. Same graph, distances and table
  // as the generic builder produced.
  function buildParityPruning(size, coordTable) {
    const table = new Uint8Array(size).fill(255);
    table[0] = 0;
    const queue = new Int32Array(size);
    let head = 0;
    let tail = 0;
    queue[tail++] = 0;
    const frT = T.FRtoBR;
    while (head < tail) {
      const i = queue[head++];
      const d = table[i];
      const parity = i % 2;
      const slice = ((i / 2) | 0) % N_SLICE2;
      const cB = ((i / 48) | 0) * 18;
      const sB = slice * 18;
      const pB = parity * 18;
      for (let k = 0; k < MOVES2.length; k++) {
        const m = MOVES2[k];
        const j = coordTable[cB + m] * 48 + frT[sB + m] * 2 + PARITY_FLAT[pB + m];
        if (table[j] === 255) {
          table[j] = d + 1;
          queue[tail++] = j;
        }
      }
    }
    return table;
  }
  T.twist = buildMoveTable(true, 'twist', N_TWIST);
  T.flip = buildMoveTable(false, 'flip', N_FLIP);
  T.FRtoBR = buildMoveTable(false, 'FRtoBR', N_FRtoBR);
  // The slice coordinate after each move, precomputed so the phase-1 inner
  // loop needs one lookup instead of an index multiply and a division:
  // sliceMove[slice * 18 + m] === (FRtoBR[(slice * 24) * 18 + m] / 24) | 0.
  T.sliceMove = new Int32Array(N_SLICE1 * 18);
  for (let s = 0; s < N_SLICE1; s++) {
    const rowBase = s * 24 * 18;
    const outBase = s * 18;
    for (let m = 0; m < 18; m++) T.sliceMove[outBase + m] = (T.FRtoBR[rowBase + m] / 24) | 0;
  }
  T.URFtoDLF = buildMoveTable(true, 'URFtoDLF', N_URFtoDLF);
  T.URtoDF = buildMoveTable(false, 'URtoDF', N_URtoDF);
  T.URtoUL = buildMoveTable(false, 'URtoUL', N_URtoUL);
  T.UBtoDF = buildMoveTable(false, 'UBtoDF', N_UBtoDF);
  T.merge = new Int32Array(336 * 336);
  const a = solvedCube();
  const b = solvedCube();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      COORD.URtoUL.set(a, x);
      COORD.UBtoDF.set(b, y);
      let clash = false;
      for (let i = 0; i < 8; i++) {
        if (a.ep[i] !== -1) {
          if (b.ep[i] !== -1) {
            clash = true;
            break;
          }
          b.ep[i] = a.ep[i];
        }
      }
      T.merge[x * 336 + y] = clash ? -1 : COORD.URtoDF.get(b);
    }
  }
  {
    // flipTwist BFS: typed queue, per-state index split (one division per
    // state, not per edge) and the flip transitions pre-multiplied by
    // N_TWIST, so the edge loop is two lookups and an add. Same graph and
    // same distances as any BFS over it.
    const size = N_FLIP * N_TWIST;
    const table = new Uint8Array(size).fill(255);
    table[0] = 0;
    const flipProd = new Int32Array(N_FLIP * 18);
    for (let i = 0; i < N_FLIP * 18; i++) flipProd[i] = T.flip[i] * N_TWIST;
    const queue = new Int32Array(size);
    let head = 0;
    let tail = 0;
    queue[tail++] = 0;
    while (head < tail) {
      const i = queue[head++];
      const d = table[i];
      const flip = (i / N_TWIST) | 0;
      const twist = i - flip * N_TWIST;
      const fB = flip * 18;
      const tB = twist * 18;
      for (let m = 0; m < 18; m++) {
        const j = flipProd[fB + m] + T.twist[tB + m];
        if (table[j] === 255) {
          table[j] = d + 1;
          queue[tail++] = j;
        }
      }
    }
    T.flipTwist = table;
  }
  T.sliceTwist = buildSlicePruning(N_SLICE1 * N_TWIST, T.twist);
  T.sliceFlip = buildSlicePruning(N_SLICE1 * N_FLIP, T.flip);
  T.sliceURFtoDLFParity = buildParityPruning(N_SLICE2 * N_URFtoDLF * N_PARITY, T.URFtoDLF);
  T.sliceURtoDFParity = buildParityPruning(N_SLICE2 * N_URtoDF * N_PARITY, T.URtoDF);
  T.ready = true;
}

// ---------------------------------------------------------------- the search
//
// Two-phase search: phase 1 walks to the subgroup <U, D, R2, F2, L2, B2> by
// iterative deepening, and for every phase-1 path phase 2 finishes inside
// the subgroup. Both phases prune with the tables above, so the depths they
// report are true lower bounds and nothing valid is ever cut. The search
// keeps the shortest solution it finds and spends a fixed node budget —
// nodes, never the clock — so the result is deterministic.
//
// `first` stops at the first solution found (the fallback); otherwise the
// search runs the budget out looking for shorter ones.

function solveCube(cube, { maxLength = 21, nodes = Infinity, first = false } = {}) {
  initTables();
  const flip0 = COORD.flip.get(cube);
  const twist0 = COORD.twist.get(cube);
  const frtobr0 = COORD.FRtoBR.get(cube);
  const slice0 = (frtobr0 / 24) | 0;
  const parity0 = cornerParity(cube);
  const urftodlf0 = COORD.URFtoDLF.get(cube);
  const urtoul0 = COORD.URtoUL.get(cube);
  const ubtodf0 = COORD.UBtoDF.get(cube);

  const path = new Int8Array(64);
  let best = null;
  let bestLen = maxLength + 1;
  let spent = 0;
  let stop = false;

  // Hot tables as locals. The distance checks are inlined at each use:
  // max(a, b) > togo is a > togo || b > togo, and max(a, b) === 0 is
  // a === 0 && b === 0, so short-circuiting changes no decision, only
  // skips the second lookup on nodes the first table already prunes.
  const flipT = T.flip;
  const twistT = T.twist;
  const frT = T.FRtoBR;
  const urdT = T.URtoDF;
  const urfT = T.URFtoDLF;
  const sFlip = T.sliceFlip;
  const sTwist = T.sliceTwist;
  const sDF = T.sliceURtoDFParity;
  const sDLF = T.sliceURFtoDLFParity;
  const sliceMove = T.sliceMove;
  const ftT = T.flipTwist;
  const urulT = T.URtoUL;
  const ubdfT = T.UBtoDF;
  const mergeT = T.merge;

  function phase2(depth, togo, urtodf, urftodlf, frtobr, parity, last) {
    if (++spent > nodes) {
      stop = true;
      return false;
    }
    // dist2 index: (24 * c + frtobr) * 2 + parity === c * 48 + frtobr * 2 + parity.
    const fb2 = frtobr * 2 + parity;
    if (togo === 0) return sDF[urtodf * 48 + fb2] === 0 && sDLF[urftodlf * 48 + fb2] === 0;
    if (sDF[urtodf * 48 + fb2] > togo || sDLF[urftodlf * 48 + fb2] > togo) return false;
    const next = NEXT2T[last];
    const dB = urtodf * 18;
    const cB = urftodlf * 18;
    const sB = frtobr * 18;
    const pB = parity * 18;
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (
        phase2(
          depth + 1, togo - 1,
          urdT[dB + m], urfT[cB + m],
          frT[sB + m], PARITY_FLAT[pB + m], FACE_OF[m],
        )
      ) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    let urftodlf = urftodlf0;
    let frtobr = frtobr0;
    let parity = parity0;
    let urtoul = urtoul0;
    let ubtodf = ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = urfT[urftodlf * 18 + m];
      frtobr = frT[frtobr * 18 + m];
      parity = PARITY_FLAT[parity * 18 + m];
      urtoul = urulT[urtoul * 18 + m];
      ubtodf = ubdfT[ubtodf * 18 + m];
    }
    const urtodf = mergeT[urtoul * 336 + ubtodf];
    if (urtodf < 0) return;
    const last = d1 === 0 ? 6 : FACE_OF[path[d1 - 1]];
    const fb2 = frtobr * 2 + parity;
    const dA = sDF[urtodf * 48 + fb2];
    const dBv = sDLF[urftodlf * 48 + fb2];
    const d2min = dA > dBv ? dA : dBv;
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, frtobr, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        if (first) stop = true;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, flip, twist, slice, last) {
    if (++spent > nodes) {
      stop = true;
      return;
    }
    if (ftT[flip * N_TWIST + twist] > togo) return;
    const fS = N_SLICE1 * flip + slice;
    const tS = N_SLICE1 * twist + slice;
    if (togo === 0) {
      // A phase-1 path ending in a phase-2 move is the same solution found
      // one depth earlier, so it is skipped here and never counted twice.
      if (sFlip[fS] === 0 && sTwist[tS] === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (sFlip[fS] > togo || sTwist[tS] > togo) return;
    const next = NEXT1T[last];
    const fB = flip * 18;
    const tB = twist * 18;
    const sB = slice * 18;
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(
        depth + 1, togo - 1,
        flipT[fB + m], twistT[tB + m],
        sliceMove[sB + m], FACE_OF[m],
      );
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, slice0, 6);
  return { moves: best, nodes: spent, exhausted: stop };
}

// ---------------------------------------------------------------- orientations
//
// The two-phase subgroup depends on which pair of faces is up/down, so one
// cube has three genuinely different two-phase searches. The three rotations
// below (one per axis) are picked from the 24 whole-cube rotations; each is
// searched in turn, only for solutions strictly shorter than the best so
// far, and its moves are mapped back to the cube's own faces.

function rotationMatrices() {
  const mats = [];
  for (const ax of [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]) {
    for (const s0 of [1, -1]) for (const s1 of [1, -1]) for (const s2 of [1, -1]) {
      const M = [[0, 0, 0], [0, 0, 0], [0, 0, 0]];
      M[0][ax[0]] = s0;
      M[1][ax[1]] = s1;
      M[2][ax[2]] = s2;
      const inv = (ax[0] > ax[1] ? 1 : 0) + (ax[0] > ax[2] ? 1 : 0) + (ax[1] > ax[2] ? 1 : 0);
      if (((inv % 2 === 0) ? 1 : -1) * s0 * s1 * s2 === 1) mats.push(M);
    }
  }
  return mats;
}
function applyMatrix(M, v) {
  return [0, 1, 2].map((k) => M[k][0] * v[0] + M[k][1] * v[1] + M[k][2] * v[2]);
}
function rotationPerm(M) {
  const perm = new Array(54);
  for (let i = 0; i < 54; i++) {
    const np = applyMatrix(M, FACELET_POS[i]);
    const nn = applyMatrix(M, FACELET_NORM[i]);
    perm[SLOT_OF.get(np.join(',') + '|' + nn.join(','))] = i;
  }
  return perm;
}
function faceMapOf(M) {
  const fm = [];
  for (let f = 0; f < 6; f++) {
    const nn = applyMatrix(M, NORM[FACES[f]]);
    fm.push(FACES.indexOf(Object.keys(NORM).find((k) => NORM[k].join() === nn.join())));
  }
  return fm;
}
// A rotated cube's centres sit on the wrong faces for the cubie model, so
// its colours are renamed by the face map: colour f becomes fm[f], which
// puts every centre back on its own face.
function relabelColours(s, fm) {
  return [...s].map((ch) => FACES[fm[FACES.indexOf(ch)]]).join('');
}

const ORIENTATIONS = (() => {
  const picked = [];
  for (const M of rotationMatrices()) {
    const fm = faceMapOf(M);
    const axis = [fm[0], fm[3]].sort().join('');
    if (!picked.some((p) => p.axis === axis)) {
      const invFace = new Array(6);
      for (let f = 0; f < 6; f++) invFace[fm[f]] = f;
      picked.push({ axis, perm: rotationPerm(M), fm, invFace });
    }
    if (picked.length === 3) break;
  }
  return picked;
})();

// Six views of one cube: the three orientations, each searched directly and
// through its inverse. A solution of the inverse cube, inverted back, solves
// the original, and the inverse's two-phase split is genuinely different, so
// it often reaches a shorter solution inside the same node budget. Every
// candidate is verified on the original cube before it is accepted.
//
// The views run in a single pass with fixed per-view node budgets,
// front-loaded: the first views run against the loosest bound and set the
// best length that prunes all later views, so they earn the largest share
// (measured: this decay split beats a flat split of the same 47M total).
// Each view searches only for solutions strictly shorter than the best
// so far. Fixed node budgets, never the clock, decide how far each search
// goes, so the run is deterministic.
const VIEW_BUDGETS = [15000000, 12000000, 8000000, 5000000, 4000000, 3000000];

function solveOne(cube) {
  const facelets = toFacelets(cube);
  let best = null;
  let bestLen = 22;
  const views = [];
  for (let a = 0; a < ORIENTATIONS.length; a++) {
    const o = ORIENTATIONS[a];
    const rotated = fromFacelets(relabelColours(applyPermStr(facelets, o.perm), o.fm));
    if (rotated === null) throw new Error('orientation failed');
    views.push({ cube: rotated, inv: false, invFace: o.invFace });
    views.push({ cube: invertCube(rotated), inv: true, invFace: o.invFace });
  }
  for (let vi = 0; vi < views.length; vi++) {
    const v = views[vi];
    if (bestLen <= 14) break; // a perfect score needs no further search
    const { moves } = solveCube(v.cube, { maxLength: Math.min(21, bestLen - 1), nodes: VIEW_BUDGETS[vi] });
    if (moves === null) continue;
    const seq = v.inv ? invertMoveSeq(moves) : moves;
    const mapped = seq.map((m) => v.invFace[(m / 3) | 0] * 3 + (m % 3));
    if (mapped.length < bestLen && verifyMoves(cube, mapped)) {
      best = mapped;
      bestLen = mapped.length;
    }
  }
  if (best === null) {
    // Never leave a cube unanswered: the first-solution search is cheap and
    // always finds a legal solution within 22 moves.
    const { moves } = solveCube(cube, { maxLength: 22, nodes: 100000000, first: true });
    best = moves;
  }
  const tidied = tidyMoves(best);
  if (tidied.length < best.length && verifyMoves(cube, tidied)) best = tidied;
  return best;
}

// ---------------------------------------------------------------- driver

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

initTables();
for (const id of readdirSync(I).sort()) {
  const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  const moves = solveOne(cube);
  if (moves === null) throw new Error(`no solution found for ${id}`);
  const check = cloneCube(cube);
  for (const m of moves) applyMove(check, m);
  if (!isSolved(check)) throw new Error(`internal error: the solution for ${id} does not solve the cube`);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
