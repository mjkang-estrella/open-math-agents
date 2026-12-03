import Mathlib

/-!
https://mathoverflow.net/questions/10972 asks about the decision power
of a polynomial-time poster using an omniscient site that supplies a
verifiable answer whenever one exists. This formalizes the first site.

We use Circuit-SAT as the NP-complete decision oracle. A query contains
a Boolean circuit and optional prescribed witness bits (equivalently,
inputs fixed to constants). The witness length is padded to a bound
polynomial in poster input length; a shorter string may be represented
by its length and padding. Uniform polynomial-time checks can be
unrolled into these circuits. The search site may return any satisfying
word, and returns no answer precisely for an unsatisfiable question.

A poster is a finite word-register program with conditionals and loops
clocked by the polynomial bound. Registers implement tape stacks by
push and pop. Gates are appended one at a time, reading input or
earlier gate indices from unary register lengths. A fixed program has
fixed loop nesting depth, and all primitives have polynomial bit cost.
Conversely a clocked multi-tape machine is simulated with two stacks
per tape, a finite instruction state, and a clock loop. The prefix is
stored in reverse order, so committing another bit is a stack push.
The run relation permits a new choice at every query. Output is the
first bit of register zero. Mitch answered this part on MathOverflow.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_10972
abbrev Word := List Bool

inductive Gate where
  | input (i : ℕ)
  | nand (i j : ℕ)

def gateVal (w v : Word) : Gate → Bool
  | .input i => w.getD i false
  | .nand i j => !(v.getD i false && v.getD j false)

def accepts (g : List Gate) (w : Word) : Bool :=
  (g.reverse.foldl (fun v t => gateVal w v t :: v) []).headD false

structure State where
  reg : ℕ → Word
  gates : List Gate
  pref : Word
  out : Option Word

def witness (N : ℕ) (g : List Gate) (p w : Word) : Prop :=
  w.length = N ∧ (∃ a, w = a ++ p) ∧ accepts g w = true

inductive Mode where | decision | search

def allowed (m : Mode) (N : ℕ) (s : State) (a : Option Word) : Prop :=
  match a with
  | none => ¬∃ w, witness N s.gates s.pref w
  | some w => match m with
    | .decision => w = [] ∧ ∃ v, witness N s.gates s.pref v
    | .search => witness N s.gates s.pref w

inductive Step where
  | clear (i : ℕ) | copy (i j : ℕ) | push (i : ℕ) (b : Bool) | pop (i : ℕ)
  | clearGates | inputGate (i : ℕ) | nandGate (i j : ℕ)
  | setPrefix (i : ℕ) | readWord (i : ℕ)
  | prefixBit (b : Bool) | chooseTrue | outputPrefix | forgetWord

def writeReg (s : State) (i : ℕ) (v : Word) : State :=
  {s with reg := Function.update s.reg i v}

def advance (s : State) : Step → State
  | .clear i => writeReg s i []
  | .copy i j => writeReg s i (s.reg j)
  | .push i b => writeReg s i (b :: s.reg i)
  | .pop i => writeReg s i (s.reg i).tail
  | .clearGates => {s with gates := []}
  | .inputGate i => {s with gates := Gate.input (s.reg i).length :: s.gates}
  | .nandGate i j => {s with gates := Gate.nand (s.reg i).length (s.reg j).length :: s.gates}
  | .setPrefix i => {s with pref := s.reg i}
  | .readWord i => writeReg s i (s.out.getD [])
  | .prefixBit b => {s with pref := b :: s.pref}
  | .chooseTrue => {s with pref := true :: s.pref.tail}
  | .outputPrefix => {s with out := some s.pref}
  | .forgetWord => {s with out := s.out.map (fun _ => [])}

inductive Test where | bit (i : ℕ) | nonempty (i : ℕ) | success | atBound

def test (N : ℕ) (s : State) : Test → Bool
  | .bit i => (s.reg i).headD false
  | .nonempty i => !(s.reg i).isEmpty
  | .success => s.out.isSome
  | .atBound => s.pref.length == N

inductive Code where
  | skip | act (a : Step) | ask | seq (a b : Code) | branch (c : Test) (a b : Code)
  | loop (a : Code) | savePrefix (a : Code)

def steps (R : State → State → Prop) : ℕ → State → State → Prop
  | 0,s,t => t = s
  | n+1,s,t => ∃ u, R s u ∧ steps R n u t

def run (m : Mode) (N : ℕ) : Code → State → State → Prop
  | .skip,s,t => t = s
  | .act a,s,t => t = advance s a
  | .ask,s,t => ∃ a, allowed m N s a ∧ t = {s with out := a}
  | .seq a b,s,t => ∃ u, run m N a s u ∧ run m N b u t
  | .branch c a b,s,t => if test N s c then run m N a s t else run m N b s t
  | .loop a,s,t => steps (run m N a) N s t
  | .savePrefix a,s,t => ∃ u, run m N a s u ∧ t = {u with pref := s.pref}

def initial (x : Word) : State := ⟨Function.update (fun _ => []) 0 x,[],[],none⟩

def decides (m : Mode) (L : Set Word) : Prop :=
  ∃ (k : ℕ) (c : Code), ∀ x, (∃ t, run m ((x.length+2)^k) c (initial x) t) ∧
    ∀ t, run m ((x.length+2)^k) c (initial x) t → ((t.reg 0).headD false = true ↔ x ∈ L)

theorem main : ∀ L : Set Word, decides .search L ↔ decides .decision L := by
  sorry

end OMA.S_mo_10972
