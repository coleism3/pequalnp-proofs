import PEqualNP.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
namespace PEqualNP.Outside.L_meta_57080
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
namespace ForestCore
def pn (a b : Nat) : Nat := a * 1000000000000000000 + b
open PEqualNP.CircuitLowerBounds
private def word80 (xs : List Nat) : Nat :=
  xs.foldl (fun a b => (a <<< 80) ||| b) 0
abbrev Sig := BitVec 512
def zero : Sig := 0
def one : Sig := BitVec.allOnes 512
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 512) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 512
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
def inputs : List Sig := [(BitVec.ofNat 512 (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)),(BitVec.ofNat 512 (0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc)),(BitVec.ofNat 512 (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0)),(BitVec.ofNat 512 (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00)),(BitVec.ofNat 512 (0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000)),(BitVec.ofNat 512 (0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000)),(BitVec.ofNat 512 (0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000)),(BitVec.ofNat 512 (0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000)),(BitVec.ofNat 512 (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000))]
def graph : Sig := (BitVec.ofNat 512 (0xfffffffffffffffffffffffffffefffefffffffefffffffcfefefafaeeccaa00fffffffffffffffffffffffffffefffefffffffefffffffcfefefafaeeccaa00))
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 3) || (x 1 && x 4) || (x 0 && x 5) || (x 2 && x 5) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 5 && x 7) || (x 6 && x 7)
theorem edge_table : ∀ r : Row, bit r graph = edge (sample r) := by decide +kernel
theorem graph_proper : proper graph := by unfold proper; decide +kernel
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = inputs.map (bit r) := by
  rw [←input_list]
  rw [List.map_ofFn]
  rfl
theorem table_eval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates inputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega
theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i,(asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws,(column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]
theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]
theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig),(∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))
theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h
theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he
theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he
def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))
theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h
abbrev Choice := Nat × Sig × Sig
def choiceVal (c : Choice) := bin c.1 c.2.1 c.2.2
def allowedB (u : Bool) (d : Nat) := decide (d<2) || (u && decide (d<4))
theorem allowedB_ok {u d} (h : allowedB u d=true) : allowed u d := by
  simpa [allowedB,allowed] using h
def choiceOK (u : Bool) (d : Sig) (pool : List Sig) (c : Choice) :=
  allowedB u c.1 && (availableB u d pool c.2.1 && availableB u d pool c.2.2)
theorem pay_choice {u} {f : Row → Row} {d : Sig} {roots bank pool q}
    (dom : ∀ r, bit (f r) d = true) (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (c : Choice) (valid : choiceOK u d pool c = true) :
    ∃ next, Reach u roots (q+1) next ∧ poolSupply u f next (choiceVal c :: pool) := by
  simp only [choiceOK,Bool.and_eq_true] at valid
  obtain ⟨op,x,y,e,hx,hy,_,_⟩ := comb_prime (allowedB_ok valid.1) (availableB_sound dom hs valid.2.1)
    (availableB_sound dom hs valid.2.2)
  refine ⟨_,Reach.two op hp hx hy,?_⟩
  intro a hm
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [choiceVal,obs_bin,restrict_comb,e]
    exact Or.inl (by simp)
  · exact available_cons _ (hs _ hm)
def makePool (u : Bool) (d : Sig) (pool : List Sig) : List Choice → Option (List Sig)
  | [] => some pool
  | c::cs => if choiceOK u d pool c then makePool u d (choiceVal c::pool) cs else none
theorem makePool_sound {u} {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    {roots bank q pool} (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (cs : List Choice) {result} (ok : makePool u d pool cs = some result) :
    ∃ next, Reach u roots (q+cs.length) next ∧ poolSupply u f next result := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨_,hp,hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next,hr,sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out,hr',sh'⟩ := ih hr sh ok
      exact ⟨out,by simpa [Nat.add_assoc,Nat.add_comm 1] using hr',sh'⟩
    next => contradiction
def isMaskedConstant (d a : Sig) := masked d a == zero || masked d a == d
theorem count_constants {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    (ws : List Sig) : ws.countP (isMaskedConstant d) ≤ mass ((ws.map observe).map (restrictRows f)) := by
  classical
  induction ws with
  | nil => simp [mass]
  | cons a ws ih =>
    simp only [List.countP_cons,List.map_cons,mass_cons]
    cases h : isMaskedConstant d a
    · simpa using (Nat.le_add_left _ _ |> ih.trans)
    · have hc : Constant (restrictRows f (observe a)) := by
        have hh : masked d a = zero ∨ masked d a = d := by simpa only [isMaskedConstant,Bool.or_eq_true,beq_iff_eq] using h
        rcases hh with hz | ho
        · exact ⟨false,masked_zero dom hz⟩
        · exact ⟨true,masked_one dom ho⟩
      simpa [cost,hc,Nat.add_comm] using Nat.succ_le_succ ih
def poolCut (u : Bool) (d : Sig) (L k p : Nat) (pool ws : List Sig) :=
  decide (k+p < L+ws.countP (isMaskedConstant d)) && ws.all (availableB u d pool)
theorem poolCut_sound {u raw T d L} (slice : Slice u raw T d L) (cs : List Choice)
    {pool ws cap} (built : makePool u d raw cs = some pool)
    (nd : ws.Nodup) (cut : poolCut u d L cap cs.length pool ws = true) :
    Impossible u T cap ws.toFinset := by
  intro k hk h
  obtain ⟨f,roots,dom,base,nc,lo⟩ := slice
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) base cs built
  simp only [poolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
  obtain ⟨ineq,all⟩ := cut
  have coveredS : supply u bank ((ws.map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact availableB_sound dom hs (List.all_eq_true.mp all a ha)
  have b := projected_bound f (list_run h ws nd rfl) nc hr coveredS lo
  have massLo := count_constants dom ws
  have hu := ineq
  simp only [Nat.zero_add] at b
  omega
abbrev Move := Sig × Sig × Row
def shifted (d r : Row) : Row :=
  if h : r.val < 512-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(512-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 512 (512-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)
theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 512-d.val <;> simp [shifted,h,r.isLt]
theorem bool_mux (p x y : Bool) : (p && x || !p && y) = (if p then x else y) := by cases p <;> simp
theorem bit_mux (r : Row) (m a b : Sig) :
    bit r (mux m a b) = if bit r m then bit r a else bit r b := by
  simp only [bit,mux,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,r.isLt,
    decide_true,Bool.true_and]
  exact bool_mux _ _ _
theorem bit_move (r : Row) (m : Move) (a : Sig) : bit r (wordMove m a) = bit (rowMove m r) a := by
  simp only [wordMove,bit_mux,bit_shift,rowMove]
  cases bit r m.1 <;> cases bit r m.2.1 <;> rfl
def movedRow (ms : List Move) (r : Row) := ms.foldl (fun j m => rowMove m j) r
def movedWord (ms : List Move) (a : Sig) := ms.foldr wordMove a
theorem bit_moved (ms : List Move) (a : Sig) (r : Row) :
    bit r (movedWord ms a) = bit (movedRow ms r) a := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih => exact (bit_move r m _).trans (ih _)
theorem moved_eq_rename (ms : List Move) (a : Sig) : movedWord ms a = rename (movedRow ms) a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (bit_moved ms a ⟨j,hj⟩).trans (bit_rename _ _ ⟨j,hj⟩).symm
def freeWord (roots : List Sig) (w : Sig) := w==zero || w==one || roots.contains w
theorem freeWord_ok {u roots w} (ok : freeWord roots w = true) :
    Available u (roots.map observe) (observe w) := by
  simp only [freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at ok
  rcases ok with (rfl | rfl) | hm
  · exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
  · exact Or.inr (Or.inl ⟨true,funext bit_one⟩)
  · exact Or.inl (List.mem_map_of_mem hm)
def checkMap (ms : List Move) (raw : List Sig) (T : Sig) (base : List Sig) (G : Sig) :=
  movedWord ms T == G && raw.all (fun a => freeWord base (movedWord ms a))
theorem map_correct {u ms raw T base G} (ok : checkMap ms raw T base G = true) :
    rename (movedRow ms) T = G ∧
    ∀ a ∈ raw, Available u (base.map observe) (observe (rename (movedRow ms) a)) := by
  simp only [checkMap,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,moved_eq_rename] at ok
  exact ⟨ok.1,fun a ha => freeWord_ok (ok.2 a ha)⟩
theorem lower_map {u ms raw T base G L} (ok : checkMap ms raw T base G = true)
    (pT : proper T) (nT : plainWord T=true) (nR : raw.all plainWord=true) (pG : proper G)
    (hL : Lower u base G L) : Lower u raw T L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  simpa using lower_slice pT nT nR pG (movedRow ms) eq supp ∅ (by simp) (by simp) L hL
theorem slice_correct {u ms raw T base G L d} (ok : checkMap ms raw T base G = true)
    (all : movedWord ms d = one) (properG : proper G) (hL : Lower u base G L) :
    Slice u raw T d L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  have obs : restrictRows (movedRow ms) (observe T) = observe G :=
    (observe_rename _ _).symm.trans (congrArg observe eq)
  refine ⟨movedRow ms,base,?_,?_,?_,?_⟩
  · intro r
    rw [←bit_moved,all,bit_one]
  · intro a ha
    rw [←observe_rename]
    exact supp a ha
  · rw [obs]
    exact observe_proper properG
  · rw [obs]
    exact hL
def witnessB (T : Sig) (roots : List Sig) (a : Sig) (rs : Row × Row) :=
  (bit rs.1 T != bit rs.2 T) &&
  roots.all (fun w => w == a || bit rs.1 w == bit rs.2 w)
theorem witnessB_sound {T roots a rs} (ok : witnessB T roots a rs = true) : Essential T roots a := by
  simp only [witnessB,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ⟨rs.1,rs.2,ok.1,fun w hw hne => (ok.2 w hw).resolve_left hne⟩
def checkEssential (T : Sig) (raw : List Sig) (xs : List (Sig × Row × Row)) :=
  plainWord T && raw.all plainWord && xs.all (fun a => witnessB T raw a.1 a.2)
theorem essential_ok {T raw xs} (ok : checkEssential T raw xs = true) :
    ∀ a ∈ (xs.map Prod.fst).toFinset, Essential T raw a := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  intro a ha
  obtain ⟨⟨a,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact witnessB_sound (List.all_eq_true.mp ok.2 _ hm)
theorem essential_plain {T raw xs} (ok : checkEssential T raw xs = true) :
    plainWord T=true ∧ raw.all plainWord=true := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  exact ok.1
theorem lower_count {u raw T} (properT : proper T) (xs : List (Sig × Row × Row))
    (ok : checkEssential T raw xs = true) :
    Lower u raw T ((xs.map Prod.fst).toFinset.card-1) := by
  intro p bank hr hit
  obtain ⟨k,S,hk,run,sub⟩ := reach_live properT (essential_plain ok).1 (essential_plain ok).2 hr hit
  have le : (xs.map Prod.fst).toFinset.card ≤ S.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨r,s,hd,iso⟩ := essential_ok ok a ha
    exact raw_required run raw a sub r s hd iso
  have bound := live_size run
  omega
def checkLift (ms : List Move) (T : Sig) (raw : List Sig) (base : List Sig) (G : Sig)
    (xs : List (Sig × Row × Row)) :=
  checkMap ms raw T base G && checkEssential T raw xs &&
    xs.all (fun a => movedWord ms a.1 == zero || movedWord ms a.1 == one)
theorem lift_ok {u ms T raw base G xs L} (ok : checkLift ms T raw base G xs = true)
    (properT : proper T) (properG : proper G) (low : Lower u base G L) :
    Lower u raw T (L+(xs.map Prod.fst).toFinset.card) := by
  simp only [checkLift,Bool.and_eq_true] at ok
  obtain ⟨eq,supp⟩ := map_correct ok.1.1
  apply lower_slice properT (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 properG _ eq supp _ (essential_ok ok.1.2) _ L low
  intro a ha
  obtain ⟨⟨v,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hh := List.all_eq_true.mp ok.2 _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,moved_eq_rename] at hh
  rcases hh with h | h
  · rw [h]
    exact ⟨false,funext bit_zero⟩
  · rw [h]
    exact ⟨true,funext bit_one⟩
def selected (m : Nat) : List (Nat × Sig) :=
  (List.range 8).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none
def vars (m : Nat) := (selected m).map Prod.snd
def typeWord (t : Nat) : Sig := bin (t/81) (inputs.getD (t/9 % 9) zero) (inputs.getD (t % 9) zero)
def varsX (m : Nat) : List Sig := if m<512 then vars m else vars m ++ [typeWord (m/512-1)]
def vertex (m j : Nat) := if m.testBit j then inputs.getD j zero else zero
def qG_ (m : Nat) : Sig :=
  let x := vertex m
  if m.testBit 8 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) ||| (x 1 &&& x 6) ||| (x 1 &&& x 7) ||| (x 3 &&& x 5) ||| (x 3 &&& x 6) ||| (x 3 &&& x 7) ||| (x 4 &&& x 6) ||| (x 4 &&& x 7) ||| (x 5 &&& x 6) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
  else (x 0 &&& x 3) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
def cube0 : Nat → Nat
  | 0 => 0xff
  | 1 => 0x55
  | 2 => 0x33
  | 3 => 0x11
  | 4 => 0xf
  | 5 => 0x5
  | 6 => 0x3
  | _ => 0x1
def cube3 : Nat → Nat
  | 0 => 0x101010101010101
  | 1 => 0x1000100010001
  | 2 => 0x10100000101
  | 3 => 0x100000001
  | 4 => 0x1010101
  | 5 => 0x10001
  | 6 => 0x101
  | _ => 0x1
def cube6 : Nat → Nat
  | 0 => (0x10000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001)
  | 1 => (0x1000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001)
  | 2 => (0x100000000000000010000000000000000000000000000000000000000000000010000000000000001)
  | 3 => (0x10000000000000000000000000000000000000000000000000000000000000001)
  | 4 => (0x1000000000000000100000000000000010000000000000001)
  | 5 => (0x100000000000000000000000000000001)
  | 6 => 0x10000000000000001
  | _ => 0x1
def subcube (z o : Nat) : Sig :=
  let fixed := z ||| o
  if z &&& o != 0 then zero else
    BitVec.ofNat 512 ((cube0 (fixed &&& 7)*cube3 ((fixed >>> 3) &&& 7)*cube6 ((fixed >>> 6) &&& 7)) <<< o)
def fixRows (z o : Nat) : List Move :=
  (List.range 9).filterMap fun j =>
    let x := inputs.getD j zero
    let step := Fin.ofNat 512 (1 <<< j)
    if z.testBit j then some (zero,x,step)
    else if o.testBit j then some (~~~x,zero,step) else none
def swapRows (v : Nat) : Move :=
  let i := v &&& 15
  let j := v >>> 4
  let a := inputs.getD i zero
  let b := inputs.getD j zero
  let d := (1 <<< j)-(1 <<< i)
  (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 512 d)
def supportPairs (t : Nat) (mask : Nat) : List (Sig × Row × Row) :=
  (selected mask).map fun (i,a) =>
    let r := if t/81==2 && i==t/9 % 9 then 1 <<< (t % 9) else if t/81==2 && i==t % 9 then 1 <<< (t/9 % 9) else 0
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))
def graphPairs (m hints : Nat) : List (Sig × Row × Row) :=
  (selected m).map fun (i,a) =>
    let r := 1 <<< ((hints >>> (4*i)) &&& 15)
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))
def properB (T : Sig) := T != zero && T != one
theorem qP_ (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
def colFree (m z o : Nat) := m ^^^ (m &&& (z ||| o))
def chartGoal (m : Nat) : Sig := qG_ m
def rawMask (m : Nat) (c : ColumnInfo) : Nat := m % 512+512*(c.1/512)
def columnPairs (m z s : Nat) (G : Sig) : List (Sig × Row × Row) :=
  if m.testBit 8 then
    (selected s).map fun (i,a) =>
      let v := 1 <<< i
      let candidates := (0 :: (List.range 8).map (fun j => 1 <<< j))
      let r := (candidates.find? fun r =>
        bit (Fin.ofNat 512 r) G != bit (Fin.ofNat 512 (r ||| v)) G).getD 0
      (a, Fin.ofNat 512 r, Fin.ofNat 512 (r ||| v))
  else supportPairs (z/512+80) s
def colCheck (m : Nat) (c : ColumnInfo) (prior : Nat → Nat) : Bool :=
  let (z,o,q,s,L) := c
  let ms := fixRows z o
  let raw := rawMask m c
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := columnPairs m z s G
  let count := (xs.map Prod.fst).toFinset.card
  properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G &&
    (movedWord ms (subcube z o)==one) &&
    (if q=0 then checkEssential G (varsX free) xs && decide (L ≤ count-1)
     else properB (qG_ q) &&
       checkLift (fixRows (colFree free q 0) 0) G (varsX free) (varsX q) (qG_ q) xs &&
       decide (L ≤ prior q+count))
theorem col_sound {u} {m : Nat} (c : ColumnInfo) (prior : Nat → Nat)
    (valid : ∀ q, Lower u (varsX q) (qG_ q) (prior q))
    (ok : colCheck m c prior = true) : Slice u (varsX (rawMask m c)) (chartGoal m) (subcube c.1 c.2.1) c.2.2.2.2 := by
  revert ok
  obtain ⟨z,o,q,s,L⟩ := c
  intro ok
  let ms := fixRows z o
  let raw := rawMask m (z,o,q,s,L)
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := columnPairs m z s G
  change (((properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G) &&
    (movedWord ms (subcube z o)==one)) && _) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  apply slice_correct ok.1.1.2 ok.1.2 (qP_ _ ok.1.1.1)
  intro p bank hr ha
  have hh := ok.2
  by_cases hq : q=0
  · simp only [colCheck,hq,if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lower_count (qP_ _ ok.1.1.1) xs hh.1 p bank hr ha)
  · simp only [colCheck,hq,if_false,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lift_ok hh.1.2 (qP_ _ ok.1.1.1) (qP_ _ hh.1.1) (valid q) p bank hr ha)
def carryOK (old rep : Nat) (swaps : List Nat) :=
  (properB (qG_ old) && plainWord (qG_ old) && (varsX old).all plainWord) && properB (qG_ rep) &&
    checkMap (swaps.map swapRows) (varsX old) (qG_ old) (varsX rep) (qG_ rep)
theorem carry_of {u old rep L swaps} (ok : carryOK old rep swaps = true)
    (h : Lower u (varsX rep) (qG_ rep) L) : Lower u (varsX old) (qG_ old) L := by
  simp only [carryOK,Bool.and_eq_true] at ok
  exact lower_map ok.2 (qP_ _ ok.1.1.1.1) ok.1.1.1.2 ok.1.1.2 (qP_ _ ok.1.2) h
def boundsBefore (entries : List (Nat × Nat)) (q : Nat) :=
  ((entries.find? (fun a => a.1 == q)).map Prod.snd).getD 0
theorem before_sound {u} (entries : List (Nat × Nat))
    (sound : ∀ e ∈ entries, Lower u (varsX e.1) (qG_ e.1) e.2) (q : Nat) :
    Lower u (varsX q) (qG_ q) (boundsBefore entries q) := by
  unfold boundsBefore
  cases h : entries.find? (fun a => a.1 == q) with
  | none => exact fun _ _ _ _ => Nat.zero_le _
  | some e =>
    have he := List.mem_of_find?_eq_some h
    have hit : (fun a : Nat × Nat => a.1 == q) e = true := List.find?_some (p:=fun a : Nat × Nat => a.1 == q) (a:=e) h
    have eq : e.1=q := beq_iff_eq.mp hit
    simpa only [Option.map_some,Option.getD_some,eq] using sound e he
abbrev BoundPool := Sig × Nat × Nat × List Sig
def BoundPool.domain (c : BoundPool) : Sig := c.1
def BoundPool.bound (c : BoundPool) : Nat := c.2.1
def BoundPool.paid (c : BoundPool) : Nat := c.2.2.1
def BoundPool.wires (c : BoundPool) : List Sig := c.2.2.2
def ValidPool (u : Bool) (raw : List Sig) (T : Sig) (c : BoundPool) :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bit (f r) c.domain = true) ∧ ¬Constant (restrictRows f (observe T)) ∧
    (∀ q ws, Reach u (roots.map observe) q ws → Available u ws (restrictRows f (observe T)) → c.bound ≤ q) ∧
    Reach u (roots.map observe) c.paid bank ∧ poolSupply u f bank c.wires ∧ True
theorem build_valid {u raw T d lb} (h : Slice u raw T d lb) (cs : List Choice) {ws}
    (build : makePool u d raw cs = some ws) : ValidPool u raw T ⟨d,lb,cs.length,ws⟩ := by
  obtain ⟨f,roots,dom,sup,nc,prior⟩ := h
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) sup cs build
  exact ⟨f,roots,bank,dom,nc,prior,by simpa [BoundPool.paid] using hr,hs,trivial⟩
theorem valid_exclude {u raw T c} (valid : ValidPool u raw T c) (k : Nat) (rest : List Sig)
    (choice : Choice) (paid : Bool)
    (known : ∀ a ∈ rest, availableB u c.domain c.wires a = true)
    (buy : if paid then choiceOK u c.domain c.wires choice = true
       else availableB u c.domain c.wires (choiceVal choice) = true)
    (bound : k+c.paid+paid.toNat <
      c.bound+(choiceVal choice :: rest).countP (isMaskedConstant c.domain))
    (nd : (choiceVal choice :: rest).Nodup) :
    Impossible u T k (choiceVal choice :: rest).toFinset := by
  intro t ht run
  obtain ⟨f,roots,bank,dom,nc,lo,hp,hs,_⟩ := valid
  let ws := choiceVal choice::rest
  have done (n : Nat) (out : List (Wire Row)) (reach : Reach u (roots.map observe) n out)
      (zs : poolSupply u f out (choiceVal choice::rest)) (le : n = c.paid+paid.toNat) : False := by
    have covered : supply u out ((ws.map observe).map (restrictRows f)) := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact zs _ ha
    have b := projected_bound f (list_run run ws nd rfl) nc reach covered lo
    have cm := count_constants dom ws
    change k+c.paid+paid.toNat < c.bound+ws.countP (isMaskedConstant c.domain) at bound
    omega
  cases paid with
  | false =>
    apply done _ _ hp _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact availableB_sound dom hs buy
    · exact availableB_sound dom hs (known _ hm)
  | true =>
    obtain ⟨out,hr,hc⟩ := pay_choice dom hp hs choice buy
    apply done _ _ hr _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hc _ (by simp)
    · have point : ∀ v ∈ c.wires, Available u out (restrictRows f (observe v)) :=
        fun v hu => hc v (List.mem_cons_of_mem _ hu)
      exact availableB_sound dom point (known _ hm)
def scalarPoolCut (u : Bool) (c : BoundPool) (k : Nat) (rest : List Sig) (op : Choice) :=
  let z := choiceVal op
  let extra := !(availableB u c.domain c.wires z)
  ((k+c.paid+extra.toNat < c.bound+(z::rest).countP (isMaskedConstant c.domain)) &&
    rest.all (availableB u c.domain c.wires)) && (!extra || choiceOK u c.domain c.wires op)
theorem scalarPoolCut_sound {u raw T c} (valid : ValidPool u raw T c) {k rest op}
    (nd : (choiceVal op::rest).Nodup) (cut : scalarPoolCut u c k rest op = true) :
    Impossible u T k (choiceVal op::rest).toFinset := by
  let extra := !(availableB u c.domain c.wires (choiceVal op))
  apply valid_exclude valid k rest op extra _ _ _ nd
  · simp only [scalarPoolCut,Bool.and_eq_true,List.all_eq_true] at cut
    exact cut.1.2
  · simp only [scalarPoolCut,Bool.and_eq_true,Bool.or_eq_true] at cut
    cases he : availableB u c.domain c.wires (choiceVal op) <;> simp_all [extra]
  · simp only [scalarPoolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
    exact cut.1.1
def materialize (u : Bool) (raw : List Sig) (cs : List Choice) (d : Sig) (lb : Nat) : Option BoundPool :=
  (makePool u d raw cs).map (fun pool => ⟨d,lb,cs.length,pool⟩)
theorem materialize_sound {u raw T d L cs c} (slice : Slice u raw T d L)
    (h : materialize u raw cs d L = some c) : ValidPool u raw T c := by
  unfold materialize at h
  cases he : makePool u d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst c
    exact build_valid slice cs he
abbrev Bits := BitVec 152
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals
def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 152 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 152 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 152 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 152 → Row) (x : Decor) := x.2 = pairSig r s x.1
def bv {n : Nat} (d : Nat) (a b : BitVec n) : BitVec n :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1,bv d x.2.1 y.2.1,bv d x.2.2 y.2.2)
theorem ofRows_bin {n : Nat} (r : Fin n → Row) (d : Nat) (a b : Sig) :
    ofRows r (bin d a b) = bv d (ofRows r a) (ofRows r b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := ofRows_bit r (bin d a b) ⟨j,hj⟩
  rw [bit_bin,←ofRows_bit r a ⟨j,hj⟩,←ofRows_bit r b ⟨j,hj⟩] at h
  rw [h]
  unfold bv
  split_ifs <;> simp [hj]
theorem faithful_bin {r s x y} (d) (hx : faithful r s x) (hy : faithful r s y) :
    faithful r s (dbin d x y) := by
  change x.2 = _ at hx
  change y.2 = _ at hy
  simp only [faithful,dbin,pairSig,ofRows_bin,hx,hy]
def defaultDecor : Decor := (zero,0,0)
theorem faithful_default (r s) : faithful r s defaultDecor := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · change (0 : Bits).getLsbD j = (ofRows r zero).getLsbD j
    rw [show (ofRows r zero).getLsbD j = bit (r ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
  · change (0 : Bits).getLsbD j = (ofRows s zero).getLsbD j
    rw [show (ofRows s zero).getLsbD j = bit (s ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
theorem faithful_get {r s ws} (all : ∀ v ∈ ws, faithful r s v) (i : Nat) :
    faithful r s (List.getD ws i defaultDecor) := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : ws[i]? with
  | none => exact faithful_default _ _
  | some v => exact all _ (List.mem_of_getElem? e)
def decodeBank (n : Nat) (bits : Nat) (ws : List Decor) : List Decor :=
  match n with
  | 0 => ws
  | k+1 =>
    let a := ws.getD (bits &&& 15) defaultDecor
    let b := ws.getD ((bits >>> 4) &&& 15) defaultDecor
    decodeBank k (bits >>> 10) (ws++[dbin ((bits >>> 8) &&& 3) a b])
theorem decode_faithful (n bits) (ws) (r s) (base : ∀ v ∈ ws, faithful r s v) :
    ∀ v ∈ decodeBank n bits ws, faithful r s v := by
  induction n generalizing ws bits with
  | zero => exact base
  | succ n ih =>
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with hw | hz
    · exact base _ hw
    · obtain rfl := List.mem_singleton.mp hz
      exact faithful_bin _ (faithful_get base _) (faithful_get base _)
def asRow (cols : Nat → Bits) (i : Fin 152) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 => (cols j.val).getLsbD i.val))).toFin.cast
    (by simp [List.length_ofFn])
theorem coordinate0 : ∀ r : Row, bit r (inputs.getD 0 zero) = r.val.testBit 0 := by decide +kernel
theorem coordinate1 : ∀ r : Row, bit r (inputs.getD 1 zero) = r.val.testBit 1 := by decide +kernel
theorem coordinate2 : ∀ r : Row, bit r (inputs.getD 2 zero) = r.val.testBit 2 := by decide +kernel
theorem coordinate3 : ∀ r : Row, bit r (inputs.getD 3 zero) = r.val.testBit 3 := by decide +kernel
theorem coordinate4 : ∀ r : Row, bit r (inputs.getD 4 zero) = r.val.testBit 4 := by decide +kernel
theorem coordinate5 : ∀ r : Row, bit r (inputs.getD 5 zero) = r.val.testBit 5 := by decide +kernel
theorem coordinate6 : ∀ r : Row, bit r (inputs.getD 6 zero) = r.val.testBit 6 := by decide +kernel
theorem coordinate7 : ∀ r : Row, bit r (inputs.getD 7 zero) = r.val.testBit 7 := by decide +kernel
theorem coordinate8 : ∀ r : Row, bit r (inputs.getD 8 zero) = r.val.testBit 8 := by decide +kernel
theorem input_coords : ∀ (j : Fin 9) (r : Row),
    bit r (inputs.getD j.val zero) = r.val.testBit j.val := by
  intro j r
  fin_cases j
  · exact coordinate0 r
  · exact coordinate1 r
  · exact coordinate2 r
  · exact coordinate3 r
  · exact coordinate4 r
  · exact coordinate5 r
  · exact coordinate6 r
  · exact coordinate7 r
  · exact coordinate8 r
theorem asRow_bit (cols : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow cols i) (inputs.getD j.val zero) = (cols j.val).getLsbD i.val := by
  rw [input_coords]
  change (BitVec.ofBoolListLE (List.ofFn (fun h : Fin 9 => (cols h.val).getLsbD i.val))).getLsbD j.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [j.isLt]
def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor :=
  (selected m).map (fun (j,a) => (a,p j,q j))
theorem selected_entry {m j a} (h : (j,a) ∈ selected m) :
    j<9 ∧ a=inputs.getD j zero := by
  obtain ⟨v,hv,hh⟩ := List.mem_filterMap.mp h
  simp only [List.mem_range] at hv
  split at hh
  next =>
    cases hh
    exact ⟨by omega,rfl⟩
  next => contradiction
theorem raw_faithful (m) (p q : Nat → Bits) :
    ∀ a ∈ rawDecor m p q, faithful (asRow p) (asRow q) a := by
  intro a ha
  obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,rfl⟩ := selected_entry hv
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact (asRow_bit p ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
  · exact (asRow_bit q ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
def liftGoal (m : Nat) (v : Nat → Bits) : Bits :=
  let x := fun j => if m.testBit j then v j else 0
  if m.testBit 8 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) ||| (x 1 &&& x 6) ||| (x 1 &&& x 7) ||| (x 3 &&& x 5) ||| (x 3 &&& x 6) ||| (x 3 &&& x 7) ||| (x 4 &&& x 6) ||| (x 4 &&& x 7) ||| (x 5 &&& x 6) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
  else (x 0 &&& x 3) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (qG_ m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  by_cases ht : m.testBit 8 = true
  · simp only [bit,qG_,liftGoal,if_pos ht,BitVec.getLsbD_and,BitVec.getLsbD_or,
      pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),
      pos 4 (by decide),pos 5 (by decide),pos 6 (by decide),pos 7 (by decide)]
  · simp only [bit,qG_,liftGoal,if_neg ht,BitVec.getLsbD_and,BitVec.getLsbD_or,
      pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),
      pos 4 (by decide),pos 5 (by decide),pos 6 (by decide),pos 7 (by decide)]
abbrev Cov := Bits × Bits × Bits
def addCov (z : Bits) (c : Cov) : Cov :=
  (z ||| c.1,(z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))
def coverage (d : Bool) (v : List Decor) : Cov :=
  v.foldr (fun a c => addCov (column d a.2) c) (0,0,0)
def takeOne (c : Cov) (a : Bits) : Bits := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : Bits) : Bits :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))
private theorem cov_one (c : Cov) (a : Bits) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl
private theorem cov_two (c : Cov) (a b : Bits) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl
private theorem add_swap (c : Cov) (a b : Bits) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl
private theorem cov_perm (d : Bool) {l r : List Decor} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (column d a.2)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2
theorem cov_word (d : Bool) (v : List Decor) {r s} (good : ∀ a ∈ v, faithful r s a) :
    (coverage d v).1 = covered d (pairSig r s) (v.map Prod.fst) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (column d a.2 ||| (coverage d v).1) = column d (pairSig r s a.1) ||| _
    rw [show a.2=pairSig r s a.1 from good _ (by simp),ih (fun a ha => good a (by simp [ha]))]
def delOne (ws : List Decor) (a : Decor) (keep : Bool) :=
  if keep then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) :=
  delOne (delOne ws a ka) b kb
theorem delOne_perm {ws : List Decor} (a : Decor) (ha : a ∈ ws) :
    ws.Perm (a::ws.erase a) := List.perm_cons_erase ha
theorem cover_one {ws : List Decor} (d : Bool) (a : Decor) (ha : a ∈ ws) (keep : Bool) :
    (coverage d (delOne ws a keep)).1 =
      (if keep then (coverage d ws).1 else takeOne (coverage d ws) (column d a.2)) := by
  cases keep
  · change (coverage d (ws.erase a)).1 = takeOne (coverage d ws) _
    rw [cov_perm d (delOne_perm a ha)]
    exact (cov_one _ _).symm
  · rfl
theorem delTwo_perm {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (hne : a≠b) :
    ws.Perm (a::b::(ws.erase a).erase b) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  exact (delOne_perm a ha).trans (List.Perm.cons _ (delOne_perm b hm))
theorem cover_two {ws : List Decor} (d : Bool) (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a ≠ b) (ka kb : Bool) :
    (coverage d (delTwo ws a b ka kb)).1 =
      (if ka then (if kb then (coverage d ws).1 else takeOne (coverage d ws) (column d b.2))
       else if kb then takeOne (coverage d ws) (column d a.2)
       else takeTwo (coverage d ws) (column d a.2) (column d b.2)) := by
  cases ka <;> cases kb
  · change (coverage d ((ws.erase a).erase b)).1 = takeTwo (coverage d ws) _ _
    rw [cov_perm d (delTwo_perm a b ha hb ne)]
    exact (cov_two _ _ _).symm
  · exact cover_one d a ha false
  · exact cover_one d b hb false
  · rfl
def sameWords (a b : List Sig) := (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))
theorem sameWords_sound {xs ys} (h : sameWords xs ys = true) : xs.toFinset=ys.toFinset := by
  simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  ext a
  simp only [List.mem_toFinset]
  exact ⟨h.1 a,h.2 a⟩
def keyWord (v : Sig) :=
  let n := v.toNat % 2305843009213693921
  (n*(n+971)) % 2305843009213693921
def keySet (xs : List Sig) := xs.foldl (fun v x => v+keyWord x) 0
def closeChild (u : Bool) (pools : List BoundPool) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  let ws := choiceVal op::rest
  (links (keySet ws)).any (sameWords ws) || pools.any (fun p => scalarPoolCut u p k rest op)
theorem closeChild_sound {u raw T pools links k rest op}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild u pools links k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨xs,hx,ok⟩ | ⟨p,hp,ok⟩
  · rw [sameWords_sound ok]
    exact lValid _ _ hx
  · exact scalarPoolCut_sound (pValid _ hp) nd ok
abbrev CovPair := Cov × Bool
def preCov (u : Bool) (ws : List Decor) : CovPair := (coverage (!u) ws,u)
def restCov (v : Cov) (a b : Bits) (ka kb : Bool) :=
  if ka then (if kb then v.1 else takeOne v b) else if kb then takeOne v a else takeTwo v a b
theorem delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k
  · exact List.erase_sublist
  · exact List.Sublist.refl _
theorem keep_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    (delTwo ws a b ka kb).Sublist ws := (delOne_sub _ _ _).trans (delOne_sub _ _ _)
theorem len_keep (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) :
    (delTwo ws a b ka kb).length =
      ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  cases ka <;> cases kb <;> simp [delTwo,delOne,List.length_erase_of_mem ha,List.length_erase_of_mem hb,List.length_erase_of_mem hm]
def movedChoice (op : Nat) (a b : Decor) : Choice := (op,a.1,b.1)
abbrev NodeContext := Nat × Nat × List Decor × CovPair × List BoundPool × (Nat → List (List Sig))
def evalMove (c : NodeContext) (op : Nat) (a b z : Decor) (ka kb : Bool) :=
  let (cap,n,ws,cov,pools,links) := c
  let len := 1+(n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len>cap then true else
    let d := !cov.2
    let rs := restCov cov.1 (column d a.2) (column d b.2) ka kb
    if (rs ||| column d z.2) != BitVec.allOnes 152 then true else
    if !properB z.1 || ws.any (fun v => v.1==z.1) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChild cov.2 pools links (cap-1) rest (movedChoice op a b)
def moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (dbin op a b).1 :: (delTwo ws a b ka kb).map Prod.fst
theorem evalMove_sound {u raw T r s ws pools links cap a b op ka kb}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a≠b) (hcap : 0<cap)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (pro : proper (dbin op a b).1) (fresh : (dbin op a b).1 ∉ ws.map Prod.fst)
    (test : evalMove (cap,ws.length,ws,preCov u ws,pools,links) op a b (dbin op a b) ka kb = true) :
    Impossible u T (cap-1) (moveFront ws op a b ka kb).toFinset := by
  let z := dbin op a b
  let rest := delTwo ws a b ka kb
  let child := z.1 :: rest.map Prod.fst
  have sub : rest.Sublist ws := keep_sub _ _ _ _ _
  have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => fresh ((sub.map _).subset hm),
    nd.sublist (sub.map _)⟩
  have fr : ws.any (fun v => v.1==z.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
    exact fresh (beq_iff_eq.mp he ▸ List.mem_map_of_mem hx)
  have pp : properB z.1 = true := by simpa [properB,proper] using pro
  have leq : 1+(ws.length-(if ka then 0 else 1)-(if kb then 0 else 1)) = child.length := by
    change _ = (z.1::rest.map Prod.fst).length
    rw [List.length_cons,List.length_map,len_keep _ _ _ _ _ ha hb ne,Nat.add_comm 1]
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k+1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have len : child.length ≤ cap := by omega
  unfold evalMove at test
  change (if 1+(ws.length-_ - _) > cap then true else _) = true at test
  rw [leq,if_neg (by omega)] at test
  have sep := cover_required h (pair_sep pairs)
  let d := !u
  have g : (coverage d rest).1 = covered d (pairSig r s) (rest.map Prod.fst) :=
    cov_word _ _ (fun v hv => faith _ (sub.subset hv))
  have rz : (coverage d rest).1 = restCov (coverage d ws) (column d a.2) (column d b.2) ka kb :=
    cover_two d a b ha hb ne ka kb
  have hf := faithful_bin op (faith _ ha) (faith _ hb)
  change column d (pairSig r s z.1) ||| covered d (pairSig r s) (rest.map Prod.fst) = _ at sep
  change z.2 = pairSig r s z.1 at hf
  rw [←hf,←g,rz,BitVec.or_comm] at sep
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
  rw [be,pp,fr] at test
  exact closeChild_sound (op:=movedChoice op a b) (rest:=rest.map Prod.fst) pv lv ndc test k hk h
def testPair (ctx : NodeContext) (a b : Decor) (op : Nat) :=
  let z := dbin op a b
  let attempt := evalMove ctx op a b z
  attempt false false && attempt true false && attempt false true && attempt true true
def opsOf (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]
theorem opsOf_mem {u d} (h : allowed u d) : d ∈ opsOf u := by
  rcases allowed_four h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> simp [opsOf]
  · cases u <;> simp [opsOf]
  · simp [opsOf]
  · simp [opsOf]
def testRow (ctx : NodeContext) (a : Decor) (bs : List Decor) :=
    bs.all (fun b => (opsOf ctx.2.2.2.1.2).all (testPair ctx a b))
def testAll (ctx : NodeContext) : List Decor → Bool
  | [] => true
  | a::bs => testRow ctx a bs && testAll ctx bs
theorem all_binary {ctx ws} (h : testAll ctx ws=true) {a b : Decor} (ha : a∈ws) (hb : b∈ws)
    (ne : a≠b) : (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx a b d=true) ∨
      (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx b a d=true) := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [testAll,Bool.and_eq_true,testRow,List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · have bm := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl fun d hd => h.1 b bm d (opsOf_mem hd)
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr fun d hd => h.1 a haTail d (opsOf_mem hd)
      · exact ih h.2 haTail hbTail
theorem testPair_at {ctx a b d} (h : testPair ctx a b d = true) (ka kb : Bool) :
    evalMove ctx d a b (dbin d a b) ka kb = true := by
  simp only [testPair,Bool.and_eq_true] at h
  cases ka <;> cases kb <;> first | exact h.1.1.1 | exact h.1.2 | exact h.1.1.2 | exact h.2
theorem keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]
theorem mem_delone {v : List Decor} (nd : v.Nodup) (a w : Decor) (k : Bool) :
    w ∈ delOne v a k ↔ w∈v ∧ (w≠a ∨ k=true) := by
  cases k <;> simp [delOne,nd.mem_erase_iff,and_comm]
theorem unique_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (eq : a.1=b.1) : a=b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbTail))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haTail))
    · exact ih ht haTail hbTail
theorem kept_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ka kb : Bool) (v : Sig) :
    v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
    v ∈ ws.map Prod.fst ∧ (v≠a.1 ∨ ka=true) ∧ (v≠b.1 ∨ kb=true) := by
  have wn := nd.of_map
  have dn := wn.sublist (delOne_sub ws a ka)
  simp only [delTwo,List.mem_map,mem_delone wn,mem_delone dn]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1.1,rfl⟩,hw.1.2.imp (fun ne eq => ne (unique_value nd hw.1.1 ha eq)) id,
          hw.2.imp (fun ne eq => ne (unique_value nd hw.1.1 hb eq)) id⟩
  · rintro ⟨⟨w,hm,rfl⟩,h1,h2⟩
    exact ⟨w,⟨⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,
        h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩
theorem binary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (ne : a.1≠b.1) (d : Nat) (ka kb : Bool) :
    (moveFront ws d a b ka kb).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v
  have av := List.mem_map_of_mem (f:=Prod.fst) ha
  have bv' := List.mem_map_of_mem (f:=Prod.fst) hb
  simp only [moveFront,childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    kept_value nd ha hb,keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,dbin]
  by_cases va : v=a.1 <;> by_cases vb : v=b.1 <;> cases ka <;> cases kb <;> simp_all
theorem childTwo_swap {u} (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : allowed u d) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x
  simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_flip hd a b]
  tauto
theorem node_sound {u raw T r s ws pools links cap}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (out : T ∉ ws.map Prod.fst)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (checks : testAll (cap,ws.length,ws,preCov u ws,pools,links) ws = true) :
    Impossible u T cap (ws.map Prod.fst).toFinset := by
  by_cases hc : cap=0
  · intro k hk h
    have ke : k=0 := by omega
    subst k
    generalize he : (ws.map Prod.fst).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact out (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  have hc' : 0<cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne fresh pro len
  obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
  have ab : a≠b := fun e => ne (congrArg Prod.fst e)
  have one (a b : Decor) (d : Nat) (aa : a∈ws) (bb : b∈ws) (ne' : a.1≠b.1) (ka kb : Bool)
      (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst)
      (test : testPair (cap,ws.length,ws,preCov u ws,pools,links) a b d = true) :
      Impossible u T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
    rw [←binary_front nd aa bb ne']
    exact evalMove_sound pairs faith nd aa bb (fun e => ne' (congrArg Prod.fst e)) hc' pv lv
      pr fr (testPair_at test ka kb)
  rcases all_binary checks haW hbW ab with hh | hh
  · exact one a b d haW hbW ne ka kb pro fresh (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    exact one b a (flipOp d) hbW haW (Ne.symm ne) kb ka (bin_flip hd a.1 b.1 ▸ pro)
      (bin_flip hd a.1 b.1 ▸ fresh) (hh _ (flip_flip hd).1)
theorem agree_inputs (r s : Row) (h : ∀ a ∈ inputs, bit r a = bit s a) : r=s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<9
  · let i : Fin 9 := ⟨j,hj⟩
    have hm : inputs.getD i.val zero ∈ inputs := by
      rw [← input_list]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (input_coords i r).symm.trans ((h _ hm).trans (input_coords i s))
  · have le : 512 ≤ 2^j := by
      change 2^9 ≤ 2^j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt le)).trans
      (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le s.isLt le)).symm
def composedOK (p q : List Move) := inputs.all (fun a => movedWord p (movedWord q a) == a)
theorem composed_id {p q} (h : composedOK p q = true) (r : Row) :
    movedRow q (movedRow p r) = r := by
  apply agree_inputs
  intro a ha
  rw [←bit_moved,←bit_moved]
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h a ha)
  rw [eq]
def autoOK (T : Sig) (p : List Move) :=
  (movedWord p T == T) && composedOK p p.reverse && composedOK p.reverse p
theorem rotate_excluded {u T n} {ws : List Sig} (hi : Impossible u T n ws.toFinset)
    (p : List Move) (ok : autoOK T p = true) : Impossible u T n (ws.map (movedWord p.reverse)).toFinset := by
  simp only [autoOK,Bool.and_eq_true,beq_iff_eq] at ok
  have onto : Function.Surjective (movedRow p) := fun r => ⟨movedRow p.reverse r,composed_id ok.2 r⟩
  intro k hk h
  have run := live_rename h (movedRow p) onto
  have goal : rename (movedRow p) T = T := (moved_eq_rename p T).symm.trans ok.1.1
  have inv (x : Sig) : rename (movedRow p) (movedWord p.reverse x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change bit ⟨j,hj⟩ _ = bit ⟨j,hj⟩ _
    rw [bit_rename,bit_moved,composed_id ok.1.2]
  have back : (ws.map (movedWord p.reverse)).toFinset.image (rename (movedRow p)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      simpa only [inv] using hw
    · intro ha
      exact ⟨_,⟨a,ha,rfl⟩,inv a⟩
  rw [goal,back] at run
  exact hi k hk run
abbrev Packing := Nat × Nat × Nat × Nat × Nat × Nat × Nat × (Nat → Nat)
def emptyPacking : Packing := (0,0,0,0,0,0,0,fun _ => 0)
def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)
def lookupWord (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 16 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none
def lookupShort (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 4 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none
abbrev Forest := Nat × Nat × (Nat → Bits × Bits) × List ColumnInfo × List (List Nat) ×
  (Nat → Packing) × (Nat → Nat → Option (Nat × Nat))
def Forest.mask (g : Forest) : Nat := g.1
def Forest.mode (g : Forest) : Bool := !(g.1.testBit 10)
def Forest.cap (g : Forest) : Nat := g.2.1
def Forest.samples (g : Forest) : Nat → Bits × Bits := g.2.2.1
def Forest.cols (g : Forest) : List ColumnInfo := g.2.2.2.1
def Forest.autos (g : Forest) : List (List Nat) := g.2.2.2.2.1
def Forest.levels (g : Forest) : Nat → Packing := g.2.2.2.2.2.1
def Forest.index (g : Forest) : Nat → Nat → Option (Nat × Nat) := g.2.2.2.2.2.2
def wiresOf (g : Forest) :=
  let ws := rawDecor g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)
  ws
theorem wires_faithful (g : Forest) : ∀ a ∈ wiresOf g,
    faithful (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2) a := by
  exact raw_faithful g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)
def targetOf (g : Forest) := chartGoal g.mask
def chartSamples (m : Nat) (v : Nat → Bits) :=
  liftGoal m v
theorem chart_bit (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (chartGoal m) = (chartSamples m v).getLsbD i.val := by
  exact bit_liftGoal m v i
theorem chart_pairs {m : Nat} {p q : Nat → Bits}
    (hp : chartSamples m p = BitVec.allOnes 152) (hq : chartSamples m q = 0) :
    properPairs (chartGoal m) (asRow p) (asRow q) := by
  intro i
  simp only [chart_bit,hp,hq,BitVec.getLsbD_allOnes,i.isLt,decide_true,BitVec.getLsbD_zero]
  simp
def selectLive {α : Type} (bits : Nat) : List α → List α
  | [] => []
  | w::ws => if bits &&& 1 == 1 then w::selectLive (bits >>> 1) ws else selectLive (bits >>> 1) ws
theorem selectLive_sub {α : Type} (bits : Nat) (ws : List α) : (selectLive bits ws).Sublist ws := by
  induction ws generalizing bits with
  | nil => exact List.Sublist.slnil
  | cons a ws ih =>
    unfold selectLive
    split
    · exact List.Sublist.cons₂ _ (ih _)
    · exact List.Sublist.cons _ (ih _)
def prefixWidth (d : Nat) := 10*(d-1)
def denseRowWidth (d flags : Nat) := flags % 16 + (if d=0 then 0 else 10) + flags/16
def denseRowStart (d raw dict : Nat) :=
  (dict % 65536)*prefixWidth d + (dict/65536)*(raw+d)
def forestRecord (tab : Packing) (raw i : Nat) : Nat :=
  let (_,d,_,dict,flags,_,marker,word) := tab
  let width := 10*d+raw+d
  if marker<1024 then packedAt word (i*width) width else
    let off := denseRowStart d raw dict+i*denseRowWidth d flags
    let pre := packedAt word off (flags % 16)
    let lastBits := if d=0 then 0 else 10
    let last := packedAt word (off+flags % 16) lastBits
    let mask := packedAt word (off+flags % 16+lastBits) (flags/16)
    let base := (dict % 65536)*prefixWidth d
    packedAt word (pre*prefixWidth d) (prefixWidth d) |||
      (last <<< prefixWidth d) ||| (packedAt word (base+mask*(raw+d)) (raw+d) <<< (10*d))
def storedDepth (_g : Forest) (depth : Nat) := depth
def readNode (g : Forest) (k i : Nat) : Nat × List Decor × List Decor :=
  let raw := wiresOf g
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*storedDepth g depth
  let width := len+raw.length+depth
  let recp := forestRecord (g.levels k) raw.length i
  let stored := recp &&& ((1 <<< len)-1)
  let ops := stored
  let bank := decodeBank depth ops raw
  (ops,bank,selectLive (recp >>> len) bank)
def getFieldV (x pos width : Nat) := (x >>> pos) &&& ((1 <<< width)-1)
def chosenSteps (bank : List Decor) (ops paid : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let more := chosenSteps bank (ops >>> 10) (paid >>> 1) n
    if paid &&& 1 == 0 then more else
      (getFieldV ops 8 2,(bank.getD (ops &&& 15) defaultDecor).1,
        (bank.getD (getFieldV ops 4 4) defaultDecor).1) :: more
def buildRule (g : Forest) (ops d : Nat) (bank : List Decor) (idx paid : Nat) : Option BoundPool :=
  (g.cols[idx]?).bind fun ci =>
    materialize g.mode (varsX (rawMask g.mask ci)) (chosenSteps bank ops paid d) (subcube ci.1 ci.2.1) ci.2.2.2.2
theorem buildRule_sound (g : Forest)
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    {i ops depth bank paid c} (h : buildRule g ops depth bank i paid = some c) :
    ValidPool g.mode (vars g.mask) (targetOf g) c := by
  unfold buildRule at h
  cases e : g.cols[i]? with
  | none => simp [e] at h
  | some ci =>
    simp only [e,Option.bind_some] at h
    apply materialize_sound _ h
    exact cols ci (List.mem_of_getElem? e)
def getPairs (data : Nat → Nat) (w v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | n+1,pos =>
    let x := packedAt data pos (w+v)
    (x &&& ((1 <<< w)-1),x >>> w) :: getPairs data w v n (pos+w+v)
def forceDatum {α : Type} : Nat → (Nat → α) → α
  | 0, next => next 0
  | n+1, next => next (n+1)
def readSortedHints (data : Nat → Nat) (dict cw d gapBits : Nat) :
    Nat → Nat → Nat → List (Nat × Nat)
  | 0,_,_ => []
  | left+1,st,first =>
    forceDatum st fun pos => forceDatum first fun base =>
    forceDatum (packedAt data pos 32) fun head =>
    forceDatum (Nat.log2 (head ^^^ (head+1))) fun ones =>
    forceDatum (base+(ones <<< gapBits)+packedAt data (pos+ones+1) gapBits) fun key =>
    forceDatum (packedAt data (dict+key*(cw+d)) (cw+d)) fun pair =>
      (pair &&& ((1 <<< cw)-1),pair >>> cw) ::
        readSortedHints data dict cw d gapBits left (pos+ones+1+gapBits) (key+1)
def promoteHints {α : Type} (a b : Nat) (xs : List α) : List α :=
  let rec collect : List α → Nat → List α → List α → List α → List α
    | [],_,first,second,other => first ++ second ++ other.reverse
    | x::tail,i,first,second,other =>
      if i=a then collect tail (i+1) [x] second other
      else if i=b then collect tail (i+1) first [x] other
      else collect tail (i+1) first second (x::other)
  collect xs 0 [] [] []
def forestHints (tab : Packing) (raw i : Nat) : List (Nat × Nat) :=
  let (num,d,cw,dict,flags,ow,marker,data) := tab
  if marker<1024 then
    let start := num*(10*d+raw+d)
    let pos := start+num*ow+packedAt data (start+i*ow) ow
    getPairs data cw d (packedAt data pos 6) (pos+6+marker)
  else
    let off := denseRowStart d raw dict + num*denseRowWidth d flags
    let pairs := off+num*ow
    let priority := decide (4096≤marker)
    let pos := pairs+(marker-(if priority then 4096 else 1024))*(cw+d)+packedAt data (off+i*ow) ow
    let n := packedAt data pos 5
    let gap := packedAt data (pos+5) 3
    if !priority || decide (n≤1) then readSortedHints data pairs cw d gap n (pos+8) 0 else
      let width := (n-1).log2+1
      let a := packedAt data (pos+8) width
      let b := if n=2 then 1-a else packedAt data (pos+8+width) width
      let extra := if n=2 then width else 2*width
      let xs := readSortedHints data pairs cw d gap n (pos+8+extra) 0
      promoteHints a b xs
def stateSet (g : Forest) (k i : Nat) := (readNode g k i).2.2.map Prod.fst
def linkedSet (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Sig) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).map fun perm => (stateSet g k pair.1).map (movedWord (perm.map swapRows).reverse)
theorem linkedSet_sound (g : Forest) (k : Nat)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (earlier : ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset)
    {pair out} (h : linkedSet g k pair = some out) :
    Impossible g.mode (targetOf g) k out.toFinset := by
  unfold linkedSet at h
  split at h
  · contradiction
  next valid =>
    cases e : g.autos[pair.2]? with
    | none => simp [e] at h
    | some perm =>
      simp only [e,Option.map_some,Option.some.injEq] at h
      subst out
      exact rotate_excluded (earlier _ (by omega)) _ (names _ (List.mem_of_getElem? e))
def nodeVerified (g : Forest) (k i : Nat) :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let values := ws.map Prod.fst
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  decide values.Nodup && !(values.contains (targetOf g)) &&
    (if k=0 then true else testAll (k,ws.length,ws,preCov g.mode ws,rules,ls) ws)
theorem nodeVerified_sound (g : Forest) (k i : Nat)
    (samples : properPairs (targetOf g) (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2))
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (prior : k>0 → ∀ j < (g.levels (k-1)).1, Impossible g.mode (targetOf g) (k-1) (stateSet g (k-1) j).toFinset)
    (checked : nodeVerified g k i = true) : Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [nodeVerified,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.contains_eq_mem] at checked
  have hN := checked.1.1
  have hT : targetOf g ∉ stateSet g k i := by simpa [stateSet] using checked.1.2
  by_cases h0 : k=0
  · subst k
    intro t lo h
    have ht : t=0 := by omega
    subst t
    generalize he : (stateSet g 0 i).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact hT (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  apply node_sound (raw:=vars g.mask) samples _ hN hT _ _ (by simpa only [h0,if_false] using checked.2)
  · intro v hv
    apply decode_faithful _ _ _ _ _ (wires_faithful g) v
    exact (selectLive_sub _ _).subset hv
  · intro p hp
    obtain ⟨⟨a,b⟩,_,h⟩ := List.mem_filterMap.mp hp
    exact buildRule_sound g cols h
  · intro tag xs hx
    have e : ((g.index k tag).bind (linkedSet g (k-1)))=some xs := by simpa using hx
    obtain ⟨pair,_,h⟩ := Option.bind_eq_some_iff.mp e
    exact linkedSet_sound g _ names (prior (by omega)) h
def block (g : Forest) (k start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => nodeVerified g k (start+n) && block g k start n
theorem block_at {g k start n} (h : block g k start n=true) (j : Nat) (lo : start≤j) (hi : j<start+n) :
    nodeVerified g k j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [block,Bool.and_eq_true] at h
    by_cases eq : j=start+n
    · simpa [eq] using h.1
    · exact ih h.2 (by omega)
theorem block_merge {g k start a b} (h : block g k start a=true)
    (h' : block g k (start+a) b=true) : block g k start (a+b)=true := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    simp only [block,Bool.and_eq_true] at h'
    simp only [Nat.add_succ,block,Bool.and_eq_true]
    exact ⟨by simpa [Nat.add_assoc] using h'.1,ih h'.2⟩
def checkedTables (g : Forest) (top : Nat) :=
  ∀ k ≤ top, block g k 0 (g.levels k).1 = true
def graphValid (g : Forest) (prior : Nat → Nat) :=
  (chartSamples g.mask (fun j => (g.samples j).1) == BitVec.allOnes 152) &&
  (chartSamples g.mask (fun j => (g.samples j).2) == 0) &&
  g.cols.all (fun c => colCheck g.mask c prior) &&
  g.autos.all (fun p => autoOK (targetOf g) (p.map swapRows))
theorem forest_all (g : Forest) (top : Nat) (prior : Nat → Nat)
    (lower : ∀ q, Lower g.mode (varsX q) (qG_ q) (prior q))
    (geometry : graphValid g prior = true) (rows : checkedTables g top) :
    ∀ k ≤ top, ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [graphValid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at geometry
  intro k
  induction k with
  | zero =>
    intro hk i hi
    apply nodeVerified_sound g 0 i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2 (by omega)
    exact block_at (rows 0 hk) i (by omega) (by omega)
  | succ k ih =>
    intro hk i hi
    apply nodeVerified_sound g _ i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2
      (fun _ => by simpa using ih (by omega))
    exact block_at (rows _ hk) i (by omega) (by omega)
def indexedRoot (g : Forest) (k i : Nat) (ws : List Sig) :=
  decide (i < (g.levels k).1) && sameWords (stateSet g k i) ws
theorem root_index {g top prior k i ws} (low : ∀ q, Lower g.mode (varsX q) (qG_ q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g top) (le : k ≤ top)
    (idx : indexedRoot g k i ws = true) : Impossible g.mode (targetOf g) k ws.toFinset := by
  simp only [indexedRoot,Bool.and_eq_true,decide_eq_true_eq] at idx
  rw [←sameWords_sound idx.2]
  exact forest_all g top prior low geom blocks _ le i idx.1
theorem lower_forest {g prior i hints} (low : ∀ q, Lower g.mode (varsX q) (qG_ q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g g.cap)
    (idx : indexedRoot g g.cap i (vars g.mask) = true) (hp : properB (targetOf g) = true)
    (ess : checkEssential (targetOf g) (vars g.mask) (graphPairs g.mask hints) = true)
    (all : (graphPairs g.mask hints).map Prod.fst = vars g.mask) :
    Lower g.mode (vars g.mask) (targetOf g) (g.cap+1) := by
  apply lower_impossible (qP_ _ hp) (essential_plain ess).1 (essential_plain ess).2 _ (root_index low geom blocks (Nat.le_refl _) idx)
  intro a ha
  apply essential_ok ess a
  rw [all]
  exact List.mem_toFinset.mpr ha
def Known (u : Bool) (entries : List (Nat × Nat)) := ∀ e ∈ entries, Lower u (varsX e.1) (qG_ e.1) e.2
def extendKnown (old : List (Nat × Nat)) (L : Nat) (carries : List (Nat × List Nat)) :=
  carries.map (fun v => (v.1,L)) ++ old
theorem extend_ok {u old L m carries} (previous : Known u old)
    (main : Lower u (varsX m) (qG_ m) L)
    (ok : carries.all (fun v => carryOK v.1 m v.2) = true) :
    Known u (extendKnown old L carries) := by
  intro e he
  rcases List.mem_append.mp he with hx | h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact carry_of (List.all_eq_true.mp ok _ hv) main
  · exact previous e h
theorem baseKnown : Known true [] := by simp [Known]
theorem known_down {u es} (h : Known true es) : Known u es := fun e he => lower_down (h e he)
def lanePlace (v : Nat) (upper : Nat) := 2^153*upper+v
def combineLanes {α : Type} (f : α → Bits) : List α → Nat
  | [] => 0
  | x::xs => lanePlace (f x).toNat (combineLanes f xs)
def units : Nat → Nat
  | 0 => 0
  | n+1 => lanePlace 1 (units n)
theorem laneSmall (x : Bits) : x.toNat < 2^153 :=
  lt_trans x.isLt (by decide +kernel)
theorem place_and (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u &&& lanePlace b.toNat v = lanePlace (a &&& b).toNat (u &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_and,Nat.testBit_and]
theorem place_or (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ||| lanePlace b.toNat v = lanePlace (a ||| b).toNat (u ||| v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_or,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_or,Nat.testBit_or]
theorem place_xor (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ^^^ lanePlace b.toNat v = lanePlace (a ^^^ b).toNat (u ^^^ v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_xor,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_xor,Nat.testBit_xor]
theorem lanes_and {α} (f g : α → Bits) (xs) :
    combineLanes f xs &&& combineLanes g xs = combineLanes (fun x => f x &&& g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_and,ih]
theorem lanes_or {α} (f g : α → Bits) (xs) :
    combineLanes f xs ||| combineLanes g xs = combineLanes (fun x => f x ||| g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_or,ih]
theorem lanes_xor {α} (f g : α → Bits) (xs) :
    combineLanes f xs ^^^ combineLanes g xs = combineLanes (fun x => f x ^^^ g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_xor,ih]
def fullMarks (r packed : Nat) := ((packed+r) >>> 152) &&& r
theorem unit_bit (n i : Nat) (hi : i<n) : (units n).testBit (153*i) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [units,lanePlace,Nat.testBit_two_pow_mul_add _ (by decide +kernel : 1 < 2^153)]
    cases i with
    | zero => simp
    | succ i =>
      have di : 153*(i+1)-153=153*i := by omega
      have ge : ¬153*(i+1)<153 := by omega
      simp only [ge,ite_false,di]
      exact ih _ (by omega)
set_option maxRecDepth 8192 in
theorem guardBit (a : Bits) : (a.toNat+1).testBit 152 = (a==BitVec.allOnes 152) := by
  by_cases h : a=BitVec.allOnes 152
  · subst a
    decide +kernel
  · have lim := a.isLt
    have ne : a.toNat ≠ 2^152-1 := by
      intro eq
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa only [BitVec.toNat_allOnes] using eq
    have lt : a.toNat+1<2^152 := by omega
    rw [Nat.testBit_eq_false_of_lt lt]
    exact (beq_eq_false_iff_ne.mpr h).symm
set_option maxRecDepth 8192 in
theorem mark_at {α} (f : α → Bits) (xs : List α) (i : Nat) (hi : i<xs.length) :
    (fullMarks (units xs.length) (combineLanes f xs)).testBit (153*i) =
      (f xs[i]==BitVec.allOnes 152) := by
  simp only [fullMarks,Nat.testBit_and,Nat.testBit_shiftRight,unit_bit _ _ hi,Bool.and_true]
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [combineLanes,List.length_cons,units,lanePlace]
    have sum (u v x : Nat) : 2^153*u+x+(2^153*v+1)=2^153*(u+v)+(x+1) := by omega
    rw [sum,Nat.testBit_two_pow_mul_add _ (show (f a).toNat+1<2^153 from by have := (f a).isLt; omega)]
    have hi' : i < xs.length+1 := hi
    cases i with
    | zero => simpa using guardBit (f a)
    | succ i =>
      have ge : ¬153*(i+1)+152<153 := by omega
      have di : 153*(i+1)+152-153=153*i+152 := by omega
      simp only [ge,ite_false,di,List.getElem_cons_succ]
      apply ih i (by omega)
abbrev PackedSig := Nat × Nat
abbrev PackedCov := Nat × Nat × Nat
def packedSig {α} (s : α → Signals) (xs : List α) : PackedSig :=
  (combineLanes (fun x => (s x).1) xs,combineLanes (fun x => (s x).2) xs)
def packedCov {α} (c : α → Cov) (xs : List α) : PackedCov :=
  (combineLanes (fun x => (c x).1) xs,combineLanes (fun x => (c x).2.1) xs,
   combineLanes (fun x => (c x).2.2) xs)
def packedColumn (d : Bool) (a : PackedSig) :=
  if d then a.1 ^^^ (a.1 &&& a.2) else a.1 ^^^ a.2
theorem xor_meet (a b : Bits) : a ^^^ (a &&& b) = a &&& ~~~b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
theorem packed_column {α} (s : α → Signals) (xs : List α) (d : Bool) :
    packedColumn d (packedSig s xs) = combineLanes (fun x => column d (s x)) xs := by
  cases d <;> simp only [packedColumn,packedSig,column,Bool.false_eq_true,ite_false,ite_true,lanes_and,lanes_xor,xor_meet]
def packedOp (op : Nat) (a b : PackedSig) : PackedSig :=
  if op=0 then (a.1 &&& b.1,a.2 &&& b.2) else if op=1 then (a.1 ||| b.1,a.2 ||| b.2)
  else if op=2 then (a.1 ^^^ (a.1 &&& b.1),a.2 ^^^ (a.2 &&& b.2))
  else (b.1 ^^^ (b.1 &&& a.1),b.2 ^^^ (b.2 &&& a.2))
theorem packed_op {α} (a b : α → Decor) (xs : List α) (op : Nat) :
    packedOp op (packedSig (fun x => (a x).2) xs) (packedSig (fun x => (b x).2) xs) =
    packedSig (fun x => (dbin op (a x) (b x)).2) xs := by
  by_cases h0 : op=0
  · simp only [packedOp,h0,ite_true,packedSig,lanes_and,dbin,bv]
  by_cases h1 : op=1
  · simp [packedOp,h1,packedSig,lanes_or,dbin,bv]
  by_cases h2 : op=2
  · simp [packedOp,h2,packedSig,lanes_and,lanes_xor,xor_meet,dbin,bv]
  · have e (x y : Bits) : ~~~x &&& y = y &&& ~~~x := BitVec.and_comm _ _
    simp only [packedOp,h0,h1,h2,ite_false,packedSig,lanes_and,lanes_xor,xor_meet,dbin,bv,e]
def takePacked (c : PackedCov) (a b : Nat) (ka kb : Bool) :=
  let without1 := fun w => c.1 ^^^ (c.1 &&& (c.2.1 &&& w))
  let without2 := c.1 ^^^ (c.1 &&& ((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b))))
  if ka then (if kb then c.1 else without1 b)
  else if kb then without1 a else without2
theorem takePacked_ok {α} (c : α → Cov) (a b : α → Bits) (xs : List α) (ka kb : Bool) :
    takePacked (packedCov c xs) (combineLanes a xs) (combineLanes b xs) ka kb =
    combineLanes (fun x => restCov (c x) (a x) (b x) ka kb) xs := by
  cases ka <;> cases kb <;>
    simp only [takePacked,packedCov,lanes_and,lanes_or,lanes_xor,xor_meet,restCov,takeOne,takeTwo,
      Bool.false_eq_true,ite_false,ite_true]
def contextWire (c : NodeContext) (i : Nat) := c.2.2.1.getD i defaultDecor
def checkAt (c : NodeContext) (i j op : Nat) (ka kb : Bool) :=
  let a := contextWire c i
  let b := contextWire c j
  evalMove c op a b (dbin op a b) ka kb
def combField (c : NodeContext) (d ka kb : Bool) (op i j : Nat) :=
  let a := contextWire c i
  let b := contextWire c j
  restCov c.2.2.2.1.1 (column d a.2) (column d b.2) ka kb |||
    column d (dbin op a b).2
def onMarks {α : Type} (f : α → Bool) (mask : Nat) : List α → Bool
  | [] => true
  | x::xs => if mask=0 then true else
    ((mask &&& 1 == 0) || f x) && onMarks f (mask >>> 153) xs
theorem marked_ok {α} (f : α → Bool) (mask : Nat) (xs : List α) (i : Nat) (hi : i<xs.length)
    (bitOn : mask.testBit (153*i)=true) (ok : onMarks f mask xs=true) : f xs[i]=true := by
  induction xs generalizing mask i with
  | nil => simp at hi
  | cons x xs ih =>
    have ne : mask≠0 := by intro e; simp [e] at bitOn
    simp only [onMarks,ne,ite_false,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    cases i with
    | zero =>
      have nonzero : mask &&& 1 ≠ 0 := by
        intro he
        have at0 := congrArg (fun n : Nat => n.testBit 0) he
        simp only [Nat.testBit_and] at at0
        change mask.testBit 0=true at bitOn
        simp [bitOn] at at0
      exact ok.1.resolve_left nonzero
    | succ i =>
      apply ih (mask:=mask >>> 153) (i:=i) (by simpa using hi) _ ok.2
      simpa only [Nat.testBit_shiftRight,Nat.mul_succ,Nat.add_comm] using bitOn
abbrev Batch := Nat × Nat × Nat × List PackedSig × PackedCov
def makeBatch (k n : Nat) (xs : List NodeContext) : Batch :=
  (k,n,units xs.length,(List.range n).map (fun i => packedSig (fun c => (contextWire c i).2) xs),
    packedCov (fun c => c.2.2.2.1.1) xs)
def laneWire (b : Batch) (i : Nat) := b.2.2.2.1.getD i (0,0)
theorem laneWire_at (k n) (xs) {i : Nat} (h : i<n) :
    laneWire (makeBatch k n xs) i = packedSig (fun c => (contextWire c i).2) xs := by
  simp [laneWire,makeBatch,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,h]
theorem masked_comp (d x : Sig) : masked d (neg x) = d ^^^ masked d x := by
  apply bit_ext
  intro r
  simp only [masked,neg,bit,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_xor,r.isLt,decide_true,Bool.true_and]
  cases d.getLsbD r.val <;> cases x.getLsbD r.val <;> rfl
def constantLoss (p : Decor → Bool) (a : Decor) (keep : Bool) :=
  if keep then 0 else (p a).toNat
theorem lossBound (p : Decor → Bool) (ws : List Decor) (a : Decor) (keep : Bool) :
    ws.countP p ≤ (delOne ws a keep).countP p + constantLoss p a keep := by
  cases keep
  · simp only [delOne,Bool.false_eq_true,ite_false,constantLoss,List.countP_erase]
    split
    next h => simp [h.2]; omega
    next => omega
  · simp [delOne,constantLoss]
theorem keptCount (p : Decor → Bool) (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    ws.countP p - constantLoss p a ka - constantLoss p b kb ≤
    (delTwo ws a b ka kb).countP p := by
  have h1 := lossBound p ws a ka
  have h2 := lossBound p (delOne ws a ka) b kb
  simp only [delTwo]
  omega
noncomputable def force {β : Type} (n : Nat) (f : Nat → β) : β := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n
theorem force_eq {β : Type} (n : Nat) (f : Nat → β) : force n f = f n := by cases n <;> rfl
noncomputable def forceMap {α β : Type} (f : α → Nat) (l : List α) : (List Nat → β) → β :=
  List.rec (fun k => k []) (fun a _ ih k => force (f a) fun x => ih fun xs => k (x::xs)) l
theorem forceMap_eq {α β : Type} (f : α → Nat) (l : List α) (k : List Nat → β) : forceMap f l k = k (l.map f) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change force (f a) (fun x => forceMap f l fun xs => k (x::xs)) = _
    rw [force_eq,ih]
    rfl
def nmask (d : Nat) (a : Sig) : Nat := Nat.land a.toNat d
noncomputable def anyEq (m : Nat) (l : List Nat) : Bool := List.rec false (fun v _ ih => or (Nat.beq m v) ih) l
def nconst (d m : Nat) : Bool := or (Nat.beq m 0) (Nat.beq m d)
noncomputable def navail (u : Bool) (d : Nat) (pm : List Nat) (m : Nat) : Bool :=
  or (or (nconst d m) (anyEq m pm)) (and u (anyEq (Nat.xor d m) pm))
theorem nmask_eq (d a : Sig) : nmask d.toNat a = (masked d a).toNat := (BitVec.toNat_and _ _).symm
theorem beq_toNat (a b : Sig) : Nat.beq a.toNat b.toNat = (a==b) := by
  rw [Bool.eq_iff_iff,Nat.beq_eq,beq_iff_eq]
  exact BitVec.toNat_inj
theorem nconst_eq (d a : Sig) : nconst d.toNat (nmask d.toNat a) = isMaskedConstant d a := by
  rw [nmask_eq]
  have e : Nat.beq (masked d a).toNat 0 = (masked d a == zero) := by
    have z0 : zero.toNat=0 := by simp [zero]
    rw [←beq_toNat,z0]
  rw [nconst,e,beq_toNat]
  rfl
theorem anyEq_eq (x d : Sig) (pool : List Sig) : anyEq x.toNat (pool.map (nmask d.toNat)) = (pool.map (masked d)).any (fun v => v==x) := by
  induction pool with
  | nil => rfl
  | cons a l ih =>
    change or (Nat.beq x.toNat (nmask d.toNat a)) (anyEq x.toNat (l.map (nmask d.toNat))) = _
    rw [ih,nmask_eq,beq_toNat,List.map_cons,List.any_cons,Bool.beq_comm]
theorem navail_eq (u : Bool) (d a : Sig) (pool : List Sig) :
    navail u d.toNat (pool.map (nmask d.toNat)) (nmask d.toNat a) = availableB u d pool a := by
  have x : Nat.xor d.toNat (masked d a).toNat = (masked d (neg a)).toNat := by
    rw [masked_comp]
    exact (BitVec.toNat_xor _ _).symm
  rw [navail,nconst_eq,nmask_eq,x,anyEq_eq,anyEq_eq]
  simp only [availableB,isMaskedConstant]
def unav (u : Bool) (p : BoundPool) (w : Decor) : Nat := cond (availableB u p.domain p.wires w.1) 0 1
def slowCost (u : Bool) (p : BoundPool) (ws : List Decor) (k : Nat) (a b : Decor) (op : Nat) (ka kb : Bool) : Bool :=
  let const := fun w : Decor => isMaskedConstant p.domain w.1
  let z := bin op a.1 b.1
  let cm := ws.countP const - constantLoss const a ka - constantLoss const b kb + (isMaskedConstant p.domain z).toNat
  (((ws.map (unav u p)).sum == cond ka 0 (unav u p a) + cond kb 0 (unav u p b)) &&
    decide (k+p.paid+(!availableB u p.domain p.wires z).toNat < p.bound+cm)) &&
    (availableB u p.domain p.wires z || (availableB u p.domain p.wires a.1 && availableB u p.domain p.wires b.1))
def zN (op x y : Nat) : Nat := cond (Nat.beq op 0) (Nat.land x y) (cond (Nat.beq op 1) (Nat.lor x y)
  (cond (Nat.beq op 2) (Nat.xor x (Nat.land x y)) (Nat.xor y (Nat.land x y))))
theorem zN_eq (op : Nat) (d a b : Sig) : zN op (nmask d.toNat a) (nmask d.toNat b) = nmask d.toNat (bin op a b) := by
  have tn (x y : Sig) : Nat.land x.toNat y.toNat = (x &&& y).toNat := (BitVec.toNat_and x y).symm
  have tx (x y : Sig) : Nat.xor x.toNat y.toNat = (x ^^^ y).toNat := (BitVec.toNat_xor x y).symm
  have tor (x y : Sig) : Nat.lor x.toNat y.toNat = (x ||| y).toNat := (BitVec.toNat_or x y).symm
  simp only [nmask_eq]
  unfold zN
  by_cases h0 : op=0
  · subst h0
    change Nat.land _ _ = _
    rw [tn]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,ite_true,BitVec.getLsbD_and]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  by_cases h1 : op=1
  · subst h1
    change Nat.lor _ _ = _
    rw [tor]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,Nat.one_ne_zero,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_or]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  have e0 : Nat.beq op 0=false := Bool.eq_false_iff.mpr (fun h => h0 (Nat.eq_of_beq_eq_true h))
  have e1 : Nat.beq op 1=false := Bool.eq_false_iff.mpr (fun h => h1 (Nat.eq_of_beq_eq_true h))
  by_cases h2 : op=2
  · subst h2
    change Nat.xor _ (Nat.land _ _) = _
    rw [tn,tx]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,r.isLt,decide_true,Bool.true_and]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  have e2 : Nat.beq op 2=false := Bool.eq_false_iff.mpr (fun h => h2 (Nat.eq_of_beq_eq_true h))
  rw [e0,e1,e2]
  change Nat.xor _ (Nat.land _ _) = _
  rw [tn,tx]
  congr 1
  apply bit_ext
  intro r
  simp only [masked,bin,bit,h0,h1,h2,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,r.isLt,decide_true,Bool.true_and]
  cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
def nloss (d x : Nat) (keep : Bool) : Nat := cond keep 0 (cond (nconst d x) 1 0)
theorem nloss_eq (d : Sig) (a : Decor) (keep : Bool) :
    nloss d.toNat (nmask d.toNat a.1) keep = constantLoss (fun w : Decor => isMaskedConstant d w.1) a keep := by
  rw [nloss,nconst_eq,constantLoss]
  cases keep
  · cases isMaskedConstant d a.1 <;> rfl
  · rfl
abbrev QS := Nat × Nat × Nat × Nat × Nat × List Nat × List Nat × Bool
noncomputable def quickSpec (u : Bool) (k : Nat) (ws : List Decor) (p : BoundPool) : QS :=
  let d := p.domain.toNat
  let ms := ws.map (fun w : Decor => nmask d w.1)
  (d,ms.countP (nconst d),p.bound,Nat.add k p.paid,(ms.map fun m => cond (navail u d (p.wires.map (nmask d)) m) 0 1).sum,ms,p.wires.map (nmask d),u)
noncomputable def forceBool {β : Type} (b : Bool) (f : Bool → β) : β := Bool.rec (f false) (f true) b
noncomputable def forcePool {β : Type} (u : Bool) (k : Nat) (ws : List Decor) (p : BoundPool) (f : QS → β) : β :=
  force p.domain.toNat fun d => forceMap (nmask d) p.wires fun pm => forceMap (fun w : Decor => nmask d w.1) ws fun ms =>
  force (ms.countP (nconst d)) fun c => force p.bound fun l => force (Nat.add k p.paid) fun t =>
  force (ms.map fun m => cond (navail u d pm m) 0 1).sum fun v => forceBool u fun u => f (d,c,l,t,v,ms,pm,u)
theorem forcePool_eq {β : Type} (u k ws p) (f : QS → β) : forcePool u k ws p f = f (quickSpec u k ws p) := by
  have e (b : Bool) (f : Bool → β) : forceBool b f = f b := by cases b <;> rfl
  simp only [forcePool,force_eq,forceMap_eq,e]
  rfl
noncomputable def forcePools {β : Type} (u : Bool) (k : Nat) (ws : List Decor) (ps : List BoundPool) : (List QS → β) → β :=
  List.rec (fun f => f []) (fun p _ ih f => forcePool u k ws p fun q => ih fun qs => f (q::qs)) ps
theorem forcePools_eq {β : Type} (u k ws ps) (f : List QS → β) : forcePools u k ws ps f = f (ps.map (quickSpec u k ws)) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    change forcePool u k ws p (fun q => forcePools u k ws ps fun qs => f (q::qs)) = _
    rw [forcePool_eq,ih]
    rfl
def kwN (v : Nat) : Nat :=
  let n := v % 2305843009213693921
  (n*(n+971)) % 2305843009213693921
abbrev Lane := NodeContext × Nat × Nat × List QS × List Nat × Nat
noncomputable def laneOf (c : NodeContext) : Lane :=
  let ws := c.2.2.1.map (fun w : Decor => w.1.toNat)
  (c,c.2.2.1.length,cond c.2.2.2.1.2 4 2,c.2.2.2.2.1.map (quickSpec c.2.2.2.1.2 (c.1-1) c.2.2.1),ws,(ws.map kwN).sum)
noncomputable def forceLanes {β : Type} (cs : List NodeContext) : (List Lane → β) → β :=
  List.rec (fun f => f []) (fun c _ ih f => force c.2.2.1.length fun n => force (cond c.2.2.2.1.2 4 2) fun l =>
    forceMap (fun w : Decor => w.1.toNat) c.2.2.1 fun ws => force (ws.map kwN).sum fun t =>
    forcePools c.2.2.2.1.2 (c.1-1) c.2.2.1 c.2.2.2.2.1 fun qs => ih fun ys => f ((c,n,l,qs,ws,t)::ys)) cs
theorem forceLanes_eq {β : Type} (cs) (f : List Lane → β) : forceLanes cs f = f (cs.map laneOf) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    change force c.2.2.1.length (fun n => force (cond c.2.2.2.1.2 4 2) fun l =>
      forceMap (fun w : Decor => w.1.toNat) c.2.2.1 fun ws => force (ws.map kwN).sum fun t =>
      forcePools c.2.2.2.1.2 (c.1-1) c.2.2.1 c.2.2.2.2.1 fun qs => forceLanes cs fun ys => f ((c,n,l,qs,ws,t)::ys)) = _
    rw [force_eq,force_eq,forceMap_eq,force_eq,forcePools_eq,ih]
    rfl
noncomputable def fastCost (s : QS) (i j op : Nat) (ka kb : Bool) : Bool :=
  force (s.2.2.2.2.2.1.getD i 0) fun x => force (s.2.2.2.2.2.1.getD j 0) fun y =>
  let av := navail s.2.2.2.2.2.2.2 s.1 s.2.2.2.2.2.2.1
  let hi := Nat.add s.2.2.1 (Nat.sub (Nat.sub s.2.1 (nloss s.1 x ka)) (nloss s.1 y kb))
  let lo := s.2.2.2.1
  and (Nat.beq s.2.2.2.2.1 (Nat.add (cond ka 0 (cond (av x) 0 1)) (cond kb 0 (cond (av y) 0 1))))
  (cond (Nat.ble (Nat.succ lo) hi)
    (force (zN op x y) fun z => or (av z) (and (Nat.ble (Nat.add lo 2) hi) (and (av x) (av y))))
    (cond (Nat.ble lo hi) (nconst s.1 (zN op x y)) false))
theorem spec_get {d : Nat} (ws : List Decor) (i : Nat) (hd : nmask d zero=0) :
    (ws.map (fun w : Decor => nmask d w.1)).getD i 0 = nmask d (ws.getD i defaultDecor).1 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? with
  | none => exact hd.symm
  | some v => rfl
theorem fast_slow {u k p ws i j op ka kb} (h : fastCost (quickSpec u k ws p) i j op ka kb=true) :
    slowCost u p ws k (ws.getD i defaultDecor) (ws.getD j defaultDecor) op ka kb=true := by
  have z0 : nmask p.domain.toNat zero=0 := by
    have : zero.toNat=0 := by simp [zero]
    simp [nmask,this]
  have su : (((ws.map (fun w : Decor => nmask p.domain.toNat w.1)).map fun m => cond (navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat)) m) 0 1).sum) =
      (ws.map (unav u p)).sum := by
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro w _
    change cond (navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat)) (nmask p.domain.toNat w.1)) 0 1 = _
    rw [navail_eq]
    rfl
  simp only [fastCost,quickSpec,force_eq,spec_get _ _ z0,su,List.countP_map,Function.comp_def,nconst_eq] at h
  generalize ws.getD i defaultDecor=a at h ⊢
  generalize ws.getD j defaultDecor=b at h ⊢
  replace h : and (Nat.beq (ws.map (unav u p)).sum (Nat.add (cond ka 0 (cond ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat a.1)) 0 1)) (cond kb 0 (cond ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat b.1)) 0 1))))
   (cond (Nat.ble (Nat.succ (Nat.add k p.paid)) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb))))
    (or ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (zN op (nmask p.domain.toNat a.1) (nmask p.domain.toNat b.1))) (and (Nat.ble (Nat.add (Nat.add k p.paid) 2) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb)))) (and ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat a.1)) ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat b.1)))))
    (cond (Nat.ble (Nat.add k p.paid) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb)))) (nconst p.domain.toNat (zN op (nmask p.domain.toNat a.1) (nmask p.domain.toNat b.1))) false)) = true := h
  rw [zN_eq,nconst_eq,navail_eq,navail_eq,navail_eq,nloss_eq,nloss_eq] at h
  have ca : isMaskedConstant p.domain (bin op a.1 b.1)=true → availableB u p.domain p.wires (bin op a.1 b.1)=true := by
    intro zc
    simp only [availableB,isMaskedConstant,Bool.or_eq_true] at zc ⊢
    exact Or.inl (Or.inl zc)
  simp only [Nat.add_eq,Nat.sub_eq,Nat.succ_eq_add_one,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨hu,h⟩ := h
  simp only [slowCost,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨hu,?_⟩,?_⟩
  all_goals
    generalize ws.countP (fun w => isMaskedConstant p.domain w.1) - constantLoss (fun w : Decor => isMaskedConstant p.domain w.1) a ka -
      constantLoss (fun w : Decor => isMaskedConstant p.domain w.1) b kb = c at h ⊢
    generalize isMaskedConstant p.domain (bin op a.1 b.1)=r at h ca ⊢
    generalize availableB u p.domain p.wires (bin op a.1 b.1)=q at h ca ⊢
    cases h1 : Nat.ble (k+p.paid+1) (p.bound+c)
    · rw [h1] at h
      cases h2 : Nat.ble (k+p.paid) (p.bound+c)
      · simp [h2] at h
      · have := Nat.ble_eq.mp h2
        simp only [h2,cond_true,cond_false] at h
        subst h
        rw [ca rfl]
        simp <;> omega
    · rw [h1] at h
      have l1 := Nat.ble_eq.mp h1
      simp only [cond_true,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at h
      rcases h with rfl | ⟨l2,ha,hb⟩
      · simp <;> omega
      · first
        | (have : (!q).toNat ≤ 1 := Bool.toNat_le _
           omega)
        | simp [ha,hb]
theorem anyEq_iff (m : Nat) (l : List Nat) : anyEq m l=true ↔ m ∈ l := by
  induction l with
  | nil => simp [anyEq]
  | cons a l ih =>
    change or (Nat.beq m a) (anyEq m l)=true ↔ _
    rw [Bool.or_eq_true,ih,Nat.beq_eq,List.mem_cons]
noncomputable def linkAt (fl : Nat → Option (List Nat)) (l : Lane) (i j op : Nat) (ka kb : Bool) : Bool :=
  force (l.2.2.2.2.1.getD i 0) fun x => force (l.2.2.2.2.1.getD j 0) fun y => force (zN op x y) fun z =>
  Option.rec false (fun ys => forceMap (fun v => v) ys fun ys =>
    and (anyEq z ys) (and (l.2.2.2.2.1.all fun v => or (and (not ka) (Nat.beq v x)) (or (and (not kb) (Nat.beq v y)) (anyEq v ys)))
      (ys.all fun v => or (Nat.beq v z) (and (and (or ka (not (Nat.beq v x))) (or kb (not (Nat.beq v y)))) (anyEq v l.2.2.2.2.1)))))
    (fl (Nat.add (kwN z) (Nat.sub (Nat.sub l.2.2.2.2.2 (cond ka 0 (kwN x))) (cond kb 0 (kwN y)))))
theorem keySet_sum (xs : List Sig) : keySet xs = (xs.map keyWord).sum := by
  have go (a : Nat) : xs.foldl (fun v x => v+keyWord x) a = a+(xs.map keyWord).sum := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,Nat.add_assoc]
  exact (go 0).trans (Nat.zero_add _)
theorem delTwo_sum (f : Decor → Nat) {ws : List Decor} {a b : Decor} (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) (ka kb : Bool) :
    ((delTwo ws a b ka kb).map f).sum = (ws.map f).sum - (cond ka 0 (f a)) - (cond kb 0 (f b)) := by
  have er {l : List Decor} {x : Decor} (hx : x ∈ l) : (l.map f).sum = f x + ((l.erase x).map f).sum := by
    have := ((List.perm_cons_erase hx).map f).sum_eq
    rwa [List.map_cons,List.sum_cons] at this
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  have e1 := er ha
  have e2 := er hb
  have e3 := er hm
  cases ka <;> cases kb <;> simp only [delTwo,delOne,Bool.false_eq_true,ite_true,ite_false,cond_true,cond_false] <;> omega
theorem fastCost_good {u p k ws a b op ka kb} (ha : a∈ws) (hb : b∈ws) (ne : a≠b) (al : allowedB u op=true)
    (h : slowCost u p ws k a b op ka kb=true) :
    scalarPoolCut u p k ((delTwo ws a b ka kb).map Prod.fst) (movedChoice op a b)=true := by
  let const := fun w : Decor => isMaskedConstant p.domain w.1
  let z := bin op a.1 b.1
  let rest := delTwo ws a b ka kb
  have ck := keptCount const ws a b ka kb
  change ws.countP const - constantLoss const a ka - constantLoss const b kb ≤ rest.countP const at ck
  simp only [slowCost,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨hu,hc⟩,hz⟩ := h
  have sum := delTwo_sum (unav u p) ha hb ne ka kb
  rw [hu] at sum
  have zs : ((delTwo ws a b ka kb).map (unav u p)).sum=0 := by omega
  have hs : (rest.map Prod.fst).all (availableB u p.domain p.wires)=true := by
    apply List.all_eq_true.mpr
    intro _ hm
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    have v := List.sum_eq_zero_iff.mp zs _ (List.mem_map_of_mem hw)
    cases e : availableB u p.domain p.wires w.1
    · simp [unav,e] at v
    · rfl
  have opOK : (!(!availableB u p.domain p.wires z) || choiceOK u p.domain p.wires (movedChoice op a b))=true := by
    simp only [Bool.or_eq_true,Bool.and_eq_true] at hz
    rcases hz with hz | ⟨x,y⟩
    · simp [z,hz]
    · simp [choiceOK,movedChoice,x,y,al]
  change k+p.paid+(!availableB u p.domain p.wires z).toNat < p.bound+(ws.countP const - constantLoss const a ka -
        constantLoss const b kb+(isMaskedConstant p.domain z).toNat) at hc
  dsimp only [rest] at hs
  have ez : choiceVal (movedChoice op a b)=z := rfl
  simp only [scalarPoolCut,ez,hs,opOK,Bool.and_true,decide_eq_true_eq,List.countP_cons,
      List.countP_map,Function.comp_def]
  change k+p.paid+(!availableB u p.domain p.wires z).toNat <
      p.bound+(rest.countP const + if isMaskedConstant p.domain z then 1 else 0)
  cases hc' : isMaskedConstant p.domain z <;> simp [hc'] at hc ⊢ <;> omega
theorem zN_full (op : Nat) (a b : Sig) : zN op a.toNat b.toNat = (bin op a b).toNat := by
  have e (v : Sig) : nmask one.toNat v = v.toNat := by
    rw [nmask_eq]
    congr 1
    exact BitVec.and_allOnes
  have := zN_eq op one a b
  rwa [e,e,e] at this
theorem getW (ws : List Decor) (i : Nat) :
    (ws.map (fun w : Decor => w.1.toNat)).getD i 0 = (ws.getD i defaultDecor).1.toNat := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? with
  | none =>
    have z0 : zero.toNat=0 := by simp [zero]
    exact z0.symm
  | some v => rfl
theorem wire_ne {c : NodeContext} {i j} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length) (hij : i≠j) : (contextWire c i).1 ≠ (contextWire c j).1 := by
  have gi : contextWire c i = c.2.2.1[i] := by simp [contextWire,List.getD_eq_getElem?_getD,hi]
  have gj : contextWire c j = c.2.2.1[j] := by simp [contextWire,List.getD_eq_getElem?_getD,hj]
  rw [gi,gj]
  intro e
  apply hij
  apply (List.Nodup.getElem_inj_iff nd (hi:=by simpa using hi) (hj:=by simpa using hj)).mp
  simpa using e
theorem link_sound {c : NodeContext} {fl i j op ka kb} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ xs ∈ c.2.2.2.2.2 tag, ys=xs.map BitVec.toNat)
    (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length) (hij : i≠j) (h : linkAt fl (laneOf c) i j op ka kb=true) :
    (c.2.2.2.2.2 (keySet (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst))).any (sameWords
      (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst))=true := by
  have mem (t) (ht : t<c.2.2.1.length) : contextWire c t ∈ c.2.2.1 := by
    simp [contextWire,List.getD_eq_getElem?_getD,ht]
  have hne := wire_ne nd hi hj hij
  have ha := mem i hi
  have hb := mem j hj
  have hab : contextWire c i ≠ contextWire c j := fun e => hne (congrArg Prod.fst e)
  have kv (v : Sig) := kept_value nd ha hb ka kb v
  have sum := delTwo_sum (fun w : Decor => keyWord w.1) ha hb hab ka kb
  have wi : contextWire c i = c.2.2.1.getD i defaultDecor := rfl
  have wj : contextWire c j = c.2.2.1.getD j defaultDecor := rfl
  simp only [linkAt,laneOf,force_eq,getW,←wi,←wj,zN_full] at h
  generalize contextWire c i=a at *
  generalize contextWire c j=b at *
  change Option.rec false _ (fl (keyWord (bin op a.1 b.1)+(((c.2.2.1.map (fun w : Decor => w.1.toNat)).map kwN).sum -
    (cond ka 0 (keyWord a.1)) - (cond kb 0 (keyWord b.1)))))=true at h
  have tot : ((c.2.2.1.map (fun w : Decor => w.1.toNat)).map kwN).sum = (c.2.2.1.map (fun w : Decor => keyWord w.1)).sum := by
    rw [List.map_map]
    rfl
  rw [tot,←sum] at h
  have tag : keySet (choiceVal (movedChoice op a b) :: (delTwo c.2.2.1 a b ka kb).map Prod.fst) =
      keyWord (bin op a.1 b.1)+((delTwo c.2.2.1 a b ka kb).map (fun w : Decor => keyWord w.1)).sum := by
    rw [keySet_sum,List.map_cons,List.sum_cons,List.map_map]
    rfl
  rw [←tag] at h
  generalize keySet (choiceVal (movedChoice op a b) :: (delTwo c.2.2.1 a b ka kb).map Prod.fst)=t at h ⊢
  cases hf : fl t with
  | none => simp [hf] at h
  | some ys =>
    obtain ⟨xs,hx,rfl⟩ := hfl t ys hf
    rw [hf] at h
    simp only [forceMap_eq,List.map_id',Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,anyEq_iff,Nat.beq_eq,Bool.not_eq_true'] at h
    obtain ⟨h1,h2,h3⟩ := h
    have back {v : Sig} (hv : v.toNat ∈ xs.map BitVec.toNat) : v ∈ xs := by
      obtain ⟨w,hw,e⟩ := List.mem_map.mp hv
      exact BitVec.toNat_inj.mp e ▸ hw
    apply List.any_eq_true.mpr
    refine ⟨xs,hx,?_⟩
    simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq]
    constructor
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact back h1
      · obtain ⟨hw,va,vb⟩ := (kv v).mp hv
        obtain ⟨w,hm,rfl⟩ := List.mem_map.mp hw
        rcases h2 _ (List.mem_map_of_mem hm) with ⟨x,y⟩ | ⟨x,y⟩ | x
        · rcases va with va | va
          · exact absurd (BitVec.toNat_inj.mp y) va
          · simp [va] at x
        · rcases vb with vb | vb
          · exact absurd (BitVec.toNat_inj.mp y) vb
          · simp [vb] at x
        · exact back x
    · intro v hv
      rcases h3 _ (List.mem_map_of_mem hv) with x | ⟨⟨x,y⟩,m⟩
      · exact List.mem_cons.mpr (Or.inl (BitVec.toNat_inj.mp x))
      · refine List.mem_cons_of_mem _ ((kv v).mpr ⟨?_,?_,?_⟩)
        · obtain ⟨w,hw,e⟩ := List.mem_map.mp m
          exact BitVec.toNat_inj.mp e ▸ List.mem_map_of_mem hw
        · rcases x with x | x
          · exact Or.inr x
          · refine Or.inl fun e => ?_
            subst e
            simp at x
        · rcases y with x | x
          · exact Or.inr x
          · refine Or.inl fun e => ?_
            subst e
            simp at x
noncomputable def fallbackAt (fl : Nat → Option (List Nat)) (l : Lane) (i j op : Nat) (ka kb : Bool) : Bool :=
  or (and (and (Nat.ble (Nat.succ i) l.2.1) (and (Nat.ble (Nat.succ j) l.2.1) (and (Nat.ble (Nat.succ op) l.2.2.1) (not (Nat.beq i j)))))
    (or (l.2.2.2.1.any fun s => fastCost s i j op ka kb) (linkAt fl l i j op ka kb))) (checkAt l.1 i j op ka kb)
theorem fallback_sound {c : NodeContext} {fl i j op ka kb} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ xs ∈ c.2.2.2.2.2 tag, ys=xs.map BitVec.toNat)
    (h : fallbackAt fl (laneOf c) i j op ka kb=true) :
    checkAt c i j op ka kb=true := by
  simp only [fallbackAt,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨⟨hi,hj,ho,hn⟩,h | h⟩ | h
  · have hi := Nat.ble_eq.mp hi
    have hj := Nat.ble_eq.mp hj
    have ho := Nat.ble_eq.mp ho
    change Nat.succ i ≤ c.2.2.1.length at hi
    change Nat.succ j ≤ c.2.2.1.length at hj
    change Nat.succ op ≤ cond c.2.2.2.1.2 4 2 at ho
    have al : allowedB c.2.2.2.1.2 op=true := by
      cases hu : c.2.2.2.1.2 <;> simp [hu] at ho <;> simp [allowedB] <;> omega
    have mem (t) (ht : t<c.2.2.1.length) : contextWire c t ∈ c.2.2.1 := by
      simp [contextWire,List.getD_eq_getElem?_getD,ht]
    obtain ⟨_,hm,ok⟩ := List.any_eq_true.mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    have hne := wire_ne nd hi hj (fun e => by simp [e] at hn)
    have closed := fastCost_good (mem i hi) (mem j hj) (fun e => hne (congrArg Prod.fst e)) al (fast_slow ok)
    have cut : c.2.2.2.2.1.any (fun p => scalarPoolCut c.2.2.2.1.2 p (c.1-1)
        ((delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst)
        (movedChoice op (contextWire c i) (contextWire c j)))=true :=
      List.any_eq_true.mpr ⟨p,hp,closed⟩
    simp only [checkAt,evalMove,closeChild,cut,Bool.or_true]
    repeat' split
    all_goals rfl
  · have cut := link_sound nd hfl (Nat.ble_eq.mp hi) (Nat.ble_eq.mp hj) (fun e => by simp [e] at hn) h
    simp only [checkAt,evalMove,closeChild,cut,Bool.true_or]
    repeat' split
    all_goals rfl
  · exact h
def swapIdx (v t : Nat) : Nat := cond (Nat.beq t (v &&& 15)) (v >>> 4) (cond (Nat.beq t (v >>> 4)) (v &&& 15) t)
def validSwap (v : Nat) : Bool := and (Nat.ble ((v &&& 15)+1) (v >>> 4)) (Nat.ble ((v >>> 4)+1) 9)
set_option maxRecDepth 8192 in
theorem swap_table : ∀ v : Fin 144, validSwap v.val=true → ∀ t : Fin 9, swapIdx v.val t.val<9 ∧
    wordMove (swapRows v.val) (inputs.getD t.val zero) = inputs.getD (swapIdx v.val t.val) zero := by decide +kernel
theorem swap_input {v t : Nat} (hv : validSwap v=true) (ht : t<9) : swapIdx v t<9 ∧
    wordMove (swapRows v) (inputs.getD t zero) = inputs.getD (swapIdx v t) zero := by
  have lt : v<144 := by
    simp only [validSwap,Bool.and_eq_true,Nat.ble_eq,Nat.shiftRight_eq_div_pow] at hv
    omega
  exact swap_table ⟨v,lt⟩ hv ⟨t,ht⟩
def idxOf (perm : List Nat) (t : Nat) : Nat := perm.foldl (fun t v => swapIdx v t) t
theorem idx_move {perm : List Nat} (ok : perm.all validSwap=true) {t : Nat} (ht : t<9) :
    movedWord (perm.map swapRows).reverse (inputs.getD t zero) = inputs.getD (idxOf perm t) zero := by
  rw [movedWord,List.foldr_reverse,List.foldl_map]
  induction perm generalizing t with
  | nil => rfl
  | cons v perm ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨lt,e⟩ := swap_input ok.1 ht
    rw [List.foldl_cons,e,ih ok.2 lt]
    rfl
noncomputable def decodeN : Nat → Nat → List Nat → List Nat
  | 0,_,ws => ws
  | n+1,bits,ws => force (zN ((bits >>> 8) &&& 3) (ws.getD (bits &&& 15) 0) (ws.getD ((bits >>> 4) &&& 15) 0))
      fun z => decodeN n (bits >>> 10) (ws++[z])
theorem decodeN_eq (F : Sig → Nat) (F0 : F zero=0) (Fb : ∀ op a b, F (bin op a b)=zN op (F a) (F b))
    (n bits : Nat) (ds : List Decor) :
    (decodeBank n bits ds).map (fun w => F w.1) = decodeN n bits (ds.map fun w => F w.1) := by
  have gd (ds : List Decor) (i : Nat) : (ds.map fun w => F w.1).getD i 0 = F (ds.getD i defaultDecor).1 := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases ds[i]? with
    | none => exact F0.symm
    | some v => rfl
  induction n generalizing bits ds with
  | zero => rfl
  | succ n ih =>
    rw [decodeN,force_eq,decodeBank,ih,gd,gd,←Fb,List.map_append]
    rfl
theorem selectLive_map {α β : Type} (f : α → β) (bits : Nat) (ws : List α) :
    (selectLive bits ws).map f = selectLive bits (ws.map f) := by
  induction ws generalizing bits with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,selectLive,selectLive]
    split
    · rw [List.map_cons,ih]
    · exact ih _
noncomputable def fastState (g : Forest) (k i : Nat) (perm : List Nat) : List Nat :=
  let raw := (selected g.mask).map fun e => (inputs.getD (idxOf perm e.1) zero).toNat
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*depth
  force (forestRecord (g.levels k) (selected g.mask).length i) fun rec =>
  selectLive (rec >>> len) (decodeN depth (rec &&& ((1 <<< len)-1)) raw)
theorem fastState_eq (g : Forest) (k i : Nat) {perm : List Nat} (ok : perm.all validSwap=true) :
    fastState g k i perm = ((stateSet g k i).map (movedWord (perm.map swapRows).reverse)).map BitVec.toNat := by
  let ms := (perm.map swapRows).reverse
  let F (a : Sig) : Nat := (movedWord ms a).toNat
  have F0 : F zero=0 := by
    change (movedWord ms zero).toNat=0
    rw [moved_eq_rename,(rename_constants _).1]
    simp [zero]
  have Fb (op a b) : F (bin op a b)=zN op (F a) (F b) := by
    change (movedWord ms (bin op a b)).toNat = zN op (movedWord ms a).toNat (movedWord ms b).toNat
    rw [zN_full,moved_eq_rename,rename_bin,moved_eq_rename,moved_eq_rename]
  have raw : (wiresOf g).map (fun w => F w.1) = (selected g.mask).map fun e => (inputs.getD (idxOf perm e.1) zero).toNat := by
    simp only [wiresOf,rawDecor,List.map_map]
    apply List.map_congr_left
    rintro ⟨j,a⟩ hm
    obtain ⟨hj,rfl⟩ := selected_entry hm
    exact congrArg BitVec.toNat (idx_move ok hj)
  have len : (wiresOf g).length = (selected g.mask).length := by simp [wiresOf,rawDecor]
  unfold fastState stateSet readNode
  rcases g.levels k with ⟨a,depth,b,c,d,e,f,data⟩
  simp only [force_eq,storedDepth,len]
  rw [List.map_map,List.map_map,selectLive_map,←raw,←decodeN_eq F F0 Fb]
  rfl
noncomputable def linkedFast (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Nat) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).bind fun perm => cond (perm.all validSwap) (some (fastState g k pair.1 perm)) none
noncomputable def flOf (g : Forest) (k : Nat) : Nat → Option (List Nat) := fun tag => (g.index k tag).bind (linkedFast g (k-1))
noncomputable def batchMove (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i j op : Nat) (ka kb : Bool) :=
  let (k,n,r,_,cov) := b
  let len := 1+(n-(if ka then 0 else 1)-(if kb then 0 else 1))
  if len>k then true else
    let a := laneWire b i
    let b' := laneWire b j
    let z := packedOp op a b'
    let mask := fullMarks r (takePacked cov (packedColumn (!u) a) (packedColumn (!u) b') ka kb ||| packedColumn (!u) z)
    onMarks (fun c => fallbackAt fl c i j op ka kb) mask xs
theorem batchMove_at {fl u} (k n) (xs : List NodeContext) {i j op : Nat} {ka kb}
    (hi : i<n) (hj : j<n) {q : Nat} (hq : q<xs.length)
    (budget : xs[q].1=k) (arity : xs[q].2.1=n) (mode : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (pass : batchMove fl u (makeBatch k n xs) (xs.map laneOf) i j op ka kb=true) :
    checkAt xs[q] i j op ka kb=true := by
  let len := 1+(n-(if ka then 0 else 1)-(if kb then 0 else 1))
  have eval : checkAt xs[q] i j op ka kb =
      if len>k then true else if combField xs[q] (!u) ka kb op i j != BitVec.allOnes 152 then true
      else if !properB (dbin op (contextWire xs[q] i) (contextWire xs[q] j)).1 ||
        xs[q].2.2.1.any (fun v => v.1==(dbin op (contextWire xs[q] i) (contextWire xs[q] j)).1)
      then true else closeChild u xs[q].2.2.2.2.1 xs[q].2.2.2.2.2 (k-1)
        ((delTwo xs[q].2.2.1 (contextWire xs[q] i) (contextWire xs[q] j) ka kb).map Prod.fst)
        (movedChoice op (contextWire xs[q] i) (contextWire xs[q] j)) := by
    simp only [checkAt,evalMove,budget,arity,mode,len,combField] <;> rfl
  by_cases small : len>k
  · simp [eval,small]
  · let r := units xs.length
    let a := laneWire (makeBatch k n xs) i
    let b := laneWire (makeBatch k n xs) j
    let cov := packedCov (fun c : NodeContext => c.2.2.2.1.1) xs
    change (if len>k then true else onMarks _ (fullMarks r
       (takePacked cov (packedColumn (!u) a) (packedColumn (!u) b) ka kb |||
        packedColumn (!u) (packedOp op a b))) (xs.map laneOf)) = true at pass
    rw [if_neg small] at pass
    have ca : a = _ := laneWire_at k n xs hi
    have cb : b = _ := laneWire_at k n xs hj
    dsimp only [r,cov] at pass
    rw [ca,cb,packed_op,packed_column,packed_column,packed_column,takePacked_ok,lanes_or] at pass
    by_cases hit : combField xs[q] (!u) ka kb op i j = BitVec.allOnes 152
    · apply fallback_sound nd hfl
      have m := marked_ok _ _ _ q (by simpa using hq) (by
        rw [mark_at _ _ _ hq]
        exact beq_iff_eq.mpr hit) pass
      simpa only [List.getElem_map] using m
    · rw [eval,if_neg small,if_pos (bne_iff_ne.mpr hit)]
noncomputable def batchPair (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i j op : Nat) :=
  let f := batchMove fl u b xs i j op
  f false false && f true false && f false true && f true true
noncomputable def batchRow (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i : Nat) (js : List Nat) :=
    js.all (fun j => (opsOf u).all (batchPair fl u b xs i j))
noncomputable def batchRows (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) : List Nat → Bool
  | [] => true
  | i::js => batchRow fl u b xs i js && batchRows fl u b xs js
theorem batchRows_at {fl u} (k n) (xs : List NodeContext) {q : Nat} (hq : q<xs.length)
    (budget : xs[q].1=k) (arity : xs[q].2.1=n) (mode : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (js : List Nat)
    (bounds : ∀ j ∈ js, j<n) (allRows : batchRows fl u (makeBatch k n xs) (xs.map laneOf) js=true) :
    testAll xs[q] (js.map (contextWire xs[q])) = true := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [batchRows,Bool.and_eq_true,batchRow,List.all_eq_true] at allRows
    simp only [List.map_cons,testAll,testRow,Bool.and_eq_true,List.all_eq_true,List.mem_map]
    have hi := bounds i List.mem_cons_self
    refine ⟨?_,ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj)) allRows.2⟩
    rintro _ ⟨j,hj,rfl⟩ op hop
    have hj' := bounds j (List.mem_cons_of_mem _ hj)
    rw [mode] at hop
    have pass := allRows.1 j hj op hop
    have check := @batchMove_at fl u k n xs i j op
    simp only [batchPair,Bool.and_eq_true] at pass
    simp only [testPair,Bool.and_eq_true]
    exact ⟨⟨⟨check hi hj' hq budget arity mode nd hfl pass.1.1.1,check hi hj' hq budget arity mode nd hfl pass.1.1.2⟩,
      check hi hj' hq budget arity mode nd hfl pass.1.2⟩,check hi hj' hq budget arity mode nd hfl pass.2⟩
noncomputable def runBatch (fl : Nat → Option (List Nat)) (u : Bool) (k n : Nat) (xs : List NodeContext) :=
    batchRows fl u (makeBatch k n xs) (xs.map laneOf) (List.range n)
theorem runBatch_at {fl u k n} {xs : List NodeContext} {q} (hq : q<xs.length)
    (hb : xs[q].1=k) (ha : xs[q].2.1=n) (hm : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (hn : xs[q].2.2.1.length=n)
    (pass : runBatch fl u k n xs=true) : testAll xs[q] xs[q].2.2.1=true := by
  have all := batchRows_at k n xs hq hb ha hm nd hfl (List.range n) (fun _ => List.mem_range.mp) pass
  have eq : (List.range n).map (contextWire xs[q]) = xs[q].2.2.1 := by
    apply List.ext_getElem
    · simp [hn]
    · intro i h1 h2
      simp [contextWire,List.getD_eq_getElem?_getD,h2]
  rwa [eq] at all
def contextOf (g : Forest) (k i : Nat) : NodeContext :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  (k,ws.length,ws,preCov g.mode ws,rules,ls)
theorem flOf_ok (g : Forest) (k i tag : Nat) (ys) (h : flOf g k tag=some ys) :
    ∃ xs ∈ (contextOf g k i).2.2.2.2.2 tag, ys=xs.map BitVec.toNat := by
  change ∃ xs ∈ ((g.index k tag).bind (linkedSet g (k-1))).toList, _
  unfold flOf at h
  cases hp : g.index k tag with
  | none => simp [hp] at h
  | some pair =>
    simp only [hp,Option.bind_some,linkedFast] at h
    simp only [Option.bind_some,linkedSet]
    split at h
    · contradiction
    next v =>
      cases ha : g.autos[pair.2]? with
      | none => simp [ha] at h
      | some perm =>
        simp only [ha,Option.bind_some] at h
        cases hv : perm.all validSwap with
        | false => simp [hv] at h
        | true =>
          simp only [hv,cond_true,Option.some.injEq] at h
          refine ⟨(stateSet g (k-1) pair.1).map (movedWord (perm.map swapRows).reverse),?_,?_⟩
          · simp [v]
          · exact h.symm.trans (fastState_eq g _ _ hv)
def prelim (T : Sig) (c : NodeContext) :=
  let ws := c.2.2.1.map Prod.fst
  decide ws.Nodup && !(ws.contains T)
theorem from_context (g : Forest) (k i : Nat) :
    nodeVerified g k i = (prelim (targetOf g) (contextOf g k i) &&
      (if k=0 then true else testAll (contextOf g k i) (contextOf g k i).2.2.1)) := rfl
theorem makeBlock {g k start n} (h : ∀ (i : Nat), start ≤ i → i < start + n → nodeVerified g k i = true) :
    block g k start n=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [block,Bool.and_eq_true]
    exact ⟨h _ (by omega) (by omega),ih (fun i le lt => h i le (by omega))⟩
def contexts (g : Forest) (k start n : Nat) :=
  ((List.range n).map (start+·)).map (contextOf g k)
def header (g : Forest) (k start n ar : Nat) :=
  (contexts g k start n).all (fun c => c.2.1==ar && prelim (targetOf g) c)
noncomputable def rowCut (g : Forest) (k start n ar lo len : Nat) :=
  let xs := contexts g k start n
  let b := makeBatch k ar xs
  forceLanes xs fun ys => (List.range len).all (fun d =>
    let i := lo+d
    batchRow (flOf g k) g.mode b ys i (List.range' (i+1) (ar-(i+1))))
theorem rowCut_at {g k start n ar lo len} (h : rowCut g k start n ar lo len=true)
    (i : Nat) (l : lo ≤ i) (r : i < lo+len) :
    batchRow (flOf g k) g.mode (makeBatch k ar (contexts g k start n)) ((contexts g k start n).map laneOf)
      i (List.range' (i+1) (ar-(i+1)))=true := by
  simp only [rowCut,forceLanes_eq] at h
  have ha := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le l] using ha
theorem rowCut_merge {g k start n ar lo a b}
    (h : rowCut g k start n ar lo a=true) (t : rowCut g k start n ar (lo+a) b=true) :
    rowCut g k start n ar lo (a+b)=true := by
  simp only [rowCut,forceLanes_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have jlt := List.mem_range.mp hj
  by_cases first : j<a
  · exact rowCut_at h (lo+j) (by omega) (by omega)
  · exact rowCut_at t (lo+j) (by omega) (by omega)
theorem cutsRun {g k start n ar} (h : rowCut g k start n ar 0 ar=true) :
    runBatch (flOf g k) g.mode k ar (contexts g k start n)=true := by
  let xs := contexts g k start n
  have go (lo num : Nat) (eq : lo+num=ar) :
      batchRows (flOf g k) g.mode (makeBatch k ar xs) (xs.map laneOf) (List.range' lo num)=true := by
    induction num generalizing lo with
    | zero => rfl
    | succ num ih =>
      simp only [List.range'_succ,batchRows,Bool.and_eq_true]
      refine ⟨?_,ih (lo+1) (by omega)⟩
      have ok := rowCut_at h lo (by omega) (by omega)
      simpa only [show ar-(lo+1)=num by omega] using ok
  unfold runBatch
  rw [List.range_eq_range']
  exact go 0 ar (by omega)
theorem cutsBlock {g k start n ar} (hd : header g k start n ar=true)
    (h : rowCut g k start n ar 0 ar=true) : block g k start n=true := by
  apply makeBlock
  intro i lo hi
  let xs := contexts g k start n
  have hm : contextOf g k i ∈ xs := by
    apply List.mem_map.mpr
    exact ⟨i,List.mem_map.mpr ⟨i-start,List.mem_range.mpr (by omega),by omega⟩,rfl⟩
  obtain ⟨q,hq,e⟩ := List.getElem_of_mem hm
  have one := List.all_eq_true.mp hd _ hm
  simp only [Bool.and_eq_true,beq_iff_eq] at one
  have hb : xs[q].1=k := by rw [e]; rfl
  have ha : xs[q].2.1=ar := e ▸ one.1
  have nd : (xs[q].2.2.1.map Prod.fst).Nodup := by
    have p := one.2
    simp only [prelim,Bool.and_eq_true,decide_eq_true_eq] at p
    rw [e]
    exact p.1
  have hfl : ∀ tag ys, flOf g k tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat := by
    rw [e]
    exact fun tag ys h => flOf_ok g k i tag ys h
  have hm : xs[q].2.2.2.1.2=g.mode := by rw [e]; rfl
  have hn : xs[q].2.2.1.length=ar := by rw [e]; exact one.1
  rw [from_context,Bool.and_eq_true]
  refine ⟨one.2,?_⟩
  split
  · rfl
  · exact e ▸ runBatch_at hq hb ha hm nd hfl hn (cutsRun h)
def boxes (g : Forest) (k start n ar lo num : Nat) : Nat → Prop
  | 0 => rowCut g k start n ar lo num=true
  | d+1 => boxes g k start n ar lo (num/2) d ∧ boxes g k start n ar (lo+num/2) (num-num/2) d
theorem boxesCut {g k start n ar lo num d} (h : boxes g k start n ar lo num d) :
    rowCut g k start n ar lo num=true := by
  induction d generalizing lo num with
  | zero => exact h
  | succ d ih =>
    have v := rowCut_merge (ih h.1) (ih h.2)
    simpa only [Nat.add_sub_of_le (Nat.div_le_self num 2)] using v
def cells (g : Forest) (k start n ar rows : Nat) : Nat → Prop
  | 0 => header g k start n ar=true ∧ boxes g k start n ar 0 ar rows
  | d+1 => cells g k start (n/2) ar rows d ∧ cells g k (start+n/2) (n-n/2) ar rows d
theorem cellsBlock {g k start n ar rows d} (h : cells g k start n ar rows d) :
    block g k start n=true := by
  induction d generalizing start n with
  | zero => exact cutsBlock h.1 (boxesCut h.2)
  | succ d ih =>
    have v := block_merge (ih h.1) (ih h.2)
    simpa only [Nat.add_sub_of_le (Nat.div_le_self n 2)] using v
end ForestCore
end PEqualNP.Outside.L_meta_57080
namespace PEqualNP.Outside.L_meta_57080.ForestCore
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
private def proofWord80 (xs : List Nat) : Nat :=
  xs.foldl (fun a b => (a <<< 80) ||| b) 0
def g82Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (0x3ff63ff63ff63ff63ff63ff63ff63ff63ff63f)),(BitVec.ofNat 152 (0x49204920492049204920492049204920492049))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (0xc7fbc7fbc7fbc7fbc7fbc7fbc7fbc7fbc7fbc7)),(BitVec.ofNat 152 (0x92409240924092409240924092409240924092))),(0x0,0x0),((BitVec.ofNat 152 (0xf8fdf8fdf8fdf8fdf8fdf8fdf8fdf8fdf8fdf8)),(BitVec.ofNat 152 (0x24812481248124812481248124812481248124))),(0x0,0x0),(0x0,0x0)]
def g82C : List ColumnInfo := []
def g82A : List (List Nat) := [[],[100],[65],[65,97],[97,65],[97]]
def g82D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7
def g82L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g82D3)
  | _ => emptyPacking
def g82I (_ _ : Nat) : Option (Nat × Nat) := none
def g82 : Forest := ⟨82,3,fun i => g82Y[i]?.getD (0,0),g82C,g82A,g82L,g82I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g82P3_0 : block g82 3 0 1=true := by
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g82B3 : block g82 3 0 1=true := g82P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g82T : checkedTables g82 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g82 0 0 0 = true)
  · exact (rfl : block g82 1 0 0 = true)
  · exact (rfl : block g82 2 0 0 = true)
  · exact g82B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g82G : graphValid g82 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low82 : Lower true (varsX 82) (qG_ 82) 4 := lower_forest (g:=g82) (i:=0) (hints:=16842816) (before_sound [] baseKnown) g82G g82T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K82 := extendKnown [] 4 [(82,[]),(137,[16,67,118]),(161,[16,84,118]),(164,[33,84,118]),(194,[100,84,117]),(196,[33,100,84,117]),(200,[49,33,100,84,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V82 : Known true K82 := extend_ok (m:=82) baseKnown low82 (by decide +kernel)
def g45Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xe6de3fff03fff1ffe6de3fff03fff1ffe6de3f)),(BitVec.ofNat 152 (0x648490a285024020648490a28502402064849))),(0x0,0x0),((BitVec.ofNat 152 (0x19e9c0fffc07fe3f19e9c0fffc07fe3f19e9c0)),(BitVec.ofNat 152 (0x50e8db2c3161408450e8db2c3161408450e8db))),((BitVec.ofNat 152 (0xece607fffff8003fece607fffff8003fece607)),(BitVec.ofNat 152 (0x8a7b6b04185892808a7b6b04185892808a7b6))),(0x0,0x0),((BitVec.ofNat 152 (0x1b3df8ffffffffc01b3df8ffffffffc01b3df8)),(BitVec.ofNat 152 (0x891524c082060030891524c082060030891524))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g45C : List ColumnInfo := []
def g45A : List (List Nat) := [[],[80,50]]
def g45D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xf
def g45L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g45D3)
  | _ => emptyPacking
def g45I (_ _ : Nat) : Option (Nat × Nat) := none
def g45 : Forest := ⟨45,3,fun i => g45Y[i]?.getD (0,0),g45C,g45A,g45L,g45I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45P3_0 : block g45 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g45B3 : block g45 3 0 1=true := g45P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45T : checkedTables g45 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g45 0 0 0 = true)
  · exact (rfl : block g45 1 0 0 = true)
  · exact (rfl : block g45 2 0 0 = true)
  · exact g45B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45G : graphValid g45 (boundsBefore K82) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low45 : Lower true (varsX 45) (qG_ 45) 4 := lower_forest (g:=g45) (i:=0) (hints:=1283) (before_sound K82 V82) g45G g45T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K45 := extendKnown K82 4 [(45,[]),(75,[96,33,16,49,83]),(77,[96,32,50,83]),(89,[96,32,67,50,83]),(101,[32,99,67]),(102,[32,16,83,67,100]),(105,[48,82,96,66,64]),(108,[32,16,49,81,65,100]),(147,[16,32,67,117,101]),(150,[16,67,117,101]),(209,[96,32,67,50,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V45 : Known true K45 := extend_ok (m:=45) V82 low45 (by decide +kernel)
def g86Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (0xfdf00fff81fc7e3ffbe01fff03f8fc7ff7c03f)),(BitVec.ofNat 152 (0x45c09245142904808b81248a28520901170249))),((BitVec.ofNat 152 (0xe6a8703ffe007fc7cd50e07ffc00ff8f9aa1c0)),(BitVec.ofNat 152 (0x96a9b6d618b228112d536dac316450225aa6db))),(0x0,0x0),((BitVec.ofNat 152 (0xfbb781ffffff8007f76f03ffffff000feede07)),(BitVec.ofNat 152 (0x235249820c03122046a49304180624408d492))),(0x0,0x0),((BitVec.ofNat 152 (0x64ffe3ffffffff80c9ffc7ffffffff0193ff8)),(BitVec.ofNat 152 (0x24920410040040004924082008008000924))),(0x0,0x0),(0x0,0x0)]
def g86C : List ColumnInfo := [(4,0,82,0,4)]
def g86A : List (List Nat) := [[],[65]]
def g86D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g86L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g86D4)
  | _ => emptyPacking
def g86I (_ _ : Nat) : Option (Nat × Nat) := none
def g86 : Forest := ⟨86,4,fun i => g86Y[i]?.getD (0,0),g86C,g86A,g86L,g86I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g86P4_0 : block g86 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g86B4 : block g86 4 0 1=true := g86P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g86T : checkedTables g86 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g86 0 0 0 = true)
  · exact (rfl : block g86 1 0 0 = true)
  · exact (rfl : block g86 2 0 0 = true)
  · exact (rfl : block g86 3 0 0 = true)
  · exact g86B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g86G : graphValid g86 (boundsBefore K45) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low86 : Lower true (varsX 86) (qG_ 86) 5 := lower_forest (g:=g86) (i:=0) (hints:=16844352) (before_sound K45 V45) g86G g86T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K86 := extendKnown K45 5 [(86,[]),(90,[50]),(139,[32,16,67,118]),(141,[16,67,118]),(163,[32,16,84,118]),(166,[33,84,118]),(172,[33,49,84,118]),(195,[32,100,84,117]),(197,[16,32,100,84,117]),(212,[33,65,49,115,83]),(216,[49,66,114,82]),(225,[16,98,50,84,67,116]),(226,[82,50,100,116]),(232,[49,82,100,116])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V86 : Known true K86 := extend_ok (m:=86) V45 low86 (by decide +kernel)
def g165Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xfe7d01c7fc0fc7cfe7d01c7fc0fc7cfe7d01c7)),(BitVec.ofNat 152 (0x51d124928a290a051d124928a290a051d1249))),(0x0,0x0),((BitVec.ofNat 152 (0x3f8b8e38fff007f3f8b8e38fff007f3f8b8e38)),(BitVec.ofNat 152 (0x884b924930c3210884b924930c3210884b9249))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (0x3fe7703ffffff803fe7703ffffff803fe7703f)),(BitVec.ofNat 152 (0x10002492410402010002492410402010002492))),(0x0,0x0),((BitVec.ofNat 152 (0xc018ffc0fffffffc018ffc0fffffffc018ffc0)),(BitVec.ofNat 152 (0x20004924820804020004924820804020004924))),(0x0,0x0)]
def g165C : List ColumnInfo := [(1,0,164,0,4)]
def g165A : List (List Nat) := [[],[117],[32],[32,117]]
def g165D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g165L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g165D4)
  | _ => emptyPacking
def g165I (_ _ : Nat) : Option (Nat × Nat) := none
def g165 : Forest := ⟨165,4,fun i => g165Y[i]?.getD (0,0),g165C,g165A,g165L,g165I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g165P4_0 : block g165 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g165B4 : block g165 4 0 1=true := g165P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g165T : checkedTables g165 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g165 0 0 0 = true)
  · exact (rfl : block g165 1 0 0 = true)
  · exact (rfl : block g165 2 0 0 = true)
  · exact (rfl : block g165 3 0 0 = true)
  · exact g165B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g165G : graphValid g165 (boundsBefore K86) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low165 : Lower true (varsX 165) (qG_ 165) 5 := lower_forest (g:=g165) (i:=0) (hints:=1285) (before_sound K86 V86) g165G g165T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K165 := extendKnown K86 5 [(165,[]),(169,[48,82,32]),(198,[16,101]),(201,[98,50,83]),(202,[16,50,101]),(204,[32,16,49,101]),(210,[64,16,114,50,49,81,101]),(228,[80,16,98,49,67,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V165 : Known true K165 := extend_ok (m:=165) V86 low165 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low55 : Lower true (varsX 55) (qG_ 55) 4 := by
  have q := @lower_count true (vars 55) (qG_ 55) (qP_ _ (by decide +kernel)) (graphPairs 55 66885) (by decide +kernel)
  exact q
def K55 := extendKnown K165 4 [(59,[48,82,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V55 : Known true K55 := extend_ok (m:=55) V165 low55 (by decide +kernel)
def g79Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0x1fff0007ff803ffc01fffffffffff245f3f007)),(BitVec.ofNat 152 (0x502a8350250681482d0550950a414040f37b6d))),((BitVec.ofNat 152 (0x1ffffff800003fffffffe001ffe001b15bc038)),(BitVec.ofNat 152 (0x854c2a62b62b1591482986d84c8661a159c6db))),((BitVec.ofNat 152 (0x1fffffffffffc00001fffffe00000ce425d1c0)),(BitVec.ofNat 152 (0x6703383384c19e2704e04e06f0b88a425d6db))),((BitVec.ofNat 152 (0xe00000000000000001fffffffffff22fedae07)),(BitVec.ofNat 152 (0x7803c03c0701e0380700700700c022d0c8492))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (0xfffffffffffffffffe00000000000dfa9e5ff8)),(BitVec.ofNat 152 (0x1800c004000020000180180180100452820924))),(0x0,0x0),(0x0,0x0)]
def g79C : List ColumnInfo := [(2,0,77,0,4)]
def g79A : List (List Nat) := [[],[33]]
def g79D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g79L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g79D4)
  | _ => emptyPacking
def g79I (_ _ : Nat) : Option (Nat × Nat) := none
def g79 : Forest := ⟨79,4,fun i => g79Y[i]?.getD (0,0),g79C,g79A,g79L,g79I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P4_0 : block g79 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g79B4 : block g79 4 0 1=true := g79P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79T : checkedTables g79 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g79 0 0 0 = true)
  · exact (rfl : block g79 1 0 0 = true)
  · exact (rfl : block g79 2 0 0 = true)
  · exact (rfl : block g79 3 0 0 = true)
  · exact g79B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79G : graphValid g79 (boundsBefore K55) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low79 : Lower true (varsX 79) (qG_ 79) 5 := lower_forest (g:=g79) (i:=0) (hints:=16778851) (before_sound K55 V55) g79G g79T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K79 := extendKnown K55 5 [(124,[80,49,66,33,16]),(151,[64,16,49,118])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V79 : Known true K79 := extend_ok (m:=79) V55 low79 (by decide +kernel)
def g91Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xffc00ffc3fe1ffc01ffff87ffcd452be00001f)),(BitVec.ofNat 152 (0x22a4a228884522a950a81148805012bf5ad6b5))),((BitVec.ofNat 152 (0xfffff0003fffffffe00fffffc31359e2007fe0)),(BitVec.ofNat 152 (0xb00c0b102800b0182c0a0010a025922318c63))),(0x0,0x0),((BitVec.ofNat 152 (0xffffffffc001fffffff0007ffcefd1140f801f)),(BitVec.ofNat 152 (0x4c0904c013084c020302c21200af4100a5294a))),((BitVec.ofNat 152 (0x1ffffffffff80004d2fe9f003e0)),(BitVec.ofNat 152 (0x700e07021c10700c0403001c104d06c0c6318c))),(0x0,0x0),((BitVec.ofNat 152 (0xfffffffffffe000000000000033aa61bfffc00)),(BitVec.ofNat 152 (0x8030080020018030180c04602110a019084210))),(0x0,0x0),(0x0,0x0)]
def g91C : List ColumnInfo := [(0,1,82,8,5),(1,0,90,0,5),(2,0,89,0,4),(8,1,82,0,4),(16,0,75,0,4)]
def g91A : List (List Nat) := [[],[65]]
def g91D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x57d4d41
def g91D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x20120240d140ff41fd41fd31)
def g91H5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xc0
def g91D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x18989f
def g91H6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x2051600028b5
def g91L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g91D4)
  | 5 => (3,1,3,0,0,5,0,g91D5)
  | 6 => (1,0,3,0,0,0,0,g91D6)
  | _ => emptyPacking
def g91I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g91H5
  | 6 => lookupWord 1 11 0 7 2 1 g91H6
  | _ => fun _ => none
def g91 : Forest := ⟨91,6,fun i => g91Y[i]?.getD (0,0),g91C,g91A,g91L,g91I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91P4_0 : block g91 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g91B4 : block g91 4 0 1=true := g91P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91P5_0 : block g91 5 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g91B5 : block g91 5 0 3=true := g91P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91P6_0 : block g91 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g91B6 : block g91 6 0 1=true := g91P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91T : checkedTables g91 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g91 0 0 0 = true)
  · exact (rfl : block g91 1 0 0 = true)
  · exact (rfl : block g91 2 0 0 = true)
  · exact (rfl : block g91 3 0 0 = true)
  · exact g91B4
  · exact g91B5
  · exact g91B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91G : graphValid g91 (boundsBefore K79) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low91 : Lower true (varsX 91) (qG_ 91) 7 := lower_forest (g:=g91) (i:=0) (hints:=16842819) (before_sound K79 V79) g91G g91T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K91 := extendKnown K79 7 [(91,[]),(118,[80,32,50]),(155,[64,16,49,118]),(179,[64,16,49,83,118]),(182,[64,33,16,49,83,118]),(241,[64,16,33,99,82,115])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V91 : Known true K91 := extend_ok (m:=91) V79 low91 (by decide +kernel)
def g94Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (0x3ffc003ffc01ffe00ffffffffffffeddea003f)),(BitVec.ofNat 152 (0x80a81a8128340a4160a02a094148524c6a1249))),((BitVec.ofNat 152 (0x3fffffc00001fffff007ff001ffc0118f681c0)),(BitVec.ofNat 152 (0x15315315b158ac8a45314c6d89919918f6b6db))),((BitVec.ofNat 152 (0x3ffffffffffe00000007ffffe000031f070e00)),(BitVec.ofNat 152 (0x19c19c19c260cf1389c2704e0de2e31f0736db))),((BitVec.ofNat 152 (0xc0000000000000000007fffffffffcbfdc7007)),(BitVec.ofNat 152 (0x1e01e01e0380f01c0e0380700e0300b3942492))),(0x0,0x0),((BitVec.ofNat 152 (0xfffffffffffffffffff800000000036237fff8)),(BitVec.ofNat 152 (0x20020020000100000004008010000000004924))),(0x0,0x0),(0x0,0x0)]
def g94C : List ColumnInfo := [(4,0,90,0,5)]
def g94A : List (List Nat) := [[],[50],[65],[65,50]]
def g94D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g94L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g94D5)
  | _ => emptyPacking
def g94I (_ _ : Nat) : Option (Nat × Nat) := none
def g94 : Forest := ⟨94,5,fun i => g94Y[i]?.getD (0,0),g94C,g94A,g94L,g94I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94P5_0 : block g94 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g94B5 : block g94 5 0 1=true := g94P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94T : checkedTables g94 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g94 0 0 0 = true)
  · exact (rfl : block g94 1 0 0 = true)
  · exact (rfl : block g94 2 0 0 = true)
  · exact (rfl : block g94 3 0 0 = true)
  · exact (rfl : block g94 4 0 0 = true)
  · exact g94B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94G : graphValid g94 (boundsBefore K91) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low94 : Lower true (varsX 94) (qG_ 94) 6 := lower_forest (g:=g94) (i:=0) (hints:=16868928) (before_sound K91 V91) g94G g94T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K94 := extendKnown K91 6 [(94,[]),(143,[64,16,33,50,118]),(174,[33,84,118])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V94 : Known true K94 := extend_ok (m:=94) V91 low94 (by decide +kernel)
def g103Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xe001ffc07ff01ffe003ffc07ffffd37a12000f)),(BitVec.ofNat 152 (0x48d4128d0522c8549a9128d25229934a125555))),((BitVec.ofNat 152 (0xfffe00007fffffffffc00007ff01a3a9cc0f00)),(BitVec.ofNat 152 (0x82985b16164482981305b160644d2329c83333))),((BitVec.ofNat 152 (0xffffffff80001ffffffffff800003f4479f0f0)),(BitVec.ofNat 152 (0xe01c18078700e01c01c18078701304591111))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (0x1ffffffffffffffe663f7600ff)),(BitVec.ofNat 152 (0x1301602058081301202600048000643124aaaa))),((BitVec.ofNat 152 (0xffffffffffffe0000000000000019dd38dff00)),(BitVec.ofNat 152 (0x1c01800060001c01c038020700808cd204cccc))),(0x0,0x0),(0x0,0x0)]
def g103C : List ColumnInfo := []
def g103A : List (List Nat) := [[],[16,101]]
def g103D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g103L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g103D4)
  | _ => emptyPacking
def g103I (_ _ : Nat) : Option (Nat × Nat) := none
def g103 : Forest := ⟨103,4,fun i => g103Y[i]?.getD (0,0),g103C,g103A,g103L,g103I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103P4_0 : block g103 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g103B4 : block g103 4 0 1=true := g103P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103T : checkedTables g103 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g103 0 0 0 = true)
  · exact (rfl : block g103 1 0 0 = true)
  · exact (rfl : block g103 2 0 0 = true)
  · exact (rfl : block g103 3 0 0 = true)
  · exact g103B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103G : graphValid g103 (boundsBefore K94) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low103 : Lower true (varsX 103) (qG_ 103) 5 := lower_forest (g:=g103) (i:=0) (hints:=16778597) (before_sound K94 V94) g103G g103T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K103 := extendKnown K94 5 [(103,[]),(117,[65,49]),(121,[64,81,50,33,32,96])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V103 : Known true K103 := extend_ok (m:=103) V94 low103 (by decide +kernel)
def g109Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xf003ff0ff87ff007ffff87fffcd47c560003ff)),(BitVec.ofNat 152 (0xa4280a201120a4521481102080501c1694a529))),(0x0,0x0),((BitVec.ofNat 152 (0xfffc000ffffffff801fff87fc35353a20ffc00)),(BitVec.ofNat 152 (0xc0302c40a002c060580a01010a425122318c63))),((BitVec.ofNat 152 (0xfffffff0007ffffffe00007ffcafd11df0001f)),(BitVec.ofNat 152 (0x140b002c20b0080602c220a00a741086318c6))),(0x0,0x0),((BitVec.ofNat 152 (0x7fffffffffff80004d2fe8007fe0)),(BitVec.ofNat 152 (0x982c08b044c09048130004c100d22c94a5294))),((BitVec.ofNat 152 (0xffffffffff80000000000000033aa61bff8000)),(BitVec.ofNat 152 (0xe03000c00700e0701c044702118a6118c6318))),(0x0,0x0),(0x0,0x0)]
def g109C : List ColumnInfo := [(1,0,108,0,4),(4,0,105,0,4),(8,0,101,0,4),(32,0,77,0,4),(64,0,45,0,4)]
def g109A : List (List Nat) := [[],[98,83],[32,99],[32,48,80,96],[48,101],[48,82,96,32],[80,50],[80,98,48,50],[96,32,50,83],[96,82]]
def g109D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x57d4d10
def g109D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xc1a0fd20fd10
def g109H5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x8
def g109D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x23440bf
def g109H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x25fe0093000000520031000000000000000000200000000026000000bb970000000000000000000000006a0000000000000000)
def g109L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g109D4)
  | 5 => (2,1,3,0,0,4,0,g109D5)
  | 6 => (1,0,3,0,0,0,0,g109D6)
  | _ => emptyPacking
def g109I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g109H5
  | 6 => lookupWord 2 53 0 8 1 3 g109H6
  | _ => fun _ => none
def g109 : Forest := ⟨109,6,fun i => g109Y[i]?.getD (0,0),g109C,g109A,g109L,g109I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109P4_0 : block g109 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g109B4 : block g109 4 0 1=true := g109P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109P5_0 : block g109 5 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g109B5 : block g109 5 0 2=true := g109P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109P6_0 : block g109 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g109B6 : block g109 6 0 1=true := g109P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109T : checkedTables g109 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g109 0 0 0 = true)
  · exact (rfl : block g109 1 0 0 = true)
  · exact (rfl : block g109 2 0 0 = true)
  · exact (rfl : block g109 3 0 0 = true)
  · exact g109B4
  · exact g109B5
  · exact g109B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109G : graphValid g109 (boundsBefore K103) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low109 : Lower true (varsX 109) (qG_ 109) 7 := lower_forest (g:=g109) (i:=0) (hints:=33555715) (before_sound K103 V103) g109G g109T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K109 := extendKnown K103 7 [(109,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V109 : Known true K109 := extend_ok (m:=109) V103 low109 (by decide +kernel)
def g115Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xc003ff0ffc3ffc00ffffffffc02b3e79000fc0)),(BitVec.ofNat 152 (0x90a80a204890a92a4291204088292e194d34d3))),((BitVec.ofNat 152 (0xfffc000fffffffff003ff0fffec8a9d703f03f)),(BitVec.ofNat 152 (0x2304c411002300c13004209020009d3145145))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (0xfffffff0003fffffffc000fffd77e88afc003f)),(BitVec.ofNat 152 (0x4c090026104c030040584120172a00828a28a))),((BitVec.ofNat 152 (0x3fffffffffff00012697f4000fc0)),(BitVec.ofNat 152 (0x2702e08b822702409826009c110691e4b2cb2c))),((BitVec.ofNat 152 (0xffffffffffc0000000000000039d530dfff000)),(BitVec.ofNat 152 (0x3803000c00380380e03808e0208d5204c30c30))),(0x0,0x0),(0x0,0x0)]
def g115C : List ColumnInfo := [(0,1,82,32,5)]
def g115A : List (List Nat) := [[],[100],[65],[65,97],[97,65],[97],[80],[80,100],[80,65],[80,65,97],[80,97,65],[80,97]]
def g115D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g115L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g115D5)
  | _ => emptyPacking
def g115I (_ _ : Nat) : Option (Nat × Nat) := none
def g115 : Forest := ⟨115,5,fun i => g115Y[i]?.getD (0,0),g115C,g115A,g115L,g115I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g115P5_0 : block g115 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g115B5 : block g115 5 0 1=true := g115P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g115T : checkedTables g115 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g115 0 0 0 = true)
  · exact (rfl : block g115 1 0 0 = true)
  · exact (rfl : block g115 2 0 0 = true)
  · exact (rfl : block g115 3 0 0 = true)
  · exact (rfl : block g115 4 0 0 = true)
  · exact g115B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g115G : graphValid g115 (boundsBefore K109) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low115 : Lower true (varsX 115) (qG_ 115) 6 := lower_forest (g:=g115) (i:=0) (hints:=16842821) (before_sound K109 V109) g115G g115T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K115 := extendKnown K109 6 [(115,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V115 : Known true K115 := extend_ok (m:=115) V109 low115 (by decide +kernel)
def g167Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xffc00ffc07fe03fffe00ffc0ffff447d401c7)),(BitVec.ofNat 152 (0xa0a86a128d0a458a0546a129a2929043d49249))),((BitVec.ofNat 152 (0xfffff00007fffc07ffff0000ff81386ac0e00)),(BitVec.ofNat 152 (0xc5314c5b162c89132984c5b2c324d386adb6db))),((BitVec.ofNat 152 (0xfffffffff8000007ffffffff0000be8947038)),(BitVec.ofNat 152 (0x1c0701c180f0e1c0e0701c303c709e0949249))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (0xf0000000000000007fffffffffffe6fe67803f)),(BitVec.ofNat 152 (0x601806020301020300806000400061c212492))),(0x0,0x0),((BitVec.ofNat 152 (0xffffffffffffffff8000000000001911bbffc0)),(BitVec.ofNat 152 (0x8020080004000004010080008000000024924))),(0x0,0x0)]
def g167C : List ColumnInfo := [(1,0,166,0,5)]
def g167A : List (List Nat) := [[],[32]]
def g167D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g167L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g167D5)
  | _ => emptyPacking
def g167I (_ _ : Nat) : Option (Nat × Nat) := none
def g167 : Forest := ⟨167,5,fun i => g167Y[i]?.getD (0,0),g167C,g167A,g167L,g167I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g167P5_0 : block g167 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g167B5 : block g167 5 0 1=true := g167P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g167T : checkedTables g167 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g167 0 0 0 = true)
  · exact (rfl : block g167 1 0 0 = true)
  · exact (rfl : block g167 2 0 0 = true)
  · exact (rfl : block g167 3 0 0 = true)
  · exact (rfl : block g167 4 0 0 = true)
  · exact g167B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g167G : graphValid g167 (boundsBefore K115) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low167 : Lower true (varsX 167) (qG_ 167) 6 := lower_forest (g:=g167) (i:=0) (hints:=1397) (before_sound K115 V115) g167G g167T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K167 := extendKnown K115 6 [(167,[]),(171,[48,82,32]),(199,[16,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V167 : Known true K167 := extend_ok (m:=167) V115 low167 (by decide +kernel)
def g173Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xfe1ff00ff87f87ffc07fff8fffd8b95000f0ff)),(BitVec.ofNat 152 (0x1440a0a0510110028505012008488941111111))),(0x0,0x0),((BitVec.ofNat 152 (0x1ffff0007ff87fff807ff1fc2b1e600f0f00)),(BitVec.ofNat 152 (0x5882c0c1620a010b06160a0411291e43333333))),((BitVec.ofNat 152 (0x1fffffff80007fffff8001ff941fb0f0000f)),(BitVec.ofNat 152 (0x610b0505802c222c08182c48a01416b6666666))),(0x0,0x0),((BitVec.ofNat 152 (0xffe000000000007ffffffffe000be4bf000ff0)),(BitVec.ofNat 152 (0x800c06060430443010203000c20260b4444444))),(0x0,0x0),((BitVec.ofNat 152 (0xffffffffffffff8000000000006442cffff000)),(BitVec.ofNat 152 (0x100808004000402040400100000008888888))),(0x0,0x0)]
def g173C : List ColumnInfo := [(1,0,172,0,5),(4,0,169,0,5),(8,0,165,0,5),(32,0,141,0,5)]
def g173A : List (List Nat) := [[],[80,50]]
def g173D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x4e09f
def g173L : Nat → Packing
  | 6 => (1,0,2,0,0,0,0,g173D6)
  | _ => emptyPacking
def g173I (_ _ : Nat) : Option (Nat × Nat) := none
def g173 : Forest := ⟨173,6,fun i => g173Y[i]?.getD (0,0),g173C,g173A,g173L,g173I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g173P6_0 : block g173 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g173B6 : block g173 6 0 1=true := g173P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g173T : checkedTables g173 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g173 0 0 0 = true)
  · exact (rfl : block g173 1 0 0 = true)
  · exact (rfl : block g173 2 0 0 = true)
  · exact (rfl : block g173 3 0 0 = true)
  · exact (rfl : block g173 4 0 0 = true)
  · exact (rfl : block g173 5 0 0 = true)
  · exact g173B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g173G : graphValid g173 (boundsBefore K167) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low173 : Lower true (varsX 173) (qG_ 173) 7 := lower_forest (g:=g173) (i:=0) (hints:=1283) (before_sound K167 V167) g173G g173T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior506 : Lower true (varsX 506) (qG_ 506) 8 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,118]).map swapRows ++ fixRows 128 0)
    (raw := varsX 506) (T := qG_ 506) (xs := [(inputs.getD 7 zero,2,130)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 7 zero,2,130)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior491 : Lower true (varsX 491) (qG_ 491) 8 := by
  have h := lift_ok (u := true) (ms := ([48,33,117]).map swapRows ++ fixRows 64 0)
    (raw := varsX 491) (T := qG_ 491) (xs := [(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior475 : Lower true (varsX 475) (qG_ 475) 8 := by
  have h := lift_ok (u := true) (ms := ([33,84,118]).map swapRows ++ fixRows 128 0)
    (raw := varsX 475) (T := qG_ 475) (xs := [(inputs.getD 7 zero,2,130)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 7 zero,2,130)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior459 : Lower true (varsX 459) (qG_ 459) 7 := by
  have h := lift_ok (u := true) (ms := ([48,33,101,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 459) (T := qG_ 459) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior443 : Lower true (varsX 443) (qG_ 443) 8 := by
  have h := lift_ok (u := true) (ms := ([48,33,117]).map swapRows ++ fixRows 16 0)
    (raw := varsX 443) (T := qG_ 443) (xs := [(inputs.getD 4 zero,1,17)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 4 zero,1,17)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior442 : Lower true (varsX 442) (qG_ 442) 7 := by
  have h := lift_ok (u := true) (ms := ([16,66,67]).map swapRows ++ fixRows 0 0)
    (raw := varsX 442) (T := qG_ 442) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior427 : Lower true (varsX 427) (qG_ 427) 7 := by
  have h := lift_ok (u := true) (ms := ([48,33,117]).map swapRows ++ fixRows 0 0)
    (raw := varsX 427) (T := qG_ 427) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior379 : Lower true (varsX 379) (qG_ 379) 8 := by
  have h := lift_ok (u := true) (ms := ([33,84,118]).map swapRows ++ fixRows 32 0)
    (raw := varsX 379) (T := qG_ 379) (xs := [(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior378 : Lower true (varsX 378) (qG_ 378) 7 := by
  have h := lift_ok (u := true) (ms := ([16,66,67,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 378) (T := qG_ 378) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior347 : Lower true (varsX 347) (qG_ 347) 7 := by
  have h := lift_ok (u := true) (ms := ([33,84,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 347) (T := qG_ 347) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior505 : Lower true (varsX 505) (qG_ 505) 7 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 208 0)
    (raw := varsX 505) (T := qG_ 505) (xs := [(inputs.getD 4 zero,1,17),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,8,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,8,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior504 : Lower true (varsX 504) (qG_ 504) 6 := by
  have h := lift_ok (u := true) (ms := ([33,50,84]).map swapRows ++ fixRows 144 0)
    (raw := varsX 504) (T := qG_ 504) (xs := [(inputs.getD 4 zero,64,80),(inputs.getD 7 zero,8,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,64,80),(inputs.getD 7 zero,8,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior499 : Lower true (varsX 499) (qG_ 499) 7 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 162 0)
    (raw := varsX 499) (T := qG_ 499) (xs := [(inputs.getD 1 zero,16,18),(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,2,130)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,16,18),(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,2,130)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior498 : Lower true (varsX 498) (qG_ 498) 6 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 160 0)
    (raw := varsX 498) (T := qG_ 498) (xs := [(inputs.getD 5 zero,2,34),(inputs.getD 7 zero,2,130)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,2,34),(inputs.getD 7 zero,2,130)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior497 : Lower true (varsX 497) (qG_ 497) 6 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 160 0)
    (raw := varsX 497) (T := qG_ 497) (xs := [(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,16,144)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,16,144)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior496 : Lower true (varsX 496) (qG_ 496) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,84,117,118]).map swapRows ++ fixRows 32 0)
    (raw := varsX 496) (T := qG_ 496) (xs := [(inputs.getD 5 zero,64,96)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,64,96)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior490 : Lower true (varsX 490) (qG_ 490) 6 := by
  have h := lift_ok (u := true) (ms := ([84]).map swapRows ++ fixRows 136 0)
    (raw := varsX 490) (T := qG_ 490) (xs := [(inputs.getD 3 zero,32,40),(inputs.getD 7 zero,2,130)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,32,40),(inputs.getD 7 zero,2,130)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior489 : Lower true (varsX 489) (qG_ 489) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 192 0)
    (raw := varsX 489) (T := qG_ 489) (xs := [(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,8,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,8,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior488 : Lower true (varsX 488) (qG_ 488) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,84]).map swapRows ++ fixRows 128 0)
    (raw := varsX 488) (T := qG_ 488) (xs := [(inputs.getD 7 zero,8,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,8,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior483 : Lower true (varsX 483) (qG_ 483) 6 := by
  have h := lift_ok (u := true) (ms := ([16,84]).map swapRows ++ fixRows 130 0)
    (raw := varsX 483) (T := qG_ 483) (xs := [(inputs.getD 1 zero,32,34),(inputs.getD 7 zero,2,130)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,32,34),(inputs.getD 7 zero,2,130)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior482 : Lower true (varsX 482) (qG_ 482) 5 := by
  have h := lift_ok (u := true) (ms := ([84]).map swapRows ++ fixRows 128 0)
    (raw := varsX 482) (T := qG_ 482) (xs := [(inputs.getD 7 zero,2,130)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,2,130)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior481 : Lower true (varsX 481) (qG_ 481) 5 := by
  have h := lift_ok (u := true) (ms := ([16,84]).map swapRows ++ fixRows 128 0)
    (raw := varsX 481) (T := qG_ 481) (xs := [(inputs.getD 7 zero,32,160)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,32,160)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior480 : Lower true (varsX 480) (qG_ 480) 4 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,116,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 480) (T := qG_ 480) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior474 : Lower true (varsX 474) (qG_ 474) 6 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 136 0)
    (raw := varsX 474) (T := qG_ 474) (xs := [(inputs.getD 3 zero,64,72),(inputs.getD 7 zero,2,130)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,64,72),(inputs.getD 7 zero,2,130)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior473 : Lower true (varsX 473) (qG_ 473) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 144 0)
    (raw := varsX 473) (T := qG_ 473) (xs := [(inputs.getD 4 zero,1,17),(inputs.getD 7 zero,8,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17),(inputs.getD 7 zero,8,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior472 : Lower true (varsX 472) (qG_ 472) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,84,117,118]).map swapRows ++ fixRows 16 0)
    (raw := varsX 472) (T := qG_ 472) (xs := [(inputs.getD 4 zero,64,80)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,64,80)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior467 : Lower true (varsX 467) (qG_ 467) 6 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 130 0)
    (raw := varsX 467) (T := qG_ 467) (xs := [(inputs.getD 1 zero,16,18),(inputs.getD 7 zero,2,130)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,16,18),(inputs.getD 7 zero,2,130)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior466 : Lower true (varsX 466) (qG_ 466) 5 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 128 0)
    (raw := varsX 466) (T := qG_ 466) (xs := [(inputs.getD 7 zero,2,130)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,2,130)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior465 : Lower true (varsX 465) (qG_ 465) 5 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 128 0)
    (raw := varsX 465) (T := qG_ 465) (xs := [(inputs.getD 7 zero,16,144)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,16,144)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior464 : Lower true (varsX 464) (qG_ 464) 4 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,84,117,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 464) (T := qG_ 464) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior458 : Lower true (varsX 458) (qG_ 458) 5 := by
  have h := lift_ok (u := true) (ms := ([84,117,118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 458) (T := qG_ 458) (xs := [(inputs.getD 3 zero,64,72)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,64,72)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior457 : Lower true (varsX 457) (qG_ 457) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 128 0)
    (raw := varsX 457) (T := qG_ 457) (xs := [(inputs.getD 7 zero,8,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,8,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior456 : Lower true (varsX 456) (qG_ 456) 4 := by
  have h := lift_ok (u := true) (ms := ([33,50,84,117,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 456) (T := qG_ 456) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior451 : Lower true (varsX 451) (qG_ 451) 5 := by
  have h := lift_ok (u := true) (ms := ([84,117,118]).map swapRows ++ fixRows 1 0)
    (raw := varsX 451) (T := qG_ 451) (xs := [(inputs.getD 0 zero,64,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 0 zero,64,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior450 : Lower true (varsX 450) (qG_ 450) 4 := by
  have h := lift_ok (u := true) (ms := ([84,117,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 450) (T := qG_ 450) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior441 : Lower true (varsX 441) (qG_ 441) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 144 0)
    (raw := varsX 441) (T := qG_ 441) (xs := [(inputs.getD 4 zero,1,17),(inputs.getD 7 zero,8,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17),(inputs.getD 7 zero,8,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior440 : Lower true (varsX 440) (qG_ 440) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,84,118]).map swapRows ++ fixRows 16 0)
    (raw := varsX 440) (T := qG_ 440) (xs := [(inputs.getD 4 zero,128,144)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,128,144)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior435 : Lower true (varsX 435) (qG_ 435) 6 := by
  have h := lift_ok (u := true) (ms := ([118]).map swapRows ++ fixRows 33 0)
    (raw := varsX 435) (T := qG_ 435) (xs := [(inputs.getD 0 zero,16,17),(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 0 zero,16,17),(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior434 : Lower true (varsX 434) (qG_ 434) 5 := by
  have h := lift_ok (u := true) (ms := ([118]).map swapRows ++ fixRows 32 0)
    (raw := varsX 434) (T := qG_ 434) (xs := [(inputs.getD 5 zero,2,34)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,2,34)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior426 : Lower true (varsX 426) (qG_ 426) 5 := by
  have h := lift_ok (u := true) (ms := ([84,118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 426) (T := qG_ 426) (xs := [(inputs.getD 3 zero,32,40)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,32,40)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior425 : Lower true (varsX 425) (qG_ 425) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 128 0)
    (raw := varsX 425) (T := qG_ 425) (xs := [(inputs.getD 7 zero,8,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,8,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior424 : Lower true (varsX 424) (qG_ 424) 4 := by
  have h := lift_ok (u := true) (ms := ([33,50,84,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 424) (T := qG_ 424) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior419 : Lower true (varsX 419) (qG_ 419) 5 := by
  have h := lift_ok (u := true) (ms := ([84,118]).map swapRows ++ fixRows 1 0)
    (raw := varsX 419) (T := qG_ 419) (xs := [(inputs.getD 0 zero,32,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 0 zero,32,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior418 : Lower true (varsX 418) (qG_ 418) 4 := by
  have h := lift_ok (u := true) (ms := ([84,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 418) (T := qG_ 418) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior411 : Lower true (varsX 411) (qG_ 411) 6 := by
  have h := lift_ok (u := true) (ms := ([118]).map swapRows ++ fixRows 9 0)
    (raw := varsX 411) (T := qG_ 411) (xs := [(inputs.getD 0 zero,8,9),(inputs.getD 3 zero,1,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 0 zero,8,9),(inputs.getD 3 zero,1,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior410 : Lower true (varsX 410) (qG_ 410) 5 := by
  have h := lift_ok (u := true) (ms := ([118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 410) (T := qG_ 410) (xs := [(inputs.getD 3 zero,128,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,128,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior403 : Lower true (varsX 403) (qG_ 403) 5 := by
  have h := lift_ok (u := true) (ms := ([118]).map swapRows ++ fixRows 1 0)
    (raw := varsX 403) (T := qG_ 403) (xs := [(inputs.getD 0 zero,16,17)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 0 zero,16,17)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior402 : Lower true (varsX 402) (qG_ 402) 4 := by
  have h := lift_ok (u := true) (ms := ([118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 402) (T := qG_ 402) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior377 : Lower true (varsX 377) (qG_ 377) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 80 0)
    (raw := varsX 377) (T := qG_ 377) (xs := [(inputs.getD 4 zero,1,17),(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17),(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior376 : Lower true (varsX 376) (qG_ 376) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,84]).map swapRows ++ fixRows 16 0)
    (raw := varsX 376) (T := qG_ 376) (xs := [(inputs.getD 4 zero,64,80)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,64,80)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior371 : Lower true (varsX 371) (qG_ 371) 6 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 34 0)
    (raw := varsX 371) (T := qG_ 371) (xs := [(inputs.getD 1 zero,16,18),(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,16,18),(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior370 : Lower true (varsX 370) (qG_ 370) 5 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 32 0)
    (raw := varsX 370) (T := qG_ 370) (xs := [(inputs.getD 5 zero,2,34)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,2,34)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior369 : Lower true (varsX 369) (qG_ 369) 5 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 32 0)
    (raw := varsX 369) (T := qG_ 369) (xs := [(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior363 : Lower true (varsX 363) (qG_ 363) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 66 0)
    (raw := varsX 363) (T := qG_ 363) (xs := [(inputs.getD 1 zero,32,34),(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,32,34),(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior362 : Lower true (varsX 362) (qG_ 362) 5 := by
  have h := lift_ok (u := true) (ms := ([84]).map swapRows ++ fixRows 8 0)
    (raw := varsX 362) (T := qG_ 362) (xs := [(inputs.getD 3 zero,32,40)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,32,40)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior361 : Lower true (varsX 361) (qG_ 361) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 64 0)
    (raw := varsX 361) (T := qG_ 361) (xs := [(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior360 : Lower true (varsX 360) (qG_ 360) 4 := by
  have h := lift_ok (u := true) (ms := ([33,50,84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 360) (T := qG_ 360) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior355 : Lower true (varsX 355) (qG_ 355) 5 := by
  have h := lift_ok (u := true) (ms := ([16,84]).map swapRows ++ fixRows 2 0)
    (raw := varsX 355) (T := qG_ 355) (xs := [(inputs.getD 1 zero,32,34)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,32,34)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior354 : Lower true (varsX 354) (qG_ 354) 4 := by
  have h := lift_ok (u := true) (ms := ([84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 354) (T := qG_ 354) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior353 : Lower true (varsX 353) (qG_ 353) 4 := by
  have h := lift_ok (u := true) (ms := ([16,84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 353) (T := qG_ 353) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior346 : Lower true (varsX 346) (qG_ 346) 5 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 8 0)
    (raw := varsX 346) (T := qG_ 346) (xs := [(inputs.getD 3 zero,64,72)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,64,72)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior345 : Lower true (varsX 345) (qG_ 345) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 16 0)
    (raw := varsX 345) (T := qG_ 345) (xs := [(inputs.getD 4 zero,1,17)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior339 : Lower true (varsX 339) (qG_ 339) 5 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 2 0)
    (raw := varsX 339) (T := qG_ 339) (xs := [(inputs.getD 1 zero,16,18)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,16,18)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior338 : Lower true (varsX 338) (qG_ 338) 4 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 0 0)
    (raw := varsX 338) (T := qG_ 338) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior337 : Lower true (varsX 337) (qG_ 337) 4 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 0 0)
    (raw := varsX 337) (T := qG_ 337) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior331 : Lower true (varsX 331) (qG_ 331) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 2 0)
    (raw := varsX 331) (T := qG_ 331) (xs := [(inputs.getD 1 zero,64,66)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,64,66)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior329 : Lower true (varsX 329) (qG_ 329) 4 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 0 0)
    (raw := varsX 329) (T := qG_ 329) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior315 : Lower true (varsX 315) (qG_ 315) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 18 0)
    (raw := varsX 315) (T := qG_ 315) (xs := [(inputs.getD 1 zero,16,18),(inputs.getD 4 zero,1,17)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,16,18),(inputs.getD 4 zero,1,17)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior313 : Lower true (varsX 313) (qG_ 313) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 16 0)
    (raw := varsX 313) (T := qG_ 313) (xs := [(inputs.getD 4 zero,1,17)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior299 : Lower true (varsX 299) (qG_ 299) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 2 0)
    (raw := varsX 299) (T := qG_ 299) (xs := [(inputs.getD 1 zero,32,34)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 1 zero,32,34)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior297 : Lower true (varsX 297) (qG_ 297) 4 := by
  have h := lift_ok (u := true) (ms := ([16,67,101]).map swapRows ++ fixRows 0 0)
    (raw := varsX 297) (T := qG_ 297) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior395 : Lower true (varsX 395) (qG_ 395) 4 := by
  have h := lift_ok (u := true) (ms := ([48,33,101,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 395) (T := qG_ 395) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low45
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior314 : Lower true (varsX 314) (qG_ 314) 4 := by
  have h := lift_ok (u := true) (ms := ([16,66,67]).map swapRows ++ fixRows 0 0)
    (raw := varsX 314) (T := qG_ 314) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low45
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior283 : Lower true (varsX 283) (qG_ 283) 4 := by
  have h := lift_ok (u := true) (ms := ([33,84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 283) (T := qG_ 283) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low45
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
def generatedKnown : List (Nat × Nat) := [(506,8),(491,8),(475,8),(459,7),(443,8),(442,7),(427,7),(379,8),(378,7),(347,7),(505,7),(504,6),(499,7),(498,6),(497,6),(496,5),(490,6),(489,6),(488,5),(483,6),(482,5),(481,5),(480,4),(474,6),(473,6),(472,5),(467,6),(466,5),(465,5),(464,4),(458,5),(457,5),(456,4),(451,5),(450,4),(441,6),(440,5),(435,6),(434,5),(426,5),(425,5),(424,4),(419,5),(418,4),(411,6),(410,5),(403,5),(402,4),(377,6),(376,5),(371,6),(370,5),(369,5),(363,6),(362,5),(361,5),(360,4),(355,5),(354,4),(353,4),(346,5),(345,5),(339,5),(338,4),(337,4),(331,5),(329,4),(315,6),(313,5),(299,5),(297,4),(395,4),(314,4),(283,4)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem generatedPrior : Known true generatedKnown := by
  intro e h
  simp only [generatedKnown, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prior506
  · exact prior491
  · exact prior475
  · exact prior459
  · exact prior443
  · exact prior442
  · exact prior427
  · exact prior379
  · exact prior378
  · exact prior347
  · exact prior505
  · exact prior504
  · exact prior499
  · exact prior498
  · exact prior497
  · exact prior496
  · exact prior490
  · exact prior489
  · exact prior488
  · exact prior483
  · exact prior482
  · exact prior481
  · exact prior480
  · exact prior474
  · exact prior473
  · exact prior472
  · exact prior467
  · exact prior466
  · exact prior465
  · exact prior464
  · exact prior458
  · exact prior457
  · exact prior456
  · exact prior451
  · exact prior450
  · exact prior441
  · exact prior440
  · exact prior435
  · exact prior434
  · exact prior426
  · exact prior425
  · exact prior424
  · exact prior419
  · exact prior418
  · exact prior411
  · exact prior410
  · exact prior403
  · exact prior402
  · exact prior377
  · exact prior376
  · exact prior371
  · exact prior370
  · exact prior369
  · exact prior363
  · exact prior362
  · exact prior361
  · exact prior360
  · exact prior355
  · exact prior354
  · exact prior353
  · exact prior346
  · exact prior345
  · exact prior339
  · exact prior338
  · exact prior337
  · exact prior331
  · exact prior329
  · exact prior315
  · exact prior313
  · exact prior299
  · exact prior297
  · exact prior395
  · exact prior314
  · exact prior283
def generatedSamples : Array (Bits × Bits) := #[(BitVec.ofNat 152 (0xf8000001c360580000c0e1ff1113001311333f), BitVec.ofNat 152 (0xf89526d83880069281c1a33311130011011115)),(BitVec.ofNat 152 (0xc00e0c82a00383071e000023c09c29cdcc), BitVec.ofNat 152 (0x1bd0d9051400005874b26260021409409454c)),(BitVec.ofNat 152 0, BitVec.ofNat 152 0),(BitVec.ofNat 152 (0xf80300703025081c0c38001e023c04e0ce0e0f), BitVec.ofNat 152 (0x3685902c740002d1e1a0c4c022404a04a0e0a)),(BitVec.ofNat 152 (0xc038000c830e030001fe023c02700f00ff0), BitVec.ofNat 152 (0x642d02786200168783458c822402500f00aa0)),(BitVec.ofNat 152 (0x703c003f11c300403fe0003c003800fff000), BitVec.ofNat 152 (0x4028025002001406024508024002800b4a000)),(BitVec.ofNat 152 (0x7803fffc00004007fc00001c0003fff000000), BitVec.ofNat 152 (0x1ff800000000004000124a000000)),(BitVec.ofNat 152 (0x7ffc000001e07ff80000001ffffc000000000), BitVec.ofNat 152 (0x22482880069200808111999a8000000000)),(BitVec.ofNat 152 0, BitVec.ofNat 152 0)]
def generatedColumns : List ColumnInfo := [(1,0,506,0,8),(16,0,491,0,8),(32,0,475,0,8),(48,0,459,0,7),(64,0,443,0,8),(65,0,442,0,7),(80,0,427,0,7),(128,0,379,0,8),(129,0,378,0,7),(160,0,347,0,7),(2,0,505,0,7),(3,0,504,0,6),(8,0,499,0,7),(9,0,498,0,6),(10,0,497,0,6),(11,0,496,0,5),(17,0,490,0,6),(18,0,489,0,6),(19,0,488,0,5),(24,0,483,0,6),(25,0,482,0,5),(26,0,481,0,5),(27,0,480,0,4),(33,0,474,0,6),(34,0,473,0,6),(35,0,472,0,5),(40,0,467,0,6),(41,0,466,0,5),(42,0,465,0,5),(43,0,464,0,4),(49,0,458,0,5),(50,0,457,0,5),(51,0,456,0,4),(56,0,451,0,5),(57,0,450,0,4),(66,0,441,0,6),(67,0,440,0,5),(72,0,435,0,6),(73,0,434,0,5),(81,0,426,0,5),(82,0,425,0,5),(83,0,424,0,4),(88,0,419,0,5),(89,0,418,0,4),(96,0,411,0,6),(97,0,410,0,5),(104,0,403,0,5),(105,0,402,0,4),(130,0,377,0,6),(131,0,376,0,5),(136,0,371,0,6),(137,0,370,0,5),(138,0,369,0,5),(144,0,363,0,6),(145,0,362,0,5),(146,0,361,0,5),(147,0,360,0,4),(152,0,355,0,5),(153,0,354,0,4),(154,0,353,0,4),(161,0,346,0,5),(162,0,345,0,5),(168,0,339,0,5),(169,0,338,0,4),(170,0,337,0,4),(176,0,331,0,5),(178,0,329,0,4),(192,0,315,0,6),(194,0,313,0,5),(208,0,299,0,5),(210,0,297,0,4),(112,0,395,0,4),(193,0,314,0,4),(224,0,283,0,4)]
def genData4 (j : Nat) : Nat := if 1 ≤ j then 0 else (0xa611c12959461d6550d60)
def genData5 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x610080000000283040000000000000000000000000000000000000000000000000000000000000025b2790c6e2b0f7e3d9e0ea72379b0d26631980ba5a2b950a24e259208a421f8f07236198c05a2a13890421e0d8602a1207830120601801f045d1175594354560f822cea8a80b2a86887c11475456059543443d08ac22eb2a86a0ac1e84545875954350560f0330eac28cbaa86b07819855d1865d543583c0cb230ac02eca1aa1d84651515816550d10e82b28b3aa2b2a868872199559183419544c390ccaac6c220ca9a81c86619586416550d40dc234ca8a80b2a86886e11a445d5650d51583708aa742baa8730ac1b245d3a15d54398560d82b4ab3a82b2a86886a1954ea17550e6158344cba750baa8730ac1986e959461d6550d60cc3152aa30eb2a86b06618a56518759543582f08daa82b02caa1a21782ec9a75516550d60b86762baa8eaa4c2b05c15b651d5159543442d0ddab0eb2a86a0ac160eee17551d5498560ad2762cc28cbaa86b0568bb269d9459543582a4ddb328832eaa1a214a6ee58751943545609d2762d22eaa1cc2b04e91b4e857550e61582748d8f4ea2a8730ac13a46c4a561d4650d609ca36252b0eb2a86b04e49b2295875954358254ddc348baa8730ac12a66e3a7515439856095336dd428aa1ae2b04a99b6e9d8550d4158254cda750baa8730ac11e4ec5a6e418550d408d9766d0f24baac4b0469bb3687945d56458234cdcd4ac3a8ca1ac11a62e99461d6550d60)
def genIndex5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x6bbde
def genData6 (j : Nat) : Nat := if 6 ≤ j then 0 else (if j<3 then (if j<1 then (0x60a3ee9987419544c28fba661d0655110a3ee9987419524427d3a16617550d609f46849561d4358279ba16416550d409e6e81985954350279aa94198550d409e66a54059543442799a6e418550d409e6693985d543582799a4e457550d609e66839859543502799a0e4d6550d409e66839159543502797a16616550d409e5e859459543442795a4e456550d109bce8597552615826f3a165d52985609bc693915d6615826f1a2e4575985609bc68797552615826f1a1e5d52985609bae8997552615826e9a2e4d65509609ba687925d5625826dba26616550d609b66a392595435826d9a6a558750d609b668b98595435826d9a2e4d6550d609b62a587595435826b9a6e5d4550d609ae69393595425826b9a3e5175591609ae687945d5645825d7a16617650f50975e85985d9435425cfa26617650d50967e9d945954344259fa66517550d10967e95945d94344259fa165d6550d409676a5475954344259da7e616550d4096769f915954350259da4e617650d50967693915d9435423eba266175505608fae89985d3515823eba265f81551608fae8994e0d755823dba961d43545608f6e8d985d5415823dba366175485608f6e8d91e11755823dba3647825d5608f66939361d515823bba466175485608beea58650d525822fba95d584985608beea57560a615822fba865d54985608beea19754a615822fba464b83595608bee8d98595425822faa9e1975505608beaa7865d5215822f9a8e5d54985608be6a39754a615822f9a8e4d65509608be69b98551735822f9a6e61545c5608be69b98549715822f9a6e5d85505608be69b97615215822f9a4e6175985608be69393619525822f9a3e5186549608be68f92619545822f9a2e6175985608be68b93619545821f7a1661765513087be89985d9544421efa265f835954087be8997e05655021efa2653835d95087be8990e05765521dfa865d6550d10877e8d985d9544421dfa36617654910877e8d91e11765421dfa3647825d9508776939361d654421bfa46617654910f845456550d41583e1145c594354560f415511550d72c43c19675150650f50ea4e191550d41583a93166154350560e925496560f21583a3154e191550560e8a5518649542583a19585954350560e865518550e61583a194855943d4560e865178650d51583a194561943d4560d8c651515954158363154e591550560d8a6515259542583629546496550960d865539259543582e93a64554350560ba46971650d41582e91a4c594354560b8c6971651541582e31a4c595454560b866915650f51582e19a45594354560b616911550d72c42c99a651d0650f50ab26896560f21582a9ba66154350560aa66978650d41582a99a4e194354560aa66918650f51582a99a461543985609a66939859543582699a4e496550d60) else (if j<2 then (0xd60da6e61465d54358369b935816550d40da6e4d475954358369b935197550d60da669d9459543583699a16516550d60da666160595435036999851d6550d60da6661469d543583699985197550d60da665192595435836999461d6550d60da6651869d543583699945816550d10da66515759543583699944dd6550d60da65a19059543503699646416550d10da651b915d54358369564e456550d10d9c6551759151583669955890654910d966556341953503639955910655130d8e6556441954443639656510655110d8d651515954158359ba06517550d10d66e417661543503599975016550d10d666517641543443599944197550d10d665d3915d543583599476416550d10d6565d4159543443595945d91550d10d63e8997595435035699549d0654910d5a649505d9524435399551d0655130d4e6554741954443539955017655110d4e6515741954443539945417655130d4e651505d954443535955057655110d4d651515d95444351d5465d6550d10d47517915d9435434b5965057559110d27651675954344349d64e457650d50d27591975954344346d656497654910d0f655645d95444343d656517655130d0f595945d9544433599560d0655130cd66258541943543339956110654d40cce5539160165503339546438159540cbce63165d5415832f398c597548560cbae61265d5215832eb92e197548560cb6a25865d5435832d98961a7550d60caee9198595425832bb985197550d60caee61465d5415832b94664f8255160c9e55993e09545831af94e498755121be46910645543442f91a15d54350560bc56954159543442ed3a16616550d60bb4e857550e61582eaba261d4655160ba6e9d4550e61582e9ba561d4650d60ba6e919259543582e9aa561d4650d60ba66994059543442e99a45d54398560ba66916550d71582e98a561d4650d60b9ce855755261582e6ba261d5655160b96e958759543582e5ba25616550d60b962958759543582e3ba46495655160b8ee855751954582e39a45594354960b8de856551954442d99a45d90550d10b666917550d71582d99a44197550d10b656917645543442d3ba15d54755160b3ce85755d261582ceba261d6059540b36e998741943542cd9a661d0650f50b2ee917559171582c9fa661d4650d50b276994759543442c3fa159d4559150ae6ea14550d71582b9ba76154350560ae6e958750d41582b99a85d54350560ae66918750f51582af3a164d8655160abcaa71661521582aeba265d8655160abae898758951582aeba25d58298560ab6ea17550e61582adba361d6454560ab6e8d8758951582adba36194354960aaee919261954582abba461d6454560aaee918650d52582a7ba855d5498560a9ee958759543582a7ba561d6550560a9ee9587595215828fba85d574985) else (0x45c560f0e51d5655171583c35655057655110f0d591515d954443c1d685157650f50f075a1455d943543c1d655d94354540f07595345d953503c1d646157650f50f07591855d943543c1d5859d6550d40f075516759543443b91874554350560ee445d8550d41583b315461d1550560ec66158641543503b19856014650d50ec660d50519544c3b194561d43d4560ec65158750d51583ae1684850654910eb85898141952443ae1174998548560eac5a14141954443ab1646050655110eac45d4661541583a9ba66154350560ea6e197550d41583a99a85154398560ea661d6550d41583a998751943d4560ea661d4650d51583a996850d0655130ea65a13441953503a99684198550d40ea659183419544c3a99636110654d40ea65217550e61583a9947e194354560ea651d8650f51583a99476154398560e9c5a15141954443a71656050655110e9c5958141952443a715845d6550560e9c5611759521583a71566011559110e9c5458759541583a715161d6548560e9a54b865d521583a695261d6548560e9a4a15754a61583a692855972d4560e995958149952443a59866150650f50e966198541943543a598561d6550d60e96615865d543583a3ba46195454960e8e5958441953503a39646150650d50e8e5614755261583a395751b8355160e8e553865d541583a395461d6550d60e8e5518759541583a394855d5498560e8e521565d351583a394755b8355160e8e517865d151583a394561d64d4560e8e5158759151583a394561974d4560e8e5158650d52583a35656054655110e876195859543503a1d656113654d40e665e17550d415839997461d43d4560e665d18750d51583969785497548560e5661d585d5435839598754d0559130e56615805d943543959835417655130e4e611505d953503939785517550d60e4e5e1545d5415839397851574d4560e4e5e1455d1515839397551f8355160e366198741943d438b5685057655110e2d591815d954443875685457655110e1d595815d954443875656057654910e1d55987455644438755661d1558910e17619855d943d4385d866157650d50e0f595845d95350383d6551983dc954e0f591855d943543793a06511550d10de4e454059543443791944191550d10de45059059543443761954850654910dcce454055954443731955050655110dcc6515141954443731546457550560dc666145419435437199550d0655130dc66553441953503719586416550d40dc65519059543443715945456550d10dc555391595434436e3a16496548560db8e4b165d5215836e1964850558910db864917595215836e1914997548560db4e8598595435836b1965050559110dac65117595415836b1915197550560daae9192595425836a9946496550960da6e61605954350369b9851d655))) else (if j<4 then (0xf03751b90dbc6d834b1980c6c6242fd1740b6457029713b09844a423d11a08343d81d10d8068430015f0a2048c1f80e706002ac138081033015c078033012003c000fc45510645543443f11515016550d10fc45151750d51583e93165d54350560fa46854550e61583e91644191550d10fa451f1650d51583e91415816550d10fa445d6550d41583e91175194354560f985952141952443e6152c597548560f985491759521583e51515816550d10f9445d5650d51583e31a65511550560f8c5954141954443e31645450655110f8c553165d541583e315445d6550560f8c517165d151583e314545d6454560f8a6515259542583e29546496550960f8a5152650d52583e1b5851d6550d60f86d61465d543583e19a75516550d60f866994550d51583e19685150650f50f865a14541943543e196550d0655130f865953441953503e19654194354540f865918541943d43e19646150650d50f865913541943543e19586516550d60f865616059543503e195851d6550d60f86561465d543583e19546496550d60f865518759543583e19545d54398560f865516550d71583e19545816550d10f865515759543583e19544dd6550d60f8651d5650f51583e19475594354560f855951650d51503e15645456550d10f645d11750d51583d91715d54350560f6451d0645543443d91415d90550d10f64505065d543443d91405d91550d10f58549715d521583d61215417654910f4c55d4141954443d31545c57550560f4c545405d954443d31475450655110f4c515715d151583d31415417655110f46d61745d543583d19585d90550d40f465517641543443d19545d5435c560f46551735d543583d19544197550d10f46515805d943543d19435417655130f464d1505d953503d15545d91550d10f4551d5159543443ce1714997548560f38485605d562443cb1715197550560f2c59d4141564443cb1415817559110f2665d6059543503c99785197550d60f265d1865d543583c99745d54398560f265cd465d543583c996851d0650f50f265a1065d543503c99676416550d40f2659d4059543443c996461d0650f50f265918741943543c99646017650d50f265917641543443c99644197550d10f2651d6550d71583c99475816550d10f265197550d71583c99435817559130f2559d4159543443c95645d91550d10f1c5c5565d151583c71675456541110f1c5456059574443c7151581655c910f1a5d52761952583c697549d5298560f1a59d5260165483c696549d0654910f1a55d2654971583c65654857654910f1659d8541943d43c55675456550d10f0e5d54761954583c397551d5498560f0e59d5460165503c396551d0655130f0e5954741954443c39655017655110f0e5915741954443c39645417655110f0e55d4655173583c39575195) else (if j<5 then (0xc20130804000013b06414100000000000000000000004204003d49880914a8c27c270260403d12d3050c8b8109f09c0980c12427026030ae0aa0928c27c270260824504003e8320ae209141000f42b1262024509f09c0980c0f442420420402a30c2b8114304204003d298409181000f42a028c82451430400ae4091050c1020c82b902451430ae08108100a8e261024509f09c09828a8091427c270260a28409f09c09828a8091428c27c270260a28424603d0aea840c1241081000f4426a10603d018b050c8bac1020320ae0aa0a5101000f6261024409c09808100a8d2604244a840427026020424092830c2b90242f097803bddde8eeb7713b4dd94eb57563a8dd34e9174439fdcd4e677323985cbce5b72c3925c74e317143895c2ce016f937bdbd8de96f03775ba8dcb6e136e5b54da16c635f5ae8d716b73595ab8d4d69f34eda70d2f696348da40d1768a342da04cf967b33cd9d4ce767233859b0cd56663325980cb765a32c595ccab64b324d914c8764231bd8ccc5d62a312d884c3f61b30cd860c2160c3055824c035fd2fc57d0be55f12f657acbd35e82f1d77cbb55d92ebd758ba35cd2e45710b7f5be2de56ecb735b82db56d4b675b22d856b0b4f5a62d2568cb3d5972cad644b195882c35608b0157c2ba55b4ad15642afd56caad54f2a6d524a8354029dd4dca6b53429954c4a5f528291d470a2f5132875428a0b50427fd3e09e74ef27553989c94e3270d3749b14d4269534499f4ce26653209874c225ed2f09754b925a52cc95d4ad254529c94b4a424fd26c93349824b525492748f245522490f486242520c90348023dd1dc8e546e23651ac8cd465230517c8b545622a514089d44d225d11c88544121fd0ec87343821b50d486742f213d0808314172095038813408201cffc7fb3f91fa4fcc7d73e71efcf607ad3cc1e3cf0c77d3bd1dc4ed075f3ae1d4cea07473a21d04e7c73b39c1cd4e4c72338d1c5ce287113871c2ce106ff37e1bccdd46e73721b84db06cf3661b24d806bd35d1adcd686ab3511a7cd2c68d3451a1cd0868133f19eccf066f33619a4ccc65732a192cc9064532118fcc6c63331818b4c5462730c1824c0c6032fa17c4ba05cd2e51704b7c5b52d916bcb4c5a32d01644b1c58b2c41614b045792b5159cac85612af156cab054f2a014c4a5c51f28e1464a2c5132881434a1450127f13ec9f04f527913bc9d84e9273138c9c04dd26d135c9a84cb26412e496c4b325812b49544a7252128493c49b249123c918489243120c90047123711ac8c445f22e11648ac4532281134894447222110487c42f2131074828411207102c8104052010ffc7f83f91fb0fcc7e03ed1f50f9c7c83e11ef0f6c7b03d51e90f3c7983c91e30f0c7743b11d70eac75039f1cb0e4c72038d1c50e1c7083811bf0dec6) else (0x1906420101904009806414113c3080886412314193080cc201508064201908064201308040f42b082430000000001430ae0850d024203e064201002b885c203d0ac1090c304a0c200000c20100a0c128304a0c190806420a0c22830450e4c9024383621e0a8201000184060d8113c308084f0c2020003080400190401240409080681410240400006410000180c1028201004901283040000008d00cc420300420100003c42e2170ca0c1283040f01283050d8100420100082750808a0c100003c2310886412310449c1000108040000205040cc1805040000206064141205040f0180504000000000000000a0c12830400002830642180c20006410190406410007810081414422240a03f014250804c201819054201308062610242002601419308080842060781000000004f0c202419050f1820248905420150806420190804083c051120cc2908060c41a0804a1010000242012830610c10000000121818310402840400005090400ae040041040000442050c4100000000a0c14310400000000005080542015050541410002860402830409050406410142010000009019050400180c1000000014141831908080e20cc284529f08083106824183204090506420100878121e04003c0ae080f412209050810a42020090a0fd09c3409048781283040984048781603040609040509040000000000b4064200880100000000021b040a050680c1000028141a0504000880100000022005814101814160504000000000090804000004903e0809080400000089010000000207b02429324090800127282020210a0ff02642220c5000836040908040002b8100003fa08080000000827041160802000000000819060fe0e020ae02d0800a308e08000000000004904000000000000000000000021d04043f42d080000000000000030201000000000045840080002a8100000000000000000022021d08888121d04888100000000000000000000000000000000))))
def genIndex6 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x556c15a6bc0780ad3e028e780c03abbc0780e9fe026f009f01e01ccf80f01e0214626f0053042f0865a52203c16505e03c0780627e01d1524c1fe010836ef002bec1e8bf0047b118c62b6b63548e845416790f80f00b37c0780b61e7fc0780f00e560d91831809fc0780b4a14a07704bc3912ca397f01e03c0780f01e03c0780f01a4bc0149857e000ea8df01e026502c7cf64469a00f018800335f0b6881920100f02541)
def genData7 (j : Nat) : Nat := if 17 ≤ j then 0 else (if j<8 then (if j<4 then (if j<2 then (if j<1 then (0xb1654560b75ca24ca92c16eb9349952582dd724baac4b05ba64b6454960b74c96a8b12c16e992a1562582dd3253aac4b05ba64a5654960b74c944ca92c16e99259721582dd324b2c84b05ba6496550960b74c92ca90ac16db9859543582db726b2a86b05b6e496550d60b6ccc2caa1ac16bb945d564582d73293aac8b05ae6516550d60b5cca2caa12c16b99459541582cf728ab2a4b059ee495655160b3ccb6a8a92c167995d9152582cf32b2b2a4b059e6562654960b3ccaac9a92c16799559351582cf32ab22a4b059e6556454560af8c8aa8b84435e59155172c42b3b2eb2a86a05676517650f50aceca2eca1a2159d945d543c42b3b28baa868856764f465d5419f8c8503212a33f190a05425467d724c3aa8b04f6e4d875456097dcc2eb30ac12fb98596725825f730b2c84b04bee61655096097dcb30aa0ac12fb96615215825f728c32a4b04bee4d865516097dc9b0ca92c12fb92619545825f331b22a4b04be663545896097ccc2cb90ac12f998596425825f330b2a84b04be66164d496097ccc2c9a8ac12f99858b515825f330aa4c2b04be661529856097ccc2a430ac12f998499525825f32dc3aa8b04be65b875496097ccb708a92c12f996e0d545825f32dc1aa4b04be65b825516097ccb702aa2c12f996e05525825f32d42c84b04be65a855d16097ccb50ab92c12f996a15425825f32bc3282b04be657864856097ccaf08b12c12f995e0d625825f329c32a2b04be653835956097cca704b2ac12f992e19515825f325c22cab04be64b83595608f7c930eb2a811df9361d65443d262ca1a82b07865516550d60ec2a0a86b9621c9a674194350393280bb287086f04858300910dd090b0801221b6121614024435c642c34e110eb8a4a81dd960d70c9503bb2c1ae121618024435930cc1486b06b249983c8560d4dc3286a0ac1a994850e6158332a86c08e4a0647615431c940c7943e2d10ac18f28161a708871d642c34e110e27619431c940bc8c8e0ca1a816d291dda43582da523bb286b05a66537650d60b4cca2caa1ac15e292e1d71982bc323834e58856a6404749121acc4ba80a1a415959111d43c82b2b2223a8690563652839cb10a96ca88e9224351d9511d43c82a3b2a23a869053aa4b105da10a56cb08e9224349d9611d43c8293b2c23a86904e665283c86609ccca50790ac12e996a02214865d32540eecb04ba6488694560974c910ca8ac12e992205655825d13093242b04b664c869456096cc990d10ac12d993219515825b32643242b04b664c815956095cca10d28ac12b99421a2158257328432a2b04ae650864856095cca102b2ac12799521a215824f32a43242b049e26156545608e6cc4873962119d94a0e72c4233b2941ce530c67652839ca518ceca507392210fa97e1a215821f32d406eb10c3e65a80dd221) else (0x3a074d45d4550750e96aba84aa243d2d4754954487a3aaea1aa3a07475517550f10e8eaa2eaa1a21d1d545cd51d03a3aa88aae7a0f475157650f50e8ea2aeca1aa1d1d4550d71d439d2ce8324b9073a49d6058b50e6cb3a0ca1ea1cb94758164d4396acea0ac88872d591165d541e4eb3acaa1a81c9d645d943d4393ac8bb286a87275917650d10e3cb3a0caa6a1c796741952d438f2aeb02cb9071d59d5159541e3ab3aa2b2a21c7557585655078dacea92cb9071b59d5259520e36b3a4ab16a1c6d67495625438daae932a5b071b49d5654b60e1eb3aa8b2a83c3d675516550387acea2ac9a8f0f59d4559350e1eb3a8ab22a3c3d675156454387acaa36e6aa70f59546dc954e1eb2a8db8aa9c3d575916550787a8eb2ac9a8ef249583c8560dccc3a86a0ac1b998550d4158373290a1ea2b06da5498059520dacc2b00a1aa1b5983541544c367308a82a6a06ce5518059540d9ac22a332a83b35845456550766aa9c322aa0ecd5538245541d9aaa7008aa83b35546075250766aa8c0ccaa0ecd5518159541d9aa2b03a12a3b35456066454763a8ac1e84a8ec75158399151d79c322aa0ac1af386455215835e62cc2a82b06bcc598548560d75c324a90ac1ae995608615835d30c92e42b06ba6192590960d74c324aa12c1ae92858b515835d250a94c2b06ba4a15218560d7493708a92c1ae926e0d525835d24dc0aa4b06ba49985c8560d749330b212c1ae926615425835d24cc2a42b06b6e194354560d6cc3486a92c1ad98650f515835b30aa1cc2b06b660d5218560d6cb2b0790ac1abb86515415835730ca2a84b06ae6115218560d5ca42c9a92c1ab9485935158357290aa4c2b06ae51b8355160d5ca3704aa2c1ab946e05545835728cc2a84b06ae5198550560d5ac22c2b2a83ab564605655074f70caa2a2b069ed61659c960d3dac2cb212c1a7b58595425834f324c28c2b069e61b5454960d3cc32a9a92c1a7986553515834f30caa2a4b069e56165c8560d3cac2cb392c1a7958596625834f2b0b2c84b069e5616550960d3cac2caa0ac1a7958595215834f2b0aa4c2b069e5615218560d3cab708a92c1a7956e0d545834f2adc1aa4b069e55b8255160d3cab702aa2c1a7956e05525834f2acc26a4b069e55984d4560d3cab305aa2c1a795660b515834eb0ab0ac8a8e6761d4354740ccec3a86a0ea18fb8758165c831f32ac34e110e3e61d6059720c7cc3ac0b26a18f98758162d42f3720c2a86a05e66527550d60bccca20ca1a217999441543442f3320b2a86a05e56511550f10bcaca22aa1a2179593d1915506f2b272a22aa0dcde595445541b9bc9aa88aa8373595d1915506e6b2b8b28aa0dcd6565445541b9aca62caa2a36f39645541582de72c8aa42b05bce457598560b78cae2ca0ac16f195c5921582de3298b2a2b05bc64)) else (if j<3 then (0xfb2dc02eaa0c7f65b805d5218feca706bb2a11fd94e05765423fb27c22eca847f64f845d5218fec9f04baa831fd93e01765523fb25c1aeaa0c7f64b815d9508fec8f08bb2a11fd91e09765423fb23c02ecaa47f643865d5418fec8702bb2a9f914141943443f228282a86887e45011550d10fc88ba86a0ac1f911550d41583ec242a82a4887cc5511550660f98aa22aa0ac1f315150154443e6282a82a8887ca5512550960f92a9282aa243f254254554487e32b082a86a07c65510550d10f8ca2b00a1aa1f194550f51583e328aa1aa2b07c65150650f50f8ca2a0ca1aa1f1943541544c3e3268a82a6a07c55511550f10f8aaa22aa1a21ee31649521583dc24c8aa42b07b84856058910f708ba4c90ac1ed31650d51583d924d21aa4b07acc594550560f58a322aa0ac1eb14158164443d622ea3282b07aa5192550960f549328aa12c1e999459543583d330ea3286b07a65a10650d40f4cb2a86a0ac1e996441943d43d32c883286a87a65910650d10f4cb02caa1a81e995459543583d328ec3286b07a651d6550d60f4ca3a8730ac1e99469d543583d328cbaa86b07a651943d4560f4ca3286b8ac1e994650d51583d328aa1cc2b07a650d6059130f4c9ba8ca1ac1e993458163503ce62caa2a2b079c5456550560f38a8aca90ac1e715158165443ce22eab2a2b079ad5d2654960f3593aaca92c1e6a6549952583cd2cb932a4b079a5952654a60f34b2a4ca92c1e695749952583cd2a4b2e42b079a5496590960f34a92caa12c1e695259521583cd2a4b02cb9079a5496059520f3493aaca92c1e6926d5152583cd24caa2a4b079a4956058b50f3492ac0b12a1e5b5859543583cb2b0b2a86b079655a4354960f2cab287a8ac1e595650d51583c76aea32a8b078e55d4655160f1caa2caa1ac1e395459542583c72a8b2a82b078e5516059540f1ca3aacaa2c1e394559352583c728ab26a2b078e5156454960f1ca2ac8a8ac1e394558164d43c728ab02c8a878d5915159541f1aaa2c2b2a83e354558564547b8a2aa1ae58876c505545c221ed2a0aa8b9621d997641543503b32e8baa86b076651d435c560ecca3a0ca1ea1d994741943443b328e82a86887665017650d10ecca02eaa1a21d99065d543503b2a8e8aa878876551d1550d10ecaa0aeca1a21d95415d543c43b2a82baa868876545d4354740eca8ba86a0ea1d8d4550d72c43ae2a2aa2e110f5a5d52754960eb4a92ec82a41d692754152443acaa2aa2e58875654d055d130e9cbaa8eaa2c1d395750154443a72a8bb20aa074e51d5055130e9ca3aa0aa221d355750554c43a6aaea0aa910f4d55d4155121e9aaba82aa221d3554dd915507a6aa8bb22aa0f4d55115dcd41e9aaa22bb9283d355445770507a6a8ea8aa98874d51d5155221e9aa3aa2aa243d354754554443a6a2eaa2a) else (0x915506f3f30b2a86a05e7e598550d40bcfc9acaa1a8179f9159543502f3b30b2a86a05e76516550d10bbdc8aaeaa2c177995419544c2ef32a832a8885de6550654d40bbccaa0ca92217779155954442df72eaa4c2b05bee5d5298560b7dcb302aa2c16fb9660552582df728c12cab05bee517598560b7dc9aeab22c16fb9359574582df726b2a84b05bee497598560b7dc8aeab22c16fb915d562582df720c12cab05be65d5498560b7ccbaa530ac16f99655173582df32caa2e2b05be659525c560b7ccb20ab22216f99641562442def22b2ac8885bb6496548560b6fc9acaa1ac16bd9459543582d7b28b2a82b059f6556454560afdcbaa4b8ac15fb945d571582bf722baae8b057ee41825d950afccbaca822215f99755171582bf320b2ae88857e641655c910afacbaca8a2215f59759512442bdf24c3acaa057be49845d950af7c9308baa435ef9260176552bdf24bb242a857b64b7350951af6c92eca92215df985d943542bbf2cc3a86a8577e4d815d950aefc9aeca1aa15df915d943542bbb30bb287a85776617650d50aeecbacaa1a215bf9460975506b7b2eb2a86a056f6517655130adeca2ecaa22157f915d954542afb2abb2a88853fe456759150a7ecb2eab22213fb985d5435827f730baa82b04fee6175485609fdcc2a8b9ac13fb98551715827f730a92e2b04fee5d85505609fdcbb0a90ac13fb9561d435827f72ac3a82b04fee5587485609fdca30ea8ac13fb94601654427f726c3aa8b04fee4987545609fdc8b0eaa2c13fb9161d525827f722c02caa04fee4186549109fdc830aa0ac13fb90615215827f330baa82b04fe66175485609fccc2e9a8ac13f9985cb515827f330832a8884fe65f83551609fccbf02aa2c13f997e05525827f32dc02a4884fe653835d5609fcca702baac13f993e1d545827f327c22eab04fe64f82551609fcc9f00aa2c13f992e05755827f323c3aa8b04fe64787549609fcc8f08baac13f991e09755827f323c02a8b04fe64780549609fcc8706b2a813f990e05655027f321c0aca904fde4586551109fbc8b0ca92213f594e05654427eb25c0aca884fd647805516197fcb30aa0ac12ff96615215825ff26c32a8b04bf65b805516197eca706b2ac11ff985d9435423ff30bb282a847fe6176485508ffcbb0caa2611ff97619544423ff2ec32a48847fe5d85505608ffcbb0a90ac11ff9661d544c23ff2cc3aa88847fe5987549108ffcb303b82a91ff9561d644c23ff2ac3ac88847fe5587589108ffca30eb2a211ff9460b735463ff26c3acaa047fe4d87551218ffc9b03b92a91ff9261d654423ff24c26e6a8c7fe4587595408ffc8b0eb2a411ff9061d655063fb31b9a84a8c7f66176551308fecc2ecaa2211fd985d9524423fb2fc1acaa047f65f81595408fecbf02b2a411fd97e01545863))) else (if j<6 then (if j<5 then (0xc1bf117615215837d724c3aa8b06fa61d2548560df4942e5a8ac1be792605544877cb02932a4886f94858654910dedc9b0ea8ac1bd98750f515837b30ea1aa2b06f660d0655130ddcc3a8aa1ac1bb9875154158377308832a6a06ee52174d4560ddca3f06aa2c1bb5815195444376a82c32a8886e76198550d40dcec3286a8a81b9d8650d4154373b089b2a6a06e760d4655130dce9a30ca9a81b7987553515836f30eaa2a2b06de6150650d50dbcabf06aa2c1b7581559544436eb02ab2a4886dd5458655110db692b0c90aa1b5d8561943d436bb0ac3286a86cf921545c951d9ec2a8ca1aa1b3d845595350367aa9c0acaa06cf5518654540d9ea2b0ca0aa1afb96615415835f72cc2a42b06bee518654960d7dc9b0ca92c1afb91619525835f720c32a4b06bee197550560d7dc32ea90ac1afb865d1515835f70cb92a2b06be6616590960d7ccc2caa12c1af998552615835f330a94c2b06be6615218560d7ccbb0caa2c1af997619525835f328c32a4b06be64d8655160d7cc9b0ca92c1af992619545835f322c32a8b06be6458654960d7cc3acaa1ac1af987595415835f30eb2a42b06be61d64d4560d7cc3ac8a8ac1af98758b515835f30eb12a2b06be6198355160d7cc3302aa2c1af986605525835f30cba6a2b06be61972d4560d7cc3286a92c1af9855d2615835f30ab94c2b06be6118259560d7cc02cab2221af975612615835f2eac14c2b06be5a10655130d7cb420caa221af968419535035f2d0832a4886be5838359540d7cabb0caa2c1af957619525835eb0cc0aa8b0ebb4998548560d5f3428cb8aa9abd46615415834fcd0ab2e2aa69f5616550560d3eac2ca90ac19fb9061d654833f720c3aa88867ee418754910cfdc02eca92219f987419544c33f30e832a88867e61d0654910cfcc3a0ab22619f987415644433f30e82ac48867e6017655110cfcc02eab22219f9785d5435833f2f0baa82b067e5e17548560cfcbc2e9a8ac19f9785d1515833f2f0b96a2b067d61d1559110cfac3a2ab12219f5815d9544433eb02bb2a48867be6175c9121cf7c930eb2a819ef9261d544873bf26c3aca8867764d84dcd51ceec3b0ca1ea19dd835d9544c337f28c3aa890e6f6117654d40cdea3307b92a997d855d9435432faacc1ee4aa63fe598759541c7f342ecb8aa98fd87595644431fb0eb2ac48863f5a17655110bf9c8aca822217f1915d541582fe322baa42b05fc6416545110bf8c82ca892217eb9261d54582fd724c22eab05fae497548560bf3c93088aa437db985d543582fb72ac3a86b05f6e4d815d560bedc9aeaa1ac17db915d543582fb52ac3a86b05f66627550d60beccc2eaa1ac17d99841943542fb320b2a86885f62558750d60bebc8acaa1a217bb9751543582f7328baa86b05ee6510655110bdcc82caa1a817b7946) else (0xb2a0caa221e796541953503cf2ca832a48879e5950654540f3cb2a0ca8a41e795761954583cf2aec32a4b079e55d5498560f3cabaa530ac1e795660d54583cf2acc0aa8b079e5598154960f3cab2e9a8ac1e79565d151583cf2acb96a2b079e5597254560f3cab2a8b9ac1e795655171583cf2aca92e2b079e5594354960f3ab422caa2a3e756545951503ceaca8b2a29079d5598155161f3aab22ab2221e755645562443ceaa2b2a82b079d5456548560f36b2a4ca9221e6d5649561483cdaa4b2a42b07975953654d40f1eb2a8cb9aa9e3d6551971553c7acaa32a89878f5954655110f1eab28ab1a81e3d5651561503c7aa8b2a86b078f5516550560f1ea32a8b0aa1e3d4559151583be2ec8aa088877c5d90545110ef8bb20a89221df1715d541583be2e2baa42b077c5c57454560ef8832ea8a221df1065d512443be20c8aae88877c419155c910ef4baa4ea92c1de92741952443bca42bb2a4887794857558910eecc3a0ca1ea1dd98741943543bb300bb286a87765e17550d60eecbb20aa1a21dd976415344c3bb2eaa1ae2b07765cd7550d60eec832eaa1a21dd9065d5344c3baaec8aa868876e5d90550d40edcbaa8eaa2c1db9745d543583b728eaa2e2b076e51d0655130edca3a0caa221db9405d954443b720cbaa86a076de517545121edaa0aecaa221db5415d564443b5f28baa4890f6765d6550d40ececa2eca1aa1d9d8751943d43b3b0ea3286a87676197550d40ecebb30aa1a81d9d7651543443b3aeca1aa2a07675d94350550ecebaa86b0a81d9d4761943d43b3a8eb2a86887675197550d10ecea1aecaa261d9d345d953503af2aeaa2e6b075e55d545c560ebcabaa4b8ac1d795741954443af2a0bb2a89875e5417655110ebca82eca9a81d79505d952443aeaa2bb2a88875d545655d110ebaa8acab9221d6d2755952443ada4abb242a87576157650f50eaec2aeca1aa1d3f9455d54487a7aaea32a88874f5517654540e9ea3aacaa221d3d455d943543a7a8abb282a873e61d6059720e7cc3ac0b2a81cf987581654839f2eaba4c2b073e5d57298560e7cbaac8b9ac1cf975591715839f2eab12e2b073e59d8059540e7cb3b00b2a41cf967595044439f2ce82ac88873e595745c560e7cb02eab2261cf9605d5644439f2c0baac48873e581655d110e7cb02cab9221cf668459755079eaceb2a288873d59d6544910e7ab3a2ab2221ced625d9215439bad0bb287a87375a17650d50e6eb3acaa1a21cbe685197550797aceb2a86a072f5917655110e5eb22eca1aa1cbd645d9415438ff2cabacaa0f1f5957655130e3eb2aecaa221c7d655d9535038facabb2a48871f5957654540e3eb2aeca8a41bf390605544437e720c0aa4886fc61d1550560df8c3a2a90ac1bf181419544437e302832a4886fc6011559110df88bb0aa0a)) else (if j<7 then (0x50560fccca2eaa1ac1f999059543503f330c82a86a07e66014650d50fccbaa86a0ac1f994750f51583f328ea1aa2b07e65190550d10fcca2a86b8ac1f9943419544c3f328682ac8987e65016550d10fcc9ba8aa1ac1f993441953503f320cc2a86a07e64194550d10fcc83286a8a81f990650d41543f320aa1ac2a07e55191550d10fcaa0acaa1a21f951650d51503f2a2ca1a82a87dc5456541110fb8a8a0caa221f711755151583ed2a4c02ca907da5497548560fb4a920ab0a41f695049952443ed24a83242a87d94951648550fb290aaca9221f5b585d543583eb30a83287a87d66150650d50facac2eaa1ac1f5953415644c3eb2a09b2a6a07d64d50650d50faaa8acaa1a21f395460165503e72a8baa86b07ce5517550560f9caa20ca8a81f395441561503e72a0a32a8987ce5414655110f9ca2ae9a8ac1f39455d151583e728aa1aa4b07ce5150650d50f9ca2a0ca0aa1f394055954443e6b2caa22aa0fcd64d5445541f9ac3aa88aa83f355460915507e6aa88b2a2a07cd5511550560f9aa8a8caa221f354545941543e6a82ab2a8887cb49d4550951f8ec2a8ca1ea1f1d8551943543e3ab0b2a86a07c75594354540f8eaa2caa1a21f1d4561943d43e3a8ac3286a87c75154358550f8e9aa8ca1aa1f1d3455953503de62cbaa82b07bcc597548560f798b2e8a8ac1ef3165c951583de322aa4c2b07bc6455298560f78b02ca8a221ef16059512443de2c08aac8887bc5811558910f788bacaa0ac1ef11759521583de22eb22a2b07bc45d6254560f74cb24a90ac1ee99549952583dd324b2c84b07ba6496550960f74c3a4ca92c1ee96241952443dd2c483242a87ba55d2654960f7493b0ca92c1ee92755952583dd24ea94c2b07ba4998154960f74932ea90ac1ee92654971583dd24ca1aa4b07b94991548560f7290acab1221ed99859543583db324b2a86b07b661d6550d60f6cc34eaa1ac1ed9865d543583db2eaa1cc2b07b65a10650f50f6cb420ca1aa1ed96550d71583db2c6832a6a07b65816550d10f6cac2caa1ac1ed95759543583db26eb2a86b07ae6594550d60f5ccb28aa0ac1eb99459542583d730ea32a8b07ae5910655130f5cb220caa221eb96441943543d72c883282a87ae5816550d40f5cb028ab1a81eb95751954583d728ec32a8b07ae51d6550d60f5ca3aacaa2c1eb94755261583d728cc1aa8b07ae5198155160f5ca32eaa1ac1eb9465d541583d728caa2e6b07ae519545c560f5ca3286a92c1eb94550d62583d6ad08b28aa0fad5911650550f5aa3302aa2c3eb54645541583d6a82b2ac8887a75a16550d40f4eb2a86b0a81e9d6459543443d3a8ca1ac2a879e65d5655160f3ccbaaca92c1e799655151583cf328ab2a4b079e6495655160f3cc92aca92c1e798755954583cf30eab2a4b079e5950655130f3c) else (0x1b4b198b187b176b170b16ab159b148b12cb126b120b11ab109b103b0f2b0e1b0d0b0bfb0aeb0a8b097b023afc5af5caee8ae74ae0badadad2eacdbac88ac14abb6ab58aafaaa91aa3ea9d5a94ba8e2a86ea805a7a7a754a6e0a698a624a59aa526a4bda454a401a3a3a33aa2bba273a220a196a138a0aea02f9fc69f529ede9e5f9dbf9d4b9cd79c6e9c109ba79b3e9aca9a5699e2994298b8982397d0976796fe968a961695ce957b951d94bf945693f8939a933c92f492a1922d91da9171911390b5904c8ff98f908f328edf8e768df78d6d8d0f8cbc8c488bf58b8c8b238ac58a728a2a89d7896e891088b2885f880c87b9875b86f28694863685d8854e84da846684138394832b82b7826f821c819d813480d68083801a7fbc7f537ef57e8c7e237dba7d467ce87c7f7c167bb87b5a7ae67a7d7a1479b67963790578b27854781777b9775076f27694764175d8756f751174b3743f73e17383732572bc726971f571a2714f70db70726fe86f8a6f376ed96e7b6dfc6d9e6d4b6ced6c9a6c106bb26b496ad56a6169f869a5694768e96880682267a3673a66dc667e663665ee6590652764c9646063ec636d630f62b1624861ea618c613960e6609e604b5ff85f8f5f3c5ed35e755e175db95d5b5d135ccb5c785c3b5bfe5bab5b635b105abd5a6a5a2259c45971591e58cb5862580457a6573d56c9566055ec556d551a54b15474542153ce535a52f152a9524b51f851a5514750de508050174fda4f874f344ee14e8e4e3b4de84da04d4d4cfa4ca74c3e4be04b824b194abb4a6849ff49ac4964490648a8484a47f74783471a46bc465e460045ad454f45074488443543cc4363430542914212419e414b410e40bb407340203fcd3f6f3f273ed43e813e233ddb3d933d613d193cd13c893c413bee3b9b3b533af53a973a3939e63988392a38c13879382637a7375f3701368d362f35e7357e34ff34ac344333f0339d334a32ec328e323031dd318a313730d9309c305f30012fa32f502f082ec02e832e3b2df32dc12d842d522cff2cac2c592bfb2b9d2b602b182adb2a9e2a4029e22984292628c8286a281727b92766271326c0265725f925a62553250024ad245a240723b4236c231922d12289223621ee219b214820f520a2204f1ffc1fa91f611f3a1f1e1eb51e0a1d751cf61c821c241bc61b681b0a1a961a0c19ae1924185817ef177016f11667161f15b6155814ce144413ba133012a612061192111e10d610620ff90f9b0f110ec90e600e020da40d5c0cf30c950c0b0b4a0ae10a570a0409b1090608b30855080d07ba077d06d2067f063705e405a704fc04b404770403036302d9024401ba013b00dd00740000ff090a0ca9221fe12141562443fc22e92a42b07f445d4354560fe88322aa1a21fb14141954443f628282ac8887ec45d45)))) else (if j<12 then (if j<10 then (if j<9 then (0xc4e0a8e08ce065e049e022e006dfd4dfb8df9cdf80df4edf32df0bdefaded3deb7de7ade5ede4dde26de15de0fdde8ddd7ddbbddaadd6ddd30dcfedcccdca5dc89dc57dc30dc1fdc0edbfddbe1dbc5dba9db8ddb71db60db4fdb28daf6dac4da9dda76da4fda28da0cd9e5d9b3d98cd970d95fd94ed927d921d910d8ffd8d8d8bcd8b6d89ad889d862d830d81fd803d7fdd7f7d7d0d7bfd7b9d79dd797d791d775d764d73dd72cd710d6f4d6d8d6bcd6a0d684d673d66dd651d635d619d5fdd5ecd5d0d5b4d598d571d54ad539d528d50cd4fbd4ead4ced4b2d4acd485d474d46ed468d44cd41ad3ddd3abd38fd373d341d325d309d2f8d2dcd2c0d2a4d288d277d266d260d244d228d20cd206d1f5d1efd1d3d1cdd1c7d1b6d1b0d19fd18ed172d156d150d14ad144d11dd117d106d0dfd0c3d0a7d08bd06fd053d037d01bcfffcff9cff3cfcccfbbcf9fcf8ecf7dcf6ccf50cf4acf2ecf28cf17cefbcedfcececeb2cea1ce9bce7fce79ce5dce4cce3bce2ace0ecdfdcdeccde6cde0cdc4cd9dcd76cd4fcd49cd2dcd11ccf5ccd9ccbdccb7cca6cc8acc6ecc52cc2bcc0fcbf3cbd7cbbbcb9fcb8ecb7dcb6ccb50cb34cb23cb1dcb17cb06caf5cad9cabdcaacca9bca8aca79ca73ca6dca67ca56ca50ca4aca44ca3eca38ca06c9d4c9adc991c96ac964c948c921c8fac8dec8cdc8bcc895c86ec83cc7ffc7cdc7b1c77fc763c747c720c6f9c6d2c6abc684c652c620c5eec5c7c5a0c579c55dc541c525c4fec4d7c4bbc49fc499c47dc461c450c43fc42ec412c401c3cfc39dc381c365c354c338c327c30bc2efc2bdc28bc259c248c237c226c215c204c1f3c1e2c1d1c1c0c1afc193c177c166c155c144c133c122c111c100c0e4c0d3c0acc09bc069c058c047c020c00fc009bff8bff2bfc0bfa4bf93bf82bf71bf60bf44bf1dbf17bf06bef5bee4bec8bec2bea6be74be63be47be2bbe25be09bdedbdd1bdc0bd8ebd7dbd61bd2fbd29bd0dbcfcbcebbcc4bca8bc8cbc65bc54bc4ebc48bc42bc3cbc2bbc25bc14bbf8bbd1bbaabb8ebb67bb4bbb2fbb1ebb02bae6bacabab9ba92ba81ba65ba49ba22ba1cba0bba05b9deb9c2b9a6b98ab96eb952b941b93bb91fb90eb8e7b8d6b8c5b8b4b898b892b88cb87bb875b864b853b842b83cb815b80fb7feb7edb7d1b7b5b799b788b76cb75bb74ab744b733b72db71cb700b6efb6deb6d8b6d2b6ccb6c6b6c0b6a4b688b66cb645b63fb623b607b5f6b5e5b5dfb5ceb5bdb5acb590b574b558b547b52bb51ab4feb4e2b4d1b4aab499b488b46cb45bb44ab439b428b417b3f0b3c9b3adb391b380b36fb35eb34db33cb336b325b314b303b2f2b2e1b2d0b2bfb2b9b2b3b2adb2a7b2a1b29bb295b28fb27eb26db25cb256b250b24ab244b233b22db227b221b21bb215b204b1feb1f8b1f2b1ecb1d0b) else (0xe51402704607306608b8670980f40f91d03646708e0ac0f80168cd132a503c83d4720d519c2182d03e00609812223845509210321842224006b0c414220428802511a184220358620a91121484668980f20f51c83546109611c1681f00300d81902e43c8690b812422c3905c06400c0240408790d2170248450720ba0f41681300d81902043c8690b81242283905d07a08c0360640b90f21a42c8450720aa0d4110030249442861082003f07a2b856009a11416c2283380c81282003405f09811c1e02c00280c81222003405d8921161c82900280d00f01c224418821887b0e21ac3044d08a0a20c41500288710d2182278470510620b801243c86889e11c1441882e00443384c07e0740d91982f05708e0a60f80180680780e11220c410c4388690c113c2182883105c00921e43444f0860a20c41700208c1118200348540880b000803403c07089106208621c43486089611c1441882e00490f21a2258470510620b80110ca1302081f0364660be11c1f82983e0060460850ce19631c602a2528a113f23a06c8ce11c1cc31834418c238310460700d814620c2920640941001e6380680b31582604405800608e11442484107d0da10715028c8490820fa1b420e0f4188a814667cce19832a644c718ac13823436843c4aa9111ca288490820e389111c2288490820ea1b42102444708a212420838c2a05190921041d436841c4a88e212420838a0f4188a814667cce19832a644c718ac13821436843c4708a21242083e86d08389111c2288490820e30a814642484107d0da10712a2388490820e283d0622a05199f338660ca99131c62904e08d0da10f1222384510921041c612a2388490820e28a352aa454728a21242083c8690850370510600a09302404705e0ab13c2382d82e00743384c07e0740d91982f05708e0a60f80190c81401f81f03a46c8cc1782b8470730c60cd86807e07c0e91b23305e0a20dc17821833219c2604103a06c8cc17c2382983e0058981222390688aa12421829106208c0e21b028c468610ba10984706208c0e21b028c4185d07a08af12ef112f0f6f0daf0b3f0a2f091f080f038f011eff5efd9efb2ef80ef59ef32ef0beeefeed3eeb7ee9bee74ee37ee05eddeedc2eda6ed7fed63ed52ed41ed30ed1fed0eece7eccbecbaeca9ec8dec7cec76ec65ec54ec2dec06ebf5ebefebc8ebb7eb90eb69eb58eb3ceb20eb1aeafeeaedeadceab5ea8eea72ea61ea2fea08e9e1e9afe9a9e96ce966e960e95ae933e922e911e900e8efe8d3e8ace890e87fe86ee85de841e825e7fee7e2e7bbe794e778e75ce735e70ee6dce6aae678e646e61fe5f8e5dce5b5e58ee588e561e53ae51ee502e4e6e4b4e477e466e429e40de407e3cae3a3e37ce355e323e2f1e2bfe298e266e260e244e207e1d5e198e15be134e10de0dbe0d5e)) else (if j<11 then (0x6a0a5943084a7e8450750631430842a94fd0810ca0d409050c2003f15c6954e409a1141e4314114a1842082a7e84505506404807e82604607504304415c2b104c08c0e618c228224249430840f457009a1121ac228350458492861001f8ae012a087092110a18420800f54c00950448450861001f8ae213210708a10c2003f15d026420e10c2003f14a424430841c218390682b88490820ea1080860d05290921041c4308420218341542948490820ea1080861001f0ae212a19420e10c1e8ae930425432841c248430800fc5710950838490861082003d93042542100f41181f032060507a08c0f818a0a28490780bc16a1ba1141701905101702c43742282d04506403d0780740cd0fa10a0c707a0700c50ea0aa0c605a0740cd0fa0aa0c60580700c81821228342460600a80f21430342460600a80f214342dc134230289112124a3a1181451510230390510570a551d020c3105308394315429547409a1141c728a50c5729c813422838e1082003d93082584307a0a40400760d251c8e610c1e82901005729c21342050921094fd0850ca0c60762a94ad0850c284915ca7204d0814218390680c85749c212420808610052c9c81261882984201a03215c2a852a8ea1141480680c8550a551d02684505202484007c2b94e409a1141480861005749c212a1902a84202183d15c4254320550838430682b852c8e50c815421028c4f89c131027046071c5189c12a23945608c0e38a312a2394520941161070860d0190a591c4254320550848492622b856209210c1f02904c4570aa14a42183e051c200aa14b27084b08c0a384215d27d84486c0b20c70762b852c9561121b028e124570ac938825846051c210ae15882584307c0a38ae1542964730860f814714b2390498620a610615c68d04a0830c414c20e2b8d1a0830c414c20c2964e20930c414c20c27c4e09881342283b051c4e09511d42283b05181c8340642ba4e409c10383e0680c855495c1061870802a051a98213422838e1242184233f822431831c228430802b8ce209c1038400682a051a8ea1141c708a10c200ae339027040e10c1d8aa32b822430d827046050f04605095189f1382614728a012c224192510a18420800fc1e8ae1580268450720a61141a823c1e81f0380640c11741e83905708e0a60f801a0b40f01b03205c84187a0b80f015002c0d81902e43c8690b21041541900280c81282003805c0880b000803204a0800e01702202c00200c81282003805c0880b00084468610880d61882a44485200c8128200340598ac1302303c05280c81282003cc700d01662b04c08c0f014c03204a0800e01702202c00201b03512a24c48a09610c1c43083d04204c07c0e41a0330648c5180ae1542945089c12a24c4708c612c21248827c4e098012c2183c839044aa313e2704c28) else (0x4307202003b0688c852ca311cc2183921082023454726084b0860f21b029490c1da3215525484b0890d81494861081e8ae54a4258388640aa10a54627c4e09851ca2a04e08c0e61982962554888e514825045841d2203415c2a852c8e610c1d82921104f89c13120850800fc1f23215c026410e2544728a412822c35841c2003f15c2b084d08a0ea1942182281e8ae1584268450750ca10c11228c4f89c130a28c10c108570ac412c2243083504404007e2b856209610a0870840f4570ac412c21410e1001f8ae15826904b0860e40420800f4564a31308258430724618420800f61822c230024808830c2104007a0c211a09604484015028c84c84141a03215c29604186308383406429604d0830c61070800f852c09a10618c20e28c4ac9111d22a04c081c2184007c29484c8690838430800fc5710910c21070860f45710910c21060861001fa3215c426420e0d0570aa14b422839841c1a0ae1542960450730838430682a852c0981101c82984241a03315429604d08a0e61080800fc570ac14b02684507202104007a2b051a9881342283921001d83414a28d47508a0e40a313e2704c28a81261071462544728a41282103986308484007e2a852909610a1070844d4570ac61120c60760e89a8ae14ac2043284202003f2642b856209610a1080840f4980ae15882584284201a13015c2a852b0850838430800fd190ae15842584086108504307a8c0570ac212c2043084242184007e29504b0810c21080860d1180ae14ac204308420218420800f61822c83022480580700c60f213814818e9101601d03383d82b04906422e4548958740880a302f45009911e1881b8284438610ae10b0648b91522561d016800e11021a2e83222583105609400908810d1722581ec1882b04a0048228420800f1058078098010510570ac34a68e84105308a0d41140f01001d03205e8788921161d41d002c168ac0400740c817a1f42082d00281782d81242082e03c04383d05a0700c505145602003a0700c818a0a381c03206084903204301c03042642c8420640870840f41702c847060848e1081602804007d08886206401c03206084903204301f0380640c10a81380870380608488510840c810e08c0f81c03206085089c08404007a2a051c9841230400682a051c8e610304815028e040828c4f89c13022a048c28c4e09511c22a840c28c4f89c130228848c28c4e09511c22a840c0e41a0330642b84d1091c1f0340660c85509350c384807e0e819c08c0e30390680c85709a21242083901001f8a58138230398630840340642b852e08c0e618c210110570a581181cc31841c1a03214a4248410790d21080680c8550a51184248410720220340642b8550a551d42282921241a032154296048c50c2003f0642b852c091c221430800ec1a03214aa3a8458))) else (if j<14 then (if j<13 then (0xf41702303e0700c81821521090800b80e81c43406087484201001d0320610b90b80b210803806084c0590840c810e1101181d03305c8310520920890800b812a2303a0720d10e904484005c0740e01a43043a42100b00e01821281542103204403d05a48c0f81c030414c228350451242460800e81920aa0d41100b00e01821281542103204402c0380640c20930880d0110510a182e05885e84105208a0c92860bd1650820aa0d410e910162230400740c91740a810c1940c91722a44a830844051c2222e44b02243b0660839442868b992c1911242103304a00504445c8b044c0890ec198228224188300400760e01983042c44a0850f208c0841001ea2c84606084987201e02f42e024c3d05c0639442860b844d05a08a0d411050c178892114178228350441312600800ea1c03286044908506a08b08810d1722c11242103204202204345c89484206408383445c8a912c0890e01542101082003d06046104c841c220340620c01482484642d0428780b210c0841001ea2c04646204c87201a03205c0a81290c41101642120cc1902f05609a1290d41101642141102183305c09606a0820c414821410c1982f05609a12c0d41041490680ac1340d21241d028e0d01902b04c42483c0590840420800f51842c23002642100f01782d85845c04a0880b210907a0ba0c08920c41482482202204305c0b20b8894104188290490458440861082003d46048c44c82242182f05b0b044a0820b20880842d41702d0584250340320200b205c0b416109182103d1600b816109182104007a0b11191881321c807b0c01702c11321c8310520848330642b8550a511c23182901081f83c4622700c89861120c94881082003d1582704c40960b20ca0840f4570ac13826084a0550860cc11630c1782b04c4360400550840220400790310560820e80102b01102003c01a02c8440740090580881001e10d01501d00206182f05a82604005508c08805c08c8c20910c214420e30c2104007a0b08c2091c2003d05009011909182002e0460740e11a43038440460800e81922e21470800b01181c43421842884604482e04682443085108c08708830c2104007b0c011a096044a250380640c08960820c41100b00e01903022582083104402c0380640c08960820c41100b00e01903022582083104404494627c4e09841230449462704a88e610304914627c4e098412c2071462704a88e610284413825447308144a88e91502604386708383315c2a85288c61030340660c8550a511882470800fc1f03215c269048e0d0570a5a1141d432841c5189c12a23945608184a88e51482504207b0d61080800fc550a5134425840e0ec1d23215c295844861c1a13015c2a85288e61038340660c9180ae15429446308241a0330642a85288c412c2080800fc570a51348258) else (0xc2104007a28d4c40930848442861001d834146a3a8418424220c30520911190b81121c02a8428220380680c4120a321141e02c842a190ae14a421432841a2183415c2a85290890838340642948490820ea19421010c1a0aa14a4248410750840340640ac1340d21241d02a84241c8340642948490820ea10807e0e819c3214a42102a8420a18340662b8550a514742082860d0198aa14b02462861001f8ae14b024c20e110a18400760d052a8ea10618c21430c1a22e454896040051c6182f0560991290d81001542120fc1d03304c29484405908404007e8c85289a21321a42101001f83e4642b85289a21321091648b91280d810c19820e2c81782b04c89406c0820ac109286108208ae34b420c228320a1842a1141c431845063a430760e855109610c1c43284252184207a8c0572a5930425840865085a444861082003d46926084b0860e2194218110570ac81242143284904403f15902484205509208708a50c2103d15c2b284184506a08a2861001f8ae158611410e110a18420800f456298308a0891860bc16a2c22f02002a84604483f0780b45610880b21141101001f8ae134425432841c1e8ae13042543284182003f15c2b084a8430438440841001e8ac54642542182242222e45805c44c0860cc10805e0b5160898104158228220618420800f61191841238c30841001ec3045846070841001ec3045848c448e0f51181f0308390518660a403d25c08c0f81c03206105182241e92d03e0700c20aa0a60880780bc0ba0921141701d00201f83c05a82484505506a0880840fc1e2311380644c109411c1cc198230a222e45806c0cd08608a0d41500281001d0328600b90f21742141d00281001d0328600bd05a0039310400740c90f21622484587506a08b2480800e81942e42c82a83504482f05b0b00d81902ec2082e03600503d03e0700c10aa0a302003a0640c21721741472624c01001d4380650c10ba10a0d41160f49181f0380610b90aa0aa0c924848c1001d21741541a82200e018416427029032043a444460800e81960ac1241c82241e92d03806307305306608807a4b81181f0380640c20a308483f0740cc130a521081542100cc9902f05609806c0840aa10903a05807a0e01a42e02c84a00483d25a08c0f81c03082882984241102003d05c0810620a61101d00281f83c05b02484205509208804888c1001d03305c85805904483c05e0b40b90981081542302241102003c05c8840590880c80400740ca1802e42e02c84201e82d04607c0e01882e42902c82281e82e04607c0e01903042a4112100172250460740e41821d208904808c1001d03242d02c82211622303e0700c81821238420800f61822c03042542100f41401c032060432031c1e82e14a48c0f81c032060807a07c0e01810a283d05a07c0e018215016421)) else (if j<15 then (0x48824484c08144580c2c0a0e05040912080a241a0aa0c2a100d0804000000083ca182833420281f42028710928406042d5061424a101508068402020f058402c20187f0e0287f0e0215c0b4204c0c1d832102d045702d08130a50a07830e9169830f0402a0c144e60c2c120d080704034201a100a3844982034708930406066840403e840540c1c12090f07028381410302834201a0a0d050702830641c0a0800000000000605070283814100000024008000000120c10000008450802841074283b0582244091d040024283214124460c2000008a820503070282480122c0d0504023a082003a0650c10f21742141a82a00502003a0650c10f21741680100800e81942e43c85b0820ac0090840fc1ea311380644c308907208a4881082003d54626204b05907208a14a0740b00f41c03485c05a00482003a06605a0920a61141101102104007a2b051898412414c22822c562230400740cc1721638ac0400740ca1821701470800fc570ac13826904905308a08a0800b85622503a0720c10e202002e15908c0e81c43443880440800f08620a61101d0020168ac0400740cd0820a61280120881001e20ac1041d001c2103d15c2b04c10940aa10c1929102104007a2b15189821281542183304614445c8b00c817a10c1141d00241782d45806684105608a0d4150028560220400788840590880e80120881001e22e21a02a03a00403d05a2b00f81c030414705a2b09182003a0700c81820a610a1462704a88e514c2060881001d83446528c47308b0d414a0662c80e81602803d0700d21702243d00301f8380680cc1889501e23884507295189f1382614728a212c2243120ec1d23215424c84b0860f218914627c4e098514026410e1102104007b28c4c209504402003a0650c10b11302243a82241f83d0700c44e01913102484507904584007e2b84d209504304007e0f9190ae135208728850c1e8ae15802684507a0b61141a82302103f14227c0f40921020c80820d81122104007a0c90830e80f0150031220420800f457498610c1d82c83904594445c06c0c889211c1141d00241781b03222484187a0bc1141d00281001d0360644490830f41541d00281782d24c8650b90830e41701e0260059442860f4570ac34a68c04d08a0e414c228350470420820fc1e0a113e42283883504503f0784c45702d21141e82a83504503c13e2704c68e41181cc198224a213115c82484584506a08807e4c457209211416c2283504484207a2b84e098212c2342183252204207e8c44e098212820c198229220420800f44e098212c2342183295189f13826347608c0ec14c1982281102003c06c0c91011302243d05406a0980d00381d03806c2844f81e81242143083904a04c06c2d41102003c45c0a01281080d81281a0068a313e2704c28a213210708850) else (if j<16 then (0x1101e84000422828442014680cc8406420104841420484142032414201e4142210a10201f0142c0a081421030409e840409d41840d94185414106d4142462820206ca0c2248a25840609e036030e82834141210a1022100a08040f405080cc0508005ac230187038100081ca0820780bc16a17102483c05e0b5410a11e842061062227a101236a0a130890d41601890b682844f30285064125ac14286cc1024334142512c20226c0a86040462820246282020492242011682022640a100020f040a10080605032830a12c23080000a1041541860032041e22e22e183321a103c812103391c10369061031a121033062100880a100880a100003c062424324e09245121124050c8283c184706020107d05080a0a08365061036506150506164180a828205055061010b211848b4145a0a86041a226091202890100047806428888cc0786066844050c07d0880a180065840403d84042ba16848c4078403d420405080507e050a122860a84a050a21224a12181e80a101e90c1231032101e80a1019508101e06840286410834142833814217a08000c5040282092848441541848141a100d08064482000042504000000094726104b07101a4a391cc1c48870c8848710d430510c1a28e0c0211414251c42282864f20c9080c99c0f0819020f81146261450628c4728a0c5188e40f61040900f057205600284806681580081241f04124228420822045072104907c104407aa6030880d14706878844860e222192101c4441e420309142484205101c224a12420409029484205101c133448184960f20c307b26104860d24705065420503d42042b8554860e1e2a38101c3354610494121012610405239040507818320c1e0607c05088f0212204a05508204814a81542082b104840d18405060107ac202846083da101034a10104806609980080b412019600202604803d80084c41a100d080684034141a0a0d05051682a2415060c4447a14444681284068482a101a0a0d05068403420104a0382236082e038438350c084705007d4088c101a10082e038a08350c080a0c1002484407aa1c409261c2a0a0d05060c83014104982420710cc1206020f068403814186341420282a830a1b41ea1120c4c0a0d055061609a10100219418490a1f840da828486418850fe84483128282c2241850e816d0850620042082850381a0a0b0890d414343d4142433414218a88282874201000000210081260191c820294726104860d251c8e0e19209094c408a0a1d05506121e30c114305475050b04c080a19a8e0902832724c2080e47028da0f048c60c848c607a080c020a0800d107d050e82a830a82a83081ea19081e9090918a080a040200486001489041fa314101a19050783224142c83c200041c08083c19060e0504084f41641860283064482115100488910) else (0x7d080a045050807b08080cb08080cb0820a1819060402064107e0f0168aca0aa0862104158006906828407841850f518b050c9e231032c2042780658406a24845050d22019c10181e406101e4061219210123603c101ea10a18303cc2243105806282d032c2082888900cb080c0cb05080cb050944b08a0a1a19a0a160505188302010320819046182600a1d0820a100f04198203c8284c141008282818140c415418621882a830c0f02020620aa0c3a1008c34120143a1041541864141048064203241420244908080c82064115c424c18742082a830c0c90508840230c1e82c212202c10c40c341421081062941181c81c2001101e82403241450000012923038188304418280c16100944a1010c160820c3182c14260a0883050182a608404a3884044f1519080c99aa3085189851418a311ca283432414241e4142032a248286490079050c1e83143242040680c5079081018819a1242042660c407908101a03214a183220ea1032860c822860ca04860cc842050c001e422828642102a840c1920508844840819a08081a0a594623844680cc18908a0a2a31041f03915c2aa430a1128284004528610820a8314a1932812183643c420306c42141860d884505506249881282182883041b1085062036a0aa0c346306484a08100432224228741c431845062c0921061180080d90f10810ca0c509250c56009906283d15802432862b804860f05710840a2010141a0aa0c2032420243c4170186078828442102a840c04a05081e21e210a0c42112102078820215820c215928c4c2091084283091e8312101a36042223141018ae306103e8722b85098315160090818822b00c2090c2202004106c80c360a094411212310424043812420420a120218a521021050860f456109102484315c42440864ca048610c838412057217210204841a4203c06088907018209884040908404090840410c840410c8404820141008ac10d20c315828e4c209101a0a5147238427842142064f0189080c999085081933062420346d20c246242504060d019a3141020ae15421830868b02062083104560234121800d0107a0834a1041430680cc2001a508081b020b1034030c1622383042441120844112100050820aa0c307a08))))))
def genIndex7 (j : Nat) : Nat := if 3 ≤ j then 0 else (if j<1 then (0xe0024eb6017f000230042c7800c2e7e0030257891123fe003c00455733e7e002009780083ffe077c0010a4c2e50693c671cf0f001e003c003180810be00389cf96cf001e000a80f800127705d0ccbf800d3d914e7ccc7800ebb4028047e59f9d38f402f3001949f0e5e00207c284cf000a4c860ff8704400c209cfd79a203dc036646bf800335c6097c4ff800d1aa979585e54f9b9e3e003c0074f493afe0038c67800903de00248ee03de1094137c0059b02314014bc0050e4737be0034c46805b0fde0030dbb5dc01b5e003c0029a7a1de56d5cd00ce46306a6cf82fd50ff0016177c1d78000929e00063b711aa010051fc007d2c4bcd2103ca0f80021b9e002f014c0ef001026dcd6690d587a03cf8538554f001e002e1a9c1d327bc1bc0b3e9bff00022ceef2506ef001879546f88ad7382c1c601cf19a1807e002c2cf9fcf000349284b7d7299a7e000609c9751259858fc0001f191e3209f857443328cfe003c007800496b87930123800f0008785c0cc95a631fb066e07f80038e8c4f944540d45946361fc005906d1d1e003c0038c8f000404dab5780023ebe0008337800f001e003c00595de90727368a6f8003a17e0026117800403e97b78270140f001546bc0030a2f00123b30c2f8009005e003e52e09008c5c2bfc007800f001e0030aa7800b884e2d149011c3f001e000edfe1cae17de001c194128f0fa7047c007800f0014331c687800d3cd200783ff800f001e3580a47800f001e00108a7d22ba05e65249899de01d70479502f800dad3e001846792df000c50e4dd09ebf001e002e05b195510386a889fdc8b6362e517c007156f001e6d2c74a586f001653d847f800140e416bc0034b161ffe001cd5f800fb26a449c5d2c1af001e003c005047f001e003c007800f001f55bc00780010d9e0024087800f001e003c007155f0002727c007800ea543013c000845f001e003c0049e8007f6774041d146e0f1b01fc0058cac05dd1e9ae2cccc4397c0d7c007800730fe003c0011d80323e003c007800f001e003c007800f001e003c0078004994e607c003468724be00042b5cad4bb2441daaac8f701f2a363c002844f001e0004d4f800040626e4c49f800f001e002cdc49adc061e003c0010dbf001e000c32e9eaf001a6262b81c72c129e00043578005043e00208b70e071d5819fc0008dd43fc04a90fdf800126ce438c9d11261040e7136567800fa32421eed9e90852fd0124600200230008016900228d4480020531c848a34a3840c1444fc21550c204601804208d0854890401411054c058014410510c14d14c24100cd840c10ca08000f4022d73804441810160010002031811450020021021857831010ca04508008f08608410018428414909f2032001c204b2802c000014108028300334614d10020601800c183001200107) else (if j<2 then (0x7800dbc5e003c00708df001e00104af8003ba2631448830cf32ed0104021198b6248c1a00e118d3f12ec413ebcdc969ba922dbc77295fdbcf37a8ad7f800f2e1601fc0030b8d097e001e23f14a12660123c0071d0801da1cfc00780020b7a54b08bbcdcf2efb192cc10961f001e003c007800d2cbe001ae7f800f0011701c63208bf001c3fbc003deff001e003c16549358ee527f07af800f00161a48cef80069aad5afc00781bf00017a6463a134f001e003681a5bc022be003c000023708de0038049169f00092abc00101cf001443feedf800c2a7e00123e14b722469507c007800440347b6e0b25b47143e002ed5780083258567c00780061356530c864598f001e003c0040bff000f49fc0041c0f001e0010c37800f001e003c00780032c0217bc007800e069e0038807800725e4309c134919c1dbe0012097800d97790438e9c4ebf000b0c46857800f2c4228fc00610af0000673c007c20b1e1b003c007417632de67d01dec7d6063e69685ef800095604264ecf800026aa054f01f8e10050668cc36e86479d9e003a9c600441108635c9bf16a410d000ec7b780011ca40b5408ad15199b76af6c2ad53c86182c8d037800bbc1e003c007800f000e325414f8007029e00160f7800b05e259acedf800f001e003c007800f000230fc00246a49f5e0020281903f1e8a38fc007800f000e768866a833e227760fc0078002c0f25e7c0030e69270f1cd081499ef001e0020ccb0a5f001e003c007800f001e00084f25def00104c3c0078007351e003c007800f000d541cf7d92ef00083ca415f80020f7e001cc8215cf000a15fc007800f31ca1dc26c74e548c6d08c684f968c2f5915fc001a04f00165c42407800f001e0016747800e087e001069780051bdf69bacb7800a29c66842cbf434f1739785c7391f2b06de001eea8c55c24f005bc00509d4965e003c5869d2f001e001c3070794913e002415312bd0d6a1470c22c7f837cc5af8fb79e27a2de57bc007055c3c7e00022b091bca36a7150f3a09222170273c007800d00c07500d9780080c524878557800f001e003c007800f000160560c4540e9c1f66d0ac594bf000f007ad1f8007bd9e003ad77800f045c5ece32900df071a5f0ccdcdbe9391e003e4cf800f0018263c00416db17740f3c0001bcf001e0030b27800f0000783c007818f36bc2b0880f800b376e4168e615bbf001e003c007800239de003c00648cf00036a3c000111f001e000868f80099a4330d83d7800b2dde0000ab8ca831c5826703af800f000e0314e7e144f0011451027f8001a00269bc006178e279a71bc007800f00177c36d1657ba015e0020adf80038ebe003c00485391fb81d3c007800f001e0032fd4918f000d4a3c1f7129f000c7c16be61f8a2fb62a7c006d92cb05e003c0075bdf00132ebc0018a6f001) else (0x61e91163e7f52a1f8006157d02ac2e187688c3954bc003df19804218c22db8c4b16fe80bc004c667aa2c7d187da5ee828540df47d19d560c3a0690a8e5ebc2a1c5fe42a51df1327e2d620d91f742385106a7ef800f150a6bfc0078009ad0c773c0078804183e000844f800380a126fc0005c240f9448bc000c06811d85bfa53f43c9197e000c07d1d1f001e0008db)))
def genData8 (j : Nat) : Nat := if 31 ≤ j then 0 else (if j<15 then (if j<7 then (if j<3 then (if j<1 then (0xe839d1109de839d0219de839d0209de839d0109de839cb109de839ca619de839ca519de839ca419de839c9109de831da519de831da219de831d9519de831d6619de831d6419de831d6219de831d5619de831d5419de831d3209de831d3109de831d2519de831d2219de831d1519de831d1219de831d1209de831d1109de831d0219de831c9549de831c9409de831c5549de831c0219dd8790c209dd8750c509dd8750c209dd849cc519dd849cc509dd849cc209dd839d3519dd839d3509dd839d3209dd839d3109dd839d2519dd839d2509dd839d2219dd839d2209dd839d2109dd839d1519dd839d1509dd839d1219dd839d1209dd839d1109dd839d0519dd839d0509dd839d0219dd839d0209dd839d0109dd839cb109dd839ca619dd839ca519dd839ca419dd839c9109dd831da519dd831da219dd831d9519dd831d6619dd831d6419dd831d6219dd831d5619dd831d5419dd831d3209dd831d3109dd831d2519dd831d2219dd831d1519dd831d1219dd831d1209dd831d1109dd831d0219dd831c9549dd831c9409dd831c5549dd831c0219bf87504419be849cf209be849cd209be841da519be841da219be841d9519be841d6619be841d6219be841d5619be841d5219be841d4219be841cf109be841ce619be841ce219be841cd619be841cd109be841c0219bd849cf209bd849cd209bd841da519bd841da219bd841d9519bd841d6619bd841d6219bd841d5619bd841d5219bd841d4219bd841cf109bd841ce619bd841ce219bd841cd619bd841cd109bd841c0219bc87515419bc875094097f875445197e851da2197e851d32097e851d31097e851d22197e851d12197e851d12097e851d11097e851d02197e851cf1097e851ce6197e851ce2197e851cd6197e851cd1097e851c94097e851c02197d851da2197d851d32097d851d31097d851d22197d851d12197d851d12097d851d11097d851d02197d851cf1097d851ce6197d851ce2197d851cd6197d851cd1097d851c94097d851c02197c875595197c87551518ff87584618fe869c2418fe869c2218fe869c1418fe869c1218fe861d6418fe861d6218fe861d5418fe861d3208fe861d3108fe861d2518fe861d2218fe861d1518fe861d1218fe861d1208fe861d1108fe861d0218fe861cf108fe861ce218fe861cd108fe861c9548fe861c9408fe861c5548fe861c0218fd869c2418fd869c2218fd869c1418fd869c1218fd861d6418fd861d6218fd861d5418fd861d3208fd861d3108fd861d2518fd861d2218fd861d1518fd861d1218fd861d1208fd861d1108fd861d0218fd861cf108fd861ce218fd861cd108fd861c9548fd861c9408fd861c5548fd861c0218fc87595611fd8788421e994650d60af281dd960ae98218560ad98318560ab98418560a7985185608f9869c221) else (if j<2 then (0x6d4960af986d4560af986c8560af9869c221af98699560af98698960af98694960af98690d60af98690960af98655160af98654960af98650960af98614960af98614560af98608560af98600910af985d9160af985d8960af98598560af98518560af984dd960af98498560af983dd960af983d9560af983d9160af983d8960af98398560af98318560af982dd960af982d9560af982d9160af98298560af98218560af980d8661af88694560af88688560af88654560af88648560af88159560af88158960af587d86619fb87480209fb87440109fb865c2219fa87886609fa87885609fa87809109fa87149609fa87145609fa80dda219fa80dd6219fa80dd2219fa80dc9619fa809da519fa809da219fa809d9519fa809c4219fa801da519fa801da219fa801d9519fa801d6619fa801d6419fa801d6219fa801d5619fa801d5419fa801d5219fa801d4219fa801d2519fa801d2219fa801d1519fa801d1219fa801d0219fa801ce619fa801ce219fa801cd619fa801c9549fa801c5549f987886609f987885609f987149609f987145609f9869c2219f9869c0519f980dda219f980dd6219f980dd2219f980dc9619f9809db519f9809da519f9809da219f9809d9519f9809d8519f9801da519f9801da219f9801d9519f9801d6619f9801d6419f9801d6219f9801d5619f9801d5419f9801d5219f9801d4219f9801d2519f9801d2219f9801d1519f9801d1219f9801d0219f9801ce619f9801ce219f9801cd619f9801c9549f9801c5549f887411209f887411109f88740d109f6811d4219f6811d3209f6811d1209f6811d0219f6811c9549f6811c9409f587c5a519f587c56419f587c53109f587c4f109f587c4b109f5811d3209f5811d1209f5811c9549f5811c9409f487459519f487455419f487455219f487451219f487451109f48744d109f487449109ef87484219ee82ddb109ee82dd7109ee82dd3109ee82dcf109ee829c6609ee829c6509ee829c6409ee829c6309ee829c4109ee821da519ee821d9519ee821d6619ee821d6419ee821d5619ee821d5419ee821d3109ee821d2519ee821d1519ee821d1109ee821d0219ee821cf109ee821ce619ee821cd619ee821cd109ee821c5549ed87c93209ed82ddb109ed82dd7109ed82dd3109ed82dcf109ed829c6609ed829c6509ed829c6409ed829c6309ed829c4109ed821da519ed821d9519ed821d6619ed821d6419ed821d5619ed821d5419ed821d3109ed821d2519ed821d1519ed821d1109ed821cf109ed821ce619ed821cd619ed821cd109ed821c5549ec87491219ec87491209df8790c209df8750c509df8750c209df845cc209de839d3209de839d3109de839d2519de839d2509de839d2219de839d2209de839d2109de839d1519de839d1509de839d1219de839d1209d) else (0xc660de6819cb10de5829c660de5155cb10de5145cb10dd737c4f10dd6439c420dd6435c420dd5439c450dd5439c420dd5435c450dd5435c420dce839cb10dce439cb10dce435cb10dcd839cb10dcd73c8420dcd7348420dcd439cb10dcd439c850dcd435cb10dcd435c850db9205d020db747c5310db747c5221daf47c9320dad74c8420dad7448420dac4749121d9f7650d40d9f7550d40d9f4790c20d9f4750f50d9f4750f10d9f4750e50d9f4750e20d9f4750e10d9f4750d50d9f4750d10d9f4750c50d9f4750c20d9f4750c10d9e839d020d9e835d020d9e4750f20d9e4750d20d9e474d130d9d839d051d9d839d050d9d839d020d9d835d051d9d835d050d9d835d020d9d7650d40d9d7550f40d9d7550d40d9d4790c20d9d4750f50d9d4750f10d9d4750e50d9d4750e20d9d4750e10d9d4750d10d9d4750c50d9d4750c20d9d4750c10d9d474d230d9d455cf41d9d455cf40d9d43dc540d9d439cb40d9d435c740d9d431c940d9d415cc41d9c4750f20d9c4750d20d79205d420d7757c5641d7757c5621d6d75c8420d6d7548420d5e7590c20d5e7550c20d5d7590c20d5d7550c20d5d515cc51d3d515d051d3d415d441cfb105da10cfa869c221cfa6741940cfa6741920cfa6741910cf9869c221cf9809d851cf9805d851cf97680a10cf97641210cf97640e10cf96741b50cf96741b20cf96741b10cf9655c361cf9205d820cf767c5a51cf767c5a21ced76c8420ced7648420cde7690e10cde7690c20cde7650e10cde7650c50cde7650c20cdd7690e10cdd7690c20cdd7650e10cdd7650c50cdd7650c20cdd615cc61cbd615d061cbd415d841c7d615d461c7d515d851bf281c1910bf28114960bf28100910bf280c5310bf280c4f10bf280c4b10bf280c4910bf181c1b20bf181c1b10bf181c1940bf18114960beb8048620bea82c4210bea82c4110bea829c660bea829c560bea8290e60bea8290d60bea8214560bea80c9320bea8088521be9829c660be9829c560be98290e60be98290d60be98214560be682c5a21be682c5621be682c5221be587c8621bda83c8660bda83c8560bda8314960bda8314560bd983c8660bd983c8560bd98314960bd98314560bd98300910bcd82cd130bba8414960bba8414560bb98414960bb98414560bb98400910bb684c5641bb587d0641b9d8490d40b9d83d1954b9d83d1941b9d83d1541b9d83d1540b9d83d0940b798500910b7685c5a51b7587d4651afb8694560afb8690560afb8688560afb8654560afb8650560afb8648560afb8558960afb8459560afb8458960afb8359560afb8358960afb8259560afa86d4960afa86d4560afa86c8560afa8694960afa8654960afa8614960afa8614560afa8608560afa81dd960afa81d9560afa81d9160afa81d8960afa8118560af986d5160af98))) else (if j<5 then (if j<4 then (0x51b7d8595151b7d8559351b7d8559151b7d8550d50b7d8510951b7d84d5951b7d81d5954aff8459560aff8359560aff8259560afe8610951afd8655161afd8655160afd8654b60afd8654960afd86109519ff87597209ff87595409ff87595209ff87552619ff87551619ff865d5419ff845d9509ff845d5219ff835d9509ff835d5419ff825d9509ff825d5419ff815d9549ff815d9509ff805d9549ff805d5419ff805d5219fe87d09519fe87909519fe87509519fe87109519fd87d51219fd87d49419fd87d09519fd87995419fd87991519fd87909519fd87597209fd87595419fd87595409fd87595209fd87595109fd87593519fd87593509fd87591309fd87591109fd8758b509fd87589109fd87553109fd87552619fd87552219fd87551309fd87551219fd87551109fd8754b609fd8754b109fd8754a419fd87549109fd87547409fd87547209fd87507509fd87487509fd87455419fd87455219fd87109519fd86dcd549fd86dc9549fd86dc5549fd86dc1549fd85dd9419fd85dd1219fd85dcd419fd85dc9419fd85dc1419fd85dc1219fd859cb619fd859ca619fd859c8619fd84dd9519fd84dcd519fd84dc9519fd84dc1519fd849d6619fd849d5619fd83dd9549fd83dc9549fd83dc5549fd83dc1549fd82dd9519fd82dd1519fd82dcd519fd82dc1519fd829d7619fd829d6619fd829d5619fd829d4619fd81dd9549fd81dcd549fd81dc9549fd81dc154fe3219c221fe32188660fe32188560fe3215c221fe282c4210fe2829c660fe182c4210fe1829c660fe12100910fd31090e10fd31050e10fd2439c660fd2435c660fcb2090e20fcb2050e20fca8290d60fc98290d60fa94241120f9b0650d40f9b0550d40f994350560f994050e20f994050e10f994050d20f994050d10f990650d40f990550d40f954150f10f954150d10f8e4250f20f8e4250d20f735194560f6b5294960f695241520f5b5050e50f595341530f395441540f355445541f1d4550f50f1d4550d50ef31694560ef31690560ef31688560ef31654560ef31650560ef31648560ee926c8560ee92694960ee92690960ee92654960ee92650960ee92648560edb7690d60edb7650d60eda4398560eda4358960ed98690d60ed98650d60ed96590d60ed96550d60ed94398560eb94655160eb94650d60eb94650960eb94650560eb56445941e7956d5160e7956d4960e7956d4560e795655160e795654960e795654560e756545951e3d6551954df3875c660df3155c221df3145c221df2819c221df2725c660df187c4210df1745c660df1735c660df1155c221df1145c221deb219c221deb069cb10deb065cb10dea2780910de987c8220de9069cb10de9065cb10de727c4b10de72788421de72744b10de717c8420de71748420de7155cb10de7145cb10de6829) else (0xddd8750d50ddd7690d50ddd7650f50ddd7650d50ddd7650d10ddd764d130ddd7550f10ddd7550d10ddd754d130ddd7354740ddd435c750ddd355d130ddd155cf41dbf7651541dbf465d541dbd7651541dbd7651540dbd7650d40dbd7550d40dbd4759351dbd4759350dbd4755310dbd4755261dbd4755251dbd4755221dbd4755130dbd4755121dbd4755110dbd4750750dbd46dcd54dbd46dc954dbd46dc554dbd465d541dbd45dcd41dbd45dc941dbd45dc141dbd455c740d7f7655151d7f5755261d7f5755161d7d829d461d7d825d461d7d7655351d7d7655350d7d7655151d7d7655150d7d7654b50d7d7654950d7d57d5121d7d5799541d7d5759720d7d5759541d7d5755310d7d5755261d7d5755221d7d5755121d7d5755110d7d5754b60d7d5754740d7d5751641d7d5749621d7d5745741d7d56dcd54d7d56dc954d7d56dc554d7d565d351d7d565cb51d7d54dc951d7d54dc151d7d545c750cfd7558b60cfd6759720cfd6759541cfd6759540cfd6759520cfd6759510cfd6759351cfd6759350cfd6759151cfd6759150cfd6759110cfd6758b50cfd6758950cfd655cb61cfd655cb60bfb8755160bfb8754960bfb8654960bfb845d560bfb8454960bfb835d560bfb8355160bfb8354960bfb825d560bfb8255160bfb815d560bfb8155160bfb8154960bfb8055160bfb8054960bfb8054910bfa859c960bfa8590960bfa855d160bfa855c960bfa8550960bfa8010951bf987d5160bf987d4960bf987d4560bf98755160bf98754960bf98754560bf98750d60bf98750560bf98748560bf98654a60bf98654960bf985c8560bf9859c960bf98598960bf98594960bf98590960bf98580910bf98550960bf98550660bf98550560bf98548660bf98548560bf984d4960bf984d4560bf9849d560bf982d5160bf982d4560bf9829d560bf98299560bf98059540bf98059520bf98059510bf98059110bf98055110bf98010951bf78645541bf78645521bf78445521bf78245541bf78159510bf78045541bf78045521bf681d0951bf68190951bf68150951bf68110951bf585c5941bf585c5121bf584c5951bf582c5951bf581d5121bf581d4941bf581d0951bf58199541bf58199151bf58195151bf58194951bf58191541bf58190951bf58185541bf58185521bf58159541bf58155310bf58155221bf58155121bf58155110bf58154b10bf58154910bf58110951bed85c9121bed82d5121bed8285521bed8255121bde83d0951bde8310951bdd83d0951bdd839d151bdd839c951bdd8399151bdd8395151bdd8355130bdd8310951bbf8651541bbf8351541bbd85d1941bbd84d4941bbd8499541bbd8491541bbd8485541bbd8459541bbd8454d40bbd81d1954b7f8655151b7f8355151b7e85d0951b7e8510951b7d85d0951b7d85991)) else (if j<6 then (0x90655350f790655150f790654b50f790654950f775445541f771655151f755445641f755445541f7551d5121f755199541f755159541f755159510f755155310f755155221f755155121f755155110f751655151f6d52d5121f6d5259720f6d5259520f6d5255121f6d2558b50f6d2558950f6d2548750f6d2548550f5d8550f50f5d8550d50f5d3550d50f3d54d4941f3d5499541f3d5485541f3d5459541f3d5459540f3d5454941f3d5454740f3d5454540f3d5445741f3d5445541f3d45d0951f3d4599151f3d4559351f3d4559350f3d4559151f3d4559150f3d4550d50f3d4550951f3d4550750f3d4550550efb6454960efb5458960efa8654960efa8558960efa8259560efa7559160efa7558960efa6558960efa5654960efa2654960ef98655160ef98654960ef98558960ef98459560ef98259560ef97598560ef97559160ef97558960ef97498560ef97298560ef965c8560ef9659c960ef96598960ef96590960ef9655d160ef9655cd60ef9655c960ef9655c560ef96558a60ef96558960ef96550d60ef96550960ef96550560ef96548560ef964d4960ef964d4560ef9645cd60ef9645c560ef96454960ef96454560ef962d4560ef9625c560ef96254560ef96059720ef96059540ef96059520ef96059510ef96059350ef96059150ef96059130ef96059110ef96058d40ef96058b50ef96058950ef96058910ef95759560ef95694960ef95655160ef95654960ef95498560ef95458960ef95298560ef95218560ef94358960ef926d4960ef92654960ef56159541ef56159151eed2654b60eed2654960eed2648560edd6590d60ebd6551954ebd6459541ebd4655161ebd4655160ebd4650d60ebd4650560e7d6559351e7d6559151e7d5655161e7d5655160e7d5654b60e7d5654960e7d5654560df97641540df97641520df97641510df97641110df9755d160df9755cd60df9755c960df9755c560df97541110df9745c560df9545c221df9255c221df9065d720df9065d540df9065d520df9065d510df9065d350df9065d110df9065cb50df9065c910df9055d130df9055d110df9055c910df77645541df7165d541df57645541df57645510df57645110df57644910df575c5121df57545310df57545221df57545121df57545110df57544b10df57544910df51754740df51754720df51750750df51748750df5165d541df515dd121df515dcd41df515dc941df515dc141df515dc121df5155d310df5155d221df5155d121df5155d110df5155cb10df5155ca41df5155c910ded859c861ded855cb10ded855c861ded7649720ded7649520ded75c9121ded7549121ded545cb10ded2758b50ded2754b60ded2754b10ded2754a41ded2754910ded2748750ded25dd121ded25dc121ded255d121ded255c720ddd8750f50) else (0x454d50f7d565cd54f7d565c554f7d5655130f7d5655110f7d5654d40f7d5654910f7d5654540f7d5654520f7d545c951f7d5458550f7d5454560f7d5258550efd8655161efd8459560efd8259560efd6559110efd6558910efd6558540efd6558520efd6550d60efd6550560efd6548560efd6458550efd6454560efd6254560dff865d541dff845d521dff835d541dff825d541dff805d541dff805d521dff7350951dfd8759720dfd8759540dfd8759520dfd8755261dfd8755161dfd865d541dfd845d950dfd845d521dfd835d950dfd835d541dfd825d950dfd825d541dfd815d954dfd815d950dfd805d954dfd805d541dfd805d521dfd765cd54dfd765c554dfd7655130dfd7655110dfd7654d40dfd7654910dfd7654540dfd7654520dfd7650d50dfd7650550dfd7648550dfd7559130dfd7559110dfd7558910dfd7558540dfd7558520dfd745c951dfd735c554dfd655d110dfd655c910bff865c554bff845c951bff835c554bff8359540bff825d151bff8159540bff8159520bff8055161bfd87d0951bfd8790951bfd8750951bfd8710951bfd8655130bfd8655110bfd8654d40bfd8654910bfd8654540bfd8654520bfd8650550bfd8648550bfd8550560bfd8548560ff11754560ff11750560ff11748560ff11580910ff11550660ff11550560ff11548660ff11548560ff11541110ff10645510ff10645110ff10644910ff10545110ff10544910feb2754960feb2654960feb2054910fe92754960fe92654a60fe92654960fe925c8560fe92590960fe92550960fe92548660fe92548560fe90649720fe90649520fe65245521fe55245521fe525c5121fe52545121fe52158910fe52154b10fe52154910fe515c9121fe51549121fda7550d60fda4354960fd98750d60fd98050d50fd97590d60fd97550d60fd943d4560fd9435c560fd94354560fd93750d60fd90690d50fd90650f50fd90650d50fd90650d10fd9064d130fd90550d10fd9054d130fd51550f10fd51550d10fb94755160fb94750d60fb94550d60fb94550960fb94550660fb94550560fb94055110fb90651540fb90650d40fb90550d40fb74645541fb71651541fb65445541fb554c5541fb55445541fb54645541fb54159110fb54155310fb54155221fb54155121fb54155110fb51651541faf4290951fad4255121f9d8650d40f9d8550d40f9d6550d40f9d4650f50f9d4650d50f9d4650d10f9d4550f10f9d4550d10f9d4358540f9d4355130f9d4354740f9d4354540f9d4350750f9d4350550f9d3454d40f7b5755160f7b5754960f7b5654960f7b5454960f7957d5160f7957d4960f795755160f795754960f795654a60f795654960f7954d4960f7954d4560f795454960f795454660f795454560f795055130f795055110f795054d40f795054910f7)))) else (if j<11 then (if j<9 then (if j<8 then (0xbab86e1c1b6a06d3e1b3506c6a1b0506bbe1ad786afe1aa506a341a72869601a42868b41a150681219e78673e19b28666019670655019398647c18fd0636c18b906270187f06188184c860dc18218602617ef05f5217bc85e92178f05dd2175f05d12172c85c4816fa05b2416b605a8c168b059cc165b058ee1619857de15da8570015a08562215708554e15368547a15018539214c2852aa1492851ae14420508013fe04f6613c184eb0139184dd2135c84d12132284c1612eb04b4212b884a8c1286049cc125b0490c122d8481a11e70470011a804622116904526112c8444810f78439c10cf042aa10860419a104e840c6101c040100fec03f500fbc03e7c0f8203db20f5483cd40f1d03c1e0ee083af00e95039b80e4c038d00e23838380df60376e0dc8836b80d96035f80d66035420d40034960d17834080cec833700cab032100c53030f60c28030040bdf02f120baf02e340b7782d740b4502cb40b1282bd60add82b160aad82a4c0a7b0295a0a37028860a11027ee09e38274209b38268c0990025d6095d8252a09300246009028239608c8822cc089d82220087282174084c820dc08218203007f401f5c07bf01e7e078781d8c074b01cea072281c2a06fa01bb006d681b0406b081a58067e019ac0650818e20611817f005df016fe05ac8163e057281560053d814a00510013ea04e50133e04b50127e0482811be045a01112042f01066040180fb003c000e82037480d68033a80c76030300bb602d300b0002a800a4002780098a0252008de02298085001fe807b801d38070201a8805de015300488010c803b400c10029a0084801bc005980110002e80000ff98755160ff98754960ff98654960ff9845d560ff9835d560ff98355160ff9825d560ff9815d560ff98155160ff98154960ff98059540ff98059520ff97550d60ff97550560ff97548560ff974d4560ff97454560ff972d4560ff97254560ff96541110ff95755160ff95754960ff9545cd60ff9545c560ff9525c560ff94354960ff90655130ff90655110ff90654d40ff90654910ff90654540ff90654520ff90650d50ff90650550ff90648550ff90559130ff90559110ff90558910ff90558540ff90558520ff58445541ff58445521ff58245541ff58245521ff58155261ff58155161ff56545110ff56544910ff51654540ff51654520ff51650550ff51648550ff51559110ff51558910ff51550560ff51548560fed2790951fed2750951fed2654910fed2648550fed2558520fed2548560fdd8650f50fdd8650d50fdd6550d10fdd4358550fdd3654d40fbd8651541fbd8351541fbd8151541fbd6550d40fbd465cd54fbd465c554fbd4655130fbd4655110fbd4650d50fbd4650550fbd4558d40fbd4558540fbd4550560f7d8655151f7d8355151f7d8155151f7d6) else (0x49be5252948e0521b1482051ed9474c51c0146825181145905147144a851059433450b7942885085141b4504b140d6501393fd04fd213eb64f8b93db04f4513c824ef493b544eb813a3a4e74139664e35138604dec1371e4da31360e4d66935264d251340c4cd9932e84c8e131924c2e930284be592f224bb092e6c4b7692d5c4b4192c424adf92aec4a8a1296e4a321283649e912726499b125e4495e924c04909123a648c29226e48749212c481791fd647ce91ea8478091d48472391bc046c691a9c468c919c8465a118ea4620117e445d71168e457c9157e45429148c450b113c244b81121c446a1115c443511074440290fa043c610ea4439110dbc434590c6642ff10b7442bb10a6e427c10972423d1085841e5106d0418d105de415f904c441119039640c6102ae40939020c406b10156403d900aa400d8ffc23fd88fef83f998fdfc3f670fd3c3f348fc543efd0fb943ecd0fad43e958f9ec3e608f90e3e2e0f8583dfe0f7983dcb8f6c43d8a0f5aa3d460f49a3d020f3763cbe0f2843c840f19c3c478f0a03c0b0efc23bcc0eeb23b8a8edb63b508ecc43b1b8ec043ae90eb3a3ab40ea843a8b8e9ce3a4f0e8b43a0b0e7ae39d60e70239ab0e64c39760e55a393c0e48639048e3b238cf8e2d438930e1ce38590e0a037f70df4a37b80de8a37920ddf237648dd1437258dc0e36e18dafe369b0d9e436548d8d436158d80a35ef8d76835c70d6c635920d5ac35508d4d8351b8d41834ee0d33a34af0d22034660d142343b0d07834010cf5433b08ce2633650cd2a332d8cc2e32df8caf632990c9d232578c8ea321d8c82031de8c68e317c8c54c312e8c3e230d68c2c8309a0c1e030588c0da30148bfc02fd80bf0a2fad0be222f618bd262f318bc522ef50bb742ec50babe2e950b9fe2e6c8b9482e3a0b89c2e028b76e2db98b65e2d730b51c2d2f0b4522cf28b3382cae8b25a2c7e8b1682c3a8b0622bf68af842bce0aeb02b850ad8c2b320ac682afd0ab762aaa0aa202a610a8de2a0b8a79229c28a67829680a54029290a41c28e00a30c289c0a1e828580a0ce281189fbe27d289ecc279609dda275709cfc272989c5a26fe89bae26d609b162699899f226698993c26348984a25f58972625a78962025688953825310943224ed0934a24b58926c247e091a22450890d8241b88ff023e188f0823a008e0c236b08d56233b08c8c230b08bcc22dd88b0222a8889fc2258088d822050878c21be8861821668853021318845c20f50836a20b60825a20770817c2049880e420238802e1ff107f781fc387eae1f9b07e201f7287d881f4507cdc1f2687c3a1efb87b7a1ead879f21e620791e1e2a8785e1dff8779e1dd7076841d7c875b01d5b8752c1d3a8748a1d0a873d41cc40727e1c8f071fa1c69071581c45870d41c1d0701e1bed06f401)) else (if j<10 then (0x83fa20f8883c2a0e8c8383a0d868344a0cb2831220bca82d320ac4828ca09b48250208cc8211207c681d7206b6818ba05b0814a204aa81062039a80c22029e80882017a803a2004c7fee9ff287faa9fe227f691fd267f251fc207ee89fb1a7ea21f9ec7e569f8d27e129f7d67dce9f6bc7d881f58e7d3f1f4747d001f3787cb71f25e7c759f1447c341f0707bf01ef387ba99ee3c7b771ed7c7b3a9ec447aea1eb2a7ab29ea6a7a7b1e9507a321e8687a021e7a879c81e6c079909e5ba79569e4f0791f1e3fe78e79e32a78b29e256787b1e17878399e04a77f09df4477b19de5277729dd4277361dc5a76fe9db9a76ce9dae476a39da3876711d94676321d87276049d7bc75d71d70675a71d63275771d56875421d49e750f9d3e874e21d32874b71d286748c1d1da74611d12e742c1d05073fc1cf8673c71cebc73971cdf273699cd46732f9cc5472fd1cb6c72c09ca98728b9c9d872609c92c72309c84e71f91c76671b51c656716c1c53271281c42270e91c33070aa1c23470701c16070401c096700b1bf906fbd1be946f8a9bdca6f5a9bd0a6f281bc366ef59bb766ec59bab66e9a9ba146e6a9b9546e3d1b8a86e149b8066dec1b75a6dc39b6b86d939b5da6d5c1b5066d299b43c6cf99b3866cc99b2c66c971b1fc6c649b1326c349b0726c049afa86bcf9aed46b9d1ae1e6b6f9ad546b3d1ac946b0d1abca6add1ab146aad1aa546a781a9586a3e1a8986a0b9a7ce69d41a6e6699c9a612696c9a552693c9a48869051a38c68c39a286687f9a18a68431a08e680199f9267c519ea0679299dcc674e99cd0671999bf266e219b1466ad19a5466781996c663e1988e6606997b065cc996b46588995a4654c194a86508193ac64cb992b0648a191aa644b190a4640718f9463c598eac639098de2635e18d0e632698c1c62ea18b5262bf18aa66291989f062669893a62341887a6204187ba61d4186fa61a698644617918584614b984ce61209842c60f59838060ca982ca609a98214606d18154603d1808a600817fc05fd817f0a5faa97e4a5f7d17d8a5f4817cb65f1317bec5ed917ae65ea417a1c5e71979705e44178c45e1b9780e5dee177585dbb9767a5d89175c45d591750e5d30974625d03173ac5cd3172ec5ca31722c5c75971805c39170525bed96f565bb896e465b7716d405b3a96c6c5afb96b705aba16a745a7b169785a43968865a071679e59ca966ac598e165c45956964fa59241641258ea1635258ba1627e5887961b45852960d658189600257e395f2457ae95e50577215d54573815c6c56fe15b8e56c915ab0568f159f056641591c562a1583455f51576a55c0156825583955a4554e954da5517153de54d8152e2549e1520e54669511c542c9505253fc94f6053bd94e78538394d90534714cb2530f94bb652ce14ab0528c9) else (0xf02c894230520c82c0080300b0288920c8218300380b0290821b0520c81c00a0c00e02c0a2188320470c40f02d0821b0520c81c0090f8250841c06c1a2549424c8f2388d23109c1b05c1303c0930cc2605c1403c8e0348c42508c1703c0b00383d08c1f07019060952489123c8e22c8a42706c1704c0f024c18044900300a2208520080f43008d1c4610e42a0981c8621484303008c180440c02c0a6258861d866158460d826058044421003f0f83d0250841c83208a0781b064140481003c0d02e0902207014d2a0a3254912388a0240820a828c952448e2280902082a0a3254912388a0240820a828c952448e2280902080fc380cc310be2809a2387c1b860148460e0360a220854a74c69d23a74609d02a73c89ce4273589cc5a72e89caea72789c90272129c79271ac9c5aa71329c3ea70c29c27a70529c06a6fec9bed26f7c9bd126f169bb7a6eb09ba326e689b9126e169b7ca6dce9b6d26d869b58a6d489b4ba6d009b34a6ca49b1da6c489b06a6be29aed26b9a9ae026b669ad0a6b149ab726aa49a98a6a349a81a69e29a6fa69a49a5b269349a3f268c49a28268869a13a681699fa267ba99e0a675499cea671699ba266ce99ad2669a999b26634997f265ce996d2657c9953a65349944264f69934a64b89927a64709915a641498fea63c298e2a635c98ce2631498bea62e098aa2627a9893262329879a61ae985da613e9846a60f69834a60ae98202605c980ba600a97f9a5fc297e2a5f3e97c6a5ed897a825e729793a5e209777a5d929756a5d22973825ca8972125c429707a5be696ee25b9496d9a5b4c96cca5b1896baa5ad096ab25a92969ba5a369682259da966b2597e96542592c963fa58da962da58889619258409607257ee95f7a57ba95e82578695d8a574895cba571495b9a56b89591255c69554a54de951d2540a94e0a531894aba52449474251669441a50a69411a4fdc93da24f0893a7a4e2a936b24d42933624c5092f9a4b7c92c4a4abc9299a49f29264a491492282482c91f0a476291b92465c917f245a6914ca44be910b2439a90bd24276907ba41669037a404c8fe9a3f3c8fb223e4a8f6e23d628f36a3c3e8ef2a3b608ebda3a828e862397c8e3fa38a88e12237f28de4a37148dafa36548d7aa35808d48234b68d15a34008ce82330e8c9f231f48c5da31028c1c22fd48bce22eb08b82a2d8c8b4122c7c8affa2b768ac322ab68a95a29ec8a60a29228a33228768a032279889c9226c48994225e6895ca25088927a243e88f2a235688bb2228c8888a21cc885b221028828a204c880021fa087cb21ec2879621dee875ea1d1a872ea1c5a86fea1b9086c9a1abc8694a19e88664a193c86372187c8607217bc85d4a16f285a4a163285722155e8535a146c8503213ac84d0a12e284a321218846e2114e843e21084))) else (if j<13 then (if j<12 then (0x7182808c8922087c1b05c1080c0180380a427072188521090c0180380a2188521070f4302b8ac294234270721885210b0d01c038862148418300600c02886214841c300380b02b0821b0520c81c00a0c00e02c0ac23072188320490c00e02c0a2188320470c01524c1204708c1c8620c81283103c0bc2086c1483207002418044900300a2208520080f41c0610e42a092188521203808b05c1403c0d2310b4210580e02400b0c0230600e0280601404200e028892208761985610803089c21056108320b00200a227084158420c82c0080380b028896158420c82200e2258561083208603489c21056108320b00200b227084158420c82c0080300b028896158420c8220300380ac2105610832070024300380b02b08c1c866158420c812c300380b028866158420c8124300549304811c23072198561083204c0c40f02f084158420c81c0090cc170500f2380d23309c210561303c0b0038180440c02888618856108024110380a2248821c60380d03089c210520c82c0090380b02889c210520c82c0090380b0288920c82180f0388920c82140f03489c210520c82c00803c0b227084148320b00200c02c0a2248320860c00e02c0ac2086414832070028300380b02b08c1c8620c8124300380b0288620c811c300549304811c230721883204a0c40f02f082190520c81c0090cc26294170500f2380d23309c2105c0f02c00f060112400c02888214802023455114390a2248821e06816042c1c0641843d0e42d0a2260581083208c08c110380a0240801c703c8d02e0a4248861c85c0f02200b064122400d02e0a6248861c85200b03c8d02d092218721703c08802819048900340b6248861c85200a0290961c8621484c0f0220300600e0298961c86214842418425872188521303c0880380c42187c148320b00200e0290861f0520c82c0080380b0288962187c170420c82280e02c0a2258861c8320880709a064182258861f05c1083208b03c0e2258861c83208703c0d42187c148320b00200f02d0861f0520c82c0080300b028896218720c82200a4218721b0520c81c0080c00e02c0a6218721883204902d0861c86c148320700201c068952509323c8e2348c4258861f06c1704c0f02441403c8e0348c4250861f05c0f02c00c07018254922448f2388b2290962187c1b05c1303c091060112400c02989221872148028170480f8388d02e0a22085c0f02200c0661804a112400d02e0a22085200b05c1203c8d02c8821703c08802819048900340b2208520080c0180380a4248621484c0f0228300600e02886214841c3d070184248621484c0f02240e0340c22508c148320b00240e02c0a22508c148320b00240e02c0a22705c108320880380b0288920c8218230709a0641822705c1083208a03c0e22483208503c0d22508c148320b0020) else (0x170440f02604f0cc2603c8e0348cc230540f0260700303d070190608f2388b22b0941b05c1103c09813c180440c028882158360480241704c120410e4310b42105a0881400c06c1905d0f4350b4200641083a0900301a064170410e4310b4210520e82400c0f41c0620e829898160420d82204b0660f8360b8220420d8220600281983a0c82e088148360881800a060898160420c82181926089c22058108320b00242d0681905e0f83a0d83089c230520c82c00e0b41b0601783e0e82e0a22708c148320b00382c0701883e0e82e0a22705c1083208c83e0d82e088170420c8280090b81a0641883e0e82e0a22483208b83e0d82e088148320a00201883e0d82e088148320a00241c2681906089c170420c82241926089c2205c108320b00242e068190620f8388920c82242d0681983e0d22708c148320b002c2d06c1883e0b22708c148320b002c1883a0a226058108320880660f8360b8220420c8280090b81a0641883a0d8320b8288920c82301983a0c82e088148320a00260e8360a8220520c8280080cc2606e18050930440e0348c82e0ac2305c00f0ca230701524c0f0388d2320b82b09c230738340941c8601524c0f0388d2320b82906c17043c340ba230681524c0f0388d2320b82b0940f023c330981b8641424c0e0348c82f08c170034110380a2248821d06c170424110380a2248821c60a0232248821d06c170420300600e02b09c1c862148424300600e02b092188521103c08a0c0180380a2188521070f4302b8a508f09c1c8621484283d07018c24862148440f02240e0340c22708c148320b00240e02c0a22708c148320b00240e02c0a22705c108320880380b0288920c8218230709a0641822705c1083208a03c0e22483208503c0d22708c148320b00200f02c89c230520c82c0080300b0288920c82183e094210701b068952509323c8e2348cc2506c170440f024c33098170509303c8e0348cc2708c1503c0b003c3d08c1f07019060952489123c8e22c8ac2506c170440f024c18044900300a22085200808c180380b0280900c02203604c120420f83a0d8330821b0520d82207003c3604c120420f8370821b0520d8220700340e0288922087c1b05c1183608a0440e028892208760d82202808d1f471182248821f06c170460d82340a42707218852118360880c0180380a624862148460d82291c46109c1c862148460d8224340700e624862148460d8224300600c029892188521183608a0c00e02c0ac2086c148360881c00b02c0a42708c1c8620d8220490c00e02c0a6248620d8220490481142708c1c8620d8220490c40f02f0821b0520d822070028180440c028882158360880243604c120420f83a0d8330821b0520c81c00e0d8130481083e0dc2086c148320700300e0288922087c1b05c1080440e028892208)) else (if j<14 then (0xc02c0a2248320860c00e4340b02b0821b0520c81c00b0c00e02c0ac23072188320490c0150481143d0ec230721883204b0c40f4340bc2086c148320700283d08c1f07019060952489123c8e22c8ac2706c1704c0f024c0c42d0841483209001c23060110380aa2608a1f05c00a0c0180440e02b08a1a05a1300283008c180440e02c0aa2708c1683a0b00343008c180440e02c0ac2286c1683a0700341904a1003c8e0340b22b09823078160034190480f2380b22a08c1a05c12002c180480f2380b22a0881703c0a002c190440f2380b22a0881703c06002c18046100380a8220580080380a2248821f06c1704202808c8922087c1b05c1080c0180380ac27072188521090c0180380ac248621484c0f02283d0c0ae29423c270721885210a0f41c063092188521303c0890380b02889c230520c82c0090380b02889c170420c8220230709a0641822705c1083208a03c0b22708c148320b0020300380b02b0821b0520c81c00a0c00e02c0ac23072188320490c01524c1204708c1c8620c81283103c0bc2086c148320700243d08c1f07019060952489123c8e22c8ac2706c1704c0f024c0f0390b4288920c821c0d42d0841483209001d0e4310b4210520e8220500241943d0d42d0841083a090024194390c42d0841483a0900241704c120420e8320b8220520d82800c0541383e0e8360c22708c148320981c00d0541183e0e82e0a22708c148320981c00d83e0e82e0a22506c170420c82604b83e0d82e088170420c826060028150481183e0e82e0a2258620c82604c83e0d82e088148320981800983e0d82e0881483209818009459154491122506c170420c82604b4591444889c2205c108320981c00b0581583e0e2258620c8260490581483e0d22708c148320981c00b0581283e0b22708c148320981c00b04c120460e8360c82e0a2258620c82604d83a0c82e088148320981800983a0d82a08814832098180090cc2606c110380d2320b82b0861b0560d81c00f0c8280701103c0e2348c82e0ac2708c1d8660d8140340700f0388d2320b82906c170460d8134340a00f0388d2320b82b0961903c098134330981b0480e0348c82f0861b0560d81c00e028892208741b05c118360490380a2248821d8660d812115444892208741b05c1183604a0c0180380ac27072188521183604b0c00e02b092148440f0260490c0180380a218852118360490f4302b91f45511c27072188521183604d0f41c06115447092148440f02604b0380d03089c230520c8260700280e02c0a22708c148320981c00a02c0a22506c170420c8260490380b0288961883209812116455124448941b05c1083209812c0f0388961883209811c0f03489c230520c8260700240f02c89c230520c8260700240c02c0a2258620c8260480f81c06c1a23c8e2348cc2506c) else (0x80b22b09423074c3e0cc322709a2388cc2508c1c8601484343d0d0310c09c2608e22b094230721805210e1103d0dc330c02f8a02688e1f06e18052118380d829892218721480583d0d21c8620e829892218781a04200c0c023060110380b02a8922287283008c180440e02c0aa1885a10a0c023060110380b02a89a0e8228440f4370d0310c21c8540f83b094230734340c22588c892208781805810a10c370d2238561183a0a2248821f064170438440dc328a2238561183a0a2248821cc0dc342c8308a2232248821f0641704303483a0a2248821e0601604240e0288922087c1905c1080440e0288922087182808c8922087c1905c1080c0180380ac27072188521090c0180380ac248621484c0f0228300600e02886214841c3d0c0ae29423c270721885210a0f41c063092188521303c0890d01c038862148418300600c02886214841c0e02c0a22505c108320880380b0288920c8218230709a0641825c894170420c822c0f0388920c82140c02c0a2248320860c00e02c0a423072188320490c00e02c0a2188320470c01524c12044904230721883204b0f8250841c06c1a2549424c8f2388d23309c1905c1303c0930f42307c1c06418254922448f2388b22b09c1905c1303c09303d0e0350c226088148320a00280f4380b428898220520c82800a0c40f4380b42a0821a0520c81800b0c0180300a2188521070380c42c89c230520c82c00903c0d42c89c230520c82c0090300b0288920c82183e094210701b06919460952509323c8e2348cc2706c1704c0f025433098170500f0348c42f09c2305c0f02c00e0288921d0641504180a42485211034086029084148320900180a4210520c814006060114400d2300a4210540090380d03089c230520c82c00903c0d22708c148320b00203e094210701b068952509323c8e2348cc2706c1704c0f024c33098170500f2380d23309c2305c0f02c00e08c8921d06415041818424852110340860d01c4680e4308621484200f0390d4308920c821c0b4210520c82400602d0841483205001819049100348c02d0841500243008c180440e0300b0288060110390d02a8982287c17002830060110390d02b08a1a05a13002c3008c180440e4340b02a89c2305a0e82c00e0c023060110390d02c0ac2286c1683a0700381904a100340b22b0982307816002c190480d02c8a8230681704800a060120340b22a0881703c0a0028190440d02c8a82205c0f01800a060118400d02a0881600200e0288922087c1b05c10808d154388922087c1b05c1090c0180380ac27072188521090c0180380ac248621484c0f02283d0c11c43b09c1c8621484243d0701843b092188521303c08a0390d02c0a22708c148320b00280e02c0a22705c108320880710f43889c170420c82200f4340b22708c148320b00240))))) else (if j<23 then (if j<19 then (if j<17 then (if j<16 then (0x1a05a1111003f0f83b0e8330c8ae2849c2680942283a08f0f8330c89c2688e231094210721805210d0f4340c430270982388a4250841c860148438440f4370c8310c0ae2a0a528c9f2689824c912388c22909421075419048100388c02c08014002445110430e4370d0302b8090200761984a0e823c45110430dc340c0aa29409020076198434a828c9f27098254912388a8260881d86415843ca828c952448e2280902007619842c1e06c170501203c0d02c090220701583608003ca327c9c260952448e228098220760d82341e050120400f0340b02207015836040034390dc350d0aa2a0090200721a05a1183604e114390dc350d0a127c0801d8620e82604d114390dc352a89524c090200761983604d2a09f254912388a8220761983604b2a0a3254912388a0240801d8660d81301b0501003c0d02e0902207014002c390d0320c0aa2940902007a1a05a10c0e4340c8ae2849c2680902007a0e8230a3270952448e22a098220724a3254912388a0240801c888e1183a0a0240801c728c912388a4250841e86a10928c912388a4250841c70d0a828d0942107a1a8420442548e4250841c60f4340c4a828d9f67198655916398a8260881e86a1111103168c9c255912398a8260881cb08c110380a0240801c7068130400e0340c02c08014002818044100380d02c0a02005000a0c02488c1904a1103e0e02e0a6248861cd064124400d02c8ac2508c1d05400b1103d0dc330c0a828c9f27098254912388ac2508c1d10c42406518049110388c02d0a82205800d0f8322709a2388cc2508c1c8601484303d0d09c2608e22b094230721805210c060110390d02a8922287615802830060110390d02988a1885a11802c3008c180440e4340b02a8962185a0e82600e074164480f8388d42f094230761580300f8380b8288921f0641704600a04a1103d0d02e0a2248821d85600b4591243d0b22487c1905c1180283008c180440d8300b02988615802c0e0288921f064170460080440e4340a2248821d8560094591243d0b22487c1905c118028180380ac2508c1c8621484600a0c0180380ac25882188521303c098030300600e4340a6208621484600a0f51d4650f42f09423072188521180303d0701843d0bc25882188521303c09803434071190390d42d8821885211802c300600c029882188521180240a225884170420c8260080390d02c0a225886148320980290f42c8962105c108320980240e4350b225886148320980240c02c0a225886148320980240a423072198520c8160080c00e4340b029882198520c81600b43d0b423072198520c8160090f8210701a4649524c8e2330962105c1303c0980403d07c1c060952448e22b0962105c1303c09803c30090190489103c0d02c8ac27074150034440f4370d0310c0a828c9f270982549123) else (0x380c02c0a20320981b0480f0348c82f09c230761b0560d81c0101183e0dc330ca318c0ae2a0a52709a24c912380d23309c23076198360570f8330c89c2688e23309c23072180521183604f0f4340c430270982388ac2708c1c860148460d8140320981b0509303c0d2320bc2708c1f05c00e0f8390d0330ca318c0ae2a8a52849c2689524c8e0348cc2708c1d50f8330c89c2688e23309c230721805210d0f4340c430270982388ac2708c1c86014843819048100388c02c0801400243605013048110430801b0500e820070034330c88e23109c23072180521183608c0d0310c08e22909c23072180521183608d0f8330c89c2688e23109c230721805210d0f4340c430270982388a42708c1c86014843819048100388c02c0801400240e02c0a42685a1103408808c180380b0280900c02202d06c1905c160501202708c140300881c00e0b82d0b01c06c1a0641802688a1f05c1003008f0701a0641802688a1c0300890701a0641802685a1003008906c1906017027088168400c02c00b0b41b0641783e0d02708c140300b003019048100388c02c080140024300600e02a89a1d0641504243008c180380a01805010828c982448e22909422868168428a32448e2280942283a08828c982448e229094207100342a0a34250841e8681684284427c9c2600942107a0e8224442709523909421071c3e0e4340cc322b8aa296098220761905610e1144410c421003f0f4ae0260881e86a1183608f0e4340cc322b8a12709a0260881d83608d110431083b0e8382a8a882086a1183604d0f8390d0330c8aa2849524e0881d8660d813845110431003f0ec3a0d0332b8aa2960982207a1a844432294a34250841c860148424340c0a528d094210721805210a110370c8302a8a5254932388c4250841cd10c390d0322949524c8e2310942107a1a8438430e4340c9302a8a54250841e86a10c0c88e23109421072180521090d08e2290942107218052109110370c8a8294a324c912388c229094210738190481003c0d02d8a8240881c05000c0d0a828d956458e6280902007a1a05a10d1109f27098655916398a0240801e83a08d110956448e628090200720a32448e22809020071c4410c400fca528c094208601484a0e82344410c400fc340ccae294a34250841c86014843c430f4340c4ae294a34250841c8601484343e0e4340cc320c4ae2a8a52849c2689524c8e23109421074c3188e188460e0360a22085244410c34294a30240801c86014842c390d0322a8a5254932388c0240801cc0f8390d0330c8ae294a12709a254932388c4250841e868168450390dc360d49524c914210721883a088134390d0330c8aa2949524c8e2300942107a0e823c4911043108400fc3d2b8ac02508a1a05a1283a090110431003f0ec3a0d0330c8ae2a8a542508a)) else (if j<18 then (0x82a0500341a064170410e4310b42105a0e82400c0c0230600e0280601404203008c180380a01805010808c180380b0280900c022118444104380d42808014002419048900340b8298922187214802c2d0781b064170240821e05c0f02800c0981b0500f03489020878160028240641203c0b2240821e05800a0661804a112400d02e0a22085200b0d20e82889220878180581090f4340c4308721883a0a81805810b06c140420e0368c02c0801400281e06c170501203c0d02c0801683a0800341e050120400f0340b02005a0e81000c110434b92548c890210641200283e0e4340c92e4a9254851c4691544d0e4308902087816004c440f4370d0304a12347d1c461154450e4288902087816004c45110430e4340c92848c090200761885610e068130400e0340c02c0801400280e0288922087c1b05c1080440e02889220871819049100300b421054008064124400e0300b4210540090410f4350b2250861d05a0e82a050030104390c42c894218741683a0a81400c06c190410f4350b2250861d05a0e82400d06c1943d0d42c894218701904a0e82400d068190410e4310b2250861d05a0e82400d05c1404a110410f4350b42105a0e82a0500381704c120410e4310b42105a0e82a0500341e06c19860170410f4350b42105a0e82400e06c1905d0f4350b4200641283a0900301a064170410e4310b42105a0e82400c08c110380a0240801c708c110380a0240801c708c180380b0280900c0220230440e02809020071c3008c180380a018050108064120400f0340b42a890228701400303e0cc324c5302709a2388cc2708c1c86014843c19048100388c02d0a02005000a05c110390d0290841683a090028180400e4340a42105a0e81400a060114400d02908415002019049100340b0290841500241b0501003c0dc300ba2408a1c05000c064120400f0340b42a890228701400301e06c170501203c0d02e090228701703c08003c3e0cc322709a2388cc2708c1c86014843419049100380b421054008060118400d02a0881600203008c180440e0340b02a08816002c1904a100340b22b0982307816002c440f4370cc302a0a327c9c260952448e22b098230744140481043d0d82708c1c86c1483a0881c00e0e4370d933254932441082708c1c8620e82204f0f4340c430270982388ac2708c1c8601484381704c0e0310b42105a0e82400a0c023060110380d02c0a62185600b064128400f2380d02c8ac2608c1e05800d1103d0dc340c0a828c9f27098254912388ac2608c1d1050122441082708c1c86c1483a0881c00d0e4370d89524c9104209c230721883a0881383d0d0310c09c2608e22b09c230721805210e0c023060110390c02c0aa2688a1cb0c023060110390c02c0aa1a85a10b0c023060110390c02c0aa2683a08b0c02306011) else (0xa018050120451083a0d82e0a6270861b0560d82607004c370a018054120451083e0e82e0a6270861b0560d82607004c330981b8601424c110380d2320b82b08c17003c19049100300b421054008064124400e0300b4210540090f42f07c1b0641845c1183a0d82e0a62708c158360b00481b0641783e0d82e0801a0460d82800c0f41f07019061170460f83a0b82989c230560d82c01106c1905e0f8360b820068118360a00301a04c100380d0300b02005000a0380b02889c230520c82c0090380b0288920c82180e0340c22708c148320b002419049100300b421054008064124400e0300b4210540090b81a03c0e2248320870b41e06c1905d0861f0580e02c00b0f01e06c1905f084158480e02c00b4390c42d084148320a81400906c1926089c21054108320b00282d06c1805d0f4390b42889c230520c82c00e0650f4350b42105c108320900281943d0d42d084148320900241843d0d42d084148320900241b06498227084170420c82c00a0b41b0601743d0b22708c148320b00301943d0d42d08410832090024194390c42d08414832090024184390d429084148320900260e8320b8220520c8260600241704c120420e8320b8220520d81800c4c9250850e4350cc230520f0029334982243d0dc230520c82c00a0d8270501204308c140320a01c00b0620e828898160420c82201983e0d82e088108320a00241983a0c82e088148320a00243d07c1c0620e8280681604241b0641783e0d82e0801a04800a0681905c1083a0c82e0881600283f0f02f088200741b064170250861f0580f003c2e0b01c06818027084158400c02c00c0bc2d0b0220801d06c1905f084158480f00381704c120410e4310b4210520a81400c5102e0b0220801d06c19c21054108320b00383d07c1c0641843d0e42d0ac230520c82c00e06c1905d0f4350b42105c108320900301b0641743d0d42d0841483209002c1b0641743d0d42d0841483209002c20074190601743d0bc230520f002c1b0641743d0d42d080190420c82400c0681905c104390c42d084148320900301b060174390d4290841483209002c1905d0f4350b4210500e01400a0b82d0b1230701b06819060096158400c02382e0b01c06818027084158400c02c00c0f02d0781b0641783e0bc230540d02c00d89a0fa3a0da3009c230500c02c00b070190620f82c09c230500c02c00b8ce2607a0fa3a0da3308c150340b0030230600e02c0a0240300884950e4350c22708c148320b00292643d0d22708c148320b00241a04c100380d0300b02005000a0c0180380ac248621484c0f0228300600e02886214841c19049100300b421054008064124400e0300b42105400905c130490e4310b4208641584a0e82a0500381a064174390c42d082190561283a0900341704c120410e4310b42105a0e))) else (if j<21 then (if j<20 then (0x81400e0781b0641043d0d42c094210741683a090038a825491a3a8a0260881d8660d82604c0ec3a0e4380da348ce322a89524c0982207619836098148390dc360d49524c914210721883a08813442104400fca127d0841c83a08a11845511430ec3a0e0aa2a009421072190561283a0a81494450c421003f0f4ae0250841c8641584a0e823ea327c9c26091a3a8a0260881d83608c110421003f0f4ae2b00942107a1a05a1083208f1083e0f43b0e8382849f0250841e8620c82a04f1003f0f83b0e8332b8a12709a0250841c83208f110421003f0f43b0e03127c9c260094210720c824044108400f43b0dc340c4300801f0741c064180248821d034094110431003f294a3025082180521283a08d110431003f0d0330c8ae294a34250821805210f110430f4340c4302b8a528d094208601484384511043108400fc3d2b8ac0250841c0521283a0901144410c400fc3b0e8340ccae2a8a54250841c8601484484611043108400f43b0e0340c4a828d09421072180521121184410c421003d0ec370d0310c0290a02408c8921d0641504504511043108400f42f0b82d0b00921d05412038090064120400f0340b22b090230701400303008c180440e02c0a61885610a0c023060110380b0298960d822818044900350c0288821480241b0501003c0d6300bc2408c1c05000c060110400e0340b0280801400281e06c170501203c0d02d090230701583608003c1e050120400f0340b02307015836040034440f4340c0280902307c1c064180541203c0e02c0a6188561140f42307c1c064180541203c0e02c0a62583608f0c023060110350c02c0aa2285a00b064124400d02e0a6250861d05400b064124400f8380b8298942187415003024064120388c02e0881600241a04c100380d0300b02005000a1103d0dc330c02f8a02688e1f06e18052118380d82989421874150058440f4370d0308a22387e1c862158460e8298942187415004c3008c180440d2300b02b08c17002c3008c180440c02c0a1c330981b060140440e0348c02b08c17003419049100300b22908415002419049100380c02c8a42105400a0c0180440e02b086190561300283008c180440e02c0a62708c158360b00341904a100340b22b0982307816002c18045100348c0290841500241904a1003c8e0340b22b09823078160034440f4340a02307c1c060150380ac218641584c0100f41f07019061170541203c0e02989c230560d82c0110c00e02c0ac2086c148320700281704c120420e8320b8220560d8260600341704c120420e8320b8220560d8260600341b0641783e0d82e0801a0460d82800c0681905c1083a0c82e088158360a00301b0641783e0d82e0801a0460d82800c0681905c1083a0c82e088158360a0030330981b0440e0348c82e0ac2186c1583607003c37) else (0x81c86214841c342941c03a0ac270721885210a0d0ae2942343b09c1c8621484280e82a0981c86214841c420b82d0b11c46209a1f05c1303c08c1082e0b02007c95c2606c1603c0a8130400b01d0711823b09c1704c0f022c2c0801d0648fa2205c1303c0a802c3008c180440d4300b02a88a16802c3009019048910348c02c8ac2708c1f05c00e1103d0dc320c4302b8a8294a327c9a260932448e2300b22b09c2307583008c180440e4300b0288060118400d02a0881600201904a100340b22b0982307816002c18046100380d02a0881600241904a1003c8e0340b22b098230781600341904a100380b82205800805c14044104390d4290841683a0a81400d06c1805c104390d4290841683a090030120420f8360b42608c1e0560d826060034140481083e0d82d09823078158360981800e05c13048104390c42d0841683a0a81400d0681905c104390c42d0841683a090030390dc364cc9524c9104209c230721883a08813c390dc36254932441082708c1c8620e82204e0fc2f0881d06c1a064170581403c0d8220520c82801106c1905d0f4350b0250861d0580d00301b0641743d0d42d084158480d002e44108400fc3d8d23127c9c0649802708c1c83209006c1905d0f4350b4210520d00281b0641743d0d42d0841483400a0fc2f0881d06c1905d0f43508414832090038200741905d0f42d0841483209002c3f0f1330bc2d088200741b06417421874160380900442f0b4220801d06c1905d084158480e02400e0f41f070190601743d0e42d0ac230520f0038200741c0641843d0bc230520c82c00c4c9250850e4350cc230520c82c00b4cd260890f4390d43308c1483c00b0f4340c430270982388ac2708c1c8601484383e0cc322709a2388cc2708c1c8601484342f0ac26094220741b0581403c0d8208601484801006c1905d0f4350b4200641283a0900302b0a42708820078160501204208018052110340600442f0b42c088200781d06c1905e080148440d028010110421003d0b82d0b028090230801f0741c06418424852110340955102e0b0220801d06c1905f084150420f00382f0b42c088200741b067084150420c82c00e28c982448e2290942107a1a05a10b28c912388a0250841e83a08928c982448e229094210720a828c9f27098254912388a42508a1a05a10e28c9f27098254912388a02508a0e8230a3270952448e2290942080f8390d0330c8310c0ae2a8a52849c2689524c8e2310942130f8390d0330c8ae294a12709a254932388c42508a1a05a1130e4340cc322a8a5254932388c02508a0e8238441003f0f83b0e8390d0330c8ae2a8a54250841e86816844c400fc3e0ec3a0e4340cc322b8a12709a0250841e83a092110400fc3b0e4380d0330c83127095239094210740140481043d0d42c094210741683a0a)) else (if j<22 then (0x6a1503c098128480bc2b0990fa2608a1f0681704c00c1002e0741c8610ec2685a1303c08b12444108400f51c82687c1704c0f0230480a42443e8982287c1a05c13002c490bd1b4660922105c1303c09802c200741943d8821684c0f02600a075190580f6228621684600948c1c0641883889c170420c82283448c1c0540f0388ca2705c1283a08c1012848c1d0720ea2705c1283280f0388c22705c108320881002508c1ca248621484a0e8228400b0230720ec248621484c0ca0b01c0641883889c148320890b82c08d1c826872188521303282c0709a0641822687c1483208a0d0250701503c0e23289c1683a08b0d0320b82a0950ea2608a1a05c00b12444108400f51c82685c0c9124480f02f0b51b4660982205c0cb120330bc2b0990fa2608a1a052848110310a42443e8982286814a10c3d0b82c870894190541283284410c2e0b21b864898210641504a0f0034410f036088200791444a08c16032c3d0f0310801d0650f22608c16832c4410c2e0960fa260841905413002c340cc31074164480f83a89823052c3d08c1f0701843b0881683c00a08c1f070190610e82707a1683283d08c1f070190610e42a89a16832c470b427088200791444b08816032c400b81d07289a16831c2d090200741943f088168324430d0320ac2683d0941e86817002c3408c1c4601503b08a1a05a13002c3408c1c0540f0390ac2685c0f022c260901d4641603f08a1a05242c0701883d09c220540d02c00a0d025072190540ec22868170028440b0230741983f084190541283c00c1102508c1d8640fc210641504c00b0b02307018839092148440d0228348c02508c1c8600e21885210a0940f0388c22705c108320891082e0b42c8861f42606c1603c0a8130491002e0b42c8710961f05c1303c08c1083d0b82d0b21c42587c1704c0f0230490b82c86e194248881704c0f02a00c07c1c064188268761584c0f0228340b81c0540f03a8961683a08a0f41c06418857092198580f02a04b0f42e07c1c0641883b0961584c0f02303d07c1c0620fa2085c0f02a00a0d01c8641503a8861885a0090540e23209822076198561090c8a508c1c0540f0388c82b09c1d866158438150388c82a098220761985610a10028090234711822687c170460d82304208c2007e1562606c1483a04a1002808c1d0711883989c170460d82304408c200741983e888170460e802c1c0620e427072188521183608a2b8ac08d1c427072188521183608b1082e0b42c4851f82506c170440f02604d11c2c088212570941b05c1103c098130420b82c0801f2570941b05c1103c098134470b0220809424a888170440f02a00c100340a02408d0ea2687c1b05c10b1002808c1d0710ea2705c1283a08b0ed3408c1605606c1704a0e81284408c1d8641603e88c1a05c12802c2343a09) else (0x3c0e2310ac1283283448c180540f0390ac10848c0f0388c42889c170420c82282307c1c0641802a09c0880d0230701503c0e02985a0c908c1f070190600a22704203408c1c0540f0380ac1704244008c1c0610e2188521283244008c1c0388621484c0880b01c0641803889c108320890b8238248621484c0870b01c064182270420c82202307018226058108320880d0230700e2320681604202307018824852120380880d0250701503c0e23304a0c90f423070180288621484c0890d0230700e0288621484204430c421003d0c02382702243d0b42307c1c0630881700243d0b82307c1c0641843a8324400b8ac08c1d0701843a85a0ca2b0230801d0701906308817002834098230701503b088170024a508c1d0580f03b0881700240f0388c22705c108320880d0250701503c0e03185a0c9100250701a4388621484a0c90d0250700e828862148420400b8ac0941d0701a43a85a0ca058158388941b05c108320981280f0388c22506c170420c82604a0b01c0641883889c170420c82281c2681906089c170420c8224342ca230709a0549303c0e23106c170436440b01c2681906089a1f05c1083208c0709a060898160420c8220472b0220801e01a05a1003407002c0f0388c22705c108320881083d0b82d0b2180260220420b82c0801f4448600e02242c070190600900c021c400b01c838862148440880b82c08d18024862148440890b01c060092148400c02203d0b01c0620a21885211022449110c3108400f42c46009408a11c2c08820078868168400d02c00b0b01c064180270400c0220420f42e0b42c88e182260424420b82c0a02007d1181083241c0620e225054108320880388c225054108320870b01c06418838894108320890b01c064182250420c82202c08c1c060890140420c8224430f42e0b2182250641504244910c421003d0b2182250424470b022080064150420f00242503c0e230894150420c82242e0b023460890180501080b82c08e0901805013022045110430f42f2b9190260881e05a118360b003c430acaa0a4a844a0881c868168460d81c00e110430d02f0ac262950f8260881e8681684c00f03c0e2308961f05c108320891244410c421003d4c0ac8600941cb124430f42f2b8ac864094210781684a0e82c00f10c340c82b09a0f425078170028430d0320bc2b098a583d0942107a1a05a13003c0f0388c22705c108320880d02e0a82543a8982287a1a05a130030c5310c30bd1b466098228781684c0cc310c30bc2b0990fa2608a1e868168430ac08c1f070190610e82707a1684a0e8234420f4ae2b4ac87209a1684a0e822c44108400f62c8721842587a1684c0f0234480bd1b4648982205c118360b002c400b81d0720e62685a1183608a1202b0a62445112821068170460d81c00d1082007d15c248)))) else (if j<27 then (if j<25 then (if j<24 then (0x2487a08a120430bc890208741704a0890c4300801d870198610b2240821e82304410c330b8258348741905410a120430cc2f0ac268340821d05c10b10c390d03248c0902007610910c340c82b0980901d0561094c4ae2b20942205a1283a0894c4ae2a8a5c2508a1a05a1090d1302a8a54250841e868168428480fe312b909823078168460d822c400fcaa2949c26909c23078168460d8234480e8388c4aa2a20821a05a1183604c108ae2b0a127e09c230721a0520e82604d0ec3a0e4ae29495c230721a05a1183604d1203f0e8338c70982307a1a05a10b1003f2b8ac27209c230781684a0e823048110388cc3128f0982307a1a05a10c1083d2b8ac2709882708c1e05a1283a08d0d0ae2a8a523b09c2307a1a05a10b2b8ac06c1982508c1c05a1283a090030ae2a8a503f0942307a1805a11002ca50741603d0b4200540080d0322b8a52388cc2608c1d864158430340cc322948e23209c23076190561283a08e512312b9a382608619056128329448c4ae295a3c260861905610a1003f2949c82708c1d8641584a0cb0388c42c8962105c10832098028440fca528e094208601484a0e822c440fc3328f09420860148424480c4a528f09420860148424480fc3c4c4ae0b4ac82508816832c480fc3a0cd31098a5c2508a1a052c48110384cc31090a3c2508a1a052c3c0e8380d8a127c1e4228620ca9103f0f0380c49c0649882508a0cb9103f0e0330c49503c8ec250828430d0320ac262960f42507a1a05c00c10c390d0324c0a54250841e868168430340cc322b8aa2948e23309c230761905610e0d0ae2a8a52388cc2608c1d864158430342a8a52388c8260881d86415842c340cc322b8a52388cc2708c1c860148434340ccaa2948e23209c230741584a0e8234342941c0540f0388c82e08016002c400fcae2b0a52709a82708c1d05a0cc2b0a30801d0649883e09c1d05a0f003044108400f4ac28c9c26209c2307416833434294a30741603c8ec270761905c00c110400ec34294a323b09c23076190530400fcae2b09c42708c1c860148460d82343d2b8ac2709842708c1c860148460d8234442b8ac294a342608c1c860148460d8234400fca527209c23072180521283a08c0d0ae2948ec2708c1c860148428442b8a528f098230721805210a0d0a528e0982207218052109120c30bc2d8240801684c0900284830c2f0ac264340801684400a120c30a42443d0b0228701684400b0f0200741905d0f42c8902287a0900302d2b0200741905d0f42d08015002c0f0388d23089c108320881003d0a02408e184270220400d0280902383a86a1481002808c1d0701883a8560c91002808c1d0721803b0220c30d02908e08a1e05c008110230801d0651702c85c089110230741603d0d02e8621580292303c0e42889c108320880d123060150) else (0x11c270882007a1b867084148329430ac29852122250881905c1282a04c511430b92586e19225080190541283a0b0039430bd2686e192250881905c1283a08c4c5300801d870198601243d0b2250861f05a0e8240360d42208014048104230580e82804c0f52307c1c0610e42b082190561283a0b00392448c200741943d0bc208641683a08c09c220801404810c200641603a0a01301c0620f82d09c2205a110340b002e4488c200741983f0801a058118360b0034220801e85c104190561003407002d23070190610e42a096158480e022c448b01f0701906009a120224440b01c064184258740d022444108400f5308b01802684808a0f02f0b62c05c0942205a1202283c0882006c1905e140250861f0580e02a07003c2d0b0220801b06417853084158480e02a07003c3d0b82c22687419054108224440b82c22608a1d0641504208a0f42d07c1c0610a81684208908c1f070190610a0268420890f42c0701842a068160420890f42e08c1f070190610aa108228220801e05d108168400c82c00a1002e0741c0681843a8420890801d0641805d0b8168420891102c0741982d064150420891082e0b42c425878180340891002e0b42c4258740871083d0b82d0b10961d022044108400f42c88c1842587408a0f41c064182198400d02203d0b8a507c1c0641861102243d07c1c06085611021c2c0701802505610030088100280902322604a0870701842a09218852128220ae2b0238248621484a08803a0a8260721885210708c158440e82a098220720430f42e0b2182240601404a08a110430b82c85c894200601404a08b11043108400f53008c8981282284810c2f0b62c2250801604a08a110430b82583508018050109120430bc2b09a2583508016042840094230708621484a0880f42e0b023826872188521090d02e0a82543208a1c052109108400f42c08d188268721090f42d08c1f070184280521282282307c1c0641842a0921282243d0b82307c1c0641842884a08a1002e094230741c43884a089090230801d0650b01484a08910c340ac268350941c0521090b01c0620b424052110340890b023070190610a8248480e022834094230701503c0e8310a210a0b023070190620a4248440d0228422d42e0b42c425874120324402c82e0b42c4258741081083d2c02e0b42c42587410910c3d4c02e0b08961c060140428430d1300b82561c060140424400b82808c1d0709a41182244408c200741925c054118224440b0230741945c0601404608a0d0320ac268340901d0520340c82e0a82543087816842444108400f4304600921e84243c0bd170240821e05a130224330c82f0ac268950d02087816842c4430c340c4300a42488d0b020878168434430f42e224874190541282244410c2e224874190541282244410c421003d0c1232)) else (if j<26 then (0x21003d48c8921d042443108400f5302b00941c8424430f42f2b82d2b0094210701484a0e8234430d02b098a5425070148424430d02f0ac26295094210721805210c110430d029090a382d094210721805210d0f02f05d0902205a130280090cd320bc2b0980d02205a120028314c0290900f02c0861e05a12002c314c0200741903c0b2240861e82800c1203f0f02d8240841584a0891203a0e0362a0270208641584a04b1203f0e833098a5021056109120440e0330c42428c08c1d05610b091230801d0661702c05a0a00283f0f0380c49c0649842408c1d822c3d4b82307c1c0641883a0b8298961183608e0d23049423072180540f0390c82e0a61885610f0d22e8aa2583a0c6250861e8601684400d0bc2d8b01b064174250861c05c0d00302f0ac268940f0358942187a1805400c0a42488c0f02d8942187a1805400b1122e8b01b064894218781a04a0e82400d0801d0661805c0f02c894218741683400d1122e8940f6250861e0681100281d0581203e0e0340b6250861d05400c0882007817041056120340090801d0661805c0b4158440090741603e0e0340b4158440091122307c1c0641842684204908c1f070190610961c8110421003d0c0184268420340c4300a42488c0b42187816842c310c0200761c0661802c8942187a08c0c430074160480f83a0d02d0861f0030340b8230701503c0ea0880f42307c1c0621702905a0890f42307c1c0641802a8220400b92508c1d0721803a82242408c200741902d05a0880d0230701503a0d0298641700282408c1d0580f8340b61905c00a0701802d098168440d0220340901c0540e4300ba1a05a13002c4408c1d0640b4190541282244408c1d03e0d02d0641504c00a110421003d8b0230610961c90d02e48c1c0540f03984203d0a01c064180448661203243d0b92307c1c0641803984243d07c1c0600b215841c34070150380b21584a0080f42307c1c0600a41584203d08c1f070190600a61081002e0741c86818039842020074190621702d0561080d023070180540e02b086190561300303408c1c0540f0380a61584241d0580f03a0d02d056130024150388c82a098220761985610a0d01c8601503b086190561300281503a0a8260881d866158424340c82e0a825031088168424330c82f0ac268940d42205a10a0d0250701503c0ea0871002e095230741c8680ea0890f52d07c1c0620e82b084158460d82c00d110330b82503608a1d064150428340c82b0980d425078168424340981c460150380d42b08a1a05a130034340b8230701503c0e42a85a10a2941d0580f0380d42e05a130028440941d03c0d82d0641504c00a0d02e4941c0540f039842034070150380d21584a0081002e0741c06a180398420340941c0540e0318641584c00a11c220821b867080190541083c00b) else (0x4343ca8c9f27098a3a8a0240881d83608c0cea327095a448ea2a09022072846111430d0332b8aa294a3a39094210761905611050c340c4ae2a8a5a39090210761905610d10c340c0aa2968e0240801d864158431430d0332a8a5a38094210741584a0e82343f0f0312b82d0240841d0561283a08c1143a0e0362a8a809c0841c8641584a0e81383f0e8330c426295090210761905610c111430e0340cc31090a34240841d864158438430d0320ac268340901d05610a10c390d0320c0a50240801d8641584304550c420f4ae2a8a8a7d0841c8641584a0e82a05050c400fc342b8a5a70094210741584a0e82384450c421003d2b8a3a60094210741584a0e823c4450c400ec34294a3a39094210761905610e1003f0f8ae2709a4250841e868168460d82383d2b89c2610942107a1a05a1183608c0e8380d8a127c1e4240841e8620d82a04d1103f0e03127019261090210760d8230400fcae2709a4250841e05a1183608c110421003da8c9c26109421078168460d8238344c8ae2948e4250841e86816842c440fc380cd320c49503c8e4240841cc110400ec344caa32390942107a1a05a10d30c348ba2a89424c388902087a1805a110038c30bc2d09824465170240821c05a1303c09003cc30bc2b0982443d0d2240821e8601684400e110c30a4260910b2240821e8601684400d1122e06c192240821f0641704a0e82400d0bc1b064890208741704a0e82400b088200781b06512440890208741603a0b01400f0801d06c1942c890208741683a090030362d4220801e45c140480821d0580f02a05003c440ccb28ba2503c0d2240821f0641704400e0ccb20bc2b0980f0348902087c1905c110038332c81d0581403c0d42c890208741500344811043294a38240881c86211002c430d0332b8a528e8e4250841c8601484344410c3d2b8ac294a30250841c8601484a0e823c4410c342b8a528d094210721805210c28c9f27098a3a8a0260881d0561183608d1003f0fa322b89c26809822074158460d8238a32709523a8a8260881d86415842ca32548ea2a098220761984243e0ec3a0e6322b8a12709a2549382207619836098144340cc322b8a52388c4250841e868168434340cc322b8aa2948e2310942107a1a05a10e110c3108400f43008d18024872844108400f43048c182248724340c82b098a50350941e0524340cc320bc2b098a50350942107a1a05a10e110340cc32074162541403c8e0360b4250841f0041430acaa0a4a884809421072190561282a07003c4410c3d0b82c024874190541203808c110c3108400f518024874089110421003d4c0ac0250720890f42f2b82d2b009421078168420c8230222842027c1b0640942107a1b0520c82a07003c440f4200749c0649882c094210720c8234430f4300b88921d0641504244410c4))) else (if j<29 then (if j<28 then (0x2960d425070148428430e4340c8a54250841c86014842c400fcae2b09c2690921805211822c3d2b8ac26109218052118224400fcae2b0a52709a42405211822cac28c200741982d0901484608a110421003d2b0a32610901484608b0b4ac08820079100148480d00282d2b0200741942d0801484400a088200791721805212034009098a50741603c0d42d0801484400b1122e8b01905c894220681282400b0bc2d8b0192250801604a090028448ba2503c0d4220681100242f0ac268940f0350801604400a08c1c061092148440d02222c08c1f070190610a22604242c08c1c064188290921103408a08c1c064184248521103408910023070184388621484202e08d1882486214841c4430c421003d08d1882484244430c340a42408d0b82287014842c3d0b4ac08c1f0701842805210a0f42e2b02307c1c064184288428400b8ac08c1d0701843885210a0b4ac08c200741c0641842c05210b108400f5308b023060898109100250701a4388621484a0c930c340b82a0950c82005210930c2f0ac260950d8200521091002e2b0250741c0690e2128328440ccb20b8250360841905410a0ccb20bc2b09825036084150428440941d03c8e0350641504c00a0941d0580f2380d419054130028220801e0190541083c00811c22080064150420f0020220801401905410832070024400b01c069182188521102242e0b023460092188521102243d0b01c0620a2188521102244430c421003d0b11802484408a30c2f0b42c45e080148440891002e0b0a50741c4608440890b0a307018424052110340890b02428c200741945c0521102282c08c1c064188290921103408a0f42c08c1f070190620a4248521103408d0b02548c1c064182250420c82282c48c1c064182250420c82243d0b82c06089419054108224440b82c05c898210641504208a110421003d0b1232250420890bc2d0b0898210541082202c0882006c19c21054108320b002c400b82c48c1d0709a4108224440b01d0649805d0641504208a0b02007419261054108220390d0ae2709a4250841e8460d822c400fc3e8c8a52709a0260881d864158460d823c344c0aa2950942107a1a8424340cc322b8a568e098220761905610c10c340ccae2a8a563a0982207a1a0530440c4ae68e09022076190561283a08c110338c8312b8a568e090220761905610d0d0320c0a568c090200761905610b0d0a528d09421072180521090d0aa2948e2310942107a1a84284910c3d2b8ac0250841e05a1283a08c10c340c8ae2a8a54250841e868168430430f8390d0330c8a58260881d864158434491144410c3d2b8ac0260881e05a1183608e1144410c340c8a58260881e868168430482a0a3a3a8a8240881d86415842c480fc312ba090220741584a0e822c480fc3a0ce320c4a58240881d864158) else (0x86817002c34095230701503c0e83185a0ca1002e48c1d0721a03985a0c9511312b9a568e094208641584a0e82303b0e8aa2549342708c1c86816846098134420fc364cca127c1e4208324270882007905c108340080e8382a8a8825082190561282a04b0fd334c4ae825082190561283a08b1083d2baa52709842708c1c868168460d823a441083f0da338c49c0649842608c1d83608e910421003d8d2a32709842708c1c868168460d82403a0e0364cca127c1e4208620e82204c0ac29050122250861e0641704a0a81400d5122ec941b064894218781b04a0e82400d0bd2606c192250861e0641704a0e82400d0801d06c190490f42c894218741683a09003836088200781b06414048104218741603a0a0140100801d0650f42d082190561100282708820078140410561203805002c3d48c1f070184390ac208641584c00c491230801d070190610f42f082190561300383f0f02d2b1088168420880f03a0e1334c4a127c1e4230720c82a04d1083d2b8ac2849f02708c1c864158420c82a04f1003f0f8ae2b09c2680941584208b2b020074192620b02505610822844108400f4ac2600941584208a0b4ac0801d0641742d0801482400b0bc2d8b01905d08016848090028220801e06c1905c140490861d0580e02a05003c220801e06c1905d084158480e02400c0b223070190610940d02222c08c1f070190610a02602242307018424852110340880f42c07018828862148440891102e0b02307018424862148440d023044108400f6230610940880801d070190610b22608a1c82283d0b4ac07c1c0601742a05208a0f42e2b02307c1c064184288228400b8ac0741c0610ea1482242d2b0200741c0641842e05208a110421003d4c22c06009808903c0e23089c170420c8220400b8ac0741c0690e20c8224410d8220842007a1b8650861f0500e02c00e11c220842007a1b86708219056100380b00382f0b52686e1985d0861d056120380b0035440b81b0648942187c170420c82c00c0bc1b0648942187c170420c82c00b0801d0701b06418c3c8942187c148320b00383d0bc2d2b01f0701b0630ec21056108320b003c2d2b0200741c06c190630fc21056108320b003e310801d0651783e0b82287c150340b00342d2b0220801e06c1945110c2205a100320901c0108901c0620f82d09c2205a110340b0032240801d0651783e0bc2205a110340b0036440801d0649883e0bc2305c108320b003420074192620f82f08c170420c82c00c088200791705012c20868140340881c00d110ae2b0a382508218052128228442b8a528d082180521080d0a528d09421072180521091003f2949c26909218052118228440fc3c28e094208601484a08a1103f0cca528d082180521091203f2b209420052128220480fc3a0cca542005210810c340ac26)) else (if j<30 then (0x11c2c07c8600c50b01842884121e4210580c411c2c4260600c50b223061091089814222508814322508c14831019420207905081941421103d06505104910c3d0b08914470b01f01883142c08d0a20848148308470b10901a03142c08e184244422030844225080d0880c20d02642030910808244202094230720e108941421103d0901942405180f414210c3d2b00941c5124432b009814510c32296051044225050c340cd050c3141420c50508454208641683143d8650841440d20f42105103122421103d89019425088147110348900f81458b2238610961c5896230720e608588d0360438b01c43838b085600389485600348e1c0548310320950c0c3c0bc2d45c40cc26434308c1842831103d4c03124440f50961c5124480f02f0b48960870b81c6083120450d8274198118470a01f40d8114480cc2643440b81c4383124440f5181048110310a42442c6124480f02f0b50560070b4240648560050982403c856005124474258780e8118490f6184258715368b6030d318b4192250881464f28680c30d1318980f81454f2240660511338900f0d0881905a0c4865050a0f414249e890924a260841448cd240a314b5050e3149820720e608311c1f2450360455121942105114483d08414488e184258712250720e608488c9140d8110c347a050e2c0710ea08430d19814330d0f81434c4ac06508102c060820c250388c0c2e0709a0c2503b04208487818650881433161e0a0f81423121981433120f08bdc1422d305083d0670841440d00fc210510440e0340c430090a342307816842c3f0f4380c430270192620942307a08c0fc380d0330c4302540f23908c1cb0d02448c1c0540f0380b82005800b28c20074192600b82505612822844108400f4a32620941584a08a0d02428c1d0580f23a0d02d8641584c00d110400ec3428c8ec21864158429230801d0661703c0b82005800a0a42488c0f02d0861c05a11002820074198600f02c8942187a09002c1d0581403e0e0340b42187400a0801d0661803c0b4210540090741603e0e0340b4210540090d0ae2a8a52388c42205a1090d0aa2948e23109421078168428342941c0540f0388c42d08015002c3f0e8330c826295088168424340c82b098a50350941e05a10a10c390d0322950942107a1a05a10b0d0330c8ae2a8a528c8e233084158430340ccaa2948e2320941584a08a1003f2b8a52709a82505612822834098a50741603c8e0360b619056130034441003b0d0a523b0861905610a0d22e8aa2583a0c42005a1100282f0ac268940f0350801684400a0d0230700e430862148420440b82508c0e2188521080d02e494230701503c0e82985a0cb1002e4941d0721803985a0c90ccb2074160500f0380d42e08a1f003034098a5070150380d42a86817002c262941d0580f0380d42e) else (0x480f0ae0b4ac420612033098a5420510c322950710480fc3c0b4ac4260560881203609c868158118ac8248620d8114480cc262960514480e031090a381462b0a3262091034294a3238430c2d824080150018c30980801500150821905a0c48f4314210512340cc3142105153c0c41942508a1069113c0c41942054cc3103d08a105911330c40f4205864890203120ac8250801484a087120a54200521058d81e8208310448c4194260814340ce3103e0814ae2a90921983142d0790880c40b41922508014507908a1a03102603d080c24065080c2403d080d0881905a0c406508414303d08414307a030819a240841440cc0f414306505080f414208c182110210ac08c1c0604294230700e10230390c21042b0230610a10ac08c188244112192250841451120f42105103181420c605083142020c508c143066898210510348cd2403d0514440f4240650514440d02403f084146095230388c102548c1c03840d033814303d08c14303d0508440d00fc210514c10d908c108314c10d908c1483154486489421051631227050c368142124c30f42c0245))))))
def genIndex8 (j : Nat) : Nat := if 5 ≤ j then 0 else (if j<2 then (if j<1 then (0x21a7e001b4f9e001b711e38e583e47e676dde001e001e001e00120cfe000425be001e001d058b7606317e001b7dfe00185cac1b9e001e000b0fbe000a6bbe0002064459906e5c309836d474b60e96207e001e00191a8d351e000458be45c28aaf347965a4183a53f004944d19383e001e001244442856115a16023b9a595c1d7d374e63e02f28592a826e466c69910f7f0cdb801c63d43eb2758a480889221cbe001d5d8135fe001c4319585a24f80a7816282418498a2f1c1edf7d520082214a297e853e106229ba04754daf4bf88bb87d93675e001c4d92134e589e001e001e001e001e001e000b42056aec812007de001e001d301e000615be7f4567188a193a4d013e001e001e001e38ac667e000e475e001e001e0018427e001e001e001e001e001e000e4abe0012347e001e0012113e001e001e0003161e000465f43c9e00042ebe001856c0761e001e00022642245e0018729e001e00077482034e369e00116bfc75be001e001e00184eb222de001e0014563b61fe001e00020efe001d6b7e00146ab60f7337fa31e050743f1e001e001a5388842979e8724c40ca091873c4172640b28d3e26b4612e1f1f4fb24a150ade001e84da3cbe001d33fe001441cc646a80de000e871e001e001451de001d55fe000923fe0002543e001279de001e001e001e001e001e00191e5e001e0fc320d5126002c85b9e00127758528522f4425e00163fe41df6655d02005b4265c4076a17fe00173f6414b857be00142b5e001a5e5d245e001e001e001e001c4fbe000a08526888591e001e0003183e000c2596781e001e00105ad80bac109e00082a6a0fed33be001b05df7fb44dea38721a0621028b668b1e00036e2511e022207eab74fe001d359e001a14405b087b9c7e9e001476f60f3b304f3ca11cfe13876e9e001e001c70de001e000655f220de001861be001e0000c00016242813400080160c100000412d0aec012120018d1a08802061808102b010b6a0818a1a2c500042400806080007408705060420b00910050820002023c003041420000dc703003c01d2608184220008a0600887020130204cc3250e141000058b090e18900460030104ac00202110941804080063858a00a80080c0400b060c58006240000040a80062c4840214481103020b0a3c082002800d0240c8104083030420710180000c003c003050400600080860024280323018100280810008017060020b08009800a00032142800028104850664207140400206040800418003200c1873c000130238001100821122141002200180042c284184000500043810014100101088d021c083020402300000840228083061001408240010014004020c0060200a83002c00e02248800208180020060400283020a00101020428018241090690b0a0e00000120800100000060000006) else (0xe001141641d1a10de001e001e001e001e001e001e001e001e001e000925be001e000055021fd8795e001e2cf04f7e000a439e00087c1e000e74183bde000d1e9779de001e001e000e6e63661e00151d3c68267fc8176931f420fe001e001e001e001a570837a28240505e001b17fe00181b5e001e001e58242cd8443c159e000f1f1e001e001f863e001e001e0011548d18fe329e000a0198360e7dce45f607fe001a6ce2685802be001e001e000a3ab658fe001e001a851c77998c0389e20dfd12be000b6a4a5e3e001c7bcb33c285c319b61c6a8172835e51b46d5a6ebe001f4f063d586c200bde000476b051fe001174c32e9e001e001f4810078f34857f205abe001d107855a63533838d5f247a625e8e1480883275d8123760b739d616733cd04cd6501a2ede001955a870873c9e000c58483cc70caa46412d01715e00065f5e001a767e000058d609f6131e001e001f482f234047fc043e0002810c399e00101d4e7aa8479e00066de848626d9e00004ec8555e001e001061e230078b34739e001e0000797e001909de0892055e001405666aea4bb3316e2dbe293b605e001c89747f3d08b42c70494c32de001e000105e4614e56be001d741e000b5d32191e0006643e00127afe0003607d7c7c8d1e001e000e1a2a54de001e001479be001e0016669e001e7fae4e3e00077a1e0002337e3d0e7cd808e53520429e001c453b093e001b8cec074970c93796787341fb229b276e23c4307e001a3774849246878428789e48b7630446a7861e5a1d233e693f2d261ade0010687e00108c3e000b79015a9c283624de001e000565dc05155ffe001e001e7efe0014546d21fe001f2c0d2f47771e001027027a247bb470fc119823ec59e44b6311662f7c0c0e2cba071a57dc28c88a2a6f4c6624513b0375887771a678e46954802a5e62133e001e000f13655daf023e00042d767e5e001e001e00103cfe00145dfe001e001e00011e78472859d85d9e00042a8009a1005e001e001c2630338b7f180a3d06cd303e0008136c34de001e00171dfe001e000a675860928c9e001e001f16a6771e001e001e00055c9e00084f1083283e901e186d3e0018519e4e7e001e00198124636e3fba0cc14ffe00102d9e00003dea3d9e351e001e001e001e001e001e001b21de001959de001e0009096f6c3e001e001e001e001e00020c6b63a01cde000d0a066bde001e0010679e001e000a2fdf1f81139230de001e354032164ee6249e001e000654be001e00035dfe0000532c719e001b595e00097186397e001e001c69ca0d7726ea42ca7463846a0d2600ec295e001e001e0008763e0013109e00114e44540518be00126a185cd4873e001e001c0e5e001e000d113e00091ba71234829e00098ba6023619d135ca691e001e00111d9361ba659a455e001e00087ca)) else (if j<3 then (0x80050791e001e001e001e00065a9e001e001e001a4a3c61de001e001e001e001e000849be001e001e00043ad42ff873fe001e0002462e1e4e6f7e001c55d862f88940845c899e001e001424707377877e000832be001e00143d3e001e001e001682ed5ccc71245dde000737797030052c36784ff62b343a3141343dbe001256524f5e00126dcf1d79875e00140fbe001e001e001930d6291e000e18da7b7e001e001e000319cd45184db71dbe001e001e001e001e001e0018044280508b3e001a561e001627916f390bec70517ae0509540c04f306c1019838851381e0012099e2b7031de001e000486c974b750e17dde89ea29ec23106cca22fe0011611e001e000a20be000f6f80447e001e2f4710b4639e49de8b8e753e0018493e000070be001276484cbc21284fd41164227e001e001d66782bf0180052be00024d3e001e0016125c0ab94a5e00176dbe001e0002579c5e1e001e000e6bf215346a7e000234b406ba1f33321e001e000b4d2630536cde00005cf0677e001e001c483e001e000c11de00028bc579ad10c48a7e001e621a2e5e001e001e001e267f591e001e001183be00122e1c6f1189b453cc7b2c5a2b78fe001e001e001c60fe00003c6c600610be001a311c20503b5062af487a720e287a33e7391c101e000a165e001e01b2251e001640fb62aa64bc627e001e001e001e001e001e7e3e001e001e001e001e001e001e00184a7e00038a5e00126c7110e4733d4ec30b30072c4bf96b3e001e001e001664ff882036a7799e001f7e9e001e0004237e001d597e80903c1e0000033e001467267f7e001e001c88c457fe00145bae412a657e001e001433392bad099e1f5e001243cc4580490028fa581e000023560c448a4e5118846c21a47a9e0010255a56e269e874da5bfe62803a88225b4b1e00147b48881a7d1e001404b32f707ede6b3f36de001e001e001467e91188831a68fe0008261e00084e5e66de000e572a840a46d4885e001e001406de000a103e00005eda8c5a1ffe0003322e04f6855e00083bbc51521b68415e7f1e68de2d54218a2bc4731e00006b7415687cfa4b565fd40f091c7c2dfe00197cd4185c6f9c43f45304749845105c3902cb258e45bc416265273c74864f57f553a8335e0014189060be00183fde001e001e0000348681e48140345e00178365515e001e001484f5249e001e00172bf5407b12fe00143e505d12187e001e001e001e001e001e001e001078de001a73b80b2722c7203009c65d60327e000115fc229e001e19fe001e001e001d2c504bc5038a093e000c8ade001d31af785b1f3e001e000388860584801e001e001e001454ff145e001e000e11b7755e001e001018b82a00743e000e365c33c0385e000c80b6041c0ec2401f8146701e0014497a330f1a3e0010061e51713fa816fe001) else (if j<4 then (0xe00090e2c34fe0016610b385e001e000089de001f6de4221e00051e1e000c0b5e00062c1e00121afe001e000c2bbe000f30be001e001e00175fc88af403805a578b70373543ad792c6b4a14dc0f8a57623f8e0a5817a902b60b7607a97f903236381e001e001e001e000c1c9e001e001a649e0003746812be000c5c7e00025664017e001e001e001a11e0147c49fe001e77ee0682681e00066456503e000282b405be001e001e001e0006341e000002e10f347c9827427a0801d48d66750119966d060e720af04d56448085e3616e6b9003cd1340011e0005620b7d9e78ba42a666ed20786b0003ae62de000802697e2122643efe001a79f64d7c26ec79370db40d08403e001e001e4a8089a18296632c83c01c168b5e00026efe001e001e00108bfe001e000c5dae1f7e001e001e001e00164dda00be001687545a7e00051283355e000629d487fe001e001e00081ef455347dfe52421bae64de001a2a3e00060ebe001e001a5699713e001e000d489e000423be00007a5039aa42ee5b3e001b5f048a882c4e3b6e8cb2203e00000e1e000871047b1e00024e87797e001e001c2eee1dca2d221c49745e001e001e001072de00104a5e00015ede001c2fa91e3e0016150c15fe001e00060bfe001c35f50d1c03fe001237d865bc77ba3b0459ad2ede00151ed28799345f131e00046a5f0e0f6b4f018a3d7e0006407a887d231e001e001e0014194384595b4f357a527887c4423628880c3e00103e1c155e16c45bd82e7e001e44be001c8206021e000a5f1a8563091027fe6e1d789e0000389c60464c2235be000a1686232a3a47639460c663166d740966378e037a13aa36393614242f89d35a0a2c306f3e001d25e56876461c72fe0003195e0002822e434412e244187fea5c1e1c3e000b0d5e0009236f4c326fc10c0a26d80ace174860740b8c52f8456021618a6018ef496400d475fb27d60c8608d812de3f731ac968ea83ff0abe001e001d8ade00004f967aca04d44ad16d1a537e00127c7e001e000a14e822be0000596a799e00021f886db04b9e00151dd22afe81c221d50b7454537e1e001e000a7bfe001c617e000d09f4549e001e001e001e001e001e707e00105d3e001e405401e400646cbe000c13de001e001e001e00083ae341c62e9e001e001d6d7e001e001e001e001e00138c534e3625d31d5e001430fe0004140b587e001230be00022e3e0006268d4f5e001e001e001e00116cfe00170c943a086ac2755e001e00165f3e000876d00017816088a1811e001e001e001244c447b234335ebe001e001232e8756323de00172ffe0012370e121c3f3a1d8e38c71f661bed0dd635c271ac1a522d0267de00076d9d5af12cd01d3e000252c448c27d385d502a441bd21e2e63aa0e3e000c5f9e6a22272f0ce1314e7c310eee77ca2abe000) else (0xe05f6717e0008651934226e3e000a6961503e001b0c5e001365750d204c907d7d34110a5e00111d1c7dbe2c9e001b4c1c3ddf881e00195e0224be001f7e6041142dd306fe000a477808760a901eb77ad127fe00030d9e001e001e00195cf43824665e001e000e74e628a250fe0018819e001e000010e20d4639e067190bde000f36a81cfc85bb679e314f83de12811ee202844080575d840c4c1e8cfc55847f9e0019618a1b131fde807e001e81ad32e6634053aa50a507123c20201e001e001e001c46fe0007125077625c5e0011225e0019835e001406fe001d8a1e000044fe001e001e4af821fe3e30419e00046a8b8b4d707e0a1025f0208872af1c9f2a90391166fe00146fe51a7819666ece3195577e001c17cc74545c9667a98abc80fe00004c5a523e001d4fde5eba6c5e001e000a0db6095668be00128d5f0d66534b40be001e2b9e001e00064c7e00122391415e05de2b1e00032fce5fe1387e030c375e001e485e37fe001e001f13db54db1cbe001d017a27b83120062047ce521e001039587e111a1e001e001e001e001e001e001e00184e180258277c015488fe001e00085ef48cc4876e2f911038142732561b385aea110e50de001c889685861fb305b4179d690a41ee359e0015750c89160dde001876835efe000e489e001e000b073e001f41ba3bfe000e36f561d00cbe001e001e000c43ac193e001866a208100d9e001e001c7841121f7f5e001e0010013e001e001e001483be001c33be001087be001e001e001e001e00063f4e16a61abb1ebb893e0006105e001e001e001e001e001e001e001e001e001d191e001e000a863e001e001643366e970b8a71435fbe00080b121daa783e001e3e623a785f6686103929318c839e00151afe001e001e001e001e001e001e000e4b3e001e001e0006624839d2298048ef13e68c0c71ed7f7e000419be001e000682d0066671de001a27de001e000c86be000413fe001e001e0008587e001e001e00081e9e001a281c6fac4cfe00083c5a8690623a3ecf12c208be0013085e000c735415da84ae17167d575d58421e001e001157c350078a85222a661e001e000a837c7c41373e001e1e7e001e001c6c82325e0f50471e001b8bde0002641166b518443b3e001e001e0014772c4b0c1a9a69a7111e001b6d245fbe0000003e001e31a8723e001e001e001e001b5d1e001e000e726734fa2564603b6e1e000643622adc41b4083e000a5b7c8c62357b602086fe001e001e001e0016557e619e001e0006302c7038127e0004253e001e001e867e001e001))))
def genData9 (j : Nat) : Nat := if 17 ≤ j then 0 else (if j<8 then (if j<4 then (if j<2 then (if j<1 then (0x5886febaa837f5d540bfaea985fd75486febaa417f5d510bfaea325fd75186feba8837f5d421bfae9a8dfd74d42feba6417f5d310bfae930dfd74982feba4a37f5d250bfae920dfd74902feba4617f5d221bfae9105fd74842feba2617f5d121bfae8905fd74442feba0a37f5d050bfae810dfd74082feba0217f5cf61bfae7b05fd73c82feb9e217f5ce61bfae7305fd73946feb9ca17f5ce41bfae7205fd738c2feb9c437f5ce20bfae7085fd73442feb98c37f5cc60bfae6105fd73042feb96c37f5cb60bfae5aa5fd72d46feb96a17f5cb41bfae5a05fd72c42feb94c97f5ca61bfae5305fd72952feb94a37f5ca50bfae520dfd72902feb94617f5ca21bfae5105fd72842feb92217f5c861bfae4305fd72152feb90a37f5c850bfae420dfd72102feb90217f5c760bfae3aa5fd71d42feb8e817f5c720bfae3325fd71982feb8ca97f5c650bfae3205fd718c2feb8c417f5c610bfae2325fd71182feb88a97f5c450bfae2205fd710c2feb88417f5c341bfae1325fd70986feb84a97f5c251bfae120dfd70886feb80837f5c021bf8ed28dfc76886fe3b2a37f1d661bf8eb20dfc75886fe3aac37f1d541bf8ea90dfc75086fe3a6417f1d310bf8e928dfc74886fe3a2a37f1d121bf8e8905fc74442fe3a0437f1cf20bf8e7885fc73986fe39c437f1cd61bf8e6905fc73442fe396217f1c961bf8e4aa5fc72546fe392837f1c940bf8e4885fc71552fe38a817f1c530bf8e2905fc70906fe384437f1c141bf8e090dfc70087f988421fc9c660fe2e3307eb20883f390c43f6cc230fb487307da43583eca1ac1eed0240f6e8320f9d43d03cea1a81ded4250eeea328f3f549537dbb2c1bed9560df6c8b06fb625837db04c1be98560df2cab06f9645837cb12c1be18560deec330ebf64992fd386c37e9c221bf4e0325fa70186fd380c17e9c054bf4e028dfa70106fcbb4c17e5c361bf2e110df970192fcb80c37e5c054bf2e028df970106fb38cc17d9c464bece22a5f671142fb388817d9c430bece2105f571982fab88c97d5c454beae2285f571102fab88617d5c420bdce5885ee72186f7390a97b9c851bdce4285ee72106f7390817b5cb10bdae430ded72152f6b90a37b5c850bdae420ded72102ef39e83779cf40bbce7325de73952ef398c3779cc54bbce628dde73142ef39883779cc40bbce6105dd73d06eeb9e81775ce64bbae72a5dd73186eeb98a9775cc51bbae6285dd73106eeb9881775cc20b7ce830dbe74146df3a0a16f9d030b7ce8105bd74186deba0a36f5d050b7ae8185bd74082bf3a8c95f9d461afcea20d7e75102bf3a8615f9d420afaea3257d75186beba8835f5d440afaea1857d750827f3b4213f9d8549fcec28cfe761427f3b0833f9d8409fcec104fd768427ebb0a93f5d8519faec284fd761067ebb0813f5d820) else (0xfb48421fda42107df348c3ef9a261f790f20fbc87887de43943ef21c81f790e20fbc87087de43583ef21aa1f790d40fbc86907de43443ef21841f790c10fba87a87dd43c83eea1e21f750e50fba87207dd43883eea1c21f750d50fba86a07dd43483eea1a21f750c50fba86107dd43043ee9a461f74d130f7e8caa7bf46507dfa2a83efd1540f7e86a07bf42503dfa0c83ef90541f7a8caa7bd46507dea2e83ef51740f7a8aa0fbd45503dea1a81ef50b40f7a84a07bd41107bfab2a9dfd5951efea8a8f7f51947bf28aa3df55b51efaacaa77d56547beaa6a3df55350efaa8a8f7d54543bea9aa1df54b50efaa4a877d511477fb2ac3bfd9161dfec330efe61d837f30ac3bf98560dfacbb0efd65d837eb2ac3bf59560dfac8b0efd645837eb16c1bf58960dfac230dff76c82ffbb6217fdda51bfeed20dff76886ffbb2a97fdd951bfeeca0dff76502ffbb2417fdd910bfeeb905ff75c42ffbac837fdd621bfeeab0dff75506ffbaa817fdd530bfeea90dff75482ffbaa217fdd421bfee9905ff74c42ffba4437fdd161bfee8a8dff744c2ffba2437fdd120bfee8885ff74086ffb9e217fdcd61bfee6aa5ff73546ffb9a837fdcd40bfee6905ff73442ffb96217fdc961bfee4aa5ff72546ffb92837fdc940bfee4885ff71552ffb8a817fdc530bfee2905ff70586ffb82a97fdc151bfee0a0dff70486ff3b6a37f9da51bfced10dfe76546ff3b0a37f9d761bfceba0dfe75992ff3acc37f9d641bfceb10dfe75592ff3aac37f9d541bfcea90dfe75192ff3a8c37f9d441bfcea10dfe74d46ff3a6a17f9d320bfce9885fe74946ff3a4a17f9d221bfce9105fe74842ff3a2a37f9d150bfce890dfe74482ff3a2217f9d051bfce8285fe74086ff3a0417f9d010bfce7b0dfe73d82ff39e417f9cf10bfce730dfe73982ff39c437f9ce20bfce7085fe73586ff39ac17f9cd20bfce6885fe73186ff398c17f9cc20bfce6085fe72d86ff396c17f9cb54bfce5a8dfe72d42ff396837f9cb40bfce5885fe72992ff394c37f9ca60bfce52a5fe72946ff394a17f9ca41bfce5205fe728c2ff394217f9c910bfce430dfe72182ff390a97f9c851bfce4285fe72106ff390817f9c820bfce4085fe71d82ff38ea97f9c750bfce3a05fe71c82ff38cc97f9c660bfce32a5fe71942ff38c817f9c630bfce310dfe71882ff388c97f9c461bfce2305fe71152ff388a37f9c450bfce220dfe71102ff388617f9c421bfce2105fe71042ff386837f9c241bfce110dfe70506ff382437f9c041bfce010dfd76d52febb6a37f5db50bfaed905fd76c42febb4c37f5da51bfaed20dfd76886febb2a97f5d951bfaeca85fd76506febb2817f5d920bfaec885fd76146febaec37f5d760bfaeba0dfd75d02febae417f5d710bfaeb325fd75986febaca97f5d651bfaeb20dfd7)) else (if j<3 then (0x78603b941d7c0e80870b037aa1b870d9386b1c34ce1a190cab063fc316218510bf885e442e8616d10b2f857482ac014f70a50050b8278a1353097e04a28243011a608958430820d6101d07de83d741dfa0eaf071a0372c1ab20cf0064c8309c17a00b70058802b08148e09de04ba82430116a085e03ed01de80e4606c3033a8189c0b5805280268811a007fe038d019b00ac8046e01e900c4804a40192007b00007ff54487ffa9283ffd0951ffceaa0ffe75487ff3a2a3ff9c951ffce2aa7fe65507ff322a3ff95151ffca4a8ffe45507ff212a3ff85541ffc2a90ffd76553febaa83ff5d521ffae8a8ffd73553feb92a3ff5c554ffacb907fd65507feb2a81ff59520ffaca887fd64d47feb26a1ff59151ffac8a87fd644c3feb2221ff58d40ffac5a87fd62543feb1221ff58550ffac2a07fd61483feab2a9ff55310ffaa930ffd54947feaa443ff55161ffaa8b07fd54547feaa261ff55121ffaa8887fd53503fea96c1ff54b10ffaa520ffd52583fea92a3ff54941ffaa4887fd51d03fea8e41ff54560ffaa2a07fd51483fea2c83ff51541ffa86b07fd43543fea12a3ff50750ffa82b07fd41543fe92c43ff48750ffa42b07fd21543fe8ae83ff45541ffa2a90ffc42547fdaa2c1fed4960ff6a2b07fb21983fd90ac1fec8220ff640907fb10843fd88221fec1b20ff60d887fb06503fd83241fec1910ff60aa07fb054c3fd82a41fec1510ff608907fb04443fd81a21fe9d560ff4e7307fa73583fd394c1fe9c960ff4e3307fa71583fd38443fe99560ff4c5307fa62583fd30cc1fe98560ff4a5307fa52583fd28cc1fe94560ff487307fa43583fd214c1fe90960ff483307fa41583fd10cc1fe88560ff405087fa02443fcbaac1fe5d260ff2e8b07f973983fcb9ac1fe5ca60ff2e4b07f971983fcb8ac1fe5c221ff2cb307f965583fcb14c1fe58960ff2c3307f961583fcaa4c1fe55160ff2a5307f952583fca8cc1fe54560ff286b07f942983fca12c1fe50660ff282b07f921983fc90ac1fe48020ff220087f906d43fc83641fe41b10ff20ca87f906503fc83241fe41910ff20aa07f9054c3fc82a41fe41510ff209107f904843fc82241fe41110ff207087f903443fc292c1fe14560ff043307f821583fc01221fdc5a51fee2d20ff716887fb8b2a3fdc5941fee2b887f715907fb8ac43fdc5541fee2a90ff715443fb8a621fdc5221fee2890ff714443fb89e21fdc4d10fee25887f712443fb10843fd45a51fea2d20ff516887fa8b2a3fd45941fea2b887f515907fa8ac43fd45541fea2a90ff515443fa8a621fd45221fea2890ff514443fa89e21fd44d10fea25887f512443f792e41fbc9520fde49907ef24487f792241fbc8621fde43107ef21083f739621fb88521fdae5887ed25c83f692a41fb49320fda4890fed24483f690c41) else (0x9c37c9fbe2edf014f76b7b73bd8fdeb1cf5137a4c3cfe5e690f2a0790e3c6a9e24cf0a278063be69ddf6ee6576f53b5bdd9e8ec8b75ff3adc5d634eac3752d3a735d2b6e916745b3a081cf14e706734a39769ca88e4b77222b8e99c6b0e2ef7147b8899c3c2e18170833819dbf5adf446f5bb77d1bacedce36e38b6f6db71adb126d503696db3d2d9926c8736229b00cd74c6b5fb5815aaded4eb6a1434f69a6f4d31a694fb48fda3bed164687934249a040cfc067b033c019d40ce2566e2b34bd998ccc5465f132e519668cad4653a327e592fcc91e644431fa58f00c729635bb19158bcac56a62583108d8708c3096142b084d8342c1386055b00317efebf045f372f8157ababcc75e21aef457640ba9c5d07ae5e5720eb8b05c11adea16e5ab6d65b48ad8c56b90b5565a692d18167dcb38e598e2caf164b8b20e58dbac4f161dcb0855800abdf55e04ae995713ab71d5acead075653ab14157bcab6c55862aa8d5450a9c854b42a48d5186a83f53dda9d014daea6655302a96954a8aa4e55239a90054754a34a517528a294478a1ca50b0a844d4142a04a4ff0a7d753da09e4c4eed2755939929c574de9a6da936029a984d0ea671932cc99064c53261192fba97864b9325af52c9695e24ab82541d291893ff49c6a4c25252e922e48e2a4601222e90ae4834a40251f528f64478223afd1cd08e1146e1a356919f48cb54621a2f6916f48b2c456aa298d13e2897644822214d0f4487274324a163d0974841b41b0a0b75047c81a8407ba013cffba7f593f6a9f944fbbe7d493e551f074f6a27af13d3f9e6f0f1f278483bd91dc70ed0c75f03ab19d3c4e8fe740d39a09cb60e4a8719138701c104df566f03373b1b834db486d32364e1b060d7286b1035419a76cd29c68dc343519f08ce6a66b1331b1965cc9de645031dd18cfcc564622e30d5184e0c19e604b2fec97d9cbdb45e682efb175ecba125cb22e1716f14b6ee5b052d52968ccb37059462c6a161acb00457902b9395af8acbc55fe2abd15444a962544829fd14e8ca6aa52fe295394940a40451a2288a942b0a0864fda27ab13bd89d1a4e3626e6935b49a1a4ca4261912f6c97084b36256f92a44948649e324b8923fc9108481223cb91c4c8cfa460b22c8114c089d64494221e90f748730432f216c10a7084ae41f720cb9050081f6409b202f900207f623f6c1f860fab07caa3e101ed80f5647a043c991e0f0edb475f63a891d028e69471e838701bf60dde86e3436cc1b360d8786ba035551a688d13467a432fd19578c888633c313e18780c240603c2f8817940bb205cf42df616c20b424592e2c3715d98ad4c55e62a8115150a74c52e6290a141a89f304ec627031351898c44b7e254412690906047702361118988acc44a621cf10b78848441822073101287ea83e4c1ec60f3c0))) else (if j<6 then (if j<5 then (0xc3217078341608030100050b8482307838160a0480c04503c1a0b04014060200101e0d0642e13090401c0c058200a003450230a8441c0a048200e8341163418070300e052240c050220d04606c320f0682c10060220d04002c1e0d058200a0341004004868321309038180b04015068200182811854220e050241007247a3418070300e050180a042836190b83c1a0b040180800281e0d058200a030080080f068321709848200e0602c1005001a441707034180401d0a8401808b11854220e050241007432150858b8460f0702c140942a1006022c1e0d058200a840180800483c1a0b0401508030080090f0683217098481c0c058210c0542000e220b8581c0d060100701808a1408c2a1107028120803922e1208c1e0e05828120301140f0682c10050180800403c1a0b04014060100101e0d0642e13090401c0c058200a00343c1b0c85024100783416890421c0a0038381a0c0250e050200c0448d0601c0c0381489438180a042c36190783416890421c0c0400162e1208c1e0e0582812884380c04603c1a0b0421c0a030100090f0683213090401c0c05a24108702800e0f06c32170a048200f0682c1005001a1c0d06012050200c0440f468300e0601c0a0301408506c3217078341608030100050b8482307838160a0480c04503c1a0b04014060200101e0d0642e13090401c0c058200a0036eddd768ebb12dd73aeb257529ba575d0aae75f732bb965dc9aee43b71a2b89cdc38ae0e16ffeb7cf5bcb2dd636e48b6efdb54ad98b6c2fb5d15ac32d5476a28b4d6da512d15d6821b3ca59c42cd1965f6b2bdd93bac8d563e6b1a858b32c4b561bbb09bd82aac0715f99af8f57a22bc095d92ae82d7206b7fb5b9dad95d6a7ab4355996ac895623ab015578fab97d5a1eac075591aa8b55202a81d536fa97ed499ea3eb5183a8845425aa06d4fa9a789d3a1a9c054d2da666d31b6981b4bada59dd2b26946749caa4b0d235290a147f0a3c851cc28da14670a2ff516568a4744b1a20050e3a85bb4274a10150642820740919ffdcfe027d8d3e4b9ec8cf45a79253c179dc0cec1a74cf39e39c94ce32670af37dc9ba34db766cc536029acccd4e669a134679a114ce7a66353296991fcc6ca62a530c59817cbe1e5dad2e2e96ba4b332586d2b8e9580ca9425399291b945dca16e4fd327269331c977e4a4b246b91e1c8cb6451d220190bec83e640eb1fcd8fa047b3a3c831dbd8e9cc72d637d31b928d8bc6ade34af198b8c7ac6256303517ba8b8945a822c4b15aa8aa54538628bb13e289af44bd624e3122c88a7442521f7f0efc87214368e19c10c1d85ad42aca144b0974846f421460f77071c83434180a0b210530825ac10ea07a3034d817fc0aa204b501f180d640532016d00207faebfb1dfc3efdbf7eb8bf469f93efc247db53eac1f458f) else (0x88280c05004036190b83c1a0b040180800287a3418070300e050180a0428381a0c0240a040180880f06c3214090401e0d05824100702800e220e46e34190c0120803a180a84308a44218e46e34190c0120803a0d04691488431c8dc6a34190c01208039814090401e0d058240e0500143818aa1469f4e2612a91472281208039c462291086090401d0c05421442200fc7c3d048200e834114401f8f8763a1c8d06632048200e62a1469548a3914090401c91408c2a11070281208039244170b0381a0c0200e0301142912058240f05824100742a00b220f46e33180bc50261187c36190c050241107034160a4421500b9105c1c0d06010074280c04802c50230a8441c0a048200e85401614090401e0d058240e0500141c0d060128802810060240143d1a0c03818070291006028110060b8460f0702c1409442140602401845220e46e351a0c860090401c0a00348a44218e46e351a0c860090401cc220f46e34188c050241187c38190c054241107838160a50882e1607034180401c06022850230a8441c0a048200e4870341804814080301103d1a0c03818070280c0502142e1208c1e0e05828120301141e0d86428120803c1a0b848220e05001c44170b0381a0c0200e0301141c0d06012050200c04406c32170783416080301000503c1a0b04014060200100f0682c10050180400407834190b84c241007030160802800d0f06c3214090401e0d05c24110702800e220b8581c0d060100701808a0e06830090281006022036190b83c1a0b040180800281e0d058200a030100080783416080280c0200203c1a0c85c261208038180b040140069107a37198c05e281308c3e1b0c8602812088381a0b054220b005c50230a8441c0a048200e4870341804814080301103d1a0c03818070280c0502141b0c85c1e0d058200c0400142e1208c1e0e05828120301140f0682c1005018080041107a371a0c050230f87032180a848220f0702c150882c0151408c2a1107028120803921c0d06012050200c0440f468300e0601c0a0301408506c3217078341608030100050b8482307838160a0480c04503c1a0b04014060200102e148a02c15090441286018090260ac52160a04813088280c0481801846170b4381b0d06430098441d0c0301204f0e06c34190c0240d058200c04813046150883814090401d0c8340961c0d06012050200c0481247a3418070300e050180a0441a04c0d8641e0d058200c0441a040058b8482307838160a04a18060240980f0682c1005018090200243419098481c0c058200a8340800c170b4581c0d86832180b8240602305c1c0d868321804c220a0301400c170b4581c0d868321804c220e03011a2e0e06c34190c0260b0401808b1408c2a1107028120803921c0d06012050200c0440f468300e0601c0a0301408506)) else (if j<7 then (0x98481e0e06830170882c00e1607034190c026110701808a0c848200f0682e12088381400587034190c0260b040180890c85c240f0682c110602c10005864240f0682c100581c08005064240f0682c100581c040050642e120803c1c0d058200a002c3217090401e0e0682c140802800c220b0381a0c0200e030112120803c1a0b0481c0a0024381a0c0240a040180880c85c1e0d058200c0400120f0682c10050180800403c1a0b0401406010010190b848200e0602c100500142d0d8642e0f058251085018090060b4361a0c8602e0883a1406024018240c848220f0702c15090441d0a8034361a0c8602e0944016080301200c18864301207838160a444180b04401a3112064240f0702c1509442160702401c311809046190c048220f07034160a44215008090460f0702c140944214060240183112064301208834180b052210a8034461107029128843c1a0b04284611070291288438e341408d128843c1a0b042460180702a1307432150848c0300e054250c854240e0450c0300e052190a841c7a34182b94a2384c1d0c8542163d0e062128642a12070224681c072190a84186018060290c85420e250703418898441506828014230702c14898441506828014230702c148982c11068224460e058291283410e230e268321844c16088341142e078391283410c2607835130882a0d050024480f05a26110541a0a00488c180b0522506821c640e06832108682a0d030028600e0582a108682a0d030028600e0582a11074320d0248c01c0b0521906811c601549848230883a19068128660f06c210d0541a060048c41e0b8421a0a8340c0091808c301106a30160a8441600591060a50e055260f0723519098441cd1f094421c0d8692a9449a3d1c8d464260d058240e0498d0461c4d0541e0e46a320d05821834172943015078391a8c84c0e0460cc4c170a03d1c0d46426110581c0a0070c4481909035180b844160050f4461f0e0643095492451e8e45a2a130682c1207024c62240b8481e8e05a2a130882c0e05003862240c8401e8e05a2a110682c0e03003862240ca6024910682d150882c00c0b8441c8d052210b0381200a0c045200d052210a80202e1207a34168842c0e048028321248034168842a0080c045200c052210a80203c1b0c05c2811080381a0a0401400687836190a048200f0682e12088381400707836190a048200f0682e12088381400707834190b84c241007030160802800d220f46e32188c05c2812890461f0d0643013090441c0d0602c14b83c1a0b04014060100102b14858281208026110743415068240c00f230ec74391c0dc6c098441d0c8341204e211007e3e1e826110741a08a0783416080280c0400205c241183c1c0b050240602285c1c0d868321804c220a0301400c1f8f05e2d110803c1d0d8642f0) else (0x203d0f87032180a848220f0702c148983416088341241e0d8642e140903c1a0b04016088341000f11870321807838160a0480c04586c32170783416080280c04002c36190b83c1a0b04014068280800c1e88c3e1c0c8602a120883c1c0b052250682403c1b0c85c281207834160802a0d0400383c1b0c85c281207834160802a0d04003844200f05c2c1409042110501a0a030038803b17074381a0c8602c15078391283411e3f178883a1b0d0642e160a03c1a898441506828024200e86430170b0481e0b44c220a8341400f1e8c038180702912060281106823036190b83c1a0b04018088341000c1e8b8461f0d0643013090441c0d0602c148941a0920f068321709848200e0602c100541a0800787836180b850220e06828100541a0800711472371a8a02a11048200e8641a04d228e46e35158a42c14090241007434150681802239150842a1409848200f0703419084341506818024371407c2a12088401e0e0582a108682a0d0300446e280f854241107838160a84c220e8641a0500f0502410078341608838150681001a371807c2a120883c1c0b0501a0b0441a04f0f050241007834160803016088340800e1b8a02a120883c1c0b054250c0381204e0a048200f0682c100501c0902003028120803c1a0b040140601001637180a03e15090441e0e058290c83409c1e0a048200f0682c100541a0400607828120803c1a0b040150681001838148802c12088401e0b8421a0a8340c00f1408c2a1107028120803a1906813028120803c1a0b0481c0a8340800c0f05c261208038180b040150681001a1e0a044200e06828100541a0400610c7234190541c090401c91c8d0642b13058280f06824100782c00e200b84a1c0d4240c050240e0458d05c250e0380c05021044170943a1b078361006028120060b8581c0d8681e0e0480c0450b8381b0d03c1a098441406028018340e0602a11078381a0b054220b00345c2c0e06c34190c026110701808c1a08c38150883c1c0b0542611073036140803c1a0b848220e0500162e0e06c34190c0260b0401808b1a0c038180a83c1c0b0541a0b043036170a03c1a0b044180b04001634118702a0f0702c150981c08b0d8501e0d058200b0381000a0d8501e0d058200b0380800a1a0c0461c0c0542611078381a0c05828e0d85c281007834180b0401400586c2e140803c1a0b0401400507432160903c1c0d05c220b002c46150883814090401c80a0401e0d058240e0500121c0d06012050200c0440d0601c0c03814060281090d85c1e0d058200c0400122e1183c1c0b050240602241e0d058200a030100080d85c281007034140802800a220dc6830148902c120782c120803c1600791080230e06212060281207022c88230e8641e0b840180a0480161c0c8601e0b04c220a0301400b1a0703215)))) else (if j<12 then (if j<10 then (if j<9 then (0x450c0300e050180a041c321707834168a04018080028460e058281203010e0f0682d14080280c0400241e0d05a281005018040048c0461808838180b0510190b848200e0602d140802800b0c05c221007034140802800a0782d10850180900385c240f07234160a4421607024018190c04822900682c148842a00b0b8481e8d05a210b0381200a0c849200d05a210a80201e0e05829108501809004864301208a401a0c058291085401844219004a2304a1c0c050240e046110863d1a0c05c2511a250e0602810d2210c5c2511a241087030140900307c391a0c85c2a12884381a0a84c1c0c448210f058026441e8dc68301408c3e1c0c054220e05224108782c013220dc68301408c2a11070281208039a441e8dc68311808c3e1c0c8602a120883c1c0b0522510878341608c1106e34188c0502411854241107838160a04a210f038128441e8dc6831180a048230f87032180a848220f0702c14894421d7249108642200f45e2e1602510878341609038122462210c84401e8ec6e34180a4502411a2510878341608a120862f158a44c24448210f0602c1200711084401e8ec60200f87438190c025108781c0911f8f05e221007436190b824108782c0e0500407e3a198c85e2b130883a1b0b0501e0d448210f058026381a0c46029120803a190b0481e0b448210f0580243d1a0c038180702912870301408611488431c8d064281182410074321508711488431a0ac5226120240e8602a120070b85a2c11870361a0c86012854200c0470b8581c0d060130802a100602801834170a84a210e0682a1307032108602a120081107a341408c3e1c0c054220e054210c05424011170b4581c0d868321804c220e854200c04791068281208c3e1c0c8602a120883c1c0b0542611074321508b0b8581c0d06012050200c0451107a341808c3818070280c050218441a0a048230e0643015090441e0e0582a128642a12070254883d1a0c050241187c38190c054241107838160a4321508a91084401e8b858231007c3a1c0c862128642a1207024c5e2d16088401d0d8642f09840150903814010158a44e22100582812084200c054240e03004088401d8d05c251187438160a83c1c8642a110178ac4c251107436160a03c1b08430150900405224118803a190b0481e0b842180a84801e44170b0381a0c0200e854200c0460a046150883814090401d0c8542182e1208c1e0e0582812854200c046110602e1409448230f868321809848220e06830160a4321508b0f45c2c0e06112060281106822c882e16074361944c200c050220d0500387c2e10870361a0c85c2a140983c1c0d06226110541a0a00a8f43e1c0c8602e15090441e0e05829130882a0d05004c461f0e0643015090441e0e05828130883a0d04887836190b850240f0682c12088381506820) else (0x26110541a0a0070b038190c03c1c0b052260b0441a08d0d8641e0d058200b0441a080058b8461a0c8601e0e05829128341181a0c83c1a0b04015068200141b0c03c1a0b04015068200142c0e268321844c16088341141b0ca61130802c11068280142e0d064300f072250682245a1a0c85c1e0d44c220a8341400c1686c30170782d130882a0d050030381807029120602811068228361907834160803011068200162e11868321807034180b05225068234341907030160802a0d040028361807034140802a0d0400282a110401d0c83408e1409244100743415068180143609848200f070341908434150681801c360a044200f0702c1508434150681801c350a848220f0702c150883a1906813428120783416088381506810016371804c241107838160a4320d02604c240f0682c100541a04005050220f0682c100541a040050d42a930904611074320d02505024910441d0d0541a060050d826120803c1b084341506818018360a044200f05c210d0541a06006054220e050200e8641a0490a0481e0d0581c0a8340800a098481c0c058200a8340800a0a0441c0d050200a8340800a21855260e460241007204c144983d1c0d46024100782c00c1f070348e464240c050240e0458d0389a072300c050210330da681e8e06a321006028120060b8580f0723518090180891303d1c0d4602611050180a0058cc4c1b0c050220e06a30160a844160070b8581c0d868308f4723518098441c06023c64230e054220f07235180b0542611073836140803c1a8c05c24110702800c12870361a0c23d1c8d460260b0401808e1a0c04a1c0c0541e0e46a30160a8341608786c2e1407835180b044180b040018341708c3415078391a8c0582a1303811c1a0a03c1a8c058200b0381000b0d84c1e0d4602c100581c0400586c2e14080381a8c058200a002c66260d864281207035180b8441600688c2a110723014090401c90a0401e0d4602c120702800a0e068308e460240a0401808a1a0c0381807230140602810a0d85c1e0d4602c100602000a1708c1e0e46a30160a0480c04583c1a8c058200a030100090d05c261007030160802800a0d85c281007035180a04014005890249107a38168a048200f0580183d0e0611c8a848180a0481c08b18865300f4702d150803014090030480f4702d140984414060280163112065301248838180b454220b0034882c0e068321847a39168a04c220e03011e19090401e0d05a2a12088381400608c381a0c8611e8e45a2813058200c0470642e1207834168a044180b040018180903c1a0b450200b0381000b0c8441e0d05a28100581c040058c0461808830160a1c3217090401c0d05a28100500164416070341847228100701808b118441c0a048200e3848200f0682d14090381400507034184722812050200c)) else (if j<11 then (0x190903c16890421e0b0028641a0983819084301509002860180883815084301509002860230c0441c0b054250c854240e0468c0461808838160a432150851107a371a0c460291409047098441d0c8542203d0f870321884a190a8481c08b1e07836190bc2610054240e0500306c1e0a048210803015090380c00c1a0702a0f072190a8420661b0a03c1b084301509002862190903c17084301509002860230c044180b052190a842864250d04c1c0d06226110541a0a0068c0461808838160a44c220a8341400d1808c30110702c148941a08a220dc6831180803e1d0e06430098441d06824088401409046200f87438190c2260d058220d0488d84e1409042110501a0a03002c682e0e0541e0e44a0d0448cc4c1b0a03c1a8984415068280183112064240f05a26110541a0a0060c0461808830160a44a0d0450c0461808838160a8421a0a8340c00d220f46e34188c052281007c2c1509046130883a19068150842e168b044211007e120682c100702409e44210ec6e24118803e160a848220682c110681447a1c0c8602c1509046128601c090268f05a1b0c85c2c14094220a03812060070cc4c1b0a03c1b0843415068180183112064240f05c210d0541a060060c04618088381a0b054220b002c883d1b8d062300e8702c150783a1308839e40170b45825110843a1c0d86a130682c1207024488401a0a048230e8702c150783a0d05821e3d1707c38190c0582a0f07426070234782d0f06c32170b0501e0d84c220b03814010188903212078381a0b844160059087a2e168b046200f87438190c4260d058240e0490f05a1e0d8642e160903c17098441607028020361387828120803c1708834160701801c331306c32140903c1a0b844160061107a371a0c052241007432160903c17090441d0a804c5c2c110803a1b0cc2510058240e0480388828118803a190b0481e0b444180b04401e3d0f87032180b858240f05c25108581c090080d038190a8481e0e0682d1085401834180944689438180a042486371a0c046150883814894421e0d05821e441b8c8602811854220e0522510873486371a2c8602811a251087834160868d0600e052250e060281091908c1207432150838b8461c0d06012854200c0451105c1c0d060130742a1006022c863411870300e054260e8642a10c220b858230e0601c0a84a190a8481c08e220c05c2511870300e052190a8430883d17295460983a190a8481c08c218d15ca511c260e8642a10a220b858230e062128642a12070230883417094461c072190a8428882e0e068300742a10060228460e050240e8642a1081708c1c0a04a150803011244180b84a230d0601c0c052190a84343818448180a0441a0880d8653089840180a0441a0a0058b434190b83c1c0d06226110541a0a0070b436180b83c1c0b052) else (0x301400c1f8bc441d0d86832170a43e1a898441506828022200e87036190c05c250f85a26110541a0a00807836190bc3e1b0b8401a088341400d0f06832170843a190b844150682801a1e0d8602e1087436150882a0d050034361987c3617088280d04018016221007836190b050241084414068200c00f170b4581c0d868321804a210f058200c04787034190c02510870180890e068321804a15080301121b0c8602e0984015080301400b1686c32170b050241004c220a03012060078b436190b83c1a098441406028018230702c14090180871808c30110702c140901808a22108803d178b85a2c04a210f0682c100602408842200f476200f87438190c0251087018090170b458230e06c34190c0250a8401808e170b0381a0c02610054200c0500308842200f45c2d1608c401f0e870321804a190a84018094178b45822100783a1b0c85e10054200c05004044200f06c32170b05025088280c0481801e2e0e06c340f0682611050180a0060fc5e220e86c34190b858280f06c220a03014011118601c0b050240602205c2c1288c12870301409038116441a0b84a2344a1c0c050214442008c3818448180a0441a08b180601c0a030140838c0461808838160a03014085110863d1a0c05c2511a250e0602810d229108642200f45e2e168b012884381409038122462210c84401e8ec6e34180a4502411a2510870301408a0f45c2c0e06112060281106822c882e1607436190ba261006028110682801e44211007a2e168b05024118803e1d0e0643089028110682545e2d16088401d0d8651308028110682801e2b1488840160a04a1006028110681801c44170943a1b078361006028120060bc5626128883a1b0b0501e0d840180a04802030118601c0a030140841106e34190c05023048200e8642a10d220dc68300f87030090401d0682304611070281208038e24092441e8e05a28120803c1600608c30110702c14090401c91228c32124883d1c0b45024100782c00e2291086391a0c85023048200e8642a10e229108634158a44c240481d0c0542400e231108642200f476371a0c4602914090460903a190a84508a44218bc562913090120803a180a84801e44211007a3b1b8d062301007c3a1c0c860120803a0d04a0fc7c3d17888401d0d864120803c1506828020391a0c856260b0501e0d048200f05801c3f1d0e46833190bc56261107436160a03c1a090401e0b005460230883814090401c812868260e06224108782c00a11860220e05224108782c00a1808c30110702c14894421e0d05821a2308838160a04a210f0381143011860220e0582912884394421e8b85a2c04a210f0682c1207023488401a0a0482344a210f0682c10c2207c38190c025108781c08a1687836190b824108782c0e0500304c1b0a03c1a890421e0b002848))) else (if j<14 then (if j<13 then (0x2210c84401e8ec6e34188c052281208d128843c1a0b04548842200f476371a0c460200f87438190c025108781c094220f468281187c38180a8441c0a842180a848022441a0a048230e0643015090441e0e0582a128642a12070254883d1a0c050241187c38190c054241107838160a4321508a91084401e8b858281208c401f0e870321884a190a8481c095221007634170a04a241187438160a83c1c8642a1121489046200e8642c120782e108602a120078f43e1c0c8602e15090441e0e05829130882a0d05004c7a230f87032180a848220f0702c148941a090200ec5c1d0e06832180b0541e0e44a0d0478803a1c0c8602e160903c16898441506828020371407c2a12088401e0e0582a108682a0d0300447029100582a12088401e0b8421a0a8340c0101a07030150a0441e0e0682c150882c00e0e8642c140903c1c0d05c220b0030641a09838190843015090028661b0d0501e0e06832108602a120068c84a1a098381a0c44c220a8341400d1a0943815078381a0c44a0d0458cc4c1b0a03c1c0d06226110541a0a0070c0461808838180b051019094401a0c05c220b0024321288030170882c0081808c301107034160a844160058c0461808838160a1c60230c0441c0b054220b0028682e15094421c0d054260e064210c05424010178ac4c251107436160a03c1b08430150900407c2e10870361a0c85c2a140983c1c0d06226110541a0a00a900762e0e870361a0c8602c1507839128341203f178883a1b0d0642e160a03c1a89844150682802419094401e0e0682e110580143011860220e0602c144064251007030170882c0090a04c241187c3617088280d0401801a360a04c2411084200d0501a08030034722a0d0542813090421f0e86c31130843415068240c0141b8a030150a048221087c3a170a44c210d0541a090300502e140943e1b0b8401a0b0441a09030038281287c3617088280c04818016170a04c241087c36170882a0d0481801c170a048221087c36170882a0d0481801c3a1c8e06e36158a42c1409026110743415068240c013168ac521b0c858281244c200d058220d048180222d0d8642e160a04813088280c0481801c3a1586c2c1409848210f86a26108682a0d0481802438148642c150a048221087c2d130843415068240c0130b84c241087432170882a0d0481801a170a044210e86c2a110541a09030036882e1649444200e86c32898401a0b0441a0a0088f85c210e06c34190b84e1f0e86c31130882a0d05004c7a1f0e06c32180b8461f0e85c29130882a0d0500483c1b0c85e1f0d85c200d058220d050038361a0c8621f0d85c220a0301400c0f06c34190b8421f0d85c220a8341400e0f06c32180b8421f0d85c220a8341400e178b64c2210074361944c200d058220d0500405a1b0d064301704c220a0) else (0x3a180a84802444219007e3b1d0e46833192b954a584c220e8602a113220d05224518803a190b0481e0b84c1d0c05424012231108642200f476381b8d062305428e130883a180a8450843e1e8ec74391c0dd429f0f02611074320d0481485e220e86d34160a03c1a098441e0a83414010200fc7c3b1d0d0663257285381b4d026110741a0921007432980b0481e0b04c220f0541a0a00791084401f8f476381a0c4609f4e06530098441d06824c681d0b050240f4703417098441e0b003888401f8ec72381b8d06632188c1389507a3a130883a61a098401c0d0602c1005001418088401c0d058281005001444198c65d2591a241087834100060f872361a0c8632e95496431c8d456270e862241087028015220f46e361a0cc612891c7e39188ac461d0a448210e05002a33188bc562913091120843c180b04001c3f1e0cc622f16888401e0e86c3217048210e0581c0800a0fc7436198c45e2b130883a1b0b0501e0d448210e050028381b0cc6229120803a190b0481e0b448210e0500242f16888401e0e86c3217848200a8481c080080ac5227110803c160a0482008030150903808011178ac4c220e86c2c1407834108602a100078a448200e8642c120782c108602a1000707836190b850240f0682c100541a0800707836190b850240f0682c100541a080070fc5e220e86c34190b858280f06a24100541a080090803a190c05c2c120782d120802a0d04003c3c14090401e0d058200a8340800c1c0a4401609044200f058210c0541a040078f8683319271348e464261107430150870f4683118271308e454261107430150870c04819092441a8c05a2a130883c160071107a37190c460ae54295469f4d261269147230168a84c220eb06424100723016080280091808c30110702c14894421e0d05821a2308838160a04a210f0381143011860220e0582912884394441a0a048230f87032180a848220f0702c14894421e0d05822c1f0e0643015090441e0e05828128843c0e0480c030110702a108602a120050c0461808838160a84a190a8481c08d1808c30110702c148642a10a1e87c38190c054241107838160a84a190a8481c0921a0c038180a83c1c0b052190a843062190c0481e0e0582a108602a120068c0461808838160a44c220a8341400d1808c30110702c148941a08a1a08c381507838160a44a0d0458c448190903c1c0b05226110541a0a0070c0461808838160a8421a0a8340c00d18890321207838160a8421a0a8340c00e1808c301107034160a844160058c448190c048220f07034160a844160070c0461808830160a1c883d1b8d062301187c38190c054241107838160a44a210f0682c118220dc6831180a048230a848220f0702c14094421e070250883d1b8d0623014090461f0e0643015090441e0e05829128843ae46)) else (if j<15 then (0x4791086401f8d066325729547098441d0c05422044218f46831182b94aa384c220e8602a10f1909836140903c1a8c05c26110782c00e220f872371a0cc6431182b954a550a71349549a381a8c84c220eb8682e1308038180b040140050c84a1a098381a0c040140050602e11080381a0a040140050c0461808838160a0401400506c281007836180b448210e05001819090401e0d05c2912084381400607836190b850240f0682c120843816070200201b0a0401e0d05a24108702800b0c848200f0682d12084381400587836190b850240f0682c10054240e04003c3c14090401e0d058200c054240e020038361407834160843015080028321207834160843015080028361407834160802a0d040028321207834160802a0d040028321207834160802a0d020028883318ab94aa3848220e8602a10c0a0481e0d058220e0541a040058e46e3318a5526910441d0c8340981b0a0401e0d4602e1208838140060f872361a0c862ae55295429c4d255268e4642411074c32120803c1a0b45424110702800c220f46e361a0cc60a851a7d38984aa451c8a848220e98c04618088381a0b052210a802c8834190c14aa3048200e8602a10c13051260f4703518090401e0b003086391a8d06430552952a93472301208039e24092441e8e05a28120803c1600611086371a8d064305428d2a9147228120803a0320d8501e8e06a321307430150900347c391a0cc64ae52a85389a4aa4d1c8c84c220e8602a11418064240f4702d150983a180a84801a441e8dc68311828d3e9c4c255228e4542611074301508a050249108026110743415068240c00d1c8dc6c9549a4420098441d0c8341204e130501e8e06a30130883c150682801a391a0cc64aa52a55268e06a30130883a0d048090240f4702d14098441e0a8341400d220dc6831182a1469548a38168a04c220e8341223012064249107834168a84c220f05801c441e8dc6832188c150a34fa71309548a38168a84c220ea06c281007035180b040140050d038190a8481e0e4602c1005001848220fc7438198c6120883a180a84343c1b0c85c28120783416090441c0a834100101f8f07438198c4120883a0d04587828120803c1a0b0441c0a8340800d1d0e06c33188220e8641a04a0d850200f0682e1208838140058fc74381b0cc6431848220e506424100783417090441c0a002c883f1c0d86833188c2120883963011860220e058287229108634158a44c240481d0c0542400e2291086391b8d06430048200e8602a10e1c8d0642b13058280f06824100782c00e218e46a34190c012080392441b8d0602912058240f05824100782c00f2210c6e351a0c860090401ca178b5582210074361904c1c0a8441a0a00791084401f8f87aae560261107430150883412034178ac4ca51107436160a03c1b098) else (if j<16 then (0x42a10a220b0502411870308982c110682308e2e168b0421f8481a0b0401c09026910682812890461c0741a0b042c5c2d1608c381884c1609038116c31a0b854251243a18890421d0c0542400f2230c84401e8b8471c8c0250e854240e047b0c5e2d1309237198b824108702a1207028020c3178ac4c251243e1a890421d0c0542400f2230c682913090470f85a241087430150900407a2e0e06112878341608834116441706c32890421e0d058220d0500348842200f6461c0c2250f058220d0468bc3619448210f058220d05002c44200f06c331489441120843c14068280c01010074381b0c8621f0b448210f0541a0a0078d96a221007a2e14090210f0501c0903003c8833590b84a0f06a2410878341609003866b2178ac4c0f06a241087834160900386833590742c148903c1c0d85a24108782c01018ac052240782d120843c1a0b04801a31580803a198b83c16090421e0b0381400f18ac03a160903c1d0d05a24108782c00e2210c7a2e160944609438180a0481c08e1e8bc5aac0f87036188742a10054220d05004158230f870321887428130742a110682387a2c0e0621d0a448180a0441a08c1e8bc5cac1187c381a0c8621d0a44a150883412244211007b3056070300983a150883411c3d17ab85aac0d864130883815088341400f220b858230e0611206028110682305aac110803c1b0cc522510840150803414060089005cac0e8703418872250a8441a08d16ab0401d0e06c321887c2e10054220d05004044200f45c2812842180a8401c09030038682b132941e0d84c1d0c0542400c1a0994a1c0dc602a0e06c2a108602a120078d05ca5118702a0f0742a12854240e0470d05e2b132941e0d84c220e8602a12007110682e1288c380e030140851005ca50e872300e84a1509038118265287437190b03c1c0d85c210c0542400f14891461c0c03c170984015090381400e1a091461c0c8541d0c05c210c0542400e220d052245183c17098441d0c0542400e1228c401d0cc5c1e0b84015090381400e1228c3a190b03c1d0d05c210c0542400e1608c381a0c8621d0a04a150803011a2c0e068321804a15080301143611284409f0f06c3214094220e8682a0d04818024221006c3214094200d058220d0481801c401748c3a1c4d03913058220d0461103a194c03c170883416088341400d220f4401d4e065300f05826110782a0d050040401d0ca601e0b84416088341400c1a0ca60261288c381a8c0541e0e064290c854222440e8641e8e0682e110682c12006110681d0b254281207a381a0b84c220f0580201d0c8581e8e0682e110682c120060a0461c0c8601c0a84a15090381183d1187c38190c038150942a12070234683011870301507838148642a10c12c8c1e0e462260b0441a08a221007e3e1ea9546098441d0c054220d) else (0x400e068310e44a190a8441a08b20072300e84a190a8481c08a1648c38190c03913058220d0458f4381884a190a8481c0891a0701c8642a1061408c389a0c86113058220d0458d1642811871341507839190682c10d1e8b0461f0e064308e454260b0481c08e1e8b94a238e4601287432150903811a46220b2461c4d064308943c160883411c230e26830890301408834114345908c389a072300c0502141c0d06012854200c0440d04b230e0541e0e462260b0441a08d1e870300e054250c854240e0458d0601c0c038148642a1092490c7a2e168b0128782c120702307a2c1187c38190c4250a8481c08c1a094461c0a83c1c86))))))
def genIndex9 (j : Nat) : Nat := if 7 ≤ j then 0 else (if j<3 then (if j<1 then (0xbef000f000112fbd609b43d375f00022ba101060dc30084510b18422b6d0a363d40473a2ffe400e013b5dcb4e451e041fa310d45b0fc06f000d2537b12f346dc7aa4f3208aed62f2379c5bf0001496c219c069818e2053543003104511b3cafbd3b181b14a84153a93eafdab8a5d046cacb4f4d21d932c02bc1b6af000f000b369f000f000f000d31ef000c5abd559f0004363f5a0f00062c62d2bb088f000f000f000f000f5e3f2e2f000e485f0009398f3fbf000f000f000f000e583f000010cf000c3b5051ff000f000cb05f000e23b550cf000f0005171dce3f000f000f000d19ff0005390a529631df000759bf000f0003d191be6b1ccb28bf000f000f0f4ac5e40ccf000b1af9003f00060d6ecb8b48101c7ec5ff0009148f000c0fff000f00052dff381f000f00020fdf000f000a06ff000cc656596919aeb7fa460f0006dadb3bca17a80986c9130dbfa1c50bec318a230a29af000e4a6f000c0ec53c5d20bb29cf46702f4220f020df0000ce8f25ee2742b341049fd0d75a4606dd1497360a36a10aaf000b1133344f000809ff000ebd2c0a5db5cc0a1f000f000f000f0007bcc54918203f000f38ff000d1e3f000b9c8a469a5c4103fb01af0002cb53cabd0d2e417550af0000251fd16d1047b1b93b7f0006373517845930cbbf000853733e74dabf000d1873313310a41daf1170017f000c122f000f00054ccf0005463007be5b6f000f000c14c2b6103bbc0440140f000034ca49ef000f22a337f130f824ac0fea3ecf00085c9edc90592b3ed3285f000b52bf00081e7b48d0083f000f000f0004c58333d342841b3b43672cf09bc0400a8302ac9924820080025c014000ca82327c9820208413620000a0814a03140412004249130c08086000c48c000048e6c78d010a042800c0010602300013e0c001020878402003810c44183000c222261000008008860e0418716a408300881011608485020098804241141470e000e00193061420a0404901024c4271014c000210a241400001080998700046800090609061ca8810141030800089080800016242860264702060c6040a0410100200800600300000018308084b6000810016001381600384045c501060408a0618299020c6800030206006c20e0a100020c000850a1c0000264285005c003002438a16d82000a18208022448100509000020102180001600ccb8b0604012000451a00347830214085004cc022a00000000c08308380010808080024c00402007060600c05040008414080880000110020000204003030e00a05042c10102001011004b010200084360c3800024004280419b00082009a3429606046180e0c00014200021c1c280023028408001030c0000b020060e06181060a18180000c200205c000200c481106c38210280011418002021c08000107034c28201) else (if j<2 then (0xa18643dea9b7e3c8b42de9e7f000f000ddea746cf000d13af000c52df000f000f000f000b40f63a0f000f000f0004296f000f0008295f000f000f000bac8f000f000f000f000e0bd1534f0004cb1631af00085b2f000735310c2813dc1d7f0000cede4747081d5d831c4b44da4a0f000f0001dd354cff000cc2af000f000c1cfb0d511b4322da070428f5a38b1fd03c1f000d425d5a8f000f000c4daf22733ea6b89604b4b8085e7f9c3034b805271d1026f91ad20fb7c0d546bacb7856074c4e0e0e9a919ad600084c3f494a03ad034ccba128720c4504cf0000b0c0539f000b9cb2b23f000d004b333f000110694e61de319c9f000f0008aa832d854acf000f00044dee0190989f1a3bb69f0003416f000b2ad60f1f000f000f000fb31d2abb131f000e2527276f0007136cd8b81654b6d41a18451b348123cf00081d4c53fa18b6055f000acb98111b351f000f00024baf0004137f000f0003a8fe073f000f000447ff000f000f0002b256343f000f000f000f00051abf2c9031bf00002c53547f000f000f0003130421c501163c4f317f00081f1a2c1cdccf000d915f000b45af000692661e1f00065ccf000a05ed2a9f000f000cb83f000f00015d6f000d08424abf00070b0f000d4d3634ff00062d4f000c55785b1f000a0ebd41e326e12403255b2e8f000f000f000baf324c981938144e312d022a029f0006138acd5f0008578f808f00091180b0af000f000f000f000a1fe9c98f000f000f000b1bccc03f000f2576d27ab06f0008ce222b0711f23b96495053ef000f00094f745ad2293f9a7f000936fc5641bbf3d8a2021f000e116f000240abaab99d4b52e8229d3f5f000f000f000f000f00025d1f000f000f000f000f000f000f000820ce12cf0003518f000f00003ddf000f0008047a079cabdf000b38bf000f0007384f000f000f000f000e2dcf000f000f000f0007be5f000f0000514f000a4f633e29aaa43b3646ff000c51bf000f000f000b41af000f000f0007d85f000d5c5f000f000f0000b3651b8f311f0003291f288f00023ad622c141f8283f000f00011c3f000f00020607441f000418df000d426f000d1d68407bd14f00079cd7c86f00095dedb99f000c2ce24c0f000ed1df000f0009bfff0003109f0004597f0005364f000f000f000f0006324f0002143132df000003e4057e47af000f000f000843d0a40f000e1a6e126f000c442f00015ebb53ba0fa83d8819d62b7f0008a827934e1a7c09ef48fe28ef000f000f00045bef000b31cf00084fcba8ad3cdf0000133620ad33bf000e1e562c8da24f000a050f000f00003681ac6f000f000bc9ff000f0003065824d652fec64d4eb947cf00001b6e4a1f000135831a8f1d5f391b1a2d49fc4c5f0009b28f0005c0c1371b982699e41a405d4651db1df958973beb4b712) else (0x710b63cee0b7e38269da1453f000f27af000f000f00002f9f437a56c5298f03c30bc5456f000a39720ef40f78bc8f000d3aba9a3b0c71142f000f000f000f000f000f141f000f000f000a3d7f0007bb5f000f000f000a263c3d3f000f000f0005236f000c3a1f57dc04f02c4f000f000425813401462f000b15da3f0b2c35dc1032254edf146f000f0007d08417cf000f00011ef22a8bb2a90ab45bb14cacc76f00081ba444af0002b7ef00032d70cebf00005dbd2b49bc102c08544516744e5f000f000dd40804580f8114bfc4ba38664bc301e31dbca90c01fc245f000549c7aad35aee1f411ac427715775bb69105f000356dabcf0b72f000f00091ecf09623809b2c7bd0f0000d1cd3ba73b64226f000f0002bfb802fd4e9b4b2d001a194f0003552d23480e51c7473dff000f00092d012eae05478dc254ff000f000d49bcd135b35f000e470a2e9116e54710d95105d85e8b2d9e161f000f0007576a169b461b56904d9934a55c6f00003f8c41090580b3e7374f000c42a123a1573f0002c53a176f000f000f000e06c8444c26afb4fe307f00042398294e551730232c262db2a8ca3b09c55f102f000f0002cb4305af00062ccd01bf0000101e1ddd3d9db16f0000517f000927cf000e4e372247571b392ad4ec3eeadb9f000f000a0cf7b2f75ac6515e5e95195540ca22134febc9cf000897cf3ae4a2fb158f0009362f00074d6f000f000f000f000103bf000f2387b9bdab9f000f000f000f000f000f000f000f000f000f00015dff000f0005438f000156ac28400e6f000704ef000fcd6d454c55cf000f000f0007188f000f000f000e91df000f0004862f000d4a3f000f0004ba6e290f000f000f000027d659ef000f000510e1395f0009123f0009418f000f000837af000b3dc926160c1f000a22ff000353cf0002ce7f00025cdf000cd9f14eef000d98ef00072e512440574b40bf00084f563f1c170f000f000f000b4aa9497715015c7f000ec8894dd80dfdc7bf000db95cb209359c1c5733ed4a4a34e544b34fd630045e6a11b94a78d28f35c53c6bce40506b02594e0e3f644d1847790374daf40a0f000f000c44f2233f000f000436b010030b6f108f0009a8df00090b5c2e341bb7ac7f0c9548ac58ff000c043b30ec13f955f1dbdf000f000f0005c57f000519051fcf000f000f000c9a8b2ddf000f00031b7f00064f0e555f000f000f4b1c13bf000f000f0004097f000f00065840145f000b49ae5032d1f82bbf3c2cd653d89c58bc50753d01566427bb4553264f0004988f000f000f0006db2f25d2157f000f000f000d338f00000c629ac0b8bb023b254f000e28cf00072bff000f000f000452791ff50e8342ff000f500f000f000e5e5852523a8f0a8109cd095e4689207c1e2a0750329f00031e4c23fe0096aa264c2351ef0))) else (if j<5 then (if j<4 then (0x65d5d380665cf0155d13cf745ef00040fc03c7f0005b4a7159106252ace354bc63f03180058536f00040b8f000f000f000c53ab24805d2e4404d58f15e1af9f000f08052fa3480f000f000a090a2f505b9d45de28a759540aea26984cecd5de4a9c4f15535f000a22ef2f6138d342bb52af00083394b5020a932a072d3f0006c90f000f000549979587366f000535ff000dbad85b7a41db4a56314f000f00062789532a18c8bfcf1f02579f00073b2acb6c14f5192730520a270f5f0008562fce921996859f000c0272272007d4198807c1452ac5d437cd47251b5f35af000f00005a5f1e8b2e13d76bb67cbf8e32bf0007331e5cff000f000b0ea6512135b59a43482c3fa3561f000f000f030cb260204b4e843da31a573087519847ef000f000f000836d94061202f00095c892a18d71f000cb869419f000f000a5cef00012b8c2677316a124d1eef000705b32bdf000f000e4669082f00010c560b9659c609bf000848369a5e26c9993736ef000f0004282f000d0ee2a41f02ef000f000f000f000f000bc8ff000f000f000a04a85b3d2e45cd7f0001042953033dba31f717333a2dd4684c7c3d6305cd304639af000d2b2acee443c7da3f000f0006522d08cf000f000f000946e34b8d523023df000f000640de5635c7f20da209904dc7015821432683aafbb4484b4a4e1f08f33b4e5a1b0b3f0006345f00072eeb0e1f0003222f000e02b8ce1f000550df000f121f1771bedf000643ab1603071c3673b2d5c4d35e140721ccec1b231fbf000f000c4bdc36cf00043f3f000f000503812a5114ef0008ce6f000f0008914f00012b3f000f0005151f00061d0ecb33b24498bc446f000b1cbf0009cd355d0b06b23d1f000f00082dac0b1a501f00061b0c077e5ca9378f0004266f000f000f0005de2f000f000f521f000646dfa96f000350bf000f000d59af000f000f0008b5214987303f000a3651bf470e2a5a2f000a046333f5992124cf000f000b97bf00073acd54c6912e37e2c8ef1d8cb4df00022ec038cf000d0264292f000212df0006568f000c516210384354d44b2edf575b286b58c5012119e3342f000f000051c158ebcdc63c930de641c6091839ff000e21ef00051a0102ce0244a89027f5260a29d5323647943cc6c7e3d183175f000f00080357c4af000b1f2816bf0001259fcadf000f0002a948414f000f000f0005250f00024432326c0adf000f0004d456168d334f000f00052c7e10f5999f000f000f0003dd031ca01c8f000f0008464f00093a6f000f000f0005429b39cf0003509f000101c645bf000f000f000dd2ef0001590f000f000f0005528f000f000621ff000f0007201f000f00062d6f0002129f000340e906af000f000f000f000a1cdd5581b08f0004336a542f4c8f000907e43e3f000c1f655aff411f000ed03f0) else (0xe3e9f000f000fdb1f4ff312ef000646af000f000f000fb30ab51f000f3a305bfb243f000f000e061b35da427bbb78a8530512379404020678c49e388f00055b5f000f000f000c08663aaf000f000f00025aa1556f00073eb348642cacdaac524cbf7b45079804540253d6d4dd280f000f000f000f000f000f0007275c020f000511443e1216d74b5f000248e807a94e2fba392230b581531a49df000d3a5f00088fcd3bd516c54cb450e1a92023ef000b5e299ae21967591e249a25b657f0cea64d75d5f427e9d93a54af0000172f0001064454655c1656bf000c2b96bc3f000e3f2b38aa9aae5eca24fda99b5ddc5a9a580dc0ef000f0001174f0009c5cf000f0008c2be315f5dab19bf00014f8f00080d14b2e8217f000f000042e4513700ef000f000e036bc8089eaf9e1ea838b3af000f0009ab6f0005585e4fba981239ee2157408f347f000f000f000f000f000f000720ef00034dbbd7ac11cb50ff000f000f000d4122b1493a9b1123b5a80e965cb31e970ce70e4e3198107211da9ce0b4cf000f2b53c4c1449f000f000d59f80166c93f00050dd95b4f1def000c21af000858df000f000f000f000f000f24bf000f000e032f00048398a9b917e34d2f00024f2b0f3f00031e6700ff321a4faf000f0009d074361f000bd7720d0730b41d29376f0005156221b83f9357b312ae9c7d1d90cfefc60f000f0000a86f0008a8ee487d0aff0008211f000f000f0003d94f000c183601df000f00055531991f00022f8b231f000f0001420ed3ef0003152f0002cdd1a314c04aaecf000e4769210943f34d0803964c135a7f00070859aac38dde27061c1d4c60132e5e40a3af000e11ac586554873e54147195762eb22af6b0bf9352d98f0003b49d598a2f73cb0c55ae115b0bfe34df000f0006218b281b9d824882543f000b0ed35d50306e44ccc2795658068d402759d95d721aa717b0ac51c9bb2352434434905d9d1f375265dae8545e0cb608df000f000f000f000bd7ef0000493743bf0001974f000e15b14cded0e633c48f6b0d8417ff000406e104d499cf000f0009028f000f000f000f000f000f000a1aef000f000137dc5bcb9721520141bf000997339a2f00055a6845863e8f000f000f000c18af000f000f000f000f000948bf000c4a2f000f00019abf00023d5f000615ff000014d21f9f000b212199df00090b4f0004d29f000c9dbf000f22522ae3d25f00044eff2735372f000f0009383f000db5f83fcf000e2000cecf0004a9700b2919165411a986aa1954df000f000dc56cb3b317da4b3f0004ba8f000f000c29ff0005ce02431456fd25c51eaf000dc9af000f0002401219ca0a7e0f2e08723a702a714b0bbc01d63f000e265a30d8d2281c20911f00059c10c69c4d52d80db9cf000a16ff000f000f000f000f000f355933744)) else (if j<6 then (0x169155a51a5399ab216247f000edb0337bf00042562422025fd1f7f000f0f07a2854e70abca52c4c4ea209dc94f000f000f000f0008350f000f000f00079a029d3f0001377f00090c0f0001c72f000cd11000b818fcb296093f00051280d1ef279f2f164a8fd881328f000adac91cea39b400df0009489f000639d4492b432f0008357f000f3f485a3a594f000f0007389ac9994332b2bf58a83cb612b4d12f000f4ad52d15db79189f000f00072cdcab4f000d006f0004587f000f000f000f000f000f000f00031ed3b0442a6f000f000f000f000dda1922bf000b2e7d3b13d6c203df000f00009ccf000d0f630740bb0f000f000f000f000f000a0d3f000f00031be25c0f000e35ef000f309f000f000f000f0002289f000f000d3bf82de516ab0c8598d5154f3351de1bb3ff000c02a94215139455bd861f000a0c3b44ea0d44424f000f0006330f000f000f000f000599792d53af8f0005396e4846439f0009413f00014afb162732e745961809502f000424ef000f000f000b990f000728df000f000047bc092a54bd1b1f2321508a1ebb2f0500cf0000b2790baf000843e9163c3e401bdf000f000f0000076f000b5bd91c6f000f000f000a3e6545c23c364bb5994e1858c95f57c5549915ca1c0f000f000d2201271f000a17910e3f000148cc47d22a4f000f000f000f0004d50d1f8002df000f000430cf000ec02f000f000f00044bf154ef0001242a00234bef0001125f000233a31f53505f000f00040acecb2b394f00033b8f000ebeef0002907f000f000d4ea4041111083d2f000bd2a83709ab842a305704387f0007b96eb60f000f000f000f000b4b6f000f00094230588b2e0c356815af1c91d2013c0f000a134f000a2d2457ef000c241a4f9f00af0e7f000f1b9f00059c4f000f000f000832ff000094a80787447f000844853fd805fc1531059a12781bf1213908eb327c404f0009d26f0006572f000f000f000298ffc7ddd0cf000f000fd68e872f000f000f000f000f000f000f000f32ab089f000e405bc6bf000b0cdf2fb257af000e3feab85f299d208955e8056053830d70d97f000f38500a67164a567e07ff00080d9f000d8714197f000f0006007f000f000f000f00072cb3599f000f0006ca612f303e0c06372f2f00090caf0004409711e035285baf000f000f000f0007393d38e05b8811900334b785478f000f0009120f00075ea5d6af0002d8df000f0005475f000f000ab9eb42c81d3329ef000f00090a4229b05e0432083255dd2026df000e2eff000f3411533f000dda603aff00073f782a2a3a48d5aa403f000d135f000f00074dff000b2467490d5823ca0f26b10bbb048d25aca9111a9c56e745f15c3c332609de2b1c4d883eff000b08bf000f0008297409a6182f228f00002fcf000f000f000f000f0001995f0) else (0x90187bfef00044ec82fe3445f0001094dd8394aee2e66550f30a1c85fd544c6225819bfa613c6205d206f000f000f00023fff00082fdf0f94301d2aaf000f0001bb1f000d5c244d4455451dc2ceff000f000f000f0007ce5f000c16624b9f000f000f000f0009504f000713ef0005b87f000da9af000f000d014a262f0005457ca95bb4b62))))
def genData10 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x22a2219c9b9a9a1918048403988a88726e6a68646012100e0a006a21712918483028201811488865c584a460c0a084a2171612918403028200145c5a5838363432302e1206046170e0d8d0c8c048402818100187c7268645c544a423836342a28261e1c1a18100a00aa21e9b9a1814118f8e0c8c0a8908878705850402802a5c5a58383634323012100e06046a21b9a181412118f8e0c8c0a890887870585048403aa3c36322824201e1a1612100e0a007170e0d8d0c8c048282018116887a6e686260463e3832302a24221e1c16140c0a08a8f0d8c8b8a0907868584030282001c886e6862605048463832302a24221e1c1614120604a8d8c8a09078685840281810018363228241e1a16100a0602006221e9b9a18981412118f8e0c8c0a890887870585283c36322e2824201e1a16100a0068f0d8c8b8a09080786858402801a84807e7c7a12100e06045232221201e9d9c1b9a18980484039c7e74706c666212100e0a00597971696048302820181148c88525048460c0a08497969594931204030282001684807a403e3a38323012060461f9e179691100f0e8d8c8b8484028181002274706c56524e44403c2c282420100c0a0602009a01d9a0e8e0b0a8787127e74665e564c443a362c281e1a100a0081c189492100e8c8b0907858402801c885c58383430100e0604514118a888705048403922824201e1a16120e0a0050e0d0c0482820181107a686038301c140c0a0850d8c8b87868584030200145c48461e1c161412060450786858402818100101e1a16100a0602004221e9b99189817141292118f8d0c8c09890887068605852e3c34322e2624201c1816100a0068f0d8c0b8a08880706850402801a12100e0a0028484038735c9774a624951f48c744a20f4fcc7af3ac1c74ddc69732e1814ba459f2a614549bc4b323c112483c3f71e40e5469c2ff16c0a544b422f104077437418f0b204e422c0f304a017404c00f0003ff61ffd83ff54ffd47ff50ffd07ff40ffc83ff10ff993fe61ff983fe54ff947fe50ff907fe40ff8c3fe21ff883fe10ff593fd61ff583fd54ff547fd50ff507fd40ff4c3fd21ff483fd10ff193fc61ff183fc54ff147fc50ff107fc40ff0c3fc21ff083fc10fe983f960)
def genIndex10 (j : Nat) : Nat := if 4 ≤ j then 0 else (if j<2 then (if j<1 then (0xde001716502320cd8151136bc70dd16806d539f8005cb2f92d75a20129e278a2e516c950f001f72ec157800e262f2ed0c3bde90359e002aa0718d414483fab2498aed3c9e003038914751276762a2a530e4349c56a55e58657c60f801446f0ccf44ca0b68f0d0f50e43e001d664ad2d35ac2790c238524377e003c007800e567da546f828e4523097824e4818343dbe003c002096f001b70bc000ac180ee4a534af78003da04227c007800a08329898307800209ea1e7891000de91104a7c0048453214438d8440240f001c68e132623ff001e00157c994c73cbb25d836c813b906abc8065417e7a000b2bd1a5cb64c344522c7c78fca47a0142447229d85026607c00585bf0fe8bd70bd780050d3a5a7c0010a175388c43c000639f001e45b00d7800f632080bc000aaff000c39fc004936f001e003c0020d4f000228d824f800f001e003c007800ec3a0217c0078004bd1189bc00526e15e7e003c005e33e5ab19748eadafb755bcb9180a780061fbe00152cf82490abe003c0068a5548fc8e473d7311f001e003856f800505dc002d427f09eddcb2abc0078003167861ad079e37bd5c271006faeabf275f8f3c00695f646a82d7c007800b361b1af1397800a3b2608b90bf800f001e00246bf800825be001913802513d148f04a9f800fdb1e0033177800f000ca5a9077a0af0003247c0010bf26424375e37f800f000633bc004847f0018737c007f0ba2f7063b69b914310b5e25003eaa3609f7e000f75a2abf000ca33c003a83f001382bc004a9045d821bbc007800f001e002a3b1282f001e00213fe10655480207c00590960ade000528f80043c5e000b6ee8212251e001f211a61f4779797831e87ba3e029c22ea7800104fe002cf568684c49e003c9ca9dc824167058195e059171e00384c7800cbced1b9d648a5790d7e003c00623ae30be003c0078000533b1438d0780043f7e0028457528f001e003c007800f001a48fc0060b9f000cc5fc0001dd13f5073b083861b63af0357773f800ba59e003c0059681249e00385e11cf43efe001118665ff001e000081c1c30e0f65d2968d29ed931e310b18faf6b4ec26c58fb3715d47c664e44ff80063a86123c001e43e89012c340190c3009138145380014599085441110dc78b060c00a0014090003868d4a001811c140a112501800a00380060490700e050402089020a80105100020402141170e0040302181000c04a84062c0850004100103800d00103040038001022c00300000082e01d0c0000215024509a0a08100201c2881a00f820200201280848a042450a52084840e0000006101010c0008806043170a0008012200910a0870304001001010002062008b00184820018300101000014340011a24795081c00a000c5820c0c1041e100110044102000c00106000840c080830008010) else (0xce34f000a20fc000ad7f001e002ef1212cf001590381c2997f0018c4bc0078008b54c55bc00780023d9e0022c37800f0001bb08a778003153db0bc006073f5cde000316f800f001e001efe6a9ff0012c8bc007800f000874f0b878006514251bc003d41f001e001970f800f001e003c007800f001e003c00780034d30015d586b09f001862902eeae36367e003c00780051d9f4aa00cf800a2ed762f78332319544ec4fc006a45f001e003c00504d24d414e7c005037f0012c73c005a5df001e0025429499f001e001527f800f001e003c00265cd005e0030f708c7f000c62fc007800f001e00198fc12f4d54411bc004e38022060d68367800f001e003c007800f00100f85127800dbc82b17c007800528402d3102b8769c8e8404d083722209d177b0b251e751d14047d83f80081bd436dd807800f0004bbc4ccf800d17de00013b9030f0011b4950d780001d5e71ff11a2e9e5a9cc2943aea48f001c54bc006dc652ebe001d3df80015c1e003c007800f00067318b1d145b1b428bfc00262105b478abc0019cbf001a5b7c007ca6f001e003c00780035b3e00062d5977fd15e003c0038e0f000ea9b721992ed242694bc004a95f000214e96e7800f00183fc47c9260f00029fad33cab813d7e423c0001aaf00157d296df8003323e003c007800c8f464d3c00714df0012961c5578004423e00244dee35f00129e2c3102ead1c4ea6fc005add5225fb7bc007800113be000920b09cf0008783c007ac8c32ad1a7c007800bc4e4c5aac538cd92f3e0034c17800f00000ad9711a2232cc0b2c8487800437bc0b20e3781ee57ac0800ed2806f000877fc001ea9f001e0037278a6ff000d857c001f05f00007c6f072e2b04e3e003c001a7cf001e001c1b2851f49de00018a42c3f000ba1ad043308f001e0006f8f800d2a3e003c001287a5dbe00392d2e6ed4d941f3c0078008457e0014bea843e4a1600e49ae1492b3b0a3ac7b4a067c384303c007800f001e00308dc89791efa933d31d1138277e00001d806fa34d245111ba1d1524a441709c7800f00063e9ae4a15cf001e0020597800f635e0016757800035143c7479f800f001e003c0020d0f001e003c00780051dce5118c60243f631387e9607800f001e003c007800f0011bab546f800f001aa5fc0052ffa5bc0a47472d834f535e003095f6e8f5133bf7c0062a5323c92080768f0af00044fe8b28018402a3a3988fd1883d67a02017f420de2a98878af9a086023209e50dafda6d019481d34b29896bf4ec07b8bf800333a0190366a9f362e468710faf800f0012973c007800f0000507c0078004616042f51461b945cba99b338a2122e3546d102f21d045bfe7d24c01f08f001664bc0034abd4468882f81e704f000401e10a90e9a4fbe001f1470c1f001e001cbe30b6a0b3e433c0045c5027)) else (if j<3 then (0x5f6c0fcfc69be6dade66ef1d3acf542889adf69b25f717b829c86491a1a426243518f6a4df000cac88f7f800f001e0034207800f001e003055f800e10918fd5829625f0006bebc00111563a5982fc007800e03b6950d54f800729fe0cfc0029b8f001e003cadc5e6ecc6617c10b5cd1632c87fd300f8006ddbe0024b57800f001ea83c0032b4ca2afbfd84cae463959e00181490f2a196f583c007800d265e002025e8c6f000e5831638e8f019fe76fc0005c1c459e003c0078efa2d92825d1986ce23f8ac8155bbe73f00031a94fccaaef000837134b90b7f0016132949f895f29468a6c688930f0008348110f8000c330363c0065dff000cb3a0f3696f55d7e003c005072f001e003d56603da4cbe9a3c007800f001e003b44a0d3f000c0289235b06e5dde003c004232f001e003c007800f00062c3c007800f001e003c007800f001e00050022015328a2925788a4bf395e003c00291ad4549883c007800f0000643c0078006de24173c0078004576a4cfc007800f001e002857f800e33d0283c001067a163e003c007800f001e003c00619f603e49d3c0072b1322fe003c00780030b1cae8061b839a24d6184573d0f0a3fbe000462f80000d46663c0000f4f0018aaaf6bf800f000975fc004d774619d86007df800f0005aa014369ab05d1a013f7f02b51255cafbe0d9891161ea5fdc3a2880445c0586422072051c2a43d875a70104bc9525c45c801862a459e41fba1de1b2a1ebc002685cc2de00085d7800f001e003c007800ea02b914ce1104a5417e003c00408f22b1e003c00097104f5e003c0022f89353e003c007800f001e0006318afcf001e00289e9d7842b2221fc007800f00073fc8ef780021ade003c007800a3446575cdb7800f49247a48b112f4121de0010a5c104f001266bc007800793d78be8e07800bdb3e003d8ea173f001e003c00598f2bd4c69fc007800f00158518386e36f001e003c00780063c7ca9f0d978005a5678124e2e80ff001e003c007800f00146ebc007800f001e00104920a8a1357abe163419cc3fc290bc007800a02c5acac88a10094eb692a0de78001bd64a8fc000aa1e44be003c00420cf001e003c0040096431e003c00780012dde00310df800f001e003c007800f0000c371547800904c42b3c007800f001e00197bf800c89a26ffc00387860af72a008e52c455a63904c8e9842a17746dd55fc137b5302b0b0e44ad083ade0017787800f28165e303f78003079e003c0042f0434b6bf7c007800843f785fc003ad6f000294d5407800f489980c5025031ec53b8cb873331b35258556b39363ef000e40bc0078009510d921d5c996bf4aa430ac53025b202fc867c000ad8e60400a3c005127f00054a774a7a8fc2ae7273c007800f407eb34224fab65074708392b78007017e000cd7f800f001e00225) else (0x501c983ec9e7800703906b891c20c8f00167c8a3af8109c89e233f112e6f9609b87844175b030)))
def genData11 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def genIndex11 (j : Nat) : Nat := if 1 ≤ j then 0 else (0xc892078050de5f4f44b73be03c049ff01993c0780991e03c0291f01e03c0287b0adad07780657e00b1780f01169aeaeef01e03c0795f85e03c0780f0040bc0780407e0371f80f01c23c02ceb4d8a676f80f01203c0780f01e03c06ac52c29fc0780f01e03c0780f5d95bc0099e82549f28a18c1b1bc0654f0046e2e124b47436a4fde5c3e0074ed8050e6bc0780cabe00b428f1181abc021439f59fc058aa16c27afa57521e03c0598f01e0389e4af01e03adb473cc89736201524410507ccb8674dce7804558b621301a90326520a830944e00821)
def generatedLevels : Nat → Packing
  | 4 => (1,7,7,0,0,0,0,genData4)
  | 5 => (49,6,7,0,0,9,0,genData5)
  | 6 => (520,5,7,0,0,13,0,genData6)
  | 7 => (1132,4,7,0,0,16,0,genData7)
  | 8 => (1517,3,7,0,0,18,0,genData8)
  | 9 => (803,2,7,0,0,17,0,genData9)
  | 10 => (47,1,7,0,0,13,0,genData10)
  | 11 => (1,0,7,0,0,0,0,genData11)
  | _ => emptyPacking
def generatedIndex : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 4 0 5 0 1 genIndex5
  | 6 => lookupWord 18 113 4 11 6 1 genIndex6
  | 7 => lookupWord 183 1095 6 15 10 1 genIndex7
  | 8 => lookupWord 391 2343 7 16 11 1 genIndex8
  | 9 => lookupWord 488 2925 7 16 11 1 genIndex9
  | 10 => lookupWord 257 1539 7 15 10 1 genIndex10
  | 11 => lookupWord 22 145 5 11 6 1 genIndex11
  | _ => fun _ => none
def qF_ : Forest := ⟨507,11,fun i => generatedSamples[i]?.getD (0,0),generatedColumns,[[], [64,49,117]],generatedLevels,generatedIndex⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP4_0 : block qF_ 4 0 1 = true := by
  apply cellsBlock (ar := 5) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB4 : block qF_ 4 0 1 = true := genP4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP5_0 : block qF_ 5 0 49 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB5 : block qF_ 5 0 49 = true := genP5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_0 : block qF_ 6 0 36 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_36 : block qF_ 6 36 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_132 : block qF_ 6 132 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_228 : block qF_ 6 228 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_324 : block qF_ 6 324 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_420 : block qF_ 6 420 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_516 : block qF_ 6 516 4 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB6 : block qF_ 6 0 520 = true := (@block_merge qF_ 6 0 228 292 (@block_merge qF_ 6 0 36 192 genP6_0 (@block_merge qF_ 6 36 96 96 genP6_36 genP6_132)) (@block_merge qF_ 6 228 192 100 (@block_merge qF_ 6 228 96 96 genP6_228 genP6_324) (@block_merge qF_ 6 420 96 4 genP6_420 genP6_516)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_0 : block qF_ 7 0 70 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_70 : block qF_ 7 70 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_166 : block qF_ 7 166 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_262 : block qF_ 7 262 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_358 : block qF_ 7 358 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_454 : block qF_ 7 454 13 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 1)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_467 : block qF_ 7 467 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_563 : block qF_ 7 563 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_659 : block qF_ 7 659 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_755 : block qF_ 7 755 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_851 : block qF_ 7 851 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_947 : block qF_ 7 947 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_1043 : block qF_ 7 1043 89 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB7 : block qF_ 7 0 1132 = true := (@block_merge qF_ 7 0 467 665 (@block_merge qF_ 7 0 262 205 (@block_merge qF_ 7 0 70 192 genP7_0 (@block_merge qF_ 7 70 96 96 genP7_70 genP7_166)) (@block_merge qF_ 7 262 96 109 genP7_262 (@block_merge qF_ 7 358 96 13 genP7_358 genP7_454))) (@block_merge qF_ 7 467 288 377 (@block_merge qF_ 7 467 96 192 genP7_467 (@block_merge qF_ 7 563 96 96 genP7_563 genP7_659)) (@block_merge qF_ 7 755 192 185 (@block_merge qF_ 7 755 96 96 genP7_755 genP7_851) (@block_merge qF_ 7 947 96 89 genP7_947 genP7_1043))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_0 : block qF_ 8 0 7 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_7 : block qF_ 8 7 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_103 : block qF_ 8 103 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_199 : block qF_ 8 199 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_295 : block qF_ 8 295 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_391 : block qF_ 8 391 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_487 : block qF_ 8 487 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_583 : block qF_ 8 583 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_679 : block qF_ 8 679 34 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_713 : block qF_ 8 713 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_809 : block qF_ 8 809 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_905 : block qF_ 8 905 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1001 : block qF_ 8 1001 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1097 : block qF_ 8 1097 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1193 : block qF_ 8 1193 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1289 : block qF_ 8 1289 53 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1342 : block qF_ 8 1342 96 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1438 : block qF_ 8 1438 79 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB8 : block qF_ 8 0 1517 = true := (@block_merge qF_ 8 0 713 804 (@block_merge qF_ 8 0 295 418 (@block_merge qF_ 8 0 103 192 (@block_merge qF_ 8 0 7 96 genP8_0 genP8_7) (@block_merge qF_ 8 103 96 96 genP8_103 genP8_199)) (@block_merge qF_ 8 295 192 226 (@block_merge qF_ 8 295 96 96 genP8_295 genP8_391) (@block_merge qF_ 8 487 96 130 genP8_487 (@block_merge qF_ 8 583 96 34 genP8_583 genP8_679)))) (@block_merge qF_ 8 713 384 420 (@block_merge qF_ 8 713 192 192 (@block_merge qF_ 8 713 96 96 genP8_713 genP8_809) (@block_merge qF_ 8 905 96 96 genP8_905 genP8_1001)) (@block_merge qF_ 8 1097 192 228 (@block_merge qF_ 8 1097 96 96 genP8_1097 genP8_1193) (@block_merge qF_ 8 1289 53 175 genP8_1289 (@block_merge qF_ 8 1342 96 79 genP8_1342 genP8_1438)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_0 : block qF_ 9 0 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_96 : block qF_ 9 96 34 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_130 : block qF_ 9 130 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_226 : block qF_ 9 226 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_322 : block qF_ 9 322 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_418 : block qF_ 9 418 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_514 : block qF_ 9 514 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_610 : block qF_ 9 610 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_706 : block qF_ 9 706 16 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_722 : block qF_ 9 722 81 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB9 : block qF_ 9 0 803 = true := (@block_merge qF_ 9 0 418 385 (@block_merge qF_ 9 0 130 288 (@block_merge qF_ 9 0 96 34 genP9_0 genP9_96) (@block_merge qF_ 9 130 96 192 genP9_130 (@block_merge qF_ 9 226 96 96 genP9_226 genP9_322))) (@block_merge qF_ 9 418 192 193 (@block_merge qF_ 9 418 96 96 genP9_418 genP9_514) (@block_merge qF_ 9 610 96 97 genP9_610 (@block_merge qF_ 9 706 16 81 genP9_706 genP9_722))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP10_0 : block qF_ 10 0 2 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP10_2 : block qF_ 10 2 45 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB10 : block qF_ 10 0 47 = true := (@block_merge qF_ 10 0 2 45 genP10_0 genP10_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP11_0 : block qF_ 11 0 1 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB11 : block qF_ 11 0 1 = true := genP11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genTables : checkedTables qF_ 11 := by
  intro k hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact genB4
  · exact genB5
  · exact genB6
  · exact genB7
  · exact genB8
  · exact genB9
  · exact genB10
  · exact genB11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genGeometry : graphValid qF_ (boundsBefore generatedKnown) = true := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowGenerated : Lower true (varsX 507) (qG_ 507) 12 :=
  lower_forest (g := qF_) (i := 0) (hints := 268435523)
    (before_sound generatedKnown generatedPrior) genGeometry genTables
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.L_meta_57080.ForestCore
namespace PEqualNP.Outside.L_meta_57080
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds ForestCore
def graph (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0,3,0,4,1,4,2,4,0,5,1,5,2,5,3,5,0,6,1,6,3,6,4,6,5,6,1,7,2,7,3,7,4,7,5,7,6,7] : List ℕ).length / 2,(List.ofFn x).getD (([0,3,0,4,1,4,2,4,0,5,1,5,2,5,3,5,0,6,1,6,3,6,4,6,5,6,1,7,2,7,3,7,4,7,5,7,6,7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0,3,0,4,1,4,2,4,0,5,1,5,2,5,3,5,0,6,1,6,3,6,4,6,5,6,1,7,2,7,3,7,4,7,5,7,6,7] : List ℕ).getD (2 * i + 1) 0) false = true)
def coding : Fin 8 → Nat := ![0,1,2,3,4,5,6,7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def roots : List Sig := List.ofFn (fun i : Fin 8 => inputs.getD (coding i) zero)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def codedGraph : Sig := 0xfffffffffffffffffffffffffffffffcffffffffffffffeefffefffefefeaa00fffffffffffffffffffffffffffffffcffffffffffffffeefffefffefefeaa00
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem wholeBound : Lower true roots codedGraph 13 := by
  have h := lift_ok (u := true) (ms := fixRows 4 0) (raw := roots) (T := codedGraph)
    (xs := [(inputs.getD 2 zero,16,20)]) (by decide +kernel) (qP_ _ (by decide +kernel))
    (qP_ _ (by decide +kernel)) lowGenerated
  have count : (([(inputs.getD 2 zero,16,20)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [count] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def sampleInput (r : Row) (i : Fin 8) : Bool := bit r (inputs.getD (coding i) zero)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sampledInput (r : Row) : List.ofFn (sampleInput r) = roots.map (bit r) := by
  rw [roots, List.map_ofFn]
  rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sampleCorrect : ∀ r : Row, bit r codedGraph = graph (sampleInput r) := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def signedNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem binaryLower (C : Circuit) (fit : FanInTwo C)
    (comp : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = graph x) :
    13 ≤ C.gates.countP (fun g => !signedNot g) := by
  have goalEq : (execute C.gates roots).getD C.output zero = codedGraph := by
    apply bit_ext
    intro r
    rw [← b_read, execute_bits _ _ _ (fun g hg => (fit g hg).1), ← sampledInput]
    exact (comp (sampleInput r)).trans (sampleCorrect r).symm
  have out := get_rep (u := true) (execute C.gates roots) C.output
  rw [goalEq] at out
  unfold ForestCore.Repr at out
  have pg : bit 0 codedGraph = false := by decide +kernel
  rw [nrm_id pg] at out
  have properGoal : proper codedGraph := by unfold proper; decide +kernel
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := true) C.gates roots fit (by simp) properGoal
    (out.resolve_right (fun h => h properGoal))
  change k ≤ C.gates.countP (fun g => !signedNot g) at hk
  rw [nrm_map (by decide +kernel : roots.all plainWord = true)] at sub
  have step := list_run run S.toList (Finset.nodup_toList _) (by simp)
  have ready : supply true (roots.map observe) (S.toList.map observe) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, bank, reach, hit, paid⟩ := contraction (observe_proper properGoal) step _ Reach.start ready
  have lower := wholeBound q bank reach hit
  omega
def upperGates : List Gate := [⟨.or, [2,1]⟩, ⟨.or, [6,5]⟩, ⟨.or, [5,4]⟩, ⟨.or, [10,3]⟩, ⟨.or, [10,7]⟩, ⟨.or, [7,0]⟩, ⟨.or, [13,6]⟩, ⟨.or, [13,3]⟩, ⟨.or, [15,1]⟩, ⟨.and, [11,14]⟩, ⟨.and, [8,12]⟩, ⟨.and, [9,16]⟩, ⟨.or, [17,18]⟩, ⟨.or, [20,19]⟩]
theorem upper_shape : ∀ g ∈ upperGates,(g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [upperGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem upper_sem : ∀ x : Fin 8 → Bool,
    Circuit.eval ⟨upperGates,21⟩ (List.ofFn x) = graph x := by
  decide +kernel
end PEqualNP.Outside.L_meta_57080
open PEqualNP.Outside.L_meta_57080 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_57080 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gs o legal _ computes
  by_cases neg : ∃ g ∈ gs, g.op = .not
  · obtain ⟨g, hg, eq⟩ := neg
    have fan : FanInTwo ⟨gs, o⟩ := fun t ht => ⟨(legal t ht).1,(legal t ht).2⟩
    have low := binaryLower ⟨gs, o⟩ fan computes
    change 13 ≤ gs.countP (fun g => !signedNot g) at low
    have lt : gs.countP (fun g => !signedNot g) < gs.length := by
      rw [List.countP_eq_length_filter]
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨g, hg, by simp [eq, signedNot]⟩
    refine ⟨upperGates,21, upper_shape, ?_, upper_sem⟩
    change 14 ≤ gs.length
    omega
  · refine ⟨gs, o, ?_, le_rfl, computes⟩
    intro g hg
    obtain ⟨op, cap⟩ := legal g hg
    exact ⟨op.imp_right (fun h => h.resolve_right (fun eq => neg ⟨g, hg, eq⟩)), cap⟩
