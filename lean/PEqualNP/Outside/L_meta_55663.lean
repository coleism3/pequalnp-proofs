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
namespace PEqualNP.Outside.L_meta_55663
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
  if m.testBit 8 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 0 &&& x 6) ||| (x 0 &&& x 7) ||| (x 2 &&& x 4) ||| (x 2 &&& x 5) ||| (x 2 &&& x 6) ||| (x 2 &&& x 7) ||| (x 3 &&& x 6) ||| (x 3 &&& x 7) ||| (x 4 &&& x 5) ||| (x 4 &&& x 6) ||| (x 4 &&& x 7) ||| (x 5 &&& x 6) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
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
  if m.testBit 8 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 0 &&& x 6) ||| (x 0 &&& x 7) ||| (x 2 &&& x 4) ||| (x 2 &&& x 5) ||| (x 2 &&& x 6) ||| (x 2 &&& x 7) ||| (x 3 &&& x 6) ||| (x 3 &&& x 7) ||| (x 4 &&& x 5) ||| (x 4 &&& x 6) ||| (x 4 &&& x 7) ||| (x 5 &&& x 6) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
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
end PEqualNP.Outside.L_meta_55663
namespace PEqualNP.Outside.L_meta_55663.ForestCore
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
def K173 := extendKnown K167 7 [(173,[]),(203,[96,33,16,49,83]),(205,[96,32,50,83]),(214,[16,67,117,101]),(218,[16,50,66,117,101]),(229,[32,99,67]),(230,[32,16,83,67,100]),(233,[48,82,96,66,64]),(236,[32,16,49,81,65,100])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V173 : Known true K173 := extend_ok (m:=173) V167 low173 (by decide +kernel)
def g211Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (0xffc01ffff0fffc00ff0ff0ff0c8957c00f000)),(BitVec.ofNat 152 (0x22a9549452202a8aa0a212222288157c777777))),((BitVec.ofNat 152 (0xffffe01fff0fffff000ffffff2c761b0f00ff)),(BitVec.ofNat 152 (0x4030181804020300c0c4040040080613111111))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (0xffffffe0000ffffffff000fff33b526000f0f)),(BitVec.ofNat 152 (0x88c0602118448c23090098488032b104aaaaaa))),(0x0,0x0),((BitVec.ofNat 152 (0xf00000000000fffffffffff000134bf8f00ff0)),(BitVec.ofNat 152 (0x30180c06088300c0200200304014868444444))),((BitVec.ofNat 152 (0xffffffffffff00000000000000cea8c5fff000)),(BitVec.ofNat 152 (0xc0201018000c0300c08c08c0846a080888888))),(0x0,0x0)]
def g211C : List ColumnInfo := [(0,1,82,128,5),(1,0,210,0,5),(16,0,195,0,5),(2,0,209,0,4),(64,0,147,0,4),(128,1,82,0,4)]
def g211A : List (List Nat) := [[],[97]]
def g211D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x5bd4931
def g211D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xc8404fd31
def g211H5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x50
def g211D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x232a8bf
def g211H6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0
def g211L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g211D4)
  | 5 => (1,1,3,0,0,0,0,g211D5)
  | 6 => (1,0,3,0,0,0,0,g211D6)
  | _ => emptyPacking
def g211I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g211H5
  | 6 => lookupWord 1 2 0 4 0 0 g211H6
  | _ => fun _ => none
def g211 : Forest := ⟨211,6,fun i => g211Y[i]?.getD (0,0),g211C,g211A,g211L,g211I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g211P4_0 : block g211 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g211B4 : block g211 4 0 1=true := g211P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g211P5_0 : block g211 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g211B5 : block g211 5 0 1=true := g211P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g211P6_0 : block g211 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g211B6 : block g211 6 0 1=true := g211P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g211T : checkedTables g211 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g211 0 0 0 = true)
  · exact (rfl : block g211 1 0 0 = true)
  · exact (rfl : block g211 2 0 0 = true)
  · exact (rfl : block g211 3 0 0 = true)
  · exact g211B4
  · exact g211B5
  · exact g211B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g211G : graphValid g211 (boundsBefore K173) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low211 : Lower true (varsX 211) (qG_ 211) 7 := lower_forest (g:=g211) (i:=0) (hints:=16842823) (before_sound K173 V173) g211G g211T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior493 : Lower true (varsX 493) (qG_ 493) 8 := by
  have h := lift_ok (u := true) (ms := ([118]).map swapRows ++ fixRows 128 0)
    (raw := varsX 493) (T := qG_ 493) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior477 : Lower true (varsX 477) (qG_ 477) 8 := by
  have h := lift_ok (u := true) (ms := ([84,118]).map swapRows ++ fixRows 128 0)
    (raw := varsX 477) (T := qG_ 477) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior445 : Lower true (varsX 445) (qG_ 445) 8 := by
  have h := lift_ok (u := true) (ms := ([84]).map swapRows ++ fixRows 32 0)
    (raw := varsX 445) (T := qG_ 445) (xs := [(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior429 : Lower true (varsX 429) (qG_ 429) 7 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 0 0)
    (raw := varsX 429) (T := qG_ 429) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior413 : Lower true (varsX 413) (qG_ 413) 7 := by
  have h := lift_ok (u := true) (ms := ([84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 413) (T := qG_ 413) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior381 : Lower true (varsX 381) (qG_ 381) 8 := by
  have h := lift_ok (u := true) (ms := ([84,118]).map swapRows ++ fixRows 32 0)
    (raw := varsX 381) (T := qG_ 381) (xs := [(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior365 : Lower true (varsX 365) (qG_ 365) 7 := by
  have h := lift_ok (u := true) (ms := ([118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 365) (T := qG_ 365) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior349 : Lower true (varsX 349) (qG_ 349) 7 := by
  have h := lift_ok (u := true) (ms := ([84,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 349) (T := qG_ 349) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low173
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior317 : Lower true (varsX 317) (qG_ 317) 7 := by
  have h := lift_ok (u := true) (ms := ([112,33,66,115,101,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 317) (T := qG_ 317) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low211
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior508 : Lower true (varsX 508) (qG_ 508) 7 := by
  have h := lift_ok (u := true) (ms := ([33,101]).map swapRows ++ fixRows 200 0)
    (raw := varsX 508) (T := qG_ 508) (xs := [(inputs.getD 3 zero,64,72),(inputs.getD 6 zero,4,68),(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,64,72),(inputs.getD 6 zero,4,68),(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior505 : Lower true (varsX 505) (qG_ 505) 7 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 176 0)
    (raw := varsX 505) (T := qG_ 505) (xs := [(inputs.getD 4 zero,1,17),(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17),(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior504 : Lower true (varsX 504) (qG_ 504) 6 := by
  have h := lift_ok (u := true) (ms := ([33,50,84,117,118]).map swapRows ++ fixRows 48 0)
    (raw := varsX 504) (T := qG_ 504) (xs := [(inputs.getD 4 zero,32,48),(inputs.getD 5 zero,16,48)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,32,48),(inputs.getD 5 zero,16,48)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior501 : Lower true (varsX 501) (qG_ 501) 7 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 196 0)
    (raw := varsX 501) (T := qG_ 501) (xs := [(inputs.getD 2 zero,16,20),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,16,20),(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 3 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior500 : Lower true (varsX 500) (qG_ 500) 6 := by
  have h := lift_ok (u := true) (ms := ([33,101]).map swapRows ++ fixRows 192 0)
    (raw := varsX 500) (T := qG_ 500) (xs := [(inputs.getD 6 zero,4,68),(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,4,68),(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior497 : Lower true (varsX 497) (qG_ 497) 6 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 192 0)
    (raw := varsX 497) (T := qG_ 497) (xs := [(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,1,65),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior496 : Lower true (varsX 496) (qG_ 496) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,84]).map swapRows ++ fixRows 128 0)
    (raw := varsX 496) (T := qG_ 496) (xs := [(inputs.getD 7 zero,16,144)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,16,144)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior492 : Lower true (varsX 492) (qG_ 492) 6 := by
  have h := lift_ok (u := true) (ms := ([33,84]).map swapRows ++ fixRows 136 0)
    (raw := varsX 492) (T := qG_ 492) (xs := [(inputs.getD 3 zero,64,72),(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,64,72),(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior489 : Lower true (varsX 489) (qG_ 489) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 160 0)
    (raw := varsX 489) (T := qG_ 489) (xs := [(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,1,33),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior488 : Lower true (varsX 488) (qG_ 488) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,84,117,118]).map swapRows ++ fixRows 32 0)
    (raw := varsX 488) (T := qG_ 488) (xs := [(inputs.getD 5 zero,64,96)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,64,96)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior485 : Lower true (varsX 485) (qG_ 485) 6 := by
  have h := lift_ok (u := true) (ms := ([16,84]).map swapRows ++ fixRows 132 0)
    (raw := varsX 485) (T := qG_ 485) (xs := [(inputs.getD 2 zero,32,36),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,32,36),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior484 : Lower true (varsX 484) (qG_ 484) 5 := by
  have h := lift_ok (u := true) (ms := ([33,84]).map swapRows ++ fixRows 128 0)
    (raw := varsX 484) (T := qG_ 484) (xs := [(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior481 : Lower true (varsX 481) (qG_ 481) 5 := by
  have h := lift_ok (u := true) (ms := ([16,84]).map swapRows ++ fixRows 128 0)
    (raw := varsX 481) (T := qG_ 481) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior476 : Lower true (varsX 476) (qG_ 476) 6 := by
  have h := lift_ok (u := true) (ms := ([33]).map swapRows ++ fixRows 136 0)
    (raw := varsX 476) (T := qG_ 476) (xs := [(inputs.getD 3 zero,64,72),(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,64,72),(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior473 : Lower true (varsX 473) (qG_ 473) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 144 0)
    (raw := varsX 473) (T := qG_ 473) (xs := [(inputs.getD 4 zero,1,17),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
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
theorem prior469 : Lower true (varsX 469) (qG_ 469) 6 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 132 0)
    (raw := varsX 469) (T := qG_ 469) (xs := [(inputs.getD 2 zero,16,20),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,16,20),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior468 : Lower true (varsX 468) (qG_ 468) 5 := by
  have h := lift_ok (u := true) (ms := ([33]).map swapRows ++ fixRows 128 0)
    (raw := varsX 468) (T := qG_ 468) (xs := [(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior465 : Lower true (varsX 465) (qG_ 465) 5 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 128 0)
    (raw := varsX 465) (T := qG_ 465) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior461 : Lower true (varsX 461) (qG_ 461) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 132 0)
    (raw := varsX 461) (T := qG_ 461) (xs := [(inputs.getD 2 zero,64,68),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,64,68),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior460 : Lower true (varsX 460) (qG_ 460) 5 := by
  have h := lift_ok (u := true) (ms := ([33,84,117,118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 460) (T := qG_ 460) (xs := [(inputs.getD 3 zero,64,72)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,64,72)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior457 : Lower true (varsX 457) (qG_ 457) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 128 0)
    (raw := varsX 457) (T := qG_ 457) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior453 : Lower true (varsX 453) (qG_ 453) 5 := by
  have h := lift_ok (u := true) (ms := ([16,84,117,118]).map swapRows ++ fixRows 4 0)
    (raw := varsX 453) (T := qG_ 453) (xs := [(inputs.getD 2 zero,64,68)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,64,68)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior452 : Lower true (varsX 452) (qG_ 452) 4 := by
  have h := lift_ok (u := true) (ms := ([33,84,117,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 452) (T := qG_ 452) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior449 : Lower true (varsX 449) (qG_ 449) 4 := by
  have h := lift_ok (u := true) (ms := ([16,84,117,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 449) (T := qG_ 449) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior444 : Lower true (varsX 444) (qG_ 444) 6 := by
  have h := lift_ok (u := true) (ms := ([33,101]).map swapRows ++ fixRows 136 0)
    (raw := varsX 444) (T := qG_ 444) (xs := [(inputs.getD 3 zero,128,136),(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,128,136),(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior441 : Lower true (varsX 441) (qG_ 441) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 48 0)
    (raw := varsX 441) (T := qG_ 441) (xs := [(inputs.getD 4 zero,1,17),(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17),(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior440 : Lower true (varsX 440) (qG_ 440) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,84,118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 440) (T := qG_ 440) (xs := [(inputs.getD 3 zero,128,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,128,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior437 : Lower true (varsX 437) (qG_ 437) 6 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 132 0)
    (raw := varsX 437) (T := qG_ 437) (xs := [(inputs.getD 2 zero,16,20),(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,16,20),(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior436 : Lower true (varsX 436) (qG_ 436) 5 := by
  have h := lift_ok (u := true) (ms := ([33,101]).map swapRows ++ fixRows 128 0)
    (raw := varsX 436) (T := qG_ 436) (xs := [(inputs.getD 7 zero,4,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,4,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior433 : Lower true (varsX 433) (qG_ 433) 5 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 128 0)
    (raw := varsX 433) (T := qG_ 433) (xs := [(inputs.getD 7 zero,1,129)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 7 zero,1,129)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior432 : Lower true (varsX 432) (qG_ 432) 4 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,84,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 432) (T := qG_ 432) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior428 : Lower true (varsX 428) (qG_ 428) 5 := by
  have h := lift_ok (u := true) (ms := ([33,84,118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 428) (T := qG_ 428) (xs := [(inputs.getD 3 zero,128,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,128,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior425 : Lower true (varsX 425) (qG_ 425) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 32 0)
    (raw := varsX 425) (T := qG_ 425) (xs := [(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior421 : Lower true (varsX 421) (qG_ 421) 5 := by
  have h := lift_ok (u := true) (ms := ([16,84,118]).map swapRows ++ fixRows 4 0)
    (raw := varsX 421) (T := qG_ 421) (xs := [(inputs.getD 2 zero,32,36)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,32,36)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior420 : Lower true (varsX 420) (qG_ 420) 4 := by
  have h := lift_ok (u := true) (ms := ([33,84,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 420) (T := qG_ 420) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior417 : Lower true (varsX 417) (qG_ 417) 4 := by
  have h := lift_ok (u := true) (ms := ([16,84,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 417) (T := qG_ 417) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior412 : Lower true (varsX 412) (qG_ 412) 5 := by
  have h := lift_ok (u := true) (ms := ([33,118]).map swapRows ++ fixRows 8 0)
    (raw := varsX 412) (T := qG_ 412) (xs := [(inputs.getD 3 zero,128,136)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,128,136)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior409 : Lower true (varsX 409) (qG_ 409) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 16 0)
    (raw := varsX 409) (T := qG_ 409) (xs := [(inputs.getD 4 zero,1,17)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior405 : Lower true (varsX 405) (qG_ 405) 5 := by
  have h := lift_ok (u := true) (ms := ([16,118]).map swapRows ++ fixRows 4 0)
    (raw := varsX 405) (T := qG_ 405) (xs := [(inputs.getD 2 zero,16,20)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,16,20)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior404 : Lower true (varsX 404) (qG_ 404) 4 := by
  have h := lift_ok (u := true) (ms := ([33,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 404) (T := qG_ 404) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior401 : Lower true (varsX 401) (qG_ 401) 4 := by
  have h := lift_ok (u := true) (ms := ([16,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 401) (T := qG_ 401) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior397 : Lower true (varsX 397) (qG_ 397) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 4 0)
    (raw := varsX 397) (T := qG_ 397) (xs := [(inputs.getD 2 zero,128,132)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,128,132)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior393 : Lower true (varsX 393) (qG_ 393) 4 := by
  have h := lift_ok (u := true) (ms := ([16,67,118]).map swapRows ++ fixRows 0 0)
    (raw := varsX 393) (T := qG_ 393) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior380 : Lower true (varsX 380) (qG_ 380) 6 := by
  have h := lift_ok (u := true) (ms := ([33,101]).map swapRows ++ fixRows 72 0)
    (raw := varsX 380) (T := qG_ 380) (xs := [(inputs.getD 3 zero,64,72),(inputs.getD 6 zero,4,68)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,64,72),(inputs.getD 6 zero,4,68)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior377 : Lower true (varsX 377) (qG_ 377) 6 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 48 0)
    (raw := varsX 377) (T := qG_ 377) (xs := [(inputs.getD 4 zero,1,17),(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 4 zero,1,17),(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior376 : Lower true (varsX 376) (qG_ 376) 5 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,84]).map swapRows ++ fixRows 8 0)
    (raw := varsX 376) (T := qG_ 376) (xs := [(inputs.getD 3 zero,64,72)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,64,72)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior373 : Lower true (varsX 373) (qG_ 373) 6 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 68 0)
    (raw := varsX 373) (T := qG_ 373) (xs := [(inputs.getD 2 zero,16,20),(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,16,20),(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 2 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior372 : Lower true (varsX 372) (qG_ 372) 5 := by
  have h := lift_ok (u := true) (ms := ([33,101]).map swapRows ++ fixRows 64 0)
    (raw := varsX 372) (T := qG_ 372) (xs := [(inputs.getD 6 zero,4,68)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,4,68)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior369 : Lower true (varsX 369) (qG_ 369) 5 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 64 0)
    (raw := varsX 369) (T := qG_ 369) (xs := [(inputs.getD 6 zero,1,65)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 6 zero,1,65)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior368 : Lower true (varsX 368) (qG_ 368) 4 := by
  have h := lift_ok (u := true) (ms := ([33,50,83,84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 368) (T := qG_ 368) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior364 : Lower true (varsX 364) (qG_ 364) 5 := by
  have h := lift_ok (u := true) (ms := ([33,84]).map swapRows ++ fixRows 8 0)
    (raw := varsX 364) (T := qG_ 364) (xs := [(inputs.getD 3 zero,64,72)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,64,72)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior361 : Lower true (varsX 361) (qG_ 361) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 32 0)
    (raw := varsX 361) (T := qG_ 361) (xs := [(inputs.getD 5 zero,1,33)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 5 zero,1,33)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior357 : Lower true (varsX 357) (qG_ 357) 5 := by
  have h := lift_ok (u := true) (ms := ([16,84]).map swapRows ++ fixRows 4 0)
    (raw := varsX 357) (T := qG_ 357) (xs := [(inputs.getD 2 zero,32,36)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,32,36)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior356 : Lower true (varsX 356) (qG_ 356) 4 := by
  have h := lift_ok (u := true) (ms := ([33,84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 356) (T := qG_ 356) (xs := [])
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
theorem prior348 : Lower true (varsX 348) (qG_ 348) 5 := by
  have h := lift_ok (u := true) (ms := ([33]).map swapRows ++ fixRows 8 0)
    (raw := varsX 348) (T := qG_ 348) (xs := [(inputs.getD 3 zero,64,72)])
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
theorem prior341 : Lower true (varsX 341) (qG_ 341) 5 := by
  have h := lift_ok (u := true) (ms := ([16]).map swapRows ++ fixRows 4 0)
    (raw := varsX 341) (T := qG_ 341) (xs := [(inputs.getD 2 zero,16,20)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,16,20)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior340 : Lower true (varsX 340) (qG_ 340) 4 := by
  have h := lift_ok (u := true) (ms := ([33]).map swapRows ++ fixRows 0 0)
    (raw := varsX 340) (T := qG_ 340) (xs := [])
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
theorem prior333 : Lower true (varsX 333) (qG_ 333) 5 := by
  have h := lift_ok (u := true) (ms := ([16,67]).map swapRows ++ fixRows 4 0)
    (raw := varsX 333) (T := qG_ 333) (xs := [(inputs.getD 2 zero,64,68)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,64,68)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
theorem prior313 : Lower true (varsX 313) (qG_ 313) 5 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 8 0)
    (raw := varsX 313) (T := qG_ 313) (xs := [(inputs.getD 3 zero,1,9)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 3 zero,1,9)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior309 : Lower true (varsX 309) (qG_ 309) 5 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 4 0)
    (raw := varsX 309) (T := qG_ 309) (xs := [(inputs.getD 2 zero,16,20)])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([(inputs.getD 2 zero,16,20)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior308 : Lower true (varsX 308) (qG_ 308) 4 := by
  have h := lift_ok (u := true) (ms := ([33,101]).map swapRows ++ fixRows 0 0)
    (raw := varsX 308) (T := qG_ 308) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior305 : Lower true (varsX 305) (qG_ 305) 4 := by
  have h := lift_ok (u := true) (ms := ([16,101]).map swapRows ++ fixRows 0 0)
    (raw := varsX 305) (T := qG_ 305) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low82
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior301 : Lower true (varsX 301) (qG_ 301) 4 := by
  have h := lift_ok (u := true) (ms := ([]).map swapRows ++ fixRows 0 0)
    (raw := varsX 301) (T := qG_ 301) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low45
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem prior285 : Lower true (varsX 285) (qG_ 285) 4 := by
  have h := lift_ok (u := true) (ms := ([84]).map swapRows ++ fixRows 0 0)
    (raw := varsX 285) (T := qG_ 285) (xs := [])
    (by decide +kernel) (qP_ _ (by decide +kernel)) (qP_ _ (by decide +kernel)) low45
  have card : (([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 0 := by
    decide +kernel
  rw [card] at h
  exact h
def generatedKnown : List (Nat × Nat) := [(493,8),(477,8),(445,8),(429,7),(413,7),(381,8),(365,7),(349,7),(317,7),(508,7),(505,7),(504,6),(501,7),(500,6),(497,6),(496,5),(492,6),(489,6),(488,5),(485,6),(484,5),(481,5),(480,4),(476,6),(473,6),(472,5),(469,6),(468,5),(465,5),(464,4),(461,6),(460,5),(457,5),(456,4),(453,5),(452,4),(449,4),(444,6),(441,6),(440,5),(437,6),(436,5),(433,5),(432,4),(428,5),(425,5),(421,5),(420,4),(417,4),(412,5),(409,5),(405,5),(404,4),(401,4),(397,5),(393,4),(380,6),(377,6),(376,5),(373,6),(372,5),(369,5),(368,4),(364,5),(361,5),(357,5),(356,4),(353,4),(348,5),(345,5),(341,5),(340,4),(337,4),(333,5),(329,4),(313,5),(309,5),(308,4),(305,4),(301,4),(285,4)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem generatedPrior : Known true generatedKnown := by
  intro e h
  simp only [generatedKnown, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prior493
  · exact prior477
  · exact prior445
  · exact prior429
  · exact prior413
  · exact prior381
  · exact prior365
  · exact prior349
  · exact prior317
  · exact prior508
  · exact prior505
  · exact prior504
  · exact prior501
  · exact prior500
  · exact prior497
  · exact prior496
  · exact prior492
  · exact prior489
  · exact prior488
  · exact prior485
  · exact prior484
  · exact prior481
  · exact prior480
  · exact prior476
  · exact prior473
  · exact prior472
  · exact prior469
  · exact prior468
  · exact prior465
  · exact prior464
  · exact prior461
  · exact prior460
  · exact prior457
  · exact prior456
  · exact prior453
  · exact prior452
  · exact prior449
  · exact prior444
  · exact prior441
  · exact prior440
  · exact prior437
  · exact prior436
  · exact prior433
  · exact prior432
  · exact prior428
  · exact prior425
  · exact prior421
  · exact prior420
  · exact prior417
  · exact prior412
  · exact prior409
  · exact prior405
  · exact prior404
  · exact prior401
  · exact prior397
  · exact prior393
  · exact prior380
  · exact prior377
  · exact prior376
  · exact prior373
  · exact prior372
  · exact prior369
  · exact prior368
  · exact prior364
  · exact prior361
  · exact prior357
  · exact prior356
  · exact prior353
  · exact prior348
  · exact prior345
  · exact prior341
  · exact prior340
  · exact prior337
  · exact prior333
  · exact prior329
  · exact prior313
  · exact prior309
  · exact prior308
  · exact prior305
  · exact prior301
  · exact prior285
def generatedSamples : Array (Bits × Bits) := #[(BitVec.ofNat 152 (0xff00070071b08433c040418fc004c01303333f), BitVec.ofNat 152 (0xff1260260400000000c0c29440044011011115)),(BitVec.ofNat 152 0, BitVec.ofNat 152 0),(BitVec.ofNat 152 (0x1801824108cc01818e700027009c0dcdcc), BitVec.ofNat 152 (0x36e16e1c90000003c3c6b4c025009405454c)),(BitVec.ofNat 152 (0xff00200200021000ce0e0003c93824e0ce0e0f), BitVec.ofNat 152 (0xed9fd9fbf000003f3f3d6b892824a0ce0e0a)),(BitVec.ofNat 152 (0x1c01c0c74230f1010307c01c00700f00ff0), BitVec.ofNat 152 (0x480a80a30000001414104901400500500aa0)),(BitVec.ofNat 152 (0xe00e00f8843f020203f800e003800fff000), BitVec.ofNat 152 (0x81141140600000282829020a002800aaa000)),(BitVec.ofNat 152 (0xf000fff0007c00003fc00030003fff000000), BitVec.ofNat 152 (0xf8155400000001000124a000000)),(BitVec.ofNat 152 (0xffff00000f80003fc000003fffc000000000), BitVec.ofNat 152 (0x7eaa8000000024928000000000)),(BitVec.ofNat 152 0, BitVec.ofNat 152 0)]
def generatedColumns : List ColumnInfo := [(16,0,493,0,8),(32,0,477,0,8),(64,0,445,0,8),(80,0,429,0,7),(96,0,413,0,7),(128,0,381,0,8),(144,0,365,0,7),(160,0,349,0,7),(192,0,317,0,7),(1,0,508,0,7),(4,0,505,0,7),(5,0,504,0,6),(8,0,501,0,7),(9,0,500,0,6),(12,0,497,0,6),(13,0,496,0,5),(17,0,492,0,6),(20,0,489,0,6),(21,0,488,0,5),(24,0,485,0,6),(25,0,484,0,5),(28,0,481,0,5),(29,0,480,0,4),(33,0,476,0,6),(36,0,473,0,6),(37,0,472,0,5),(40,0,469,0,6),(41,0,468,0,5),(44,0,465,0,5),(45,0,464,0,4),(48,0,461,0,6),(49,0,460,0,5),(52,0,457,0,5),(53,0,456,0,4),(56,0,453,0,5),(57,0,452,0,4),(60,0,449,0,4),(65,0,444,0,6),(68,0,441,0,6),(69,0,440,0,5),(72,0,437,0,6),(73,0,436,0,5),(76,0,433,0,5),(77,0,432,0,4),(81,0,428,0,5),(84,0,425,0,5),(88,0,421,0,5),(89,0,420,0,4),(92,0,417,0,4),(97,0,412,0,5),(100,0,409,0,5),(104,0,405,0,5),(105,0,404,0,4),(108,0,401,0,4),(112,0,397,0,5),(116,0,393,0,4),(129,0,380,0,6),(132,0,377,0,6),(133,0,376,0,5),(136,0,373,0,6),(137,0,372,0,5),(140,0,369,0,5),(141,0,368,0,4),(145,0,364,0,5),(148,0,361,0,5),(152,0,357,0,5),(153,0,356,0,4),(156,0,353,0,4),(161,0,348,0,5),(164,0,345,0,5),(168,0,341,0,5),(169,0,340,0,4),(172,0,337,0,4),(176,0,333,0,5),(180,0,329,0,4),(196,0,313,0,5),(200,0,309,0,5),(201,0,308,0,4),(204,0,305,0,4),(208,0,301,0,4),(224,0,285,0,4)]
def genData4 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x1011820010118200004c8cc96262430300f2016952153419544c910f0099459d835416550930ea01a552163419544c910ea0165521a3419544c910e809a655d835016550930e301a952153419544c910e28169521a3419544c910ce01ba59153419544c910ce01b669153419544c910)
def genData5 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then (0x49b2548f224831f4771c46b16052130461003a003f00b2a809b2a899221f8059530519544c910fc02c8a9a0caa264887c417655d3059532443e20b3aa2982ca99221f0259d535016550930f812c8aba0caa264987c096454d76415424c3d80a42a6832a899221ec052130559544c910f50290b1a0caa264887a21655210655132443d08b42a8982caa1a21e845a1454c16454d10f422c8a9b00b2a86887a11585913641543443d04b2306a82caa1261e8252135581644c950f40acaa426caa2648879095760d40595424c3c84aa306bb20aa1261e22591835d90550930f0a2d0baa6e832a6887851685d5305d953443c28b42ae98a0ca9a21e145a1574c11654d10f0a2d09baa2832a68878496760d50595424c3c0cb42aea1a0caa261e065a14754d0655130f032caa1b00bb2a898780d6455d83595424c3c06a42ce9aac8992a1da05a5404d9544c910ec8326b3aa0b2a64887641935855059532443b20b4aa6832a899221d90595904d9544c910ec2328b1aa0b2a868876116454d9059543443b04ca2c6a82caa1261d82591935416550930ec12c8a9b20b2a849875099454d76415424c3a24c9acea82ca99221d125a557419544c930e88b26b3aa2b2a648874457664d5759532443a14ca2cea82caa1261d066554758d0655130e83328abac6832a898740d9459d53595424c39c0a4260cb2a899221cc852190559544c910e62328a9b0c82a868873119454d8059543443984ca306a82caa1261cc2551836416550930e542d2a420caa264887291985913641543443928b42a6c82caa1a21c8a52195581644c950e432caca306832a89871899760d40595424c38c4ca306bb20aa1261c436515760d6550930e21aa8cbb06b2a84986f01a55013655132443780d22a6832a899221ba069163419544c910dd02c8d1a0caa264886e41a655d3059532443720d32a2982ca99221b9069563419544c910dc82cad1a0caa264886e21a55910655132443710b2b48832a899221b84699544c16550d10dc234ca2a60b22a6886e09a654d40595424c3704d2ac8832a899261b81695644d9544c910d8934caba60b2a64886c29a655d40595424c360cd32aea1a0caa261b03695645d9544c930d70290d1a0caa264886b21a55210655132443582d2a909b2a899221a94699584c16550d10d4a34ca9b00b2a86886a0da652135591325433a0d4aa6832a8992219d0695904d9544c910ce2352aa260b2a86886711a56513059543443384d4aa6a02caa12619c2695935016550930cd82d2d1a0caa264886651a958d5059153443328d332a982c8a9a219866999550d0655130cc334cca2a6832a89863a1a95210655132442f20db2a6832a899221583ec1955913655132aa1f60caa8e9b2a89953c3b865d30595324427a0dd2a6832a899221ac0695484c1544c910) else (0x241820420c1000000000000000000000000000000000000000142020208c1000000000000000000000000000000000000000000000000004460800000000000000000000000000000408c100000081182000000000000001023040000000416428a036584132ac5f11bfaf8bcaecb9ae0b6ad4b3ac8b0abcadab0aaaa4a7a98a4a8ca1a809ea749ba6898a4f926368c22a8921e8621283206801fa7d1ee7a1e2771d6741ca711be6e1b26b1a66819a6518e621825f1765c15d55d5152d454fd394cd2d49d2146d1543d0940cfd3dcf13ace5348cc318c02e8a728))
def genIndex5 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x1446286286b41fc7e0621e01cfe010fe0331e01c1e0242eb7814ac822020de06a54bf81e0085e01e4f478102126dc781e07804d008)
def genData6 (j : Nat) : Nat := if 5 ≤ j then 0 else (if j<2 then (if j<1 then (0x30d335a576551324c345d9558d7654d10d17595935d95344343d955917655130cf8e8998419534433e1a0e498759510cf466136415434433d1984c16550d10cf464d86415434433d1936016550d10cf44c394619534433c9836416550930ce952196551324433999850d0655130ce6661404d9544c33999460d0655130ce365183595424c3371985416550d10cdc6558059153443371586416550d10cd666153419544c33599560d0655130cd6655804d9544c332d48655644c950c7365d83595424c31ad47e418655132bf068d6541132442fc1a3419544c910be86910655132442f61a5419544c910bd46953059543442f49a54c1654c910bd269506551324c2f45a54d9544c910bca69540595424c2ed1a64c16454d10ba669943419544c2e71a65416454d10b9669953419544c2e59a654d0654530b966993541943542e59a64d5064c550b936993559132542e4da35953258550b5369576551324c2d2fa56594755132af86816561132442bc7a16518359532adc6958059543442b5ba460d5059530ac7e818454d6550eaf3a661d0654d10abce916841953442ad9a660d0655130ab3e99874d9544caacfa05a13655132a9ee918558163542a79a66150650d50a97e818558d6454e7e3a265d6540d109f86a506551324427d3a365d6540d109f46a530595434427c9a94c1654c9109ea6a540595424c2771a95416454d109d3e81954d9544ca5eba0661655d132979e8598595744ca5cfa3661655d13297368f925d9435423f3a66610550d108fce9198419534423f3a06617654d108fc6a580595434423f1a0e5d8654d108fc68394619534423eba066176551328f9ea197595324423e7a26617654d108f9e85985d9544ca3e5a3e4987595108f3e8d985d9544ca3cda3e5d86551328ede91985d9534421fba0661765513287de9d98595434421f7a1661765513287de85985d9544c21f7a1653805d95387d6839161d6550e1efa865d655093087bea197595324421efa464f825d95087be89985d9544c21efa26617654d1087be8990e117654e1efa2643815d95387b6a3925d9435421eda4e49875953087b68f9261d654421bfa46617654d10fc054d4055132443e4163541654c910f1259d50595324c3c0d6551d3655132ee05213055132443b2148541544c910ec4551804d543443b095460d0550930ec1521535513244390d5460d7550930dd064d505953244374153641654c910dd054d90551324437119454d0550d10dc265153415424c36519558d0654d10d94595934195344360d955913655132d43655474d9544cb3a148641544c910ce265183415424c2f41a54c1654c910bd06953055132442e49a64d5064c950b9169935459325467c1a94c1654c91096868291e11748ca3c1a324980595108e869298dc2324423a1a4a4b805cd10) else (0xd50e9659583419544c3a59656013655130e955a15359543443a4d6561d3655132e93595824d9544cba2d48595644c950e87591854d9435439c9835d90550930e6650d805d9544c398d835197550930e5660d505d9544c394d5760d6550930e3661d63419544c38d9684dd0654d10e365a1305d9534438d96361d0654d10e355e1635d9534438d5685cd7654d10e355a137459534438d5684c57654d10e3558d87459534438b96851d0655130e2b521675913254389d6850d7655130e27591874d9544cb89d6461d3655130e1e5a157419544c38796855d0654d10e1e59587419544c38796561d0654d10e1e595805d9544c3879656017654d10e1d5e1655d953443875685d57654d10e1d5a157459534438756561d1654d10e1d595815d95344386d86561655d132e1b5e1655d9544cb86d6561d2655132e1b595825d9544cb85d6855d3655130e175a1355d94354385d6561d3655132e17595874d9544c385d6560d7655130df068193595324437c1974c1654c910df064d76415324437c193459054c910df064530595324437c1904d9544c910df04c196551324437a140659544c910de46513641543443791944c16550d10de265136415424c3789935016550930dd86415655132443751954dd0654d10dd46553141953443751954c17654d10dd46553059153443751954c11654d10dd464d5741953443751935450654d10dd464d5059543443751536416550d10dd264d50595424c374993541654c910dd254d90595424c374953641654c910dd164d575953244374593545654c910dd154d975953244374553645654c910dca65150595424c3729546416550930dc665543419544c3719955013655130dc665153419544c37159454d6550d10dc3655474d9544cb70d955093655132dc365153595424c370d9454d2655132dc355193595424c36e169419544c910db25a506551324c36c5694d9544c910da665163419544c366995581644c950d9665563419544c36599558d0654d10d9659593419534436559558d7654d10d9565563591534436559558d1654d10d95655614d9514c365593585564c550d95595935d9534436556564d1654d10d9358d9559132543639955910655130d8e59594419544c362d656517655132d8b59594499544cb61d955913655132d87655644d9544c361d9458d5650d50d87595944d9544c35c9974c1654c910d7264d76415324435a9975016550930d6a65176415424c3559954dd0654d10d56655305d9534435599355d0654d10d55655735d953443555954dd1654d10d55655315d9534435559355d1654d10d5364d575953244354d5365d654c910d4e65547419544c35399455d0655130d4b65157595424c352d5465d6550930d47655474d9544cb51d9551d3655130d47655435d9544c351d9455d36551)) else (if j<3 then (0x54c910f9158d5159532443e29645416550930f8a5156059132543e2565519544c910f8659543419544c3e19655013655130f8659153419544c3e19644d50650d50f855915359543443e154558d6454d10f83595474d9544cbe0d65519544c930f83595424d9544cbe0d6454d6550930f8358d4559132543dc1305d9754c910f704c17645532443d89405d93550930f545d53741953443d51754c17654d10f545cd505d953443d51574c50654d10f5455d3045953443d51514c17654d10f544dd5141953443d51375411654d10f544c5505d953443d49574c1654c910f5255d06551324c3d49535d90550930f5254d7641532443d49505d9544c930f5154d7645532443d29575016550930f4a55176415424c3d195750d0655130f4651d53419544c3d19435417655130f436994754d544cbd0d7454d7655132f43551764d5424c3d0d4754d2655132f3258d7641532443cc5674d9754c910f3158d7645532443ca9645d90550930f2651d63419544c3c8d645d9544c930f23591764d5424c3c717655d6540d10f1c59d5159503443c7167541655cd10f1c59d5059513443c7161541655cd10f1a59d50595424c3c6967541654c910f195d95759532443c6567545654c910f1659d50595344c3c59654dd0654d10f16595305d953443c596355d0654d10f1655d63419544c3c557558d7654d10f15595735d953443c55654dd1654d10f15595315d953443c556355d1654d10f1359d53595744cbc4d6754d6550930f1359d3559132543c4d655d9544c930f13595764c9514c3c4d6355d654c910f0e59547419544c3c396455d0655130f0b69947559544cbc2d67515644c950f0b595745d9544cbc2d6551d2655132f0b59157595424c3c1d6551d3655132f07595474d9544c3c1d6550d7655130f07591574d9544c3c1d644d57650d50ee85216541132443ba148419544c910ee4601464d543443b91406193550d10ee260d46415424c3b89835016550930ee15213655132443b6150595844c910ed45613641543443b51584c16550d10ed454d8641543443b51536016550d10ed260d50595424c3b31456016454d10ec95215655132443b19835015655130ec650d80559544c3b15546193550d10ec355183595424c3b0d484d5644c950eb45a13741953443ad1684c50654d10eb45a1305d953443ad1684c16454d10eb45a13045953443ad16361d0654d10eb458d8141953443ad1636016454d10eaa5216059132543a996850d0655130ea659183419544c3a8d6851d3655132ea3591874d9544cba8d4858d644c950e9c5a15741953443a71685450654d10e9c5a15059543443a71685416454d10e9c5958741953443a71656050654d10e9c595805d953443a71656016454d10e9c5958045953443a6965419844c950e965a153419544c3a59684d5065) else (if j<4 then (0xe8bf15f42f957c4bdf5ee2f657acbd35e82f35794bc75e22eed764ba95d32e8d734b975ca2e4571cb855c12de56e0b675b22d856b0b555a92cf5674b3759a2cc565cb2b5942c95644b1f58e2c6562cb135882c35614b075822bbd5ccae35702b755b4ad756a2b4559cacb55b2acd560aad5552a85530a8f5432a0d500a7d53d29dd4e8a6b534297d4b8a4d522290547ca3b51c28d5464a235102875434a17507282d4049ff4fe27b53d49e74f227853a49cf4e6272538c9c34e026f53749b74da26c535c9ab4d4267d3389934c826353089814bf25ed2f09754b3257529c9454a124fd278933498249d24892148c245522490f486240d1f48f747a23c51dc8e5471237d1b88d946823351888c145c22d51588a9453227512888b44422150f887343521850b084f4262125080837417209503881340820350087fb3f91f74fa87d13e71f2cf907c53e11efcf787b93db1eccf607ad3d21e84f3c79b3cc1e54f2478f3c31e0cef47713b41d64ea074d3a51d1ce8874139c1cbce4c7233901c74e3471738a1c44e1c70b3841c14df86f93781bb4dd46db3661b24d8c6c335a1a94d4469f34e1a64d2068d3451a1cd0868133f19d4ce4669333198ccb465732a1944c9063f31e18ccc6062d3151884c3c60f3061824c0c60330017f4bf45f72f717acbd05e52ee1764bac5d32e81734b945c12df16ecb645af2d616a4b4059d2cd165cb285912c7162cb105852c115fcaf85792b8159cac85612af156cab05552a9153ca985492a3150ca8053729a14c4a50525291147ca3851928b144ca2050728213d49d84e327013749b44d726a134499c4cb26413149844bf25e12e496c4b325812b49544a7252128493c49b24c120c8dc4472130fcc7a43b11c80d8c66c31b17d0b4c55828512f08dc42c1ef0e406842f4153099042c1bc0b103900e4000fe05013655132443f8130519544c910fd055d3059532443f41535d9054c910fd054d6541132443f4153459054c910fd054d0655132443f41514c1654c910fd05413655132443f4130559544c910fc85015655132443f11544d90550d10fc45513059543443f11454c16454d10fc255136415424c3f09535190550930fc254d40595424c3ec1635d9054c910fb058d1641532443ec163419544c910fa85910655132443e91644d90550d10fa259136415424c3e8964419544c930fa15913655132443e6167541654c910f985950655132443e6161541654c910f945953741953443e51654d90454d10f945953141953443e51654c17654d10f945953059153443e51654c11654d10f9458d5741953443e51635450654d10f9458d5059543443e51635416454d10f9259506551324c3e49654193254530f9258d50595424c3e4963541654c910f924d56059132543e45654d9544c910f91595164c9514c3e456355d6) else (0x48306218100000088604098404000000000013a012084e8123f0408830400008830400002830402830400000000000000000100c102d040b410004830400000220c10122014030500c10004830400009c048a0c30000000000000000000000000000091850700c314104000000000000003a0278830c00000240c18830620c188304000000000a0c100a0c10010640c29030400000000011b00c20000004880402840400107ea0c200000021f50308000000000000000000001220100a0c100048604000000082248809418118788609218100001218100a0c10006030400000220c150604000000a1010000004880404860402830402830400108c128405418100048605418148604a10128304a0c100048604a0c190304a10150604a101000506054181284040fc0bc0b03216040000000000000000000283040000000000486040216040b4102d0452c858214b04000000088305220140304000000000000000004b04004b04000100a0c20402830800000466030811980c200000021604000000000a0c100a0c100021604000022305220100a10100000a0c1001350502000000000000a030400002210400000000088c10002860400008860400000000000000000008460508c10000000000000000000208c10002160400000000000108c10088c88422160488c10000000000000000000000000000000000000007c61120c302f02c1880c0bc0b084062101a00c60378224885062841428808407c06c85161220d604882c4a201b1848831407c85e04121120c512c22202101f4841428808007d06c85061220c712c22202101f21b4841031c0bc0b121820c404d02f125214486144c449408c85061120c603112502301f417883180c408407d05c21240c604d13802f425886283180fc4e00be041220a0c6037887106284403140de089221418a1100c61314a201b117214c83190c488807d05e05240c602f02c210588886582180b008c084841611608603f02f02c086203141000dc0c00b421880c604d03f02f02c2148868831e0a206a04c03fc1bc0fc00712311d11611410fc88e87e85e84e82280a406ca6a04403e42fa1ba0fa00902b01d11b81100fc0be86e83e8027235908c7b63c31d58e4c6f633318d8b4c5762a314589cc4b624311586cc2d6123085830c15609303d80cc036002ff57))))
def genIndex6 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x1739f004517c01e00f003207c01e00323330f36de0082d782b49681c321ea4a03c7001d5a66716be00c0738c71d086b354cb29d5fe00314f80198da9ff00454bc01e00f001b4577b120c8ce56bc01916e94f803c01e00f007a31e85c01f0a7803c016ce49b048813de00f007802188236e20f800daa1a0cac0cb3c01067f007803c00d2b8547801461e00d2ed92bc0112e59eea8fc00cd2d04b89558be3c6847802cdbe002897801cade00c469c6a1da311f007ab14278eb2091e0fc01e00f00780158fb0df00663ebc445c1acfe4eed12272d8e2f3c99e00f007803c01e00f007803c01e0060ef803d55e00f002c7fc01e00f007aac2912cb3197803c01d2fd22e03041beb84d4c8d7c00c9a945825c27525152a7803807e9926d8a9b1c3e0061007a2206624a4b029321c8cc81d0c3d85be00d30641159123b7156e27489e00acff803c00e2bf007803c00737d23d3068d2cda831296c242e26f007140181e55da38d4291cdb35dd7803c00e5824df803c01e00c482f9882d910f1ff803d4be00d247803c01e00f004e57c01e00f00100bc008d7f007803c01e003927800893fc3c19f90b0c6e617ca78000a7e0080df803c011666277803cd0a0510af967c01e00f006192523e00c1c78023c2066b4498f7c01e00a47b6dfc0094cc6f1c1803f25e6686db5c00d60e8af803035e00f007803c01e00d7100e75b3e0028e401832e4d31329010d10c40f00079315b46af00570bc01351817c843c00623f007047c01e00f00780081fe00f006733c002a0f007802b0f207f00006699242cc668b94e14037f1f2a5197442e56c7801c172bdc53cf44e600b1a42ea4e49b538f00308ac436180b0dad3c001da9954b9bc01e0002bf803c008b2f007801c9e3015b27803c01e00f0043a790f36c959947bc013e396ff8027a4ce3f147021a9cc5fde4c353c00c17373f803c015eb0364d125bb196f006afc1426345c678000a4d288c804308600188140204010408104a0402011c01860c02841c07c00ee08200c00104900a1821010cf6401810d5140000080080002183)
def genData7 (j : Nat) : Nat := if 11 ≤ j then 0 else (if j<5 then (if j<2 then (if j<1 then (0x9435d443e86c9286ba887d0d4754d544cb8e2cb40ae032f1c595815c065de193b0601221bc32160c0244378524c1804886f0a098300910de09870899221bc13060a5344378260c1486886f049d8300910de090b0601221bc10260c024437429082464886e8521044c910dc94230601221b918460c0244372286c0087886e450d8010d10dc4c1a80a1261b6327614024436c642c2804886d8a098500910db093b0a01221b6121614024436c20ac100b886d84098500910da942b0601221b5185a0c024436a30ac1804886d44158301710d8aa1b0a21e21b1543614434434e50cc28048869c6198500910d38b2b0032e21a7165600654434e20ac300b886995958219710d32b2b0432a21a556560c65c434aacac18ca88678de32700910cf14150e012219e187a0b108433a2e6c00e78866621d4341130ccab9b0839e21995736107344332a87c02e221e6550d8710f10ccaa1b0e21a219953761013c433290ea1a2898e63e1e8250c43cc7c3b04a188798f84e0d744cb31d25c3a8621e6364b8750c43cc6a3b072106397287614024432aae6c28e7886555cd851cd10caa9bb0a09e2194d835d6420c70eacbc02e232e1d5958719710c3ab2b0e32a217c3954c132442f853098264885f064f808c910be0c9e0a992217c193c1132442f832718264885f064d054c910be0c9901192217c1920dd03442f832382a64985f0647044c930be0c8900992617c190cd532442f813098264885e8650808c910bd0ca100992217a19408232442f432810264885e46503740d10bc4ca100992617619520232442ec32a40264885d8654208c910bb0ca840992217619215d05442ea32a1ba06885d464c5741510ba4ca900992616719615d05442bc5258ba200857865f205c620af0c86e5396215e190a07748cab9327212e018d6a6404750931ad348f08ba4655999011d344c6b2b281ba2688565644474d130ac7cbb04a188758d97a094310eb1b27c22e91955ca5f8541510ab8cbea138ca15719188175082ad3242ba0a8855664c5741510aaaca86e89a2152d9511d424c6a3b2a23a6898d47654474d130a3ccb0ae82a213e39849c024427c73081004884f8a63708c9109f14c6e0992213e292e01734427c52543e0a884f8a4a87c0d109f14950e82a213e292a1d034427c52540e0a884f8a4a81c0d109f0c9d05b82213e190a07748ca7c124c02ca884f464c82415109e8c9901292213d193201524427a13098264884ec650808c9109d8ca100992213a594e1e32c4272f30a1887884e5e614310d109b9cc20a02e2137195202324426e32a40264884dc2615054910978cb10482a212f196202524425e32c402a48849de61651971093bcc2ca32a211f190a07748ca3cb2fc246588475e61731cf108ebcc2e639a211cd932097654235b29c3c658846b65282dc131) else (0x68847f653825d9538feca700bb2a71fd92e117654e3fb23c02eca9c7f643845d9538fec8702bb2a7fc13641532443f826a82264887f04c1754c910fe0982ca99221fc13055132443f82608aa64887e8501544c910fc8a026aa1a21f89404d5424c3ec2a0b2a64887d8541544c910fa8aba60a9a21f515341543443ea2a2982a6887d44dd5054d10fa898aa0a9a21f513055953443e92a682a84987d254d054c910fa4a82ca99261f4950551324c3e926a83264a87d154d754c910fa2a9aca99621f455359532443e8aa6aa264887d154d154c910fa29aa2c992a3f314541153443e52a882a84987c654d4055130f8ca1aa0aa261f15544d543443e1aa89aa84987c354d4255132f86a3aa6aa265ed16341953443d1ac89b2a89979c59d5059510f38b2a0ca9a21e716154165443cd2ca83264a8799595164c951f2cb1aa0b2a61e593558163543caaca9b2a7887955953654d10f2ab1aa2b2a63e553558563547c9acea9aca997935953655132f26b1aac992a3e4d6355932543c9ac6a92ca9978b5954655232f16b2a8caa265e1d6454d6550fc3a8ab1ac8a9f725d9054c930ee4982ea99221da9405d5424c3b1a8e9b2a89975655d3054d10eaca9aec82a61d593754153443aaaea9baa68875555d3154d10eaaa9aec8aa63d553754553443a9aaeb2a649875355d544c930ea6a9aea99221d4d53597744cba9a6abb264a8f534d5764c950e9caba80aa261d3947541544c3a5aa8baa849874b51d5655232e96a3aacaa265d1d5750d544c3a3aa8bb26aa1f4751d5355132e8ea3aa6aa261c7967541654c38f2cea82ca8871d5d95759510e3ab3aa2b2a63c7567545654438daecabaca9971b59d5259532e2eb3aa6b2a87c5d6754d654cb8bacea9aca98f1759d5359530e2eb3a6ab1aa3c5d674d5635437c20ac2264886f46013550d10de89830ca9a21bd130615434437930682a84986e9521544c910dccc1a80aa261b9943601544c371b06a2a84986dc6015654d10db8ac20aa1a21b5983541654c36b306a82a8986d654d8059530daac1aa2b2a63b5553605654c765a90aa264a86c76115359543d78b420ca9a21acd684d9544cb4f30ab02c6a869d6156158d51d2ec2ac6b22a79cd835d5424c335a8ec32a91966b51d8655132bf0c82ca992217e19055132442fa326832a6885f464d0550d10be4c9a0a992217c990595324c2f8b26b2a65885f164d654c910bd4ca20aa12617719541953442ee32a822a6885d36553655132ba6c9aac992a374d9355932542b9b2eb2a649857364d65dd1329f8cc20ca9a213f198415434427cf24c3aca884f3e4183595328fbc8b0eb2a871ef9261d654c23df24c3aca8847b64f825d950fa0a9a0a99221d9143a057010fb2286c0ae021f62a49435c043ec4c9286b8087d869250d7110fb0b24a1ae221f43a4)) else (if j<3 then (0xab0c9aa86886f54dd8654d10dea98b0ca9a21bcd9460d654cb79b22c1aca996f36418359532de6c3a6caa265bcd864c9514c379b06b2a84986f36093655132ddca030caa261bad485913254375a8ec32a8996eb5098655132dcea1b0caa261b7985419435436f300ab2a8986de6015654d10dbac3aaca9a21b7581559534436eab0b2a86886db61d5655132db6c12acaa265b6d56611325436bb0a9b286a86d760d5655130dae9ab0ca1aa1b5d35619315435f2d0832a8986be5a10654d10d7ab42eca9a21af568459534435bad09b2a8996b75a13655130d6eb426ca8a61a7d685594354b4fad0ab286a869f5a1564c550cfcc3a0caa2619f987419534433f300bb2a89867e6017654d10cfbc8b0eb2a879f587459534433eb02bb2a68867d5e17654d10cf7c930eb2a619ef9261d654433db0e932a89967b619855d132cf6c12ecaa2659ed785d9544cb3daecc2264a867761d3655132ceec3a6caa2619dd835d9544c33ba6ec32a68866f51d8655132cdea3b0caa26197d87559544cb2fb0eab2a89865f61d5654d10cbec2aeca1aa18fd685d9544c31fad0bb2a6885fc65d6540d10bf8c8aca81a217f19059573442fe320b2a86885fc6416544d10bf4c82caa12617e99059532442fcb2eb2a64885f9659544c910bf2c8aca992217d99341953442fb320b2a68985f564d7654d10beac9acaa1a217d59345953442f9b2caa264985f364d655d132be6c9acaa12617cd9359532442f7328832a8985eb6517655132bd6ca2caa12617ad94499544caf3b289b2a8985de6550655130bbccaa0ca9a21775955d953442eeb2ab22a6885dd6551654d10bb6caac8992a175d954d9544caebb2a9b2a8985d76553654530baec9aaca1aa175d9355931542cfb2caa2c6a859f6595358550afccbaca81a215f990595744c2bf320b2ae68857de45845d953afacbacab9a215f59759513442beb22b2ae68857be59855d132af7c9300bb2a75ef925d943542bdf24bb262a857b661655d132af6cbacaba2655ed97595424c2bdb2eb2a648857b649655d132aeecbaca9a2615dd935d953442afb2abb2a89855f6557654d109fccc20caa2613f998419534427ef2ec32a6884fde598754d109fbca30ca9a213f79361d654427ef22c32a6884fd6617654d109facc2caa1a213f598459534427df2ec32a8994fbe5987551329f7ca30eb2a653ef92619544ca7df20c32a8994fb66176551329f6cc24caa2653df9460d654c27bf20c1acaa1cf766136551309bfca30ab1aa137f906156454e6fb30ab286a847fe5d86551328ffcbb0caa2611ff97619534423ff2cc3aa89947fe5987551308ffcb30ea9a211ff9461d654ca3ff28c3aca9847fe4d87595108ffc930eb2a871ff9161d654c23ff20c3acaa1c7fe4187595318fecc2ecaa2651fd985d9544c23fb30bb2a) else (if j<4 then (0x9573443ee2a0b2a86887dc5416544d10fb8a82c8a9a21f715045953443ee20caa2a6887da5416550930fb4a82ca99221f655759532443ecaacaa264887d9545654c910faca9a0caa261f5953419514c3eb2a0b2a68987d65413655130fac9aa0ca1aa1f593541931543eb260ab2a6887d554d6550d10faa9baaca9a21f553545931543eaa62ab2a6887d3559544c930fa6ab264a8a61f4d535d9544cbe9aa6b2ae8997d354d6550930fa6a9aca99221f4d53499544cbe9a6caa264a87d34d5644c950fa69aa64b0aa1f3940559544c3e5aa8b2a84987cb51d5655132f96a2ac8992a1f2d42559544cbe3a8a9b286a87c750d5655130f74b02c8992a1ed963419544c3db2c6832a6887b658d0654530f6ab1aeca9a21ed56359153443daac68b2a6887b558d164c550f6ab0a6ca8a61ecd6359132543d9a6c992c2a87ae5910655130f4eb226caa265e9d644d9544c3d3ac89b286a97a75913650d50f3cb2a0caa261e796541953443cf2ca832a29879e5950650d50f3cb2a0c98aa1e796055163543ceacabb2a68879d5956454d10f3ab2a2ca9a21e7565459514c3ceac2ab262a879b5957655132f36b2ac8992a1e6d654c961543cdaca932a89979b5952650d52f2eb2a6caa265e5d654d9544c3cbaca9b2a6887975953654530f2eb1aaca1aa5e5d6355943543cbac6ab262a87974d95358550f1eb2a8caa265e3d65519544c3c7a8caa2c6a877c5d97540d10ef8bb22a81a21df17641573443be2ec82a268877c459055cd10ef4bb20aa1261de97641532443bcaecbaa64887795d9154c910eecbb20a9a261dd93741953443bb260bb2a6887755cd7654d10eea9ba2ca9a21dd5315d953443b9aecaa264987735d9355d132ee6bb26aa1261dcd764c9514c3b9a6cbaa648876e51d0655130ed6cb28eaa265dad745d9544cbb5a8e932a89976b5197550930ecea3a6caa265d9d474d9544c3b3a86bb2a89875e55d6540d10ebcaba0caa261d795741953443af2a0bb2a89875e5417654d10ebca82caba261d795059573443aeaeabb2a68875d55d655cd10ebaabaca89a21d755745953443aeaa2bb2a68875d545655cd10eb6ac2caba265d6d57595744cbadaaeb2a849875b55d654c910eb6a92caba265d5d57595344c3abaae9b2a89875754d7655132eaea9aecaa261d5d535d9514c3aba6eab2a6887574d57650d50eae9aaec98aa1d3d47559544cba7a8eab2a89873b59d644c950e6eb1aeca9a21cbd645d9544c38faceaa2c6a871f5957655132e3eb2aecaa261c7d655d9534438facabb2a2986fc6418654d10df8c3a0ca9a21bf186415434437e30c822a6886fc6050654d10df8c02eca9a21bf180595434437e300b22a6886fc6011654d10df483308992a1be79261d654437cacac2264886f660d0655130decc026caa261bd930619534437) else (0xbc08dc085407cc079c076c073c070c06dc06ac0624059c051404e4045c03d4034c01bc013400540023ff43febbfe33fdabfd23fc9bfc13fb8bfb03fa7bf99bf96bf88bf803f6cbf643f563f483f3fbf3cbf2ebf263f1dbf1abf0cbf043f013ef8bef03eed3eea3ee1bedebedbbed8bed5bed2becfbec73ebebeb63eb33eb03ea7be9f3e913e833e753e6cbe643e613e5e3e55be47be18bde43d9f3d5a3d153cd03c963c673c3dbc03bbc9bb9abb663b2c3afd3ac33a943a5a3a1ab9f139c23993395eb924b8eab8b0b86bb837380837d3b7afb780b746b71d36e336a3b67a3650b62735fdb5c9358f354fb52bb50234c8348e3464b435b40133dd33b3b38fb355b31bb2e732c332a4b280b246b21231e8b1b431853150b121b0e7b0b33079304fb020afec2fb22f782f43af0f2ed52ea0ae66ae322dfdadcead89ad552d20acf1acc82c8e2c59ac1fabe02babab71ab37ab032ac92a94aa602a36aa0d29d8a99ea96a293b2906a8d228a3286ea84aa81627e1a7b8277e2744271526eba6bca6932664263aa60625d1a5a2a568a534250aa4d62496a467a438a409a3e023b6a387a363a33a231622e722c32294226aa25ca23322252217220921f5a1ab2181a152a11e20e9a0b52080a04c20179fcd1fae9f851f561f219ef29ed41e841e4a1e159ddb9da71d889d331ce31cb41c959c669c379be79bb89b841b659b2b9af71ad31ab49a859a569a381a1419ea99bb998719689944992098fc98de18b49896186c983d981f17ea97c1178c97631739971016e116b216889654161f95eb15b69582154d951914fa94d114a7947e1449942b140713dd93a39364132f92e5128f9250120591c6119c9157910790c8108e1049100f0fca0f900f4b0f218ee20ea28e580e188dce0daa0d808d5c8d178cf38cbf0ca08c7c8c3d0c088bd98ba50b708b470b128ad88aa40a6f8a3b0a1709f889d489b089870958092388ef08cb088b886d082d87e307a90774873a870606cc0697865d861305d38573053384f984bf84800446040c03cc83a303740350031082d102918257821d81e381c5019b815c011c80f300c40074003480007f85d9054c910ff0b2a0899221fe11641532443fc20caa264887f44dd0654d10fe89b20aa1a21fd13641153443fa262832a6887f44c17654d10fe8982caa1a21fd13059153443fa2608b2a6887f24d90550930fe49b20a99221fc93059532443f920caa264987f24193254530fe29b2ea99221fc53655132443f8a6c8aa64887f14593254530fd4a320aa1261fa940595424c3f4a8caa264887e650d6541130fcca1a0caa261f99404d9544c3f2a8c9aa86887e351d3655132fc6a32a899261f8d464d5424c3f1a849b2a8997dc55d6540d10fb8aba0ca9a21f715641153443ee2a2b2a06887dc5450654d10fb8a82eca9a21f71505)))) else (if j<8 then (if j<6 then (0x2f43683d00501902403405c09d11a1341e82241381982e0440680b813a1b41e80282002d0410600a19302404406c0b70ce0dc01b0a20d41301f03343f06d09c0f40f002c1a02f05248c8e91b22c4508790d911a1f43685d09a0f41220940d81432603c0698cd11a1141e822c4d09322003c4610bd11a1141e82280d81422003c0690bd11a1141e82281481b22e0400780d51842e4348390058a813445c0800f11842f43683d00502903645c0800f01a42f43683d00502903626a0880e01b42e85686d07a00b03e05049811020218418e07c0a09302404408086106400d0162204208310430a824a2688b81001e23085e86507a00b0524940d91702003c0690bd0ca0f40160940d81401e0354610b91121241c822c1281b02803c0698c511a1341e82281289a12603c4610b511a1341e82281281b02803c0690b511a1341e822813025110210418a2a01382604a220420831e1441a82603e06687e0da1381e81e0058290280380688cb0fa1ac2683b03a00b0300440700b10c20c400e0640901101e02c43083100402b05248c8e91b22c4508790dc11a1f42f04e04702903626a0880e01b42e85686d07a00b0560744dc1101f82f83703e004cc7bcc684c5fcc51cc43cc3b4c32cc24cc114bfdcbefcbe74be44bd0cbb7cba9cba14b934b854b71cb694b60cb52cb4a4b3c4b394b364b2dcb1a4b11cb094af5cae7cad44acbcabdcaafca9c4a834a64ca5c4a4e4a45ca3d4a3a4a2c4a1e4a15ca07ca04ca01c9fec9fbc9f8c9f5c9e7c9e4c9dc49d949d0c9c849bfc9ac49934990497cc974496bc95dc94fc94cc93ec92b4928490f490c4909490648f2c8ea48dc48d3c8d0c8c848ba48b748a3c895c892c88a488748794860485d4854c851c833481fc81cc80ec80647f847e4c7e1c7d3c7cb47c2c7b4c7a14798c795c77cc779c776c773c770c76dc754c73bc738c7254722470ec70bc708c70046f7c6ef46e6c6e3c6e0c6ddc6d546d246c9c6bbc6a2c69a4691c6894686466d4664c661c65946564653464ac647c644c641c63ec6364633462ac627c624c621c61ec61bc618c60545f745eec5e645ddc5dac5d7c5cf45cc45c945c645c345c045b245af45a6c5a3c5a0c59dc595458cc584457bc55d4549c53bc52dc52545174503c4f5c4ed44e4c4d6c4c344c044bd44af44a6c493447fc466c458c43a4426c41e440ac40243ff43ebc3d843bf43b6c3b3c3b0c3a8439a438c4383c375c367c35f435c43594356435343504342433443264318431543124309c30142f8c2f042e7c2df42d6c2ce42c5c2bd42b4c2a6c29e4295c28d4284c27c4263425ac2524249c2414238c2304227c21f4216c20e4205c1fd41e441dbc1c2c1a44196418dc17a416c4163c155c14d414a413c4133c125c11d4109c10140edc0eac0dcc0cec0c0c0bdc0bac0b240a4409) else (if j<7 then (0x7c0a09302404408086106401802203805886106200703c0548981202244083103200481e02a05009a1242284103203241001f03c04d0921142081901920b80d01502804e83503503400903c0540a01382504608406806482003e07809c1282304203403240980f01cc2d85106206a0480120940b81011802c50300440700b10c20c400e0640901101e02c430831c0c01101c02c43083100381301e03a85d0a20c40f409002413025410811018a0981288810820c410c2a01382604a220420831c1f81f0280480848670820dc1480281e029036a684981001e0354648690658bb1502684980f118a1941a80241f81f0280480800d21642543584107609401a0fc1601f0280480800d216426c3a86b08a0ec0a803c0f8141260480800d21642443083100582f0584941182102c0500901050d61041d82345409a22e0400788c21642543283500581902003c05886106200707e07c0a01202003485909c0d61201d82301f82c03e0500901001a42c84d87c0d61301d81381601f22e04c0901001a42c84e06c06581f02824c0901010d61041d82100503f05807c8b8930240400690b90d20e40182a04d11702003c4610bd0da0f40140fc1601f22e24c0901001a42f43683d0060a813445c0800f11842f43683d00503f05807c8b8930240404610bd0da0f40180640800f016218418801c1601f22e04c0901001a42c84e06c0658a824a2688b81001e23085e86507a00b07e0b09281f22e24c0901001a42f43283d0068a824a2688b81001e23085e86507a00b07e0b09281f22e24c0901011842f43283d00680f01622042083104301902003c05886106200701e02c4408410620860584940f9170260480800d21642703203300780b11021041882181342503105c08c1001a02e04920940b81001a02c504c0600880d91802c685106a0980f819a1f83684e07a07801604c0780ec1782903203b02800922444443f06109c0c40f00201401a02603806f06e0720780120780a81202221f03084c0620490320440780b10c20c400e0780a01202021f03084c06204904007c0f01342484508206406800a02a05009a1242284103203400482803404c0700d60cc0e40b00241281702003405c8890920e41120340590820840c810c0940b81081802c501e02c44084106208601e02c4408410620860320440780b10c20c400e44888887e0c21181881e00401e02a04808887c0c21101881240f01402404043e0610880c409203c0588810820c410c0e813a2503285c0921001e23005a092c12817020034058a0a40d91802203c06a8c217a1b41e802c2002d0404600a2930240440710bd0da0f401a0ac0ec1902203c86c0bd0da0f40140640900d01702744684d07a08904e0660b81101a02e04e86d07a00a03204807a0d017a2342683d0448270324600880f41a0) else (0x211021c83284807400807e0bc16410010219018e1001b83005b04404086406403701021e0320420740072588881081f4360508848420648350688710d48810f41842603241b83344522043d0610980c809a4e01782924a8510918890d20ca2624941181b22e85109184906483f2700bc08086506a0070584941182103e04242083500482c0420580a01202103d43584107608b09a4e01792542901a01e00201b82f05a0b10a18810c20c805e2b81682c42862043083201882304207c0b884a06384d2700bc12c86506a0870620941182122e21141a82202783720ca1001a8218278370600b443003a04384f05e0b043003a04304f09a0fc1782c42901a01900c01782e20d210818c1341f82f05905209486506403105807e0a41290920c784f220209e0bc1611491101a018f81301850b3018509e4404135163030c1782c24a08c1081602804943184106609401a07c0a213022041032031c0f8144260480881040c80c803c0540a01382504608406806482003e07809c1282304203403240f01502804e0941182101a01920800f81e02704a08c1080d00c903c0540a01382504608406806482003e07809c1282304203403241b8240460881082003f41842403904a06801a09812a0840880c545009c13025410811018e09e1281982e04a0808c016402784a0660b81282023005c09245442513505c0800f11902c804a05c0808c016284205e07c0b0141268490858750d61141d81500701f02824c0901010da1041e82100501f02824c0901010c20f40880241d02784a0660b81282003c4600b2813c2503305c0941001c02e04920940b81001a02c508e0d00f81d0362688c91782403c06e86d06607401e08c5102103e06c8c91702904a08686d06607401c0940b81011802dc3b84702402502e0404600b140f81412604408086106200803e0504981202021841880201182204207c0dc1982e0508911060cc0e40b003813c2503305c0941011802c804f0940cc170250404600b812482502e0404600b141d02784a0660b81282003c4600b2813c2503305c0941001c02e04920340588810820c410c0940b81001a02c502e0404600b710e10c1b82201281702023005d86307600804a05c0808c016280d01622042083104301f02824c0881010c20c703e050498120220404308320128170202300598870ee19c2920940b81011802c504c09444084106208604e09444084106208601a02c44084106208604c0944408410628a804e0981288810820c704c0944408410628a804e0981288810820c704e8940ca170248404600b2012817020230058a0991281842e0450800d01682490300440700b10c20c400e0780a1130244440810620640090300440700b10c20c400e0640901101e02c430831c0f81442604408206406381f02824c0881010c20c401))) else (if j<9 then (0x901182204007c89d0610900e412812c1f93805e218c2a83500383710e418c2a84806a0470740ac1390b110a16410e0fc9c02f11061541a821c1d23905609e1290b110a1641120fc1782c0530408408630a80d81141001b83005a0aa0890810c61501b022c1782c84a44044206181fc3805e0b092886406383705e0b41608810c61441a82900502f15c0b41608810c61441a8290050370600b61311111081870810e41b83005a49843203202083005e0b88988850b00e41120dc4410630aa11410c0dc1802d210218c2d021c1782c210218c2d02181802f05d0a08988840ca1401c82281a8340662204398510880d41481281b83311021cc2884406a0a40920dc1b11e11081e018c0dc43c0640840c507e0bc1601040d00c624e4941081642804885883b04a00a2584941182103e86c88503502483704541942403503400704e8981282102c04885883900483f8700bc1601020c80d411009c108160248440810b107208904e0840b01221620d41480201382644a0840b01221620d41480282043906e0c01681120c80d411209c108160240450810b10720940140bc16210311018019821c1602304207d08184006608824e4989282102c85009083500483005e0b90998820c21081982600514b06e0c01692642a42043203500504d05e0b092a1421021901a8024160250460840f91010880e40920b01182103e8780b91010900e41144b09282304207d0d884206a04906a0d019a1a91141842403904a04a06e0cd11488a0c21201c82502482c44a08c1081f22021001c81242483703c41e03204406a08804808c1102003e0790d113a0c21201c82301182103e0790b91010900e41120fc1c02f0584404420680720890748e41c02b04e42c44482201d02b04e42c4428590438400720dc1802d22222103403904503a0728e01582721622142c82242083005e0b88988840ca1601c82282083b0600bc1711311081942c03904584906e4784420700d01201c822420a3b0600bc1711311001a01c82282023906e0c01691111001a01c82281fa3805e0b08808800d00e411212d1c8370600b49300810d00e40141351c02f05849404086807200945808e5101b02884908184506482103e85c08484907200705e0b109210910218418e2d81182103e2790921090820c925808d1102103e05088484206c00a1440841001f036850c248330248360460840f81e22021101900c61282304207c0b884406c0090440840f81b42921081c81600482f0580950848890c20e41102d81602304207e0941010820c905e0b08808840c00c606c0b01182103e87888084006484d8700bc1602511081901b00241b83005a44444206006384b8720dc1802d04c22103203600542c0462881081f03641201d02302503706c22103c0600900e80100fc17c12820220432831c1bc2) else (if j<10 then (0x141820283040fa06082082290940c4a060812054302004628208b01885041018302000a10100000050608062010000000000660ba83060ba8305418190c0d060400142020000000488a0c1014101000014202a1015060a27042683f05e0b1080a8b4094860e164830a0fc840916824e9418487e424830d16283089d0380c189643c283e6114186000218418520c105a84a44060b5094880c2483706ca1040800b4209e1341f82f0582a3304541838240a1f90840c346608061e436030c19a229101833445223018887c100090c082d90c102d90c14860419d060819d060943020000000412506104050610405061422508100042e06160309c1a0c0c86054202a0c12400c86054182a0c109a450221e0d06068182a1015080a4d84741301894181a0c0a8406440322019100d06068303218143e0a8405418252c13a16906214b050b21231120c429a0bd11c869062a164241503050b212310194b42c141f04a59880941820040506148404202830a0f820b9111880cc4020b4430830c008d80c2a0d40c208d80c2000506084b50612830425a8308c382a101000000000906098804c402048306418262018670ba4250310268253701840224446148405118285813100c84054182a1015060e03060b41208085aa18243e0c4b22ca0c34240c2182c122143e141204086780c25080e0304084908c2c06081810183e080021f04000000001420248c122c0800121048903092118508e10850860b04c1012420800123048b112081782c02804808286106a0080460840f814024040c228350049270420590a01201e42d4358410760940180bc160294288490858810d616c2083b04602304207c0da144248414358410760ac09849c108164280490800f216a1ac2083b04602304207c0d917424840c2483302502304207c4f217906a06401008c1081f42e44281d001c1782c052495092103112184198228161250460840da1242061041982281382102c0488588350520080584941182103e21041982500482744c0840b01282042c41a8290050270420580910b107209401009e1282102c0490890b10720940140bc1621091021841c82500412c0460840f81422021081982600512724a0840b01402404143184106608b05e0b092a10311018c10e0b09282304207d08184304403f05e0b09281010c80d81100b49382102c85009083304a00906e0bc1682c42862043083304a00a05e2b81682c42862043083304a00a0462881082003e850c2083304a00a05a49c9302102c0550a01202220cc128030200370600b49301110c80d811208c1081f22e21141a82302412c24a08c1081f02e21081982241081f82e4404220318164250460840fa1e22021080462881082003e21041982503200a0460840f88420660a800e0901182283444c422035052058014) else (0x4e8094830e0f984506193a051fa8608092830a4202a0c1024a0c2274049418687e420830c0fa83094182001250c20c342562043083111fa06091d020b5430407d43040b5430830e018340c143f40c29060a1f206100048304115068061c0306818208a834030c13c8608138125061a830413c860813a83089d0125061a1231121841880bc1618890c20c590c0a2c5061283064182018890c102d90c11840416c86080000000024408608005a0800b41308090604a0822508182e4446208308002d31021835080d04051601f091381208031141820672228306003391141a0188000013f03e4183506083a0241040040080083a02410061c435040d1d01208050808008a018407c43886806200a0c1001f82f058421018a0e813a030c0080a0c25060840506103a04e80c3002328408c38289c108ca1020820b90186a101001688810c20c4000000001988710880c411021c4220310007409e4186003a02520c3000a060c8306418320c100)))))
def genIndex7 (j : Nat) : Nat := if 3 ≤ j then 0 else (if j<1 then (0x8c577800f0007c48cc0017bf000243bf45f4e382d3e003c007800ba514a65e190e198057e003c00780055b9e1b10a9f800d14184bbc004f6ef0004c179baf800f00086e4c39b9aaf001e002cd76ef0f001e003c0055a07a33e003c007800b66414d5477d93882f5663ad57e9750115b351d5db866b0ae6bdfca37ee5027aca79da064095351e001c8a30519613e00383850c9f0012de41d3435e865fe003c007800f0010c43c002a5ef001e000d8a5923f001e003c00780050d1e000780282d0337e0030b56058f001e0038621004f00011afc00627b8180016dca03c3ef000f077dc57800f0001b9dc4ff47cf001e00304a7800f001e0038ca7800f001e003c00049af001e00005830aae617e003c0014fbda01925b487f80018045bcbc007557f001833fc007800f001e002f9c7800a0c9e003c1338423a571cf05707800f000f4ca937f800f001bde8ddb78003265e003c00644706c1e000d787800cab7e003c007800a240623dd65e28bf001e00259d5ab78cc185920cff800f001e000032ba41f001e003c007831e29932efc0038bbf6234417c00780051fea35318f7816423329bbc0038888553e0fdd0d5e428311fc17c0030e3f001e0032d8f800f001e00094d78006dd880aa5c87800f0016e2fcd1f80080eee103c00649d01c3e0002dca0a5f0004170f60f800f72ba541dbdf94af001e003c0018b7b746c203c0078003db5c00bc003e6d60a1e003c0002b0a07943192437800f001e000194092af307f1a90698741f001e003c002b74f001e002c234025958be002021f800f0016333cd4f2b9ea216c8b05f02f52593e003c000127f000698000878000e1d461699047515293e001079f8008767e00159e7f06f0010da10d9e1b0e0faaaf887c608c3585e0001601b8ff001e0011d0f800f000656ae3c38fa452923d49ca539965894c23c00390b3258211fc001192881e22060dabd8af0008636098d082e96865f6880a551684fe003c0010e7f000755a75b7800993761ebc00291bb5d7e003c007800864a460ad2e48cef0002cd98ce6d5324cfe003c0002fcf001e0020b07800f0014c1169f7800f001e00039a7800f001e00324e3145610df212d47f80070ffe003c0078f4d094bc4fc007800f001712248ad2de109df1a7987302cf001e00009e780000004100010124354024714f4410800000820190050cc0155410410454ce0872047a70cb1550124c30261c224201b34b34508214102110f0c044428614d41f7c200a0421962011cd1170060400002cd3491520000050010000800450b61214006011010010003000006401c00010050070c01c70010410c70cb0002041821008c304c5031811921c90893c820610610000238d0c130e00204d20018304a2c00800802c32c108e2540040060830011403400439850845f604204004e) else (if j<2 then (0xee4c6ad20872f04c32854cfe577f800f001119e4c302b181b34ed242f7800f001e0023aa801170c1e003c006805f0019028076436f22a9e002ccd78002191e0035497800e6e4431fc000a1cf00080d106e788952e31d1b036ea97417fe00301bd876c07140a19b81963f001e003c002555f001e003c0064cde1dbe001c0a42f6112ad40bc007800f000f49fc000c7a15f1e0025317800f001e0021b6780085bac1e1381f80044b213245a2b49ff001e000c6c780076c68347c0013374a176433c007800f0007c32c5ab651f001e003c000100b427e003c005d9f461e030d0aec7180515e003c0028201626a15295d4d2a523e13f21090acaf001e000475f6eaf00170c7c007800f001e0028a1fa5d853be002ec713524ebde003c00035432ed034bc007800f000012cc1f7800f00031dfc000cdbe249e001129656af001e003c00640739100c03c007800f0011678aa0215ef0004633c006e71f98bc5b688322f9334fe00048b7800d52a6343c0051591901c35cc85275b76e6eca7c002cb001fde0002591537035e954b163f800f000cd2ee0c7800da8aa1342b48cdcc8f78d39e96236974e2699884f780074afe44fc0009a0f001a00fcafe0d573486e93c002bb721678b5c9c2001f44c366b4c81746f93030027ba000dd52b1e00018e7daf764661a9bc3f1916b13e003c000909f001604f89f52c8f001e003c003dad4ebae63fc000445d6edee4c638f800f000bb77c007800f001e003c007800f00085c3c00735ff618539fc005aaeb0abe0010297f27f0018d87c001a84c2b9e003566f199f0010187c0050a1f001e003c35b951f001e003c00400799a585209a7d14eb13b229f787f8007917c17d8ba12daa548a4d886ff800f001ee83c005508f001e003c0000a9f001e0022a30cd0f0006d63c003ce865e376abc007800909fe003c007800f000e4a4540ff19ee0fe002e01965f264d107fc003a9f3687e003c00780045fc6c7f98aa110ab59e003f7ddb9720c66a2208f69b676a37a23c0002cf119a82c44bbf922f00121bb25078004545e000c2ef800f00002afa5d7800f00120730b67800f00161592ad5d54fa70ece3c00780062c36c6883f503a31fae1c7c007800cec6cb6fc007a6c7158626fc00598a9209e0017273ae72047e0cbc007800f00121d5dd5e32ef001e0005acc55e40452b52dd4636af001e00221ef800d0c429a3c0052b3f000839ac57f800f001e001a2ce16f78c58c9cd2c48a271649044cdbf815b6b7e00398bf800f235a1e5b883f2876055147ed2a39f20de2e6be3b0461f0000390c52514de1d50ce442d635ca0a7a02bcbca4fed667e32eb8bc3b0f000a3ee9327800f000cdae4cb937efb42664fc0002a3f001e0031594a4f46da5cde89bb50df001e003c005107f001e003c000265e175e003c00780031e0a3b) else (0x6b4af001262fc006a70981995ebc000869b33b206e5049818f0018d0741dd522f001e003417456e7033e003c0078007737e000e0c90c2d685c5e2062d9253ad05215a36d4b7f9fac44bc007b7a35accd1bc9444ddeb1edd34c3a64b365f4fc6a80f359cf0002423c007db3960f809dedad0ad675351f49d57800f001e626f437800dde3e003c00011c7689e3a5243f800facca487c0058218654668b848a435f00076c1942b7082d8942f7c0078b4a725e00197dc00df0007647c005117f0004b33c007800f001e003bca140bf001e000c9cf8a3f001e003c007800351902a3c00780094372660bccf80032ab395bc007387f116093a820ba8db34de003c003184d703c273c007800f000ec64b58e162f000ce7a58d932bc669803189ff800f000800698efbb5fe4be3f3a2148e8f001e0029ab59a10321e00285b7c43b6624c93c002eb4ba53226bc006cd3f001e002547795bf000a9c807023503744f043c003195f000694cdaab087f001e003c9818bc170bec4aabf188375d1e003c0011abf001722bc007800f001e003637191d81e5e003c005d59cd93b225d5af6dba1278bd2417993bf0003825355f80011729b3f4bf992fc719f6ae65c525f0072ac85c48720ab0f6bcabc000867f00180f6e3a014b2358436845356854016a304232d944c86105f3c007800b5cbe0039727800b36360d600b8141368f659be0a62e1d973835992643626109e003c007800225be003888f800a65be0019bc796ef001e003c0012082659e0008b2f800f0019a1e8d913a759e2c95a9632049834be001155bce6f33d4460268b17368b7bcfecb43f6851ee065895ec2d190010e6195fd0f6c96c6ec8171d896728f582ccab6899e69b8ebd580f8006522c38bc00781df4fb3265446c87cf000a093c00780085e50434c49005950e5e003c007800f513853d09d7d25f001e000ecaa558a693bb73c007800f001e003c007800f001e003dd73bad373be002c5c7800f00174ee9775952230fe0001b3d033f001e003c0078000269e00080d330d426be0019c8f8003507e003c007800200d255c49980129089e0024653b3b206d13b7c006167a5e7e003c002e95f001e003c002098c053f30ca2088de62fd0e97c22d12b88d84bb0e672aeaf001c03bc0078002527e003c0061b8067be003c0030f9f001e00372efa908773e00075c5abcf0005ab7b8f7d2d701f212298c34c47b71d622cda7972962de000f9926edc958fb91aca10f1a10b640ded1f800a8cde003c0053acc11de00106df8000587ab078187897bb532e58106fb8ef000e5ac80437acf000e9d1dabf800e5da4499368fda)))
def genData8 (j : Nat) : Nat := if 28 ≤ j then 0 else (if j<14 then (if j<7 then (if j<3 then (if j<1 then (0xd8750b309ed87508319ed87508309ed874d1329ed874cb109ed849cb319ed849cb309ed849ca539ed849c8329ed849c8319ed849c8309ed839cb109ed82dd7109ed82dd5439ed82dcf109ed82dc5439ed82dc1439ed82dc1319ed829d3319ed829d3309ed829d2319ed829d2309ed829d1319ed829d1309ed829d0319ed829d0309ed829cf109ed829ce109ed829cd219ed829cd209ed829cd109ed829cc109ed829c6509ed829c6309ed829c4109ed825cc209ed821d7109ed821d6109ed821d5109ed821d4109ed821d2319ed821d2309ed821d1319ed821d1309ed821cf109ed821ce109ed821cd109ed821cc109ed821c5439ed821c1439ec87495219ec87495209ec87491329ec8748d219ec8748d209ec825d9509df874c8329df874c4319df874c0309de83dd4209de831d7219de831d7209de831d7109de831d6219de831d6209de831d6109de831d5219de831d5209de831d5109de831d4219de831d4209de831d4109de831cc209de831ca109de831c9509de831c8109de831c1529dd879cc209dd83dd4209dd831d7219dd831d7209dd831d7109dd831d6219dd831d6209dd831d6109dd831d5219dd831d5209dd831d5109dd831d4219dd831d4209dd831d4109dd831ca109dd831c9509dd831c8109dd831c1529dc874d1319dc874d1309be84dcf219be84dcc209be841cf109be841ce219be841ce209be841ce109be841cd109be841cc219be841cc209be841cc109be841c1329bd84dcf219bd84dcc209bd841cf109bd841ce219bd841ce209bd841ce109bd841cd109bd841cc219bd841cc209bd841cc109bd841c13297f875485297f875445197f875405097e85dcc2097e851d42097e851d23197e851d23097e851d13197e851d13097e851cf1097e851ce2197e851ce2097e851ce1097e851cd1097e851cc2197e851cc2097e851cc1097e851ca1097e851c81097e851c54397e851c14397e851c13297d879d42097d85dcc2097d851d23197d851d23097d851d13197d851d13097d851cf1097d851ce2197d851ce2097d851ce1097d851cd1097d851cc2197d851cc2097d851cc1097d851ca1097d851c81097d851c54397d851c14397d851c1328fe86dd4208fe861d7218fe861d7208fe861d7108fe861d6218fe861d6208fe861d6108fe861d5218fe861d5208fe861d5108fe861d4218fe861d4208fe861d4108fe861c9508fe861c1528fd86dd4208fd861d7218fd861d7208fd861d7108fd861d6218fd861d6208fd861d6108fd861d5218fd861d5208fd861d5108fd861d4218fd861d4208fd861d4108fd861c9508fd861c1525f687dc1101fd8784010fc1304c910d99435c043d95435c443d1d435d443c79655c065c75655c465c6d655c865c5d655cc65be282dc110bd18300910b71850091099f8750c4387f8759465) else (if j<2 then (0x1d7219f9801d6219f9801d5219f9801d4219f9801d2319f9801d1319f9801ce219f9801cc219f9801c5439f887415209f887415109f887411309f88740d109f787484219f787440109f7805c4659f7805c4539f7805c4529f7805c4439f687c15109f687c0d109f687c09109f687855109f68784d109f687849109f687197109f687195109f68714f109f68714d109f68714b109f687149109f68710f109f68710d109f687015109f68700d109f687009109f681dda509f681dd6309f681dd6209f681dd4209f681dd4109f681dd2329f681dd2309f681dce209f681dcc209f681dcc109f681dc8109f6819c3539f6819c3529f6819c3329f6819c2659f6819c2539f6819c2529f6819c2439f6819c2329f6819c0659f6819c0539f6819c0529f6819c0439f6819c0329f6811d7209f6811d6209f6811d5209f6811d4219f6811d4209f6811d4109f6811d2309f6811d1309f6811ce209f6811cc209f6811cc109f6811c9509f6811c8109f6811c1529f6811c1439f6811c1329f587c52319f587197109f587195109f58714f109f58714d109f58714b109f587149109f58710f109f58710d109f581dda509f581dd6309f581dd6209f581dd4209f581dd2329f581dd2309f581dce209f581dcc209f5819c3539f5819c3529f5819c3329f5819c2659f5819c2539f5819c2529f5819c2439f5819c2329f5819c0659f5819c0539f5819c0529f5819c0439f5819c0329f5819c0109f5811d7209f5811d6209f5811d5209f5811d4209f5811d2309f5811d1309f5811ce209f5811cc209f5811c9509f5811c1529f5811c1439f5811c1329f5809c4659f5809c4539f5809c4529f5809c4439f487455219f487455109f487451319f48744d109f487449109ef87c90329ef8790b319ef8790b309ef87908319ef87908309ef878cb109ef8750b319ef8750b309ef87508319ef87508309ef874cb109ef87490329ef87484219ef87480209ef845cb319ef845cb309ef845ca539ef845c8319ef845c8309ef835cb109ef825d9509ee87952329ee87951329ee87891329ee871d1329ee82dd7109ee82dd5439ee82dcf109ee82dc5439ee82dc1439ee82dc1319ee829d3319ee829d3309ee829d2319ee829d2309ee829d1319ee829d1309ee829d0319ee829d0309ee829cf109ee829ce109ee829cd109ee829cc109ee829c6509ee829c6309ee829c4109ee821d7109ee821d6109ee821d5109ee821d4219ee821d4209ee821d4109ee821d2319ee821d2309ee821d1319ee821d1309ee821cf109ee821ce109ee821cd209ee821cd109ee821cc219ee821cc209ee821cc109ee821c5439ee821c1439ed87c92329ed87c90329ed87c8c219ed87c8c209ed87952329ed87951329ed8790b319ed8790b309ed87908319ed87908309ed878cb109ed8750b319e) else (0xd10be681dd232be681c9721be681c8f21be6819c232be6819c132be6811c232be6811c132be587c8621be5878cb10be5874cb10be5848cb10be5848c910be5844cb10be5844c910be5839cb10be5838c910be582dd710be582dcf10be582dc110be5829cf10be5829cd10be58294f10be58294d10be58290f10be58290d10be58284f10be58284d10be58280f10be58280d10be5821d710be5821d510be5821cf10be5821cd10be58219710be58219510be58214f10be58214d10be58210f10be58210d10be58205710be58205510be58204f10be58204d10be58201710be58201510be58200f10be58200d10be581dd232be5819c232be5819c132be5811c232be5811c132bda83c1230bd987cc230bd98300a10bd98300910bd683c5231bd6831d710bd6831d510bd68319710bd68319510bd68314b10bd68314910bd68305710bd68305510bd68301710bd68301510bd68300b10bd68300910bd587cc631bd5831d710bd5831d510bd58319710bd58319510bd58314b10bd58314910bd58305710bd58305510bd58301710bd58301510bd58300b10bd58300910bcf844cb30bcf844c930bcf835d532bcf835d132bce87cd532bce874d532bce83c9232bce831c132bce82cd532bcd87cca32bcd85dcd32bcd83dd632bcd83dd232bcd839d132bcd8390b30bcd8390a31bcd8390930bcd8390831bcd838c930bcd8359532bcd8350b30bcd8350930bcd82cd530bcd82cd130bcd80dcd32bcd80cd532bb6841cf10bb6841cd10bb68414f10bb68414d10bb68404f10bb68404d10bb68400f10bb68400d10bb5841cf10bb5841cd10bb58414f10bb58414d10bb58404f10bb58404d10bb58400f10bb58400d10bae84dc632bae841c232bae841c132bad84dc632bad841c232bad841c132b7987d4250b798500a10b798500910b76851cf10b76851cd10b768510f10b768510d10b768504f10b768504d10b768500f10b768500d10b768500b10b768500910b7587d4651b75851cf10b75851cd10b758510f10b758510d10b758504f10b758504d10b758500f10b758500d10b758500b10b758500910b6e851c232b6e851c132b6d87d4a52b6d851c232b6d851c132af6861d710af6861d510af68614f10af68614d10af68614b10af68614910af68605710af68605510af68601710af68601510af5861d710af5861d510af58614f10af58614d10af58614b10af58614910af58605710af58605510af58601710af586015109fb87480209fb87440109fa87809109fa80dd6219fa80dce219fa80dc8109fa809c6529fa809c6329fa801d7219fa801d6219fa801d5219fa801d4219fa801d4209fa801d4109fa801d2319fa801d1319fa801ce219fa801cc219fa801cc109fa801c5439f987c12309f980dd6219f980dce219f9809c6529f9809c6329f98))) else (if j<5 then (if j<4 then (0x20d6f57c9721d6f57c9720d6f205d420d6e75c8c20d6e7590831d6e7590830d6e7550831d6e7550830d6e7548c20d6d75c8c20d6d75c8420d6d7590831d6d7590830d6d7550831d6d7550830d6d7548c20d6d7548420d6d505c850d6d205d420d5e759cc20d5e755cc20d5d759cc20d5d755cc20d5d515cc51d5d505cc50d5d315d431d5d305d430c7e769d420c7e765d420c7d765d420c7d655c865c7d655c465c7d655c065c7d525d852c7d515d851c7d505d850bf38641510bf38540d10bf38440d10bf38341510bf38094910bf3808c910bf3805d510bf3805cd10bf3805c910bf38054910bf3804c910bf287c1510bf287c0d10bf28780910bf28741510bf28740d10bf28700910bf282dc110bf282c1510bf282c0d10bf28280910bf28200910bf281c1610bf281c1510bf281c0e10bf281c0d10bf28100a10bf28100910bf280d4d10bf280d4910bf280cc910bf280c5710bf280c4f10bf280c4b10bf280c4910bf28099510bf28094d10bf28090d10bf28085510bf28084d10bf28059510bf28054d10bf28050d10bf28019710bf28019510bf28014f10bf28014d10bf28014b10bf28014910bf28010f10bf28010d10bf2800c910bf28005710bf28005510bf28004f10bf28004d10bf28004b10bf28001510bf28000d10bf187c4210bf186c1510bf185dc110bf185c0d10bf18580910bf18500910bf184c0d10bf183dc110bf183c1510bf18380910bf18300910bf181c1950bf181c1630bf181c1530bf181c1130bf18188020bf180dd710bf180dcf10bf180dcb10bf180d4d10bf180d4910bf180cc910bf1809d510bf1809cd10bf1809c910bf18099510bf18094d10bf18090d10bf18088421bf18081510bf18080d10bf18059510bf18054d10bf18050d10bf1801d710bf1801cf10bf1801cb10bf18019710bf18019510bf18014f10bf18014d10bf18014b10bf18014910bf18010f10bf18010d10bf1800c910bf08780910bf08741510bf08740d10bf08241510bf08240d10bf08094910bf0808c910bf08054910bf0804c910bf08044910beb8048e20beb8048620bea82c4210bea82c4110bea82c1620bea80c9720bea80c8f20bea809c632bea809c532bea8088521be987c8220be9809c632be9809c532be7878cb10be7874cb10be7848cb10be7848c910be7844cb10be7844c910be7835cb10be78148e21be682dd710be682dcf10be682dc110be682c5621be6829cf10be6829cd10be68294f10be68294d10be68290f10be68290d10be68284f10be68284d10be68280f10be68280d10be6821d710be6821d510be6821cf10be6821cd10be68219710be68219510be68214f10be68214d10be68210f10be68210d10be6820c910be68205710be68205510be68204f10be68204d10be68201710be68201510be68200f10be6820) else (0xdf2819c053df2819c052df2819c043df2815c221df2815c065df2815c053df2815c052df2815c051df2815c043df2815c031df2809c650df2809c630df2809c420df187c4210df1819c065df1819c053df1819c052df1819c043df1815c065df1815c053df1815c052df1815c043df1155c221df1055c630df1055c620deb709c232deb709c132deb2788020deb239c221deb235c221deb219c221dea429c031dea425c031dea2780910de987c8220de9429c031de9425c031de9239c221de9235c221de7875cb10de7755cb10de7729cb10de7729c910de7719c632de7719c532de727c4b10de72788421de72744b10de7239c620de7239c420de7235c620de7235c420de717c8620de717c8420de71748420de7155cb10de6829c650de6829c630de6829c410de681dd232de6819cb10de6718c810de6714c810de6429c630de6429c430de6425c630de6425c430de6329c650de6329c630de6325c650de6325c630de62784910de587c8621de5829c650de5829c630de5829c410de581dd232de5755cb10de5429c630de5429c430de5425c630de5425c430de5329c650de5329c630de5325c650de5325c630de52784b10de5239c620de5239c420de5235c620de5235c420de5155cb10de4815cb10ddb37c0e10dd7739cf10dd7739cd10dd737c4f10dd6739c420dd6735c420dd63784d10dd5739c420dd5735c420dd5731cf10dd5731cd10dd53704f10dd43744d10dcf874cb30dcf835d132dcf754c930dcf37c8f21dcf37c8f20dcf37c8c21dcf37c8c20dcf374ca10dcf374c810dcf3748e20dcf3748c20dcf35dd132dcf274cb30dcf274c832dcf205cc20dce829cc20dce825cc20dce3748f20dce3748d21dce3748d20dcd754c930dcd73c8420dcd7348420dcd37c8f21dcd37c8f20dcd37c8c21dcd37c8c20dcd374ca50dcd374ca10dcd374c810dcd3748e21dcd3748e20dcd3748c20dcd35dd132dcd305c830dcd205cc20daf845d232daf749d232daf749d132daf47c9032daf4790831daf4790830daf4750a30daf4750831daf4750830dae829d031dae829d030dae825d031dae825d030dae74c8c20dae7448c20dae478d132dae4789132dae4750931dae474d132dad829d031dad829d030dad825d031dad825d030dad74c8c20dad7448c20dad47c9032dad4795232dad4795132dad4790831dad4790830dad478d232dad4755232dad4755132dad4750a30dad4750831dad4750830dad474d232dac4750931d9f8750c43d9e749cc20d9e745cc20d9d745cc20d9d435c443d9d435c043d9d315d031d9d305d030d9c474d131d9c474d130d7b57c1620d7b57c1610d7a205d420d79525c052d79205d420d785741510d77759d710d77759d510d7757c5710d7757c5621d76759c420d76755c420d765785510d75759c420d75755c4)) else (if j<6 then (0xd755d132ded7550930ded754c910ded65dd132ded655d232ded655d132ded255d132ddd764d543ddd764d532ddd764d531ddd764d530ddd754d130ddd3754d10dbd4755132dbd4755130d7d5759543d7d5759532d7d5759531d7d5759530d7d5759510d7d5755130d7d5754d10cfd6758d51cfd6758d50bf98059530bf98059510bf98055130bf98054d10bf58759510bf58754d10bf58654f10bf58654d10bf58550d10bf58159531bf58159510bf58154d10bed8759532bed8755132bed8655232bed8655132bed844c950bed8259532bed8255132bdd8359543bdd8359532bdd8359531bdd8359530bdd8355130b7d8559153b7d8558d51b7d8558d50b7d8550d509ff845d9539ff825d9539ff815d9539ff805d9539fd87595439fd87595329fd87595319fd87595309fd87595109fd87551329fd87551309fd8754d10fe3808c910fe3804c910fe3708c910fe3704c910fe32700910fe3219c221fe3215c221fe32100910fe3209c620fe32094910fe3208c910fe3205c620fe32054910fe3204c910fe3108ca10fe3104ca10fe3058c910fe3054c910fe3048c910fe3044c910fe30280b10fe30280910fe282dc110fe282c4210fe28200910fe2308c910fe2304c910fe22780910fe182dc110fe182c4210fe1308c910fe1304c910fe12700910fe12100910fe1058c910fe1054c910fe1048c910fe1044c910fe10200910fe0808c910fe0804c910fe02780910fe0208c910fe0204c910fd38340d10fd3309c630fd3305c630fd30380f10fd30380d10fd28300910fd23740d10fd18300910fd130cc910fd13094d10fd13090d10fd13054d10fd13050d10fd1304c910fd03740d10fcb804c930fcb3090a30fcb3050a30fcb054c930fcb044c930fc9304ca10fc9304c910fc9054c930fc8804c930fc7834cb10fc7834c910fc7354cb10fc7354c910fc7328cb10fc7328c910fc73190a31fc73150a31fc7304cb10fc7304c910fc5354cb10fc5354c910fc5304cb10fc5304c910fa94050930f994341130f974390f10f974390d10f954345131f954310f10f954310d10f8e8250c43f8d8250c43f738541510f73509c650f73505c650f730581710f730581510f728500910f725741510f718500910f7150d4d10f7150d4910f715099510f715059510f715054d10f715054910f710501710f705741510f695241520f675294b10f675294910f595341530f575394f10f575394d10f555345531f4e574d532f4d5359532f4d5355132f4d354c951f4d354c950f1d544d543e796541950e776599710e776599510e756545951e756519710e756519510e6d6549952e5d654d953df3215c221df3205c620df31784010df31744010df3155c221df3065c650df3055c630df3055c620df3045c630df287c1510df287c0d10df28700910df2819c065) else (0x81e1c077181d66074181ca6071181bf006e401b3006b401a66067f01974063b018820606017b805d3816e405a10162e0578815960552814fe052f014700509013d804e30134004a6811f4045d810f8042b01060040500fc803df00f3003b900ea2039800e14037200d7c033d00c6c030080bc002df80b3c02be80ab8029d80a34027f009c4026080940023f8088a02058078401bc806600178805640139804860109803c600d98028e006d800de001800000ff96541130ff96540d10ff90655130ff90654d10ff90654530ff90650d50ff9064c550ff57654d10ff5655cd10ff56550d10ff56544d10ff56454d10ff51654d10ff51654530ff5164c550fed7655132fed655d132fed6550930fed654c910fed6549132fed644c950fed3258550fed2655132fed2650d52fdd654d130fdd3655132fdd3655130fdd3654d10fdd3654530fdd3650d52fdd3650d50fdd364c550fbd4655132fbd4655130f7d5655132f7d5655130f7d5654d10f7d5654530f7d5650d52f7d5650d50f7d564c550f7d5458d50f7d5358550efd6458d52efd6458d50efd6358550dfd845d953dfd825d953dfd815d953dfd805d953dfd7655132dfd7655130dfd7654d10dfd7654530dfd7650d52dfd7650d50dfd764c550dfd655d132dfd655d130dfd655cd10bfd8655132bfd8655130bfd8654d10bfd8654530bfd8650d52bfd8650d50bfd864c550ff17641510ff17540d10ff16540d10ff11641510ff11540d10ff10654d10ff1055cd10ff10550d10ff10544d10ff10454d10fe9064c950fe90550930fe9054c910fe5754c910fe5654cb10fe5654c910fe5544c910fe5164c951fe5154c910fd93641530fd93054d10fd9054d130fd53754d10fd53654f10fd53654d10fd53645531fd53550d10fd53154d10fcd764d532fcd654c930fcd544c930fcd3655132fcd364c951fcd364c950fcd3649532fcd355d132fcd3550930fcd354c910fcd3254530fb94055130fad4755132fad4655232fad4655132fad4550930fad4255132f9d464d543f9d4355130f795059530f795059510f795055130f795054d10f755759510f755754d10f755654f10f755654d10f755454d10f755159531f755159510f755154d10f6d5759532f6d5655232f6d5655132f6d564c951f6d564c950f6d544c950f6d5259532f5d5359543f5d5359532f5d5359531f5d5359530f5d5355132f5d5355130f5d5354530f5d3558d51f5d3558d50f5d3550d50f5d354c550ef96058d50ef56158d51edd6359153e7d6559153e7d6558d52e7d6558d51e7d6558d50e7d6558550df97641530df97641510df97540d10df9055d130df9055cd10df5765d510df57645531df57645510df5755cd10df57544d10df5155cd10dee7259543ded855d132ded765d532ded764c951ded764c950ded7649532de)))) else (if j<10 then (if j<8 then (0x33290cc4e32f68cb4832a38c9e8325d0c8ec32258c82c31eb8c76231a28c61631638c51031298c40a30d90c2fa30a40c208305d8c0d030170bff22fda8bef62fa80be542f820bda82f548bcf22f270bc462efe8bbb82edd8bb202eb50ba7e2e8c8b9e62e5a0b8d62e0e8b7d02dd48b6ca2d9f8b6322d6d0b5542d3f8b4b22d148b3f22ce20b3282cb20b25e2c780b1942c520b1062c310b06e2c088afcc2be00af342bba0ae922b878ad962b528acc22b0c0abe42ae60ab4c2abb0aa962a900a9f42a678a9522a3f0a8ba2a1e0a83629f80a79429d20a70629ae8a678298b0a5ae294c0a4bc29148a3e828e98a33228ad0a26828898a1d028638a14c28428a0a0280b09fd627e289f3e27a609e56277b09d82273e89c68270989be426e889b6026bd89a962692899fe265889920263789892260f097be25da0972625b9096982595895ec25630954a2542094b2250f893d424dd0930a24aa8924a247d0918a244a890e824270904623f208f6823c208ea8239208dca235308cec232308c2c22fa88b6c22c588ac02293089c42254088d22215087ea21e00872021ad886562182885c82161885442140884c02115883f620ea8835e20c4882a82097081f22055880e220280805e200207fc61fdc07f241fb607e961f9007dc21f5607cee1f2387c061edf87b141ead07a401e7d0799e1e4d078ac1e09077a61dc7876aa1d8d875d61d58875021d2b0746a1d0a073f01ceb873441cbb872a21c95871e21c5b870d21c1786ffe1be786f481bba06e921b9406e041b6b86d441b3b86c8e1b0b86bba1ad406ad21a90069c21a58869021a19867fc19e98675019b706668197d06594194d064b6190e063ba18cf062dc18a18621c18650612a182385ff217df85f3217b985e72177f85d80174305cb6171a85c0a16ed05b5e16bf85a941688059b6165d05932163e858b8161d8583415f28576015bb0568c158d855ea156505548153f054b01519053c814cb052ea14aa05248147a05174143d8508c140884fc213d884ed0139204dc0135804d00132304bf012dc84b08129d84a0c126b0494c122c0484611f70477211ae045fe115b0450c112b0441010dd042ec10990420410690413a103404070100403fb00fcf03eaa0f8603d9a0f4c03cee0f2b03c740f0c83bc80ed783b080eac83a660e86839d80e63038f00e15037fe0dec837520dbf036a60d7b035a00d52834f40d250343e0cfa033920ccf032e60ca40323a0c7b831a20c53030f60c28030540bfa82f800bc582eac0b9302dec0b6a82d680b4982ce40b2882c600b0782be60aeb82b6c0aca82ae80aa702a1e0a74829540a358286209f90276609c4026ba09990260e09708256c0945824c0090e023ce08db8232208b58228a088f821fc086c021640846020a408160200c07f001f6007c781ec8079c) else (if j<9 then (0x198c5c62ff18b6062b398a506277189906251188c6620f987f261ec1873261ad18636616b98530612f1845260f51836060bd9828260861819a6049980a8600597f8e5fcb97e9c5f8f17dd25f5f17d085f2c97c665efa17b565eb117a465e6f978f05e10177e05dcc176d05d92175d45d53174d85d16973c85cd0172ae5c89971585c369708e5c10970005bed16f545bbd16eb25b9c16e2e5b7896d8c5b5016cf45b2c96c345af296b885ad196ae65aa196a125a651692a5a301684c59fd967aa59da1670859a79663459729656059339646e58fe9639058c9962a8588a961a258469608857fd95f6457b715e54577f95da8574d15cca571d15c3256f715b9056ba95a8a568a959d456621593256371584a55eb9574455bb956845586955ba555695504552b9543054ea1536654ba152605480151a0544d950ae540714f8053c814ec0538b94dce535194cc8531a14c2652ef14b5252bf14aa6528f149d252641494e5243148c05210947f651ed1477251cc146ee51a39462e517d945b4515c94530513b944ac510e143ce50db942fa50a1941fe505d94116502d940564ffd93f964fc113e904f9113dee4f6393d2e4f3393c8c4f1013bf44ee793b484eb293a604e87939b44e55138f44e2a1385c4e04137924dca136aa4d83935a44d51134944d05933a24cbc9326a4c7b1316e4c48930a44c0992fb24bca92ea24b8692dce4b5692cf04b1a12bfe4add92b204aa892a1a4a711296e4a3e9287c4a049279e49c812684497c925a649541246448f49232c48b09224e4879121704844120b0481191fd247da11f1c47b191e66477f11d88474f11cf0472691bcc46c211a62466c918d046059178445bc9166a4571114f64523113fa44d51130844a791234447791174444a110c8441f1101c43ea10f3e43b290e60438510daa434d90c9a430210b5842c590aca429f90a3c4279909a4425390902422d908744207907c841d79071c41b690666417c90574413d9047840fe9039040c210294408a901d4405a900f6401e0fffa3fd78ff083fac8fe203f638fd103f1d0fbf63ed90fac83e8b0f9ae3e498f8bc3e148f7b63dd30f6ec3da80f6223d668f5263d2a0f4483cfc8f39c3cd18f3043cb08f26c3c880f1c03c580f1003c280f0403bf80ef8a3bd20eefc3ba98ee463b810edb83b5b0ed203b288ec2e3aec0eb323aa80ea223a668e9443a2c8e81639d48e68e39700e506391a8e3f638e30e32238a68e23038718e15c383a0e08838078dfb437d28dee0379b0de2a377a0dd9c37568dd1837308dc80370a8dbe836e48db5036c10dab836988da2036750d988364f0d8b4360b0d79a35c70d694358f8d5e835670d51e35320d47235070d39e34c80d2c034980d20a346a8d154343d0d08a34058cfc033df8cf3c33be8cea433960ce0c33728cd7e334f0ccf) else (0xf03a0e4320b42909c260801b06418050120440f0340b54cc1103f2ec3a0e0310b0a809c2507c9a0641724c120400f2300b54cc1103f2ec3a0e0310b0a809c2507c9a0641724c120400f2300b54220801f0781505013048110400600cc0a8290a027098250200400c98c0fa30068bf622faa8be1a2f4e8bcaa2ef28baea2e6e8b8da2dfe8b71a2da28b5fa2d508b4122ccc8b2522c488b01a2bd88ae822b7c8ad622b348ac6a2af68ab722ac28aa7a2a848a95a2a288a81229e08a6ca29988a5d2293c8a48a28fe8a36a28c08a24a286e8a08a27e089ea2276689d0a270a89b7226b889a2a26348981a25ce8965a2568895122516893a224c489282245e890ea23d088d7222c08890a21ba884f220c8880b21fa487c721ea8878aa1d98874421c7486f621b3c86afa1a18867321958863ba1898860e217d885e0a170e85a92161c8562a14f885212140684e4a130a849ba120e845f210ea84252101683eb20f4c83b120e32837720d7c8349a0cbc8314a0bca82dfa0b1e82ad20a4a8278209808248208a2820e207ce81dba06fa81a42061c816a205488130204608102a038c80cda02d680a0202348072a016a8042a00a08015200087fea1ff487fbc9fe9c7f919fde67f5f1fd127f2a1fc5c7eff1fb9c7ed19fadc7e9c9f9e07e5b1f90c7e1e9f7f27de21f70a7da09f5f07d579f4b87d099f38a7cca9f2b67c931f1ec7c609f1227c241f0267bf19ef5c7bbc9ee927b8f1edd27b5a1ecf47b229ec2a7ae89eb427aac1ea5a7a7e9e9867a449e88a7a081e7ac79cb9e6ba79919e5c879551e4b8790c1e3a878d21e2b678959e20078681e14078381e08a78081dfac77c91dea6778c9ddbe77529dcd6771b1dc0c76e39db1a76ac1da5076771d954762e1d84e76009d7ac75d09d6f675a31d62c75759d51c75251d41674e11d31074a21d1f674569d10e742e1d06273fe1cfac73d59ced873a31ce4073709cd6273409cc8e73091cb9272bd9ca3c72631c94072309c83a71fe1c77a71bc9c688718f1c5f071691c558713b9c484710e1c3d870db9c30e709f1c1d6704e9c0ee701c1c0106fec1bf326fa81be226f691bcfe6f201bc026ede9bb106ea71ba5a6e811b9a46e511b8d06e149b7a26dbf1b6746d7b1b55a6d2f9b47c6d099b36c6cc59b2b66c931b1d86c591b1226c381b09e6c171afe86bdd1af286baa9ae546b7f9ad586b2f1abf86aeb1ab606aa71aa506a811a9546a449a8bc6a009a79869c41a68869761a53269259a3d268e41a33a68989a216686d9a0ca681099fce67d699f1867a699e26676a19d3e673299c4266f619b7866cb19ac26696199f86663999426640198be661c9983065fb997a265d59970065aa9962c656e195446539194706506993c464de193226497991b8643d1907663fb98fac63cb98ea6639698df0636418d44633))) else (if j<12 then (if j<11 then (0x8620c801c180380b0288620c801c170340b0248620c801c170340b0248620c801c1903c0b2188320060600c02c0a21883200705c0c02c0921883200705c0d028092188320070a41b25c1003c0d22c89c1b03c00b0380d030080100300870380b028080100300870340b0240801003008705c0c02c09a198420d82a00902c092208420c82180b02887c190360881c00802c0921f0640d8220700201204487c190360881c0080481021f0640d822070020180380b02886610836088024180380b02886610836088024170340b02486610836088024170340b024866108360880241903c0b2198420d8220080600c02c0a2198420d82200905c0c02c092198420d82200905c0d028092198420d82200905c100348c02c096218460d8228170400d2300a0258861183608a054120448f2388b22b064110360b01c00d050120408f2348b227064110360b01c00d06c0f0348b227066110360b00282505c100300b0248821083208a094170400c02c09a1883a0090440e02c0a21f06211032070028100340b02487c188440c81c00a0541204487c188440c81c0090481021f06211032070020180380b0288620c801c180380b0288620c801c170340b0248620c801c170340b0248620c801c1903c0b2188320060600c02c0a21883200705c0c02c0921883200705c0d02809218832007094170400d2300b0247094170400d2300a02470b4a6060150481123c8e22c8ac1f0641103c0700402c29417050120408f2348b22707c190440f01c0100a4a506c970400f0348b2270640f0030170400c02c092218761985a1283a08c0340c221852108320870340c2218521083208702c0a2218521083208702c0a2218521083208702c092218521083208702c092218521083208703c0e22185210832087034886148420c82180b2218521083208602c0a2218521083208702c0922185210832087028092218521083208706c1403c8e0348c4218761985c1303c08d06c1403c0d22c894218761985c1303c08d094170400c02c0922284a0e82280d030882108320860340c2208420c82180b0288821083208602c0a2208420c82180b0248821083208602c092208420c82180f038882108320860348821083208502c8821083208502c0a2208420c82180b02488210832086028092208420c82182506c1403c8e0348c42304c0f022c2506c1403c0d22c8942304c0f022c170400d0280962187619856118360981600e05c100340a0258861d866158460d826058038420fc2f0b0230841f058140481021883200e0882007c1e0541404c12044100180330220801f0781505013048110400600cc0882007c1e0541404c120441001803302a0a42809c260940801003242a0a42809c260940801003242a0a42809c260940801003242a0a42809c260940801003244b114400) else (0x21284487c1884c0c81c00d0781b2681905e1284087c1884c0c81c00d0641803a0b82a0680c818009064170360b8260680c81800907c1424c110420b8288620c80281f050930441082e0921883200a080130481103c0e21883200907c130481003c0d21883200907c1424c110420b21883200907c1424c110420b82a0921883200b0e8260641203c8e0340b22a09c2304c0f02383a09c1985c1103c8e0340b22a09c1b03c00e0e4268941885c118400e0340b02a09301f04c120400c82e0921883200a02c0a2208420c82180b0248821083208602c88210832085028092208420c8218110380b02887c1884c0c81c00a0400d02c0921f062130320700281204487c1884c0c81c0080481021f06213032070020180380b0288620c801c170340b0248620c801c1903c0b21883200605c0d028092188320070b418054120448f2388b22b07c1b04c0f01c00f0b017050120408f2348b22707c1b04c0f01c00f03c0e42d0a2208420c82200d42d092208420c821c1404d12445104190320500241c03c0e42d0a21883200806c0f0350b4248620c8020340bc2b0a5234751b4591443d0d82287a1a85c1303c09204c0e0340c018030007060110380b0280600c0020170400d02c0901803000805c0c02c0961a8420e8260090340c221862108320980200d030886188420c82600802c0a221862108320980200b028886188420c82600802c09221862108320980200b024886188420c82600803c0e221862108320980200d2218621083209801c0b2218621083209801c0b028886188420c82600802c09221862108320980200a024886188420c82600805c0c02c09218832007094170400d2300b0258660d80281b03c8e0348c61b0440f02600a094170400d2300a0258660d80281b03c0d22c8961b0440f02600a094170400c02c0921883200905c100300b02688a1083a0890340c2208420c82180d0308821083208602c0a2208420c82180b0288821083208602c092208420c82180b0248821083208603c0e2208420c82180d2208420c82140b2208420c82140b0288821083208602c092208420c82180a02488210832086094170400d2300b02470941b0509303c8e0348cc230440f02302505c100348c028091c2506c142400f0348b22708c1103c08c0481143d0e42d0a21e062120320600301043d0d42d0921e0621203206002c28068130380d03187a1984a0d81a00c094170400c02c0961e86612836068030180380b0288620d8120080600e02c0a218836048020170340b0248620d81200805c0d02c092188360480201903c0b21883604801c180300b0288620d81200805c0c02c09218836048020170340a0248620d8120080a41b0400f0348b22587c1984c0d81c00d0ec28068130380d03286a0e80282505c100300b02686a0e8024180380b028)) else (if j<13 then (0xc05013449114410640c8140090501321f06213032070020180440e4340b02a88a1283a08a0882007d164551444f0681203a0b01c00d098180440e4340b02a86a0e802830070160551384a1123c8ec1f06c1303c07003c2f06c160511384a1023c8dc1f06c1303c07003c2b076190440f4388d82f06c0f002c1443d0e81a03206001c1443d0d81a03206001c1503c0e82e0a21f0621303207002c1403c0d82e0921f0621303207002c16055138490f43887c1884c0c81c00c051138490f43487c1884c0c81c00b03c0e82e0a81a0320600200d82e0981a03206001c1c03c0e4360b8288620c80241b03c0d82e092188320080740f4390d82c8620c80201b0380d82e0a8248620c8024190480d02c8a82708c1303c08a09c1985c110340b22a09c1b03c00b09a2506217046100340b02a09280b0288821083208602c092208420c82180b2208420c82140b0288821083208602c092208420c82180a024882108320860440e02c0a21f06213032070028100340b02487c1884c0c81c00a054120450f43887c1884c0c81c00b0410f43487c1884c0c81c0090600e4340b0288620c8020170340b0248620c801c1b03d0e0350c2188320080640f4340b2188320070600c02c0a21883200705c0c02c0921883200705c0d028092188320070b418054120448f2388b22b07c1b04c0f01c00f0b017050120408f2348b22707c1b04c0f01c00f0340c4190320500180d0310640c8140060680e0340c42d0a2188320090680e0340c42d0921883200906c1a2649825c87c1a03a0881c00b0801f068992609721f0680e8220700301e0541404c0f0390640e81400a078150501303c0d41903a0500281803c0e42d0a41903a0500241703c0d42d0941903a0500243d0a81c06d180440f0380d42d0aa1a83a00e0801f07a1986013449114410640e81400d0801f07a1985c13449114410640e81400d064180390b4290640e814009064170350b4250640e8140090801f0681384a118420680c81800b1002d0811805414048118400e42d0aa1a83a00f0741c26c9a4651803c0e81a0360600301b2691945c0f0360680d81800a07c9c26c9a04e12846108190480f0260600381b0680f0380d0320680d81800a0641803a0b82a0680d818009064170360b8260680d8180091002d0821805093048114400d82e0a61983600f0e4180440e02c0aa2284a0e8228490882007f0681203a0b01c00a0e426060110380b02a86a0e8028490d8220801f0781c866180561284707c1b04c0f01c012124360882007c1e06e1985c1484a10c1f06c1303c070048400b42086415050120461003e0bc1b03c00e0641884a118420680c8180090641784a118420680c8180090781c26819062128460b82887c1884c0c81c00f0781b2681905e128420b82487c1884c0c81c00f0781c2681906) else (0xa0248620c801c1b0500f0348c42f08c1303c08a094170400d2300a024706c1403c0d22c89c2304c0f02282c05c140481023c8d22c89c1f06c1303c07003c2906c970400f0348b22706c0f002c0b0290640c814006098252148420c8218a809c2609485210832088044102188420880189304811040862108220080380d230882108320870380d230882108320870441021883204801893048110408620c81200805c100340b02608a1e86a1704c0f02303805c0d02c09c1a8480e82c00a0e0170400d02c09a2284a0e8228170400c02c09a2284a0e82243b0a01a04c0e0340ca1f06a1303a07003438094170400d02c09a1f06a1303a07003438094170400d02c09a1a83a00a094170400c02c09a1a83a0090408f2348b22608c1a0480e02c00b0348b2260881203808706c0f0348b2260680e00202523c8d22c898230581203808a07c140481023c8d22c8981b0480f02800d0f02506c1403c0d8308b22708c1303c08d05c140481023c8d22c8981a03c0600303c0a41b25c1003c0d8308b22706c0f0036280982523c8d22c898160480e022e130441023c8d22c8981a0480a002c0e0360c22c898220480e0226130441023c8d22c8981a03806002c1b03c0d8308b2260680e002438094170400d02c0a02480340c2208420c82180b024882108320860348821083208502c092208420c8218100340b02487c1884c0c81c00a0481021f06213032070020170340b0248620c801c170300b0248620c801c2506c1403c8e0348cc2304c0f022c2506c1403c0d22c89c2304c0f022c2c05c140481023c8d22c89c1f06c1303c07003c2906c970400f0348b22706c0f002e280982523c8b8160480e0226130441023c8b81a0480a00240e0360c22e0881203808884c110408f22e0680e01800903c0e4350c2208420c82200b42488210832086048114410640c8140070640f4340b4248620c8020274941945c124400d2300b424a0680e0340c41903a0500201c03c0e2348c41903a0500241b03c8e0348c41903a0500241803c0e2348c42d0a41903a05002c1703c0d2310b4250640e81400a0a41b460110380d2310b42a86a0e80301d0709b26a1986013449114410640e81400e06c9a8661704d124451041903a050030190600e42d0a41903a0500241905c0d42d0941903a050024400b4204601424c12046100390b42a86a0e803c1b0680f0380d0310640e81400a0e426060110380c02c0a2038094170400d0300b0248078150501384a118420680d81800b078150501384a118420680d81800b0501384a118420641203c0981800b0600f03a0b82a0680d81800905c0f0360b8260680d8180090f42a072180440f03a0b8298660d80304d8c62c89e2582287a1a85c1303c08c06c1a43d0e4350c21f0680e8220700302207d164551444c87c1a03a0881c0))))) else (if j<21 then (if j<17 then (if j<15 then (0xf022c2906c980440e0360c22c8ac1b03c00c0340c42c8821083208702c0a2208420c82180f0390d42c8821083208802c0a2208420c82180b02488210832086028092208420c8218110380b02887c1884c0c81c00a048114410f42c87c1884c0c81c00b0600e4340b0288620c8020180300b0288620c801c170340a0248620c801c2d06015048114408f2388b22b07c1b04c0f01c01002c0941903205001839060110380b02a88a1283a08a0e426060110380b02a86a0e80283d0981c0540f03a0c22c8ac2304c0f02343d0a81c868980440f03a0c22c8ac1b03c00e0340c2208420c82180b0288821083208603c0e2208420c82180b028882108320860440e02c0a21f06213032070028150481121f06213032070024180380b0288620c801c180300b0288620c801c2d060150481123c8e22c8ac1f06c1303c07003c0d4308821083208602d0a2208420c8218124441041903205001c1903d0e02d0a2188320080ec280981a060130440e0340c02c0a3038094170400d02c0a0248098258160480e021811042068120280060380d832088120380870441081a0380600182505c100340b02688a1283a08a094170400d02c09a1a83a009094170400d02c09180b424882108320860640f4340b4248620c80203a09d2506517049100348c02d092c260950f4390b4288521083208a2a0260950f42c852108320890441043d0e42d0a218842088028930441043d0b2188420880240e0348c42d0a2208420c82240e0348c42c882108320880441043d0e42d0a218832048028930441043d0b2188320480240b0248821083208605c0d02c092188320070e02505c100348c02c0920170400d02c0982287a1a85c1303c08c05c0d02c09c1a8480e82c00905c100340b02688a1283a08905c100300b02688a1283a08905c100340a02688a1283a0890a01a04c0e0340ca1f06a1303a0700302505c100340b02687c1a84c0e81c00c094170400d02c09a1a83a009094170400c02c09a1a83a009094170400d02809a1a83a009094170400d0280918120408f2348b22608c1a0480e02c00c03c0d22c898220480e02201b03c0d22c8981a0380080982523c8d22c898230581203808b07c140441023c8d22c8981b0480f02800d06c140380d8308b22708c1303c08b05c140441023c8d22c8981a03c0600302906c970400e0360c22c89c1b03c00c0982523c8d22c898160480e0228110408f2348b2260681202800a0380d8308b226088120380890441023c8d22c8981a0380600281b0380d8308b2260680e00240d0310b2208420c821c0b024882108320860350b2208420c82180b0288821083208602c092208420c82180a024882108320860400d02c0921f062130320700281043d0b21f06213032070024170340b0248620c801c170300b0248620c801c170340) else (if j<16 then (0xec2f0a41903a0500281f050130481003c0d01803000a13c370c02f0b82d0b08801a85a1003a08d0801f0781b8661704d124451041903a050038230882107c1b86617051124428741a8440e81401007c1404c120441001a8400e82000b07c1404c120441001803a0400283c0a41b0681404c0f0380d0320680e00341f050130481104006a1003a08002c180380b0288620d8120080640f02c8620d812007044102188420981200724c1204410218842098120090600e02c0a2188360480201903c0e02c0a218836048024170340b0248620d81200805c0d02c09218836048020180380b0288620c801c1903c0b218832006044102188420880189304811040862108220080600e02c0a2188320070640f0380b0288620c8020170340b0248620c801c170340b0248620c801c28068130380d03187c1984c0d81c00c0a01a0400e0340c22c8961f066130360700383f0b01f04c120400d22c8961f0661303607003c3b0a01a04c0e0340cc1b03c00a0a01a25c100380d0308b22706c0f00303f0b01f25c13048100348b22706c0f00340d02c090200400c021c2505c100348c02c091c3a0e0270941905c120400e2300b024c0600e02c0a2198420d8220090640f02c86610836088020110408620d82204801c93048110408620d822048024180380b028866108360880241903c0e02c0a2198420d82200a05c0d02c092198420d82200905c0d02c092198420d82200905c100348c02c096218460d822838094170400d2300b0258861183608c0380b028080100300870600e02c0a2188320070640f02c8620c8018110408620c81200624c1204410218832048020180380b0288620c801c1903c0e02c0a21883200805c0d02c0921883200705c0d02c09218832007094170400d2300b02470e02505c100348c02c09201a0380d0308b227066110360b002c3f07c13048100348b227066110360b00340e0340c0200400c021c282941a25c100380d0308b2270640f00343f0b0a507c9704c120400d22c89c1903c00e02c0a2218521083208703c0b22185210832087044102198521082200724c1204410219852108220090380d230886148420c82200e0348c2218521083208802c0a221852108320870380b028886148420c82200b024886148420c821c0d02c092218521083208802c0a2208420c82180f02c88210832086044102188420880189304811040862108220080380d230882108320870380d2308821083208702c0a2208420c82180e02c0a2208420c821c0b024882108320860340b024882108320870ec280941a05c130400e0340c02c0930390982506017044100380d02c0a024c0e82749819460124440e2300b428b060110390d02c0aa2284a0e822826060110390d02c0aa1a83a00a094170400d02809181b0500e0360c22c8ac2304c0) else (0x86a0e80283a09e250661704a1003c0e0340b02a09341f050930441082e0a21883200a07c1424c120441082c8620c80281f050930441021a8420e82200a07c1424c120441021a8420e82200b07c1424c110408620e81200907c1424c120441021883a0480281f050930441082e0a21883200a07c1424c120441082c8620c80281f050930441082e0921883200a07c1424c120441082e0921883200b02c0a2208420c82180f02c882108320860600e02c0a2188320070640f02c8620c801826094852108320862a027098252148420c8220110408621082200624c1204410218842088020110408620c81200624c12044102188320480200b028882108320860380b028882108320870600e02c0a2188320070640f0380b0288620c80200b024882108320860340b0248821083208705c0d02c0921883200705c0d02c092188320070ec28068130380d03287c1a84c0e81c00d0f02906c970400f0360c22c89c1b03c00d0fc2c07c9705213048100348b22706c0f003828068970400e0340c22c89c1b03c00c0fc2c07c9704c120400d22c89c1b03c00d05c0d02c0941903a050020170400d02c09018030008094170400d2300b02470e83809c2506417048100388c02c0930180380b0290640e81400802c0a221862108320980200f02c886188420c82600809825455144491144085210832098030a80982545914449102148420c82600c0380d230886188420c8260090380d230886188420c82600902c0a221862108320980200e02c0a221862108320980240b024886188420c8260080340b024886188420c826009094170400d2300b0258660d802838094170400d2300b0258660d802c180440e02c0a01803000802c0a2208420c82180f02c88210832086098252148420c8218a809c26094852108320880380d230882108320870380d2308821083208702c0a2208420c82180e02c0a2208420c821c0b024882108320860340b02488210832087094170400d2300b02470e02505c100348c02c09201e0541404e128461081a03606002c420bc1f0581404e12841878198480d81800e130330b82a0a42809023088160541404d06a1003a090048460cc220701b068160541404e8741a8440e8140100541404c120441001a8400e82000b104220541404d0f4390d43206a1003a08d0680e0340c41903a0500201f04c120400d22c8941903400a0541404d0f4390d43006a1003a080030130380d0300600c001c4c0cc2e0a8290a0220701b0541404c0f0380d032066100360a00543b068130380d03106a1003a09002c3b0a01a04c0e0340ca1d06a1103a0500341f078160541404c874188440c81400c078150501303c0d41903a0500283d0aa180541303c0ec2f0aa1d06a1103a05003c420bc1f0581404d124400f0368741a8440e8140108601303c))) else (if j<19 then (if j<18 then (0xd42d09a1a83a00d0e8274941945c124400e0340b424b09a2506217046100340b02a092839098180440e0340b028805c100350c02c09a2284a0e82281a04c0e0340c42d09a2284a0e822c28069170400e0340c42d09a1a83a00c0a41b260110380d8308b22b06c0f0030400b4202601484c12045100388b22b06c0f003c39098180440e0340b02880e02505c100340c02c09203d0a81c868980440f03a0c22c8ac1b03c00e1002d0809805613048110388b22b06c0f00382906d180440e0348c42d0aa1a83a00c1002d0811805093048118400e42d0aa1a83a00f0a41b0500e0348c61e866128360680303c0a41b0500f0380d23187a1984a0d81a00e1082f07c150509384a1184187a1984a0d81a00f1082f07c160541424e1284187a1984a0d81a00f0f42a072180440f03a0b8298660d8030400b42046013048110390b42a86a0e8034180440e4340b02a88a1283a08a098180440e4340b02a86a0e80283a0e42709a250641885c12046100340b02a093c180440e4300b02a88a1283a08a0700f0390d82e0a2188320090740f4360b21883200707c140441043d0e43486a1083a0880301f05093048110410f43486a1083a0880341b050110410f4390d21883a04802c1b05093048110410f4348620e81200c0700f0390d82e0a2188320090740f0390d82c8620c80201b03c0d82e0921883200806c0f0360b8248620c80200b0288821083208603c0b2208420c8218180390d02c0a2188320080640f4340b2188320070982543d0e434852108320892a0260950f434852108320890441043d0e4348621082200924c110410f434862108220090441043d0e4348620c81200924c110410f4348620c81200906c0f0380d2308620c80200b028882108320860380b028882108320870600e4340b0288620c80201903c0e4340b0288620c80240b024882108320860340b0248821083208705c0d02c0921883200705c0d02c092188320070a01a04c0e0340ca1f06a1303a0700301a04c0e0340c42d0aa2284a0e822c28069180440e0340c42d0aa1a83a00c0a41b25c100380d8308b22706c0f00303f0b01f25c1484c120400d22c89c1b03c00e0a01a25c100380d0308b22706c0f00303f0b01f25c13048100348b22706c0f003439098180440e0300b02880f42a0701b4601103c0e0350b42a86a0e8038400b4204601505012046100390b42a86a0e803c470d01f0701b2691845e118400f0380d61e8661283606804c470d01f0741c06c9a4651784a1003c0d61e8661283606804c4a0dc232882007c9e06d1845c1484a1184187a1984a0d81a01408ca20842007c9e06d1945c1484a1061e86612836068048400b4208601424c12045100360b8298660d803c1f05093048110400f0348620c802c39060110380b02a88a1283a08a0e426060110380b02a) else (0x81a0100982543d0d42d092148420c8228a80982543d0d42d092148420c822c110410f4350b4248621082200a24c110410f4350b4248621082200b0380d2310b424882108320890380d2310b424882108320890441043d0d42d09218832048028930441043d0d42d0921883204802c1b03c0e0348c42d0921883200a02c0a424882108320870380b029092208420c8220180390d02c0a4248620c80241903c0e4340b0290921883200a0992506117045100348c02c0a424b0340b0248821083208705c0d02c092188320070e02505c100340b0280920440fc3c0e01f06c190501203c0d02c092218761985a1283a09412c320b42a09c260801c064150480f0380b02988611836093134310a4270941b0640f0340b026866108360a8040cc2ccae0aca809ca20749a0589303c8c6218460d8244cc0e0310b0a809c2507c9a0641724c120400f2300b025886118360961103107c1b064170501203c0d02c0961e86612836068048400b420060150481103c0e02c0a61983600e0fc1f050120400f0340b02586a1083a098038c12b8a22681624c120400f2318660d80343f0e02c0941f05c930481003c8c02c096198360100c42c0a42507c1b064140480f0340b02608a1e86a1704c0f02503805c0d02c09c1a8480e82c00a0fc1f050120400f0340b02706a1203a0b00383f0b01f050120400f0340b02687c1a84c0e81c0100e02505c108300b02470e4180440e02c0aa2284a0e822839098180440e02c0aa1a83a00a0e426060110380d02c0a20250581404888a188420c82a00a0940f0348821083208707c140481003c0d2188320090940f02c8821083208707c140481003c0b2188320090f02909c1b064140480f0348c02cb0a4a809c2609488a148420c82281f050930481104086a1083a08802c1f05093048110408620e81200a0e426060118300b02870a42503c0d02c092208420c82281f050120400f0340b0248620c802c4d0e0340bc2b0a42709488a1e86a1684a0e823c2f0b02508c210581404810a1a8420e82a00e08c2107c9e06c1905c160501204287a1a84a0e81a01102c0a2208420c8218180380b0288620c801c26060110348c02c0a1c26094852108320862a027098252148420c8220110408621082200624c12044102188420880200e0348c2208420c821c0e0348c2208420c821c110408620c81200624c12044102188320480201b03c0e0348c2188320080e82749819460124448c02d0a280f02c882108320860640f02c8620c80183c0941b0500f0358ca2284a0e822c3c0a41b6681003c0d63286a0e802cbb0949a24c0f2310b42688a1283a08c2eca8269170400f2310b42686a0e80303c0941b0500f0350b42688a1283a08c0f02906d170400f0350b42686a0e80303a09d2506517049100340b424a0fc2c07d1704c120400)) else (if j<20 then (0xa4188440d82a05002c1905c0d42d094188440d82a05002c3f07c13048100310b426866108360a8034284941a45c100380d0310b4268620e8034274941945c124400c02d09241803c0e42d0a41903a0500241703c0d42d0941903a050024190600e42d0a41903a0500241905c0d42d0941903a0500243f0b12507d1704c120400c42d09a1883a00e0e8274941945c124400e0300b424b0340b024080100300870e02505c100340c02c0920170300b026866108360a8024170400c02c096218420d82242505c100300b0268620e80242505c100300b02460380b028080100300870340b02408010030087060110380b0280600c0020170400d02c0901803000805c100300b0248861d8661684a0e82302505c100300b0248861d86614a094170400c02c09182a0a42809c260940801003008a0a82809c26094080100300890a42809c26094080100300890380d030080100300870380b028080100300870340b024080100300870c42c0a4270948861d8661684a0e82303f07c1404810a198420d82a00a0fc2c07c140481061e866128360680304d0c42909c2508c210581404986a1083a09803cbb2a09a24c0f23288a1283a08a2eca82689303c8ca1a83a00912c320b42a09c260841d064160480f02e88a1283a0911002d08019054120440f02e86a0e80303d0a827070190541203c0e0340b2ccc2ccae0aca809c230741b0581403c0da2284a0e8244c12b8a206c1624c120400f03686a0e80343a098190480f0340b02688a1283a08c0e827064170440f0340b02686a0e80303a09c190480f2300b1c3a098190480f4380b42a88a1283a08c0e827065180440f4380b42a86a0e80303a09c25064170481003c8c02c092c3c0e4290981b060140440f0358c02c0a343c2a01b0500f0358c02c09a2284a0e82343c0a41b05c9303c0d6300b02686a0e803438094170408c02c091cbb2a0252681724c1003c8c02c092c170400d02d0a02688a1283a08a0e8260641203c0d02d0a02688a1283a08d094170400d02d0a02686a0e80283a09c1905c1103c0d02d0a02686a0e80342505c100348c02d0a02480e8270941905c120400e2300b4280930140481043d0d42d09222862108320a80340f0350b4248821083208806c0f0350b4248620c8020180440e4340b02909a2284a0e822c26061170400e4340b02909a1a83a00c0992506117045100340b02909283a09d2506517049100340b029092ca80982543d0d42d092228521083208c07c1424c120441043d0d42d0921a8420e82200f05c1424c120441043d0d42d0921883a0480380f02d092208420c821c1903d0d02d092188320080c42c0a4270951f46d1945d144491043d0d42d0922287a1a85a1283a0970fc1f050120410f4350b42686a1083a0a80383f0b017050120410f4350b42687a1a84a0e) else (0x620c802828069180440e0340c42d0a21883200c0a01a45c100380d0310b4248620c80303f07c14048100350b42486c1003c0880343f0b01f45c14048100350b4248620c80343f0b01f45c14044100350b4290921883200e1002d0811805413048110390b4288620c80383f0b01f45c1404c120400d42d0921883200e0fc2c07d1704c120400c42d0921883200d0c02f0b8160541404d062110360a81400d05c100340b0240600c002038094170400d0300b02480ec28068130380d03306c0c81c00b04c0e0340c21f062130320700281404c87c1884c0c81c0080340c4190320500180f0390b4290640c8140080350b4250640c8140070781b2681905d124400d42d0921f06213032070040190600e42d0a4190320500241905c0d42d094190320500240f03a0b82a0680c8180080360b8260680c8180070600f03a0b82a0680e00201703c0d82e0981a0380080a01a0400e0340c42d0961e866128360680383f0b01f04c120400c42d0961e8661283606803c150501384a118420680c81800a0501321f06213032070021404b4240711244706c0c81c00a0541404e128461081a032060028190600e82e0a81a0320600241905c0d82e0981a032060024190600e82e0a81a038008064170360b8260680e002028069170400e0340c42d09a1a83a00c0fc2c07d1704c120400c42d09a1a83a00d0380d0310640d00181c06c1a2649825c87c1a03a0881c00c0882007c1a2649825c87c1a03a0881c00d0600f0390b4290640c81400905c0f0350b4250640c81400906c1a04e128461081a032060028350d0330741c06c1ac188480e822070034370cc2408c220842007f0621203a0881c00e1103107c1b06417449100350b42706c0c81c00f064180390b4290640c814009064170350b4250640c8140090801f0781c06c1a04e128461081a0320600381c4491121f06213032070024220801f0781505013048110400600c00342505c100300b02587a1984a0d81a00c094170400c02c0961d846049094170400c02c0918200781504c120441001803000a07c1e05013048110400600c0028180440e02c0a01803000805c100340b0240600c00201e05412044878188480c81800a078140481021e062120320600280b0248821083208602c092208420c82182505c100300b02460380d030080100300870ec280941a05c130400e0340c02c09302503c0b2208420c821c0b0288821083208603c0b2208420c82180b0288821083208602c0a2208420c8218170400c02c096218460d8224170400c02c096218460d82240b2208420c82142505c100300b0246094170400c02c09180d030882108320860340c2208420c82182505c100300b02460680e0340c42d09a198420d82a00b03c0e42d0a4188440d82a0500280d42d094188440d82a050024190600e42d)))) else (if j<24 then (if j<22 then (0x40b22a09c2304c0f022827066170440d02c8a82706c0f002c268941885c118400d02c0a824a0a01a04c0e0340ca1f06a1303a070030264941845c114400d2300b029092c2906d170400e0350b42909a1a83a00c0fc2c07d17050110400d42d0a42686a0e80382905c1403c0d82e0961f066130360700341703c0d82e0981a0360600243c0a4170500f0360b82587c1984c0d81c00e05c0f0360b8260680d81800906c0f0360b82586c1103c0980281b03c0d82e094190340080f01b03c0d82e0961b0440f02600b06c0f0360b8250640d00203a09c190480d2300b1c3b0a0260681804c110380d0300b028c0e8260641203c8e0340b22a09c2304c0f02383a09c1985c1103c8e0340b22a09c1b03c00e0e4268941885c118400e0340b02a09303b0a01a04c0e0340ca1f06a1303a0700344b0c82d0a827099250801c064150480f0380b029886118360941103107c1b06417846100360b82587c1984c0d81c011064170360b8260680d8180091103107c1b0641784a100360b82587c1984c0d81c011064170360b8260680d8180090fc1f050120400d82e0961b0440f02600d07c1444c110400d82e0941903400b0fc1f050120400d82e0961b0440f02600d07c1444c120400d82e0941903400b0f0290981b060140440e0348c02c0a303f0b01f85c1444c120400d82e0961983600e0fc2c07e1704c120400c82e0961983600d0fc2c07e1705113048100360b8258660d80383f0b01f85c13048100320b8258660d80344b0c82d0a827099250801c064150480f0380b029886118360940e4264941845c114400e0340b0290930170340b0248620c801c180380b0288620c801c1903c0b2188320060600e02c0a218832007094170400c02c09619836009094170400c02c096198360090640f02c8620c80182505c100300b0246094170400c02c0918180440e02c8620c801c190481103c0b218832008060110380b2188320070641103c0b21883200704c0f0340600c0018460cc220701b06a8741a8440e81400c0fc1f05012042066100360a00280e0340c2188320060380d0308620c80181a0380d0310b4288620c80241a0380d0310b4248620c80241f05093044100350b4248620c802c1f05093044100350b4290921883200c07c13048100350b4248620c80281f04c120400c42d0921883200a0501344911441062110360a81400b04c0f2380d2300600c0020130380d0300600c001c2505c100300b02460680e0340c82e092188320090a22506a170400e0340c82e09283b0a01a04c100380d0308620ca0f42a0701504c0f0388620c80283c0a41b0501303c0d21883200a0bc2c494230841f05814048108198400d8238274941945c124400c02d09243a09d2506517049100380c02d092c3b0a01a04c0e0340c21883200a0ec28068130380d0308) else (if j<23 then (0x2204e12c451003d0e8390dc350c8300b42b0a827098082150440d025429098252208420c821c292a027098252208420c82244e1344c118410f43c0ec350d0330c02f0b82b0a8290a0082150440d025c370c02f0b82d0b008018854100340a00353b4a0264681844c1103d0c02c0a2d3b4a0254681744c1003d0c02c092c2505c100340a02460e4260941805c110400e0340b028093039098180440e02c0a6218460d822c170400d02c094218761985c1303c08c0e0170340b027066110360b002838094170400d02c096218460d822c38094170400d02c0961f066130360700342505c100340b02688a1283a08a094170400d02c09a1a83a0090e02505c102300b02470982523c8d22c898160480e0228110408f2348b2260681202800a0380d8308b226088120380890441023c8d22c8981a03806002839098180450c02c0a1c26096058120380860441081a0480a00180e0360c8220480e021c0b02a088120380860441081a038060018180380b02a0680e001c0b228094210440d021c170340b22809419034008094170400d8300b2280920390982506017044100380d02c0a024c8a0260948f2348b2260581203808b84c110408f2348b2260681202800b0380d8308b2260881203808984c110408f2348b2260680e01800b8a027098258160480e02221304811042068120280080380d8320881203808784c120441081a0380600204b0c82d0a82709820070190541203c0e02c0a6218460d824c4d0c42909c2506c1903c0d02c09c198440d82c010134310b02909c2507c1b064140480f0340b025886118360930a01a25c100380d0308b22706c0f00303f0b01f25c13048100348b22706c0f00342505c100300b02460a41b860110380d4320b8298660d80303d0a81c8601103c0e4320b8298660d803426060110350c02c0a1c1803c0e2360b82a0680d81800a0600f03a0b82a0680d8180090e827064120388c02c70ec280941a05c130400e0340c02c0930190609703a0b82a0680d81800a0641803a0b82a0680d8180091002d0821805113048112400d82e0a61983600f1002d08218055130481103a0b8298660d80383c0a42606c18050110380d2300b028c0e426060110380b0298861183608b098180440d2300b02870e827064120348c02c70a01a260110380d0308b22b06c0f0030400b42026013048110388b22b06c0f003426060110348c02c0a1c26060110300b02860f0290981b060140440e0348c02c0a302906e170400e0350c82e0961983600c0a01a85c100380d0320b8258660d80303c0a41b85c1003c0d4320b8258660d80342806a170400e0340c82e0961983600c09d2506517049100360c02c8a424b09d2506517049100300b22909283a09d2506517049100380c02c8a424c0e426060110380b0298861183608b0641203) else (0x1021883a0480242f0b0230841f058140481021a8420e82200e08c2107c9e06c190581404810a1c86a1083a048040420bc2307c1b0581424c120400f0348620c803c190400f02c8620c801c410b82207c15050130481081a03800c05c0f0350b4250640e814009064170350b4250640e8140090fc1f050120400d42d098198400d82303f0b01f050120400d42d0961e0661203604e0fc2c07d17050120400d42d0921883302107d19058140481003d0b21883200c0bc2c49d2508c2107c1605012042066100360a00403f0b01f45c13048100350b4260680cc0f02906c9a050930380d2308620c80303c0a41b2681424c0f0380d2308620c80341f05093044102198420d82200a07c1424c12044102198420d82200b0380d2308620c80181b03c0e0348c2188320080600f0390b4290640e814009064180390b4290640e81400907c1424c110400d42d0921883200b07c1424c12044100350b4248620c8030370bc2d0b0230801f0541404811040866108360880442f2b82d0b0230841f05814048102198420d8220100fc2c07d17050120400d42d0921883200d0fc2c07d17050120400d42d0921883200d08c2107c1d06c1905c1444910c1b032070038230841f0781b06417058140481041903205003c110408620c81200624c12044102188320480204a0dc240842007c1e0701906016054120450640c81401207c1424c110408620c80201f05093048110408620c80241e0541404e128461081a03800a0882007c1e04e128461081a03800b0e02505c100340b0248821083208b02c094210440d02180b0250841103408602c092208420c82180b024882108320860e02505c102300b0258861183608b0e827094190480f02c8821083208b0e02505c102300b02470a4250581404810222862108320a8030290940f034882108320880a42709488a148420c82204d0d0310bc2c0ac2909c2522287a1a852108320900bc2c0a42508c210581404810a188420c82a00f134340bc2b0a4a809c2508c1d06c160500f034882108320930940d02c882108320870940f02c88210832087134340bc2b0a42809c2508c1d06c160500f034882108320930380d230882108320870380d230882108320870bc2c0a427094230841f05814048104188400c824011044102188420880189304811040862108220080dc300b42a09c26090210801605412045062100320900484108815050138188400c82800a0dc300bc2e0b42c22006a148400c82400d0dc2408c220842007d062100320a81400d0dc300b527498240842005815048112190400d0220110bc2c49d2508c2107c160501204086410034088040370d82408c220842007c1e8180400c82406003c4d1103f0f03a0e0340c42f0b02b0a427094082150440d024c26094852108320862a027098252148420c8))) else (if j<26 then (if j<25 then (0x3c300bc2e0b42c44c8801a85a1003a0900384f0dc300b5112200600d00244f0bc2c440880180340080d8230841f0791021003400914037020878180440d02c00913c370c02d8440821803408913c2f0b2100208600d0220360b0230841f27a1001003408a13c374892047e0641203c0981c00b13c300bc2e8b11545206a170480f02c00d13c370c02d4551281a85c1203c0b00304f0bc2c4511281a85c1203c0b002c5013c490dc364892047e06812032c4f130410c02f0b91545206a12032c4f12c400dc300b51544a06a12032c4f1343f0bc2c4511281a8480ca1344b0e82b09d0f22284a0c90d8330b82408c2245514c188480e8230360c42c08c2107d1444b06212032c2d0b027084160490fa1a8420ca2eca82689303c8ca1a83a009304ae2881f0589304810a1a83a00b0f42a071180440f0380d42d0aa1a83a00d1002d0811805414048110400e42d0aa1a83a00f0e8278941985c128408c02e092826060110350c02c0a1c39098180440e4300b02880e8278941985c128408c02e09282505c100350c02c091cbb2a09a24c0f23288a1283a08a2eca82689303c8ca1a83a0090e02505c100350c02c0920cc2ccae0aca809c252881d2681624c0f23288a1283a092304ae2889a058930481003c8ca1a83a00d0a41b45c100380d42d0a42686a0e80303f0b01f45c14044100350b42909a1a83a00e0f01b03c0d42d09a198420d82a00b0fc1f050120400d42d09a198420d82a00d0f02906c1003c0d42d0961e866128360680383f0b01f050120400d42d0961e8661283606803c2505c100348c02c091c38094170400d2300b02480e426060110380d02c0a20268941885c118400d02c0a824a0e02505c102300b024706c0f0350b4248620c80201f05093048110400d42d0921883200c0e8270641203c8c02c70e426060110380b02870e4268941885c118400e0340b02a09301f050120400f0348620c80241f05093048110408620c80243a09e250661704a1003c8c02e092c3a09e250661704a100380b824a134340ac294941d06c0f036866108360a80382f0b029494230841605012042866108360a803c470d01f0741b2691945c140480f03587a1984a0d81a01208c2107c9e06d1945c160501204187a1984a0d81a0110e02505c100340b02472eca8269170400f2310b42686a0e80303f0b01f45c93048100350b42686a0e80343a09c190488c02c62eca8269170400f2310b42686a0e80303f0b01f45c93048102310b42686a0e803438094170400d02c0921883200a05c0d02c0941903400705c0d02c0941903400705c0d02c0921883200705c0d02c092188320070e02505c102300b0258660d80283a09c190481003c0b21883200a0e02505c102300b024707c140481003c0d21883200907c1424c1204086a1083a0880281f05093048) else (0x20272982105812440032090024370c02d4988600d0220080bc2c4948600d0220070b12508c2107c9e0100340880282749421058122440340880243f0e02f0b125040862160324400e4370c02d498112188580ca0dc87018858110340070dc0821c850110340870c02f0b928020862140340890dc300b526020862140340890bc2c494082188500d02203a2e42b09d250208540880fc380bc2c0410680e82203a4e4380ac2702c8861682242749825084160480b20d82a00a0b0230841f878170408440d8228270841604a110400b20d82a00a0e82b09c0b22185a087100390dc300b41141a03a0890e8394e02b09c0b22185a08909c210581202c8360a80202709925084160480b20d82a00a09c21058120461002c8360a8028300bc2e4551444e8881a8581203a0b01c00e0cc2e0902308a2087f0621103608b104300bc2e04d0661603a08952d390dc300b42a49a158490821b0480e80384d4e02f0b029496148490821b0480e8034410ec300bc2e04d0661603a08a0b82408c220541404f062110360a81312c494230841f86c1444910c188440e81352749925084168501203d0ba198420d82a00e0c02f0ba1585213621066148440d82a070038350d0330a8288721b86988419852110360a81c0100dc330ba228821f621066148440d82a0700382e0902308a1e0681505013c188440d82a07003c490dc1e41c0681203a0a0024414ec300bc2e04c0661603a0a002c404e4370c02d0440680e82800a0fd380bc2c0400680e8280090b12508c2107c1021003a06002821058120441042c83a0880242408c220801f0781a44f0621203a0881c00e08c2107c1e05d1021203a088128370d91e22206a140400c8224300bc2e0a11322206a1403208a0dc300b4264448881a8500c82282f0b0254408881a8500c82242b09c260950b2228520880b02508c2107d102100320a81282709825084160490b20c82a00a12c390dc300b5260208621603a00b134380bc2c494082188580e80284d0e02f0b0252220680f00244d0e02b0a4270950f42c88a1684a0e823431094230841f05c8480f00242c09421058140481043d0ba1a8420e82a00e12c3a0ac2743c88a1283202d09c210581243e86a108324370bc2d0b2148461022086a10832c2f2b82d0b21484a1022086a10832cb608ca20842007c9e852128428621083344b0e4370c02d0988881a03c00a12c390ac2a09c2643d0b22284a0cb0b42608416054120450f42e86a1083304c104300bc2e4551422206a12032c330b82408c2245514c188480e822c350d0338721b8688821d0621203c00c0dc3388a2087c8821d0621203c00b8b0232882107c1b052128428641203c0981a00f1303b0c02f0b8284551422206a1203c00d0cc28090230881a45514c188480e82c00d13c370d88801a0400f0140091)) else (if j<27 then (0xa4270961484a10620866158420d82a00f0e9390ac278940f02c8861684a0e82302749821058128400f02e866108360a80343f4e02f050120408661684a0e82a00c09c210581203c0ba198420d82a00b0bc2c494230841f05012042862108360a81a00f09d250841604a1103c0ba198420d82a00d08c2107d17050120428621283a0981a00d0fd380bc2c0a5250408661603c08b4b12508c2107c17051102110360b00312749421058140481003d0ba198420d82a00e0b527084168501203d0ba198420d82a00d0dc2f0b42c0a61484610620866158420d82a00f0bcae0b42c0a61484a10620866158420d82a00f08ca20842007c1b85212842866108360981a00f101390dc300b42a498112198580f02302d49d2608416056140481103d0ba198420d82a0100bc2c8941041803400708416050120410b21a8420e82200b0b12508c2107e1e0408400e00282d084160490b20e8220080dc2f0b42c2198520e8220090bcae0b42c2198520e8220090dc300b6260450600d002023288210801f2788420d82a04802c2d08416054120450b20e82200a104300bc2e0541404c066168480e82800d0bc2e0b0298521284188019856100360a0038230882107c1b85212842066100360981800e0dc220801f41985a1003a0a81400b0dc300b4150481121985c1003c0880302f0b0140481021985c1003c08802c300bc2e8a0150501341985a1003a0900342e090230882007c15050134188440d82a05003c230841f051102110360900242d0841605414048110420f2198420d82200e89c2105815450124400f82d06a1003a090038230841f05d102120320480cc2408c220801f44f0621203a088130350d03321d066148480e82204a0dc3321d066148480e82204908c2107c1b06417853062110360881c00d0cc2408c220701b06913c188480e822070038370d81e41c0680d01800808c2107c1e4408400c8140090bc2c095102220600c82202b0a4270950b2228521083208a0b02508c2107c174408400c82282709421058140481042e862108320a80344b0ac2742c88a14821c2d09c210581242c8320a8024370bc2d0b0882198520c82a00a0bcae0b42c220866148320a802823288210801f2108320981a00a0dc300b4264448881803208912c2b0a8270990b2228520890b42709821058150481142c8320a80304c0c02f0b91322206a1403208a0d4340cc88419852100320a8128370cc88419852100320a8124370c02d0a926845082198500d022c2f0b029496104208661403408a0b12508c2107c1b8410400d02604b130300bc2e0a11322206a1403208b0dc36478880180400c8240090c02f0b82d0b11322006a148400c82400d0dc300b5112200600c8240090bc2c440880180320900202408c220801f44d062100320a81400c08c2107d1021003209) else (0x21f211030c278498821883153f07d0680c44e81221a83103a04a030c3f0bc2c21a03143a09e030c404e81221a83142d8498821883142f0b21f62086210831c2d8498821883141f61c862128314404e81221a83143a09e030c3a04a030c4650422a1040cc2e889884188440c787d884188440c50b6126208620c50cc2e889884188440c78b01f61c86412031a3a89c1240c41194108a8480c51042e80c387c8400c308906a10307d06082d218830c12418208a04081f21a040c1221820cc872120310874188480c40cd0621032210621030b48821883102741820b88600c30bc2c4208600c509c86082c07d040c27049030d0480c221c8641203103a049030c5013c490dc36411811c4f130410b913820613c4b1002d444513c4d0fc2f0b110194108a840d3f07d06a1203153a04886a0c44fe2704835302e88a03114d0bc2c88e1f21a0480c85342785a1212226210621103161f621062110316126208620c40ce22210387d0621203102d8488620c432c2784833262e08833262c07c868120318c089c120c3a0ac2703c0b22185a1283a08a09c210581203c0ba198420d82a00b0bc2c0))))))
def genIndex8 (j : Nat) : Nat := if 5 ≤ j then 0 else (if j<2 then (if j<1 then (0xf000f5c199e8f000f00010d0110e6172561e0043f03791cbf0005a7ef000e482f00035b4f000b2275a616534a60c217de618f000f0009ce6c0e9662b0243008571e8a151c100f000f000f000020fc279d596d0cdf0007286f000f000f000e634f00071af921e74e6220bee0a212ff000f000f000f1b6a152c64df000cde3f000024b7224f2166239f000f000f1bff000b1c00441263f556a41243aa8b5e8b01a3154f000a1f424caf000f000ddacf000f00074aed1a1d008f00078d555a210cf212c34ec01dff000f0004114f000906ef000f0000df3f00099cbe11640b9f000f000f000f000f000f000f000858cd277f000f0c87200f000d8c0b61ff000f652715f3283f00024d2f000f688d1eaf000f000f000f000f000f00051603584127d3890c4dc657ec0c43293f000a0d6f00095d00089d11df174904e167af000ddf6f000f000523a94df6df4307b10b7360fd551f00085ef25fe91642a32605a8999f0007428f000f000c2a0f000f0005a367006f000c5c3f0003e1b49843880f00000fcf000f000f000f000f000f22ff000f000f000f000905261961606c150b1493a9cddece69769a0e0481a2a68562a5d20f3f00000faf000f0005093f000e65cf000f0007280a0381228f0000269be4520e57605d9298186f000c157f000f000c8d2f00011ecf000f000c211313201b9720c6072f0001959665650dfc5b508eab14030b42e70a939f000f536d6145461d203713f265e5637e22034813141b96b8df95dd1421f1210f00011b7f000d2474a0bf1fb650530fd6932f000f00045bbf16ff000a134f604e020793665a6f000f000f0004017f00051e0d03e20ae50dcf000f000696d51352a52f066f000f000714b1153a2720105f000f000f000a5a1f000a225f00065ba298d7221001cf000f28df000b8930850f000f000f237f0006168497bf000f000008200d5f00011436592f00035ac9118c61d95e97240e1103a27f000a18cf0000e77911af000f000f000c241f0009582f000f0004107a15671289df2f000565dba0c2235b257a680f000f000f000f000f000f0005001f000c28830d90c22400541c01400ad08121100404e1432810ce0423464c30005085c328508114c00614a1c00024c30c00c70860110892813431846010000040bb00a3c12403032c90021c64de6000101d700704c4820c104b1c35470420c600204000000010010008035000065700200304d088a003c038c3420c144b10248f08229c1815840cd04320028000300165f6074403400c10c10452022480090440800450002d324da8370008d4e304203000c0421195011cd10614004901010d10f0020011850000473090800801400450440dc0060c131814700000008008104210001000510000200000e04020108010010800000a3c20140ce00504114000008d040) else (0xf000b0ce6dffc290695a84c6c08ef0002231617990bbf000948af000f000d488b0aff5e4245e9a88f0002021f057f000d14dc17fc0f1c1c6c64bf000b0cbe16a705ff000f000f000d0b2e23ff000f0008180f00029fc362aba15f4bef4c7f0000a9ff000f00065358a4ef0005018f000d8d8b24e1cd2f000f000965af000903ff00011acf000b005c5cef00096607062ce0031ee01dcc5c2f000f000f4f255f6e5a358b7b26421f0ed131e2709b4f4e9f1c8f000ddba3007da73284078efc8d4c14798bef000f000c0269193766c4e84062f50c531cd307380d79a0499d430a2d04578a8d27f6625518bf000f074be43745f668c31a89192a97998ed9e8685f52628a0b8f000010df00095d299d9628f257ca087426ff0002167821df000b0b5f00004b2e4ce011731d73619b67974a0022c704472087a14f000f000496ed19af000f00040021084f000d00040a06626f57ff000f00050c3f000919b598f629ee13e947f6e15d817f000f00095bdf000d05b8696225d863bf000f000f000f000c27590dbf000907af000607ff261e443f06420c748af091ec1b5f000f000a18af00070a5f00006109169d1faf0006982f000f844d127f000c08368eed262f000524df000f000a26b00462121202e4096f00071a5e03dc539f000ca2b4145082ca076f000f000f000369880f835d6f000f0001da24a2cf0000281f000300cf000f000f000ba08f000f289f0000e7ff000102911313d848a3170ccfa68c285f000642bf00021fdf000f000f000b8bf999bf000ea7b72a6f000581605aef000e2786181f000e055f609f0007111e5f36248f00081fcf0002249f000a15c929f11b190f0d29bf000f000f000f000c065a137f00015aa288348cd30d8810224b4f000f088f000a587f000f00094e3560b91ca35c5c00e1d69f0005256e1dbb08af0008039b0b6f000f4dd463e21efe4bc929cf000f000e4891142f000f175f675a9853273a9547063701df000f454b613f0000527b16c4125b9acf0005183f000f000f000f276f00021d9f0004512f000d0d31483f000f000608bf000f000a10f22227238f8493a3ef000f000727101d5f0009e13b98716513681114cb2361242a10b713d2033b0a118d6f000c1065cc7453189f8067640353284f000d12b9267e191e1aa99a7f00074c2e5139a93ea2961e5f000a0901e49f000f42af000f00011d1f49f2251c09fc06a2dc2201b21da601f3975f14409edd0716d88f0e4759406a34684b8c53a05e653d01ef1c3d0f9752a3a5bca30f000b643153a60da2198419fd818f000c5caf000f0005600e20252688e5ea21c39fa35cb6197f000124af000b460a260b516591501ba61c58583e20df0008670c031f00038d0f0f5952259f3f000821af000f000317e50b33a62263d8115c638f000826cf50b9a79aa868655)) else (if j<3 then (0x70e30976f000b891f000f00079570aa5e63670def506f299c08df0009de14668f0008a5f2dfaf000f000f000f00052a81113e01324d4d1e30d52d60d9274f000f000f000ea42f000f000f000f000f000f000f000e205f0009219360132a5b5c0b15af000f000fa182e62f00040f7b2656e50f0003997040ef23420cad259e1c1628c20dd20fff000f000f000f000789a54d3f5bf7df1f07d4019406081f5962d7977da7ff000f000f000f000e6665d68c9d1f000ea0d09f451bed843916219f6f000268ff185199f81a055f1f000f000f00051d8b22b148631846aa36207d4bd5a91c11bf0005a337059c0c0f000a199f00000d2f0007e11c0adc028f000c0e6669e3246f000610cce1cd9cfd9abf000f000f000991bf000f000f000f000f000f000557d32a21dfcf000564094b35101823bf000829691f1c255f000f000f00034fbf000f000f000d0671960322ace73f000e62248bc7099f000f000092ec25af0006602f00090fbf0009036f000f000f000f47e9041f000c023a824f00024b7f000f000f0002687319cf00074f53032e66415086213c07ef0000155f00061fef00000b0f00060eb79b5f000f000f00010acf8b4f0009933f000f1d694d03a83f000f000b00ff000f000f0007148617bf000f00064def0000904f0006dab0075d8c27091f0006097f000f000f0006133f00090c9f000f0007047f00089f9b9bc79eb9cd8f0002603816d5462a0a9f000f000f000f00091cef00051ebf0009069902f788f60bdf0004109a06df000f000e62e196220a3e009f0007586f669b9a4f0001146124cf000f000f000758df00020d1e661f000f000f000b04b9004f941e245f00010e0adb4f000b2016de4ea28d1b4b13cf5bce5fbf000f000c5fa36508569f000f000f000848731ddf000c0fed1a2f000f00028760612d0f64ce3f0e2f000f000f000544436a1f000f000f484ca2f60d4c9d39e1f7030c662f000f000000df00035cf8986525f9e19c97d514f24d669c8f000f000f000b28a3624b0809617f000f000f000e209f000819ef0009672a6414615f000f000f000f000f000f000f000f532f000f0001a10823de28b511959b830e8145af000fe3d9921906ff0000194e06bf000f948e0ea56a85581599c88e0042efa9631b8fa3bf000612e311c694f71f3f58af0003086f00035b6f0000aa202065568b9107654f000f000f00020abf0001952f000f000f000140cf000c1f270a722915266661cf000f000f000f26dde9e9d852233212d5919f000f5a5f00041fff000f000a51f205e64e08254711e30786250f000f000f000c8eb00ee208f3123f0004120fdef3a75f000865f107cf000f000f000f000f000f000c99ef1bcba7a15a486a0ad8786a4696860a85635a297816bf00061b0c5abf64ff000f0003509f000f000f8c990b19178) else (if j<4 then (0x6930f6a5f000f000ba4fc61b18c4815d414ad003b97ff000a1f830ecf0008cc8e9893514ea47bceb291d2523c6209042c171208ce5c42cdf084a9214f000f000f000f000f000f000b64e81f7f000d0bef00080bcf000f095f0f2605d9130340de24f003a70242287b204f000d1d2acb6f000514ede4afa82f000f00070c6f000525bf000f000f000816efe8f41d3189471e240151dc3f000e04a4034f000210490542136fe56b4f1696725ccf000918ef000f000a645f09d920ec292710a8892e23c15f9da41e682402cf00061e4c983f4d5f13981d49a02f000847df000f0004081f000e903f000f0008993f000f000f000f0007061f000f0008a3710c2f000f000f000f0008195adc5f000f000f0008677d158f5db204cf000b2a414e514fe7657c09ba25261de21c9a5eee61634d91108518f317c007011bd702df00090baf00039a8e25cf00011c4c5b1f00000983966c18de62cea1ff000f000f000a81580e7f000c67d0882f000f000f000f000f000ba5cf000999839d7f00031b30212f000f4cbc580366fda0eadb6f000225e11e6922df000de0da5c8e1c7f000f000f000fda12a70f000598bd0bff000f000904fc19d0dd8f000f000f000f0006693e014a881c60e027bf000a99af0008cd4f000e1bb85f204e2a5eb01c2463af000f00071edd621f000f5e1e21bf000f000f000e971f000e5cd1298f00011cc3623f000f000f000c8029016b1e1f1e9f000f000f000209c289bc43f2a64f000f20a929a51ad70f40012f00049ce6898f000f000f000f1aef000f000115b55f79226f000c27ce176f0000445f00082449182a18738e398b580511969f0000e5a4538f000564c56a6f000f000f0005e6654ebb68af000d1f62981f000f000661af000b60850589217f000f000e4bbf000f000f000f000f000f00015fdf000887531ab15c9364964cc0294c03c01e7315e104d24fd928ea8e6102aca7cf1b2e931c2a3f000e230a00bf00084f0f000d02575fcf02b523ef00090a685b80229367b4dc42e87f0008223d13af000f000ba8a869d4aa6a1cfba785068f00055d151120658b0aa9aa7f000f000f000806ca295e22ef0009188c09ea4b6d64a85f449115a920022f000a5ffe258f0000837f000f03b8908f000e66b26732263f00081a79a857011ba2d98c8f000f67ce42935256671b5f85d3301900685069bf000813bf000f0008050f00059d6427e92a78a5e54f7c9c924ff4138f4d8b103f000605682709dcba6590663f000f00076077049f000f0002678712a29d02173f0007d86b8b6f000c159ae2bf00044460e128667f000ba3fc69cd215665b6de99077f5bef00001d0f000f0009122f000d29df0002a2e9e4bf0003177f000109a5589f000698a5627f000e4d121f9a81b997cd50f85152170a0a46500d25381a4f695c17af000) else (0xf000f000d27af000d010f000d60a7165f000f000f000f000f000f000f000f995f000326a05eca11ff000cdaaf000f000f000f000826ef000f000d16390c14218f00089c76161f0003ce0f000f000f000212962a160794950f000f00021a940e1b2826040b094f000f000f000f000f000f000b699a027f000a05c8a80666e3553e0edf0008053f00041a6395ef000f00021a3ea09f000e232209298fea1668507f000f000e66d118985885126300aba3af934c0ef))))
def genData9 (j : Nat) : Nat := if 18 ≤ j then 0 else (if j<9 then (if j<4 then (if j<2 then (if j<1 then (0x4ccafeba6637f5d330bfae929dfd7490efeba4657f5d231bfae9185fd744cafeba2637f5d130bfae8195fd740c6feba0617f5cf21bfae7905fd73c42feb9ca57f5ce51bfae7285fd738cafeb9c637f5ce30bfae710dfd73882feb9c217f5cd21bfae6905fd73442feb98437f5cc20bfae6085fd72d4efeb96a37f5cb50bfae598dfd72cc2feb96217f5ca65bfae529dfd72946feb94a17f5ca43bfae518dfd728c2feb94437f5ca20bfae5085fd72442feb90cb7f5c853bfae428dfd72142feb90877f5c831bfae4185fd72042feb8ea77f5c752bfae3a85fd71ccafeb8e617f5c720bfae332dfd7194efeb8ca57f5c650bfae321dfd718cafeb8c617f5c620bfae3085fd71196feb88a77f5c452bfae2285fd7110efeb88657f5c430bfae2105fd70d4efeb86a57f5c351bfae1995fd70cc6feb86437f5c265bfae129dfd7094afeb84a37f5c243bfae1195fd708c6feb84437f5c065bfae029dfd7014afeb80a37f5c043bfae0195fd700c6feb80437f1d721bf8eb905fc75c42fe3ac437f1d620bf8eb085fc75486fe3aa417f1d510bf8ea10dfc75082fe3a8217f1d232bf8e918dfc748c2fe3a2657f1d131bf8e8985fc73c86fe39e417f1cf10bf8e710dfc73882fe39c217f1cd21bf8e6905fc73442fe398437f1cc20bf8e6085fc72c42fe394217f1c951bf8e4a85fc7250efe392637f1c930bf8e4885fc72042fe38aa57f1c550bf8e2a1dfc714cafe38a617f1c520bf8e0a95fc70546fe382877f1c132bf8e098dfc70487f9b8221fcc4210fe60a887f303443f901221fc41510fe206887f002443f590441f9c8621fcce5887e632c43f319221f95cb10fca65887e532443ed98461f5cc631f9ee6997cf354cbe799465f34d532f9a65987cd324c3cfa1c87e750c43ef6a12877751947b7a94a5d7d4e53cfecb32e7d65196fd384437e9c065bf4e029dfa7014afd380a37e9c043bf4e018df970886fcb80cb7e5c053bf2e0295f970146fcb80877e5c031bece3285f6718c2fb38c417d9c465bece229df67114afb388a17d9c443bece2185f671082fb388217d5c650beae3185f571882fab8c217d5c465beae229df57114afab88a17d5c443beae2185f571082f7ba4657bdd132bdce598dee72cc2f7396217b9ca53bdce521dee72196f7390a77b9c851bdce4285ee7210ef7390657b9c831bdce4185ed748caf6ba2657b5ce32bdae598ded72cc2f6b96217b5ca53bdae521ded72196f6b90a77b5c851bdae4285ed7210ef6b90637b5c830bbce632dde7314aef398a3779cc50bbce6105dd73196eeb98a5775cc51bbae6285dd73082df3a0a76f9d031b7ce8185bd7414edeba0636f5d030afcea21d7e750c6bf3a8615f9d420afaea21d7d750c6beba8615f5d4209fcec29cfe7614a7f3b0a33f9d8509faec29cfd7614a7ebb0a33f5d850) else (0xfb48d20fda4610fed23083f690c41fb48421fda42107ed20083f63a465fb1d132fd8e3197ec714cbf638465fb1c132fbe6aa1fdf354cbef9aa63f7cd530fbe6898fdf344c3ef99465f7cc930fbe6318fdf308c3ef39841f78c932fbc6298fde304c3eeb9841f74d953fba6aa1fdd354cbee9aa63f74d530fba6998fdd34cc3ee9a263f74d130fba65987dd324c3ee99065f74c431fba601877f5654bbfab2a3dfd5950efea6a8f7f53543bfa94a5dfd4950efea328f7f50943bf3a841df94952efca2a8f7e50543beba841df55953efaaca977d56547beab2a1df55153efaa6a8f7d53543bea96a1df54950efaa42977d51147bea80a17fdda52bfeed28dff76942ffbb2a57fdd951bfeeca85ff75c86ffbae417fdd710bfeeb195ff758c6ffbac617fdd621bfeeb105ff75842ffbaa877fdd532bfeea98dff754c2ffbaa437fdd520bfeea885ff75086ffba8417fdd410bfee9195ff748c6ffba4617fdd132bfee898dff744c2ffb9e437fdcf20bfee7885ff73886ffb9c417fdce10bfee6a95ff73546ffb9aa17fdcd21bfee6905ff73442ffb98437fdcc20bfee6085ff72c42ffb94217fdc951bfee4a85ff7250effb92637fdc930bfee4885ff72042ffb8aa57fdc550bfee2a1dff714caffb8a617fdc520bfee0a95ff70546ffb82877fdc132bfee098dff70486ff3ae437f9d720bfceb885fe75886ff3ac417f9d610bfcea90dfe75482ff3aa217f9d421bfcea105fe75042ff3a6657f9d331bfce9985fe748caff3a4637f9d230bfce8995fe744c6ff3a2617f9d032bfce818dfe740c2ff39e437f9cf20bfce7885fe73886ff39c417f9ce10bfce690dfe73482ff39a217f9cc21bfce6105fe73042ff396a77f9cb51bfce5a85fe72cc6ff396617f9cb10bfce532dfe7294eff394a37f9ca50bfce521dfe728c6ff394617f9ca10bfce4885fe72196ff390a77f9c852bfce428dfe72142ff390877f9c832bfce418dfe720c2ff390437f9c820bfce4085fe71d4eff38ea57f9c750bfce3995fe71cc2ff38e417f9c665bfce329dfe7194aff38ca17f9c643bfce3195fe718c2ff38c437f9c620bfce232dfe7114eff388a57f9c451bfce2285fe7110eff388657f9c431bfce2185fe71086ff388417f9c410bfce1a9dfe70d4aff386a37f9c332bfce198dfe70c86ff384cb7f9c253bfce1295fe70946ff384877f9c232bfce118dfe70886ff384417f9c210bfce032dfe7014eff380a57f9c051bfce0285fe7010eff380657f9c031bfce0185fe70086ff380417f9c010bfaed295fd76946febb4a17f5d953bfaeca95fd76546febb2a17f5d721bfaeb905fd75c42febaca57f5d651bfaeb285fd758cafebac637f5d630bfaeb10dfd75882febac217f5d543bfaea995fd754c6febaa617f5d521bfaea905fd75442feba8437f5d420bfaea085fd7)) else (if j<3 then (0x9187fb044c3fd81c21fec0d10ff4e110ffa20083fd08021fe80a10ff404887f970887fc90041fe44010ff20ca87f9058c3fc82c41fe41610ff20a987f905483fc82a21fe41130ff207087f903443fc01421fe00910feeeb887f775443fbb9e21fddcd10feee5887f772443fbb8221fdd4f10feea6887f752c43fba9221fdccb10fee64887f721887fb90a43fdc5a51fee2ca8ff715c43fb8ac63fdc5621fee2a98ff715487fb8aa21fdc5231fee2898ff713c43fb89a21fdc4b10fee24887f710843fb88021fdc1710fee0a887f703c43fb81a21fdc0b10fee04887f675c43fb3aa21fd9cf10fece6887f672c43fb39221fd9c650fece3187f671883fb38841fd99710fecca887f653c43fb29a21fd94b10feca4887f643c43fb21a21fd8cb10fec64887f621087fb0ae21fd85510fec27887f613443fb09621fd84910fec20887f605c43fb02a21fd80f10fec06887f602c43fb01221fd5d710feaea887f573c43fab9a21fd5cb10feae4887f571943fab8c61fd5c620feae2107f565c43fab2a21fd54f10feaa6887f552c43faa9221fd50f10fea86887f532c43fa99221fd48421fea2ca8ff515c43fa8ac63fd45621fea2a98ff515487fa8aa21fd45131fea27887f513443fa89621fd44910fea20087f505c43fa82a21fd40f10fea06887f502c43fa81221fd1d710fe8ea887f473c43fa39a21fd1cb10fe8e4887f465c43fa32a21fd14f10fe8a6887f452c43fa29221fd10f10fe886887f432c43fa19221fd05710fe82a887f413c43fa09a21fd04b10fe824887f405c43fa02a21fd00f10fe806887f402c43fa01221fbdd632fdeea997ef748cbf7ba265fbdcd32fdee3197ef714cbf7b8465fbdc132fde4d297ef2654bf792e43fbc9720fde4b197ef254cbf792a43fbc9520fde49197ef244cbf792065fbc8f21fde47907ef23887f791c41fbc8d21fde46907ef23087f791841fbc8621fde43107ef21087f790841fbc8220fde40107ee748cbf73a265fb9cb10fdce4a1fee718cbf738a65fb9c232fdce0997ee548cbf72a265fb90b31fdc85987ee428c7f721461fb90931fdc84987ee420c7f721061fb8d232fdc68997ee32c43f7194a3fb8ca50fdc6518fee328c3f719421fb8c951fdc64a87ee324c7f719261fb8c910fdc64087ee248cbf712265fb88521fdc40907ed758cbf6baa65fb5d232fdae8997ed72c43f6b9287fb5c632fdae2997ed708cbf6b8265fb59632fdaca997ed548cbf6aa265fb50b31fda85987ed428c7f6a1461fb50931fda84987ed420c7f6a1061fb4d232fda68997ed32c43f6994a3fb4ca50fda6518fed328c3f699421fb4c951fda64a87ed324c7f699261fb4c910fda64087ed2654bf692e43fb49720fda4b197ed254cbf692a43fb49520fda48997ed240cbf691e43fb48f20fda4710fed23883f691a43) else (0xc462a9313a58900c41761d730d1585b8c28561173075d82cac0f36040b00197f16bf105f38af7497a66bcaf5e15aee9d767cbad55d362e7e97310b9165c522e0c96f80b7605b802da816c4ab5aa5a97ad2d168ccb42159e9ace156614b28658fcac5d561f4b07657f92bddd5df8ae8a5707ab6515a9eacef564c2b07557b0ab6f5587aaa515432a995548d2a331510ea83953f5a9e094dfca67152f6a95c949dca46151f328e85464ca2ab5118287414316a134505ca814140169fab4faea7b893cce9dec4ecf275653a169cbd4e2a26f4136869abf4d1da66dd3254989d4c0825f2d2f0c970b4b48258c12bb295944a8ca52c1288e940249b624c7925a091fb4893241451f9a8f0a472ca36e919ca8c1045a222b6d14e48a0944b52232d1058876943532178d0aac84c0421520e7505d8823b40d720389001a7f413f511f80cfac87cce3e251ee64f5d07a373cc31e354f06c77cd3bb21dbececca75cf3aa11d2f8e87473b639949cadce48a71c1389e9c2e4e06a6fb137a41baecdc386d8f368a1b2f4d8cc6beb35b81abd4d5186a1a34d41a4d8d19a685b33f499d94cdd46678330319698ca8c64f8325519128c7e6639c319098a98c49e61f830cc184e0c17a605d2ffa17e08be205eb02f1f17730baa25ccd2e3b1707cb7a25b832d9616b54b4fc5a0c2cc8964e8b1c658832c1195ec4aea256e82b3b15810ab4855322a6015114a7dc539729a494beca548524d28fb14610a27e50fa285a941c0a0564fe627d513db89e644eed27541398c9c064da326a1933b0992a4c3e25fc92ed096de4b2a257292a8094c84a2824f61269c92c4491d246792204901e479d238391a548c4645de22c8114788958441621d210cc885a4426020f71056081cc4074200a0fd207ce63d9e1e648f0cc77703b341d340e64c717c37f21ba08da646b9a351c1a4c0d0e067b032f119368c8346348312918528c1145f942f7c17970bb805d002e2016e00b3d059282c3415f30ae6056702ad815060a6b0529828fe14580a1404fe0271b1323095e84a3424ba123609078477c235e1144886d041be200a0f9f079c83c241db20eb207458396c1c560dc086a8c33d219a40caf8624c301e17940b9a05b502d0c16380aec055e02a3014b809ff04dc425ec127b0900044d02160103507ea83dd41e4e0ed9073c838641b720d5006780324018600b52057902a9014ac0a0804998232810c207f803cc01ce00db0066f02fe8162c095a044d01f680e340570024f00fc00684029400ea004e001380001ff59543ffaca997fd654c7feb2a61ff59510ffac8a9ffd6354bfeb1aa3ff58d50ffac2a87fd544cbfeaa261ff54d10ffaa2987fd4354bfea1aa1ff4c550ff641107fb20483fd88421fec4110ff60d287fb06543fd82c61fec1620ff60b087fb054c3fd82a41fec1510ff60))) else (if j<6 then (if j<5 then (0x80200160f070341808428100602241e0e0582810850200c04483c1a0b048210a040180890a8502612088400c0401000a078381a0c040100602201e0e0582810040180880783416090401006022325b7922ac8ca6441f21079011c7cb63c6f1d538e37c6c7e340b18eb8bfac5b6e2b5f14b989e1c4ce6248711b9886ac3cae1cd70d998663c2efe15b709f78480c1f560e2b063182cac142e0903039d8138c079e0207001f7f4cbf56df7aafa4f7c88bdebded06f5457a1ebcd1de556f1c7787abc0d5deeaeec77715bb685d8a2eb497517ba5bdd13ae7cb7373b97c5cacee483716cb881dc28ee0756fb6b7a25bb4adcaf6dc1b6b0db3bed9436c2fb5f0dae72d6676acab5355a82ad38b6980b48bda2bad07967cab3a7d9b52ccd7660bb2e359606ca6764d3b239d902ac743632fb16c589e2c41f619db0ac583bec10d6014afd157c9ebd595e67aeff5760eba235c8dae0956daab53d5a1aacc6d64b6b1655849abf055e02ae7756f6ab19d562ea9d95456a9ce54b8aa4515177a870d412e9fb34f04a71c5366699ad4c2ea5bed2b9e946d49a9a49bd22f2909547fca39cd19da8be5456ea27e5122a888b4409a1e250e22867542f5a15850966842941bda0bc504aa81cb408ea024cffee7f6d3f689f91cfb567d0f3e1e9eeccf6527a9f3d0a9e5e4f1ba781d3bae9d99ceb06746939d49cb14e40a7121381e9ba4cdb826cef36179ac9cd486695f343499cf4cd4265e132909901cc5da62093092980bcbe725e9d2ee597504b9025be52dad96874b20658672b82957aca9c653c9296094774a1ce502727b39397c9aae4c2b257f92944934648ad23c991a2c8b7244e7222590ebc8572419f20428ff147e0a3e0f1e8c8ef6c75823a371cd68e1bc6eaa35f31a638d0f466b2327518bf8c26c5f6e2e7916b88b1ec56e62a47148d89f744d3e253d11ff88cfc44fe2141101c87c343c2e1d210e0c86c8c343618cb0bc685b342c1a150509fe848bc210a0edb06ce8313415b20977041c81d9c0c5204eb01f180b6c035e0094ffcf7faa3fb89fd28fe2b7eeebf5f5fa4cfcab7e183eed5f674faa47d193e725f2c0f9007c503e16df008f7bf7bbd3dc69ed74f65a7afd3d6d5ea86f4b67a0bbce29e60cf27078e8bc45de0f0f00677bcbbcd1ddccee987717bb761db02ed067645bb119d7deebaa75b2babf1d526ea2a74e0ba5f1d202e84773cfb9c25cd1ce5e672a3b93c1c87ee3f171d1b8d55c5c6e27170ffb8635c236e0a9702037f5dbedcdf0e6f5737939bbcadd7c6e89b72a9b894dbea6dc536ca9b594da6a6d00b6661b25ed8b46c1cb5ef9ae98d6da6b3435821ab50d5486a7435221a850d38969753492da3e8d19d68a334399a10cd02667ec33e4d9de8ce5566d2334c99980cc726616b2df195baca2c64d4324d9919ac81c63ba31b0d8c7ec5) else (0xe0e47031160a44c250f86c30170a044200e0682c14095c883f1e0e87029138943e1b0c85c28120803c1a0b04c220903812e4d220f07438188a44e250f86c32170a048200f0682c130681c017269107e3c1d0e0622c1489c4a1f0d8642e14090401e0d058256269107e3c1d0e0622c1489c4a1f0d8642e14090401e0d058256150a45027130940a0401808a0a8502612088400c0401000a078381a0c040100602201e0d0582410040180880a8502612088400c0300800a0d8642e0f0682c120601800a261107e3b1d0e0622c1409c4a1f0d0642e13090401c0d0602c12b9307a3c1d8a852280f070361a0a850260f07034188783212068180304321104602f17088401f0f0582a1409a1e0c8481a0600a074380f0701806001c3a1b078340c03000e4b22900783a1c8c85a2913898401b0c8602812088381a0b052c221007c2a14098482210034100702001c1c0d8682a140984822100300e02003454291409c4c25028100602282a14098482210030100400281e0e058281004018088078341609040100602202a140984822100300c020028381b0d03c1c0d0601806002838190c03c1c0b0501806002836190b83c1a0b048180600289047230d46833110803e1e0e870361a43c19090340c014250dc482311084401f0f21e0c8481a06007888401f0f054281309044200601800d110803e1e0a8502612088400c03001a221007c3c150a04c2411080180600349645200f47439190b454271308038190c054241107838160a5844200f85428130904420068200e04003844200f854281309044200601c040068a85228138984a050200c04505428130904420060200800503c1c0b05020080301100f0682c12080200c044054281309044200601804005070321807838160a0300c00506c32170783416090300c0050a85228138984a050200c04802c1e0e0683010860200c0480281e0e0582810860200c0480281e0d0582410860200c04802898441d8e870311409c4a1f0d0642e13090401c0d0602c128641a018150a45027130940a0401808a078381a0c040100602201e0e0582810040180880783416090401006022098441f8ec7438188b050271287c34190b84c241007034180b04ae150a04c241108018080240800b0e064300f0702c140601a0400586c32170783416090300d02002c2a140984822100301004002838190c03c1c0b0501806002836190b83c1a0b048180600282a140984822100300d040100161c0c8601e0e058280c8401a0800606c32170783416090321006820018441f8ec74381409c4a1f0d0642e13090401c0d0602c12884220d04c054281309044200601804005070321807838160a0300c00506c32170783416090300c005130883f1d8e87031160a04e250f868321709848200e0683016095c2a14098482210032140)) else (if j<7 then (0x23074250c8481e8d05a26110481c08c1f8b02e14090411e8d45a260f068240e03004078290da5c200f06a2d130681c00c1d09c32970803d1a0b44c1a0700307427528652e12480341689289645200f47439190b454271308038190c054241107838160a5896441f8f07238188b052261287c36180b850221007034160a04ae441f8f074381489c4a1f0d8642e14090401e0d05825108441a09726910783a1c0c452271287c36190b85024100783416094320d00bb318cc11f2ed66ae15aa1441d4d059260f46204d1a0c45e2c158a44e2544211068234843f178b046210f85828120821906803998441faec7438188b150271287d34190ba4c241007a3016095898441f8ec7438188b050271287c34190b84c241007034180b04ae4b22900763a1c8c85a2813898401a0c8602612088381a0c05829725914803c1d0e4642d1489c4c200d8643014090441c0d0582962691c7a3c1a0a8521f0e06c28110803c1c0d4320d0099348e3e1e0d056290f8743614090401e0d4320d00912c8a401e8e87232168a84e261007032180a848220f0702c14b12884401f8dc5e2d1608c401f0a85024110821906804c843f178b046210f85828120821906803836190b83c1a0b0481806002838190c03c1c0b050180600289846208f4783b198b8542914088381b0d0542813078381a0c0300c00c888401f0a8502612088400c8401a08007070361a078381a0c0300c0050dc602f170b458064200d04002c44200f8782a140984822100300c0069087e2f1608c421f0b05024100300c007054281309044200601804005088401f0f054281309044200601800d078341609040100602201e0e058281004018088078381a0c040100602202a140984822100301004002854291409c4c250281006022854291409c4c25040100602289645200f07439190b452271308036190c050241107034160a5854291409c4c25028100602282a14098482210030100400281e0e06830100401808807838160a040100602202a140984822100300c02002838190c03c1c0b050180600289645200f47439190b454271308038190c054241107838160a5854291409c4c25028100602282a14098482210030100400281e0e06830100401808807838160a040100602202a140984822100300c02002838190c03c1c0b05018060028883f1e0e87029130943e1b0c85c28120803c1a0b04c220903812e4d220f07438188a44e250f86c32170a044200f0682c130681c017269107e3c1d0e0622c1489c4a1f0d8642e14090401c0d058256150a45027130940a0401808a0a8502612088400c0401000a078381a0c040100602201e0d0582410040180880a8502612088400c0300800a0d8642e0f0682c120601800a261107e3b1d0e0622c1409c4a1f0d0642e13090401c0d0602c12b92c883f1) else (if j<8 then (0x80301122a138981e0b04010060224401c0a848220f0701806002840190a848220f058180600287a3a1509c38190a8481e0e068301668a850271309411050200c0450802a130904420068200e04002c7a2a0e0541e0e06832110481c08c1d09c32120783416098441207023040150984822100300e0200287a2a0e0682a0f07034190681c00c1d09c32170903c1a0b04c1a0700307438138943217090401e0e0682c1268e87027128642e120803c1c0d058281270a85027130940a040180890a84c241108018080200120f0703418080200c04403c1a0b0482008030110150984822100300c020024381a078381a0c0300c0048642e0f0682c12060180091d0e04e250c85c2410070301609305227128582812080220c040180a0068a44e250783410040180891489c4a0f05820080301121f0d8502410078340c0300141f0c85024100782c0c0300143c1d0a44e1b0c850240f068301660a450271309411050200c04507c28130904420068200e04002c78290d8501e0e06832110481c08c1d09c321207838160a844120702303e140984822100300e02002878290d868280f07034190681c00c1d09c32180903c1c0b0541a0700307439138983218090441e0e0682c1468a45027130940a040180890a04c241108018080200120f0703418080200c04403c1c0b0502008030110140984822100300c020024361a078381a0c0300c004864300f0702c14060180091d0e44e260c860241106830160a301c0d062210883410e0e06831108441a0870702c14884220d043838160a4421106821c1a0b04a210883410e0d05825108441a08707839108441a08607835108441a0860782d108441a0860602c14884220d04383016094421106821c1a0a04a210883410e130703418878321206818014110702c14878321206818014100682c12878321206818014150a04d0f064240d0300242a1208a1e0c8481a06004850241043c19090340c0090d0381a0c4320d0038681c0d0621906801c300e058290c83400e180702c148641a0070b83416094320d00385c1a0b04a1906801c380f07219068018360f06a19068018320f05a19068018300c058290c83400e170602c128641a0070b83414094320d0038e44c1808835180b0510381285c200d4602c1240f44c1c0a83c1c8d46422090381183c1286c280f4703519088240e0461045c1a0a850268f47235190783412070180203d150713411078391a8c8340e0060f0521b4d0401e8e06a320d0380183a13864240d4602c71c0942e1006a301409207a260e0541e0e45a2a110481c08c1d094321207a38168a84412070230802d0c054241147a39168a83c1a090380c0101e8a838980883c1c8b4541a07003074270ca60200f4702d150681c00c1d09d4c194c049220d05a28a1e094361407835168984412070) else (0x6a21088341262b138984a210e8642c120782d108441a08f258c85a2813898401a0c8602612088381a0c05829108441a096260e0622c1409c4a1f0d0642e13090401c0d0602c12884220d04b92c622c148984a1f0d8602e14088401c0d0582812884220d04b088401f0f070361a0a8502612088400c03408011110803e1e0e06430150a04c24110801806810022221007c3c1b0c85c2a140984822100300d02004444200f8782a14098482210030100702408010110803e1e0a8502612088400c0300800e230cc441c0d8682a140983c1c0d0621e0c8481a0600991464200e0643015090441e0e058290f064240d03004c88310f86c32170a048200f0682c128783212068180262411888401f0f070361a0b054281343c19090340c013250dc48211007838190c0582a1208a1e0c8481a0600988c421f0f06c32170b050241043c19090340c0110e06c340f07034180601a04005870321807838160a0300d02002c36190b83c1a0b0481806810016411708834150a04c2411078381a0c4320d0081045c220d0542813090401e0e068310c8340204016880301509044200f0702c148641a00f208882a140983c1c0d0621a080381200e200802a120883c1c0b0521a080381200e1f87c28120803c1a0b04a1a080381200e1107834150a04c2210078381a0c0300c0078803015090441e0e058280c0300181f0b85024100783416090300c0061005a200c054241107838160a4320d0070fc581f0b85024100783416094320d0070fc581f0b85024100783416094320d00710c60240e0582a13090441e0e4320d0071085e230d8582813090401e0d4320d007084321609044200f05a1906802c802d100602612088381a0c058290c83401e3f1c0b04a1f0b84c241007034180b04a190680447e2c0f85c2811080381a0b050250c83401e2a148a02c150a04c11060200c05003454291403c1c080200c0448a852280783410040180891107838150a04c2210078380c03001a220f06c2a1409844200f068180600347a391509838180a8441e0e0682c1468a85228138984a088281006022c44150a04c24110801a080381000c1e8a8381507838160a8441207023078290d8501e0d05826110481c08c11054281309044200601c040058f4541c0c0541e0e0582a0d0380183c1486c2e140783416098340e0060f4722a1307030150883c1c0d0602c1470f070291286c2e140803c1a0c05824d1e0e052250d85c2810078341609307c3a1589c3a190b0481e0e0682cc150a45027130940a0401808a0a8502612088400c0401000a07838160a040100602201e0d0582410040180880a8502612088400c0300800a0e0601e0e058280c0300121b0b83c1a0b0481806002478381489436170a0401c0d058281268a84e260b054241104418080301400d1509c4c0f070200))))) else (if j<13 then (if j<11 then (if j<10 then (0x168a030100400341e0e06831168a040100602281c0b050200803010e0f0682d1409040100602242a1309044208f4722d140601804006870340f07034188b4501806002c300e058280c03000e190b83c1a0b450240c0300143913060220e0602c1440e87027128642e1208038180b45024d1c8e04c250c05c221007034160a049a14090411e8d45a2411060200c0500341e0d45a2410040180880782d12080200c04386c1e0d45a240c0300101907a3416890300c0040e84ea50ca5c24900683016892c5228138984a8f46a2d1208828100602383e1409848221047a351689034100702001e3c1286c280f07034188b44c220903811c3a12864240f07234160a44c220903811c170a04c24110823d1a8b448180701001c3c1486c34970803c1c0d0622d130681c00f1d09c32184b8401e0e4682c14898340e0078e872271329432184b84822900682c14893c70250b840180b048e381285c200d050247148a04e2612a3d1a8b448140803011a1409848221047a351689030100400341e0e068311689040100602281e0e0582912080200c04483416090401006021c281309044208f46a2d12060180400686c340f07034188b4481806002c3218078391a0b052240c030016170682c12060180071d0e44e2652864309709045200d0602c14894070250b8401a0c0582481c0942e100682c1409208c411e8f076220e06c34150a04c1e0e068301087432160903812e45200f474391007032180a848220f0702c140843a190b0481c097220fc783a1c07c36190b85024100783416090421d0c858240e04b93c6e30178b85a2c040190b0401c0a0071389a4c1d8d46833180bc5c2b150a4500843a190b0481c0952712c72371a8c8602d158a84e260421d0c858240e0499347034188bc582b1489c4a0843a190b0481c091260cc5c2a148a04e2611070361a0a850260f0703418884220d04b930662e150a4502712888381b0d0542813078381a0c4421106825c9632168a84e261288038190c054241107838160a4421106825854291403c1c0d06020080301162a138981e0e05828100401808b1489c4a0f0682c12080200c045930662a148a0381b0d03c1c0d064190803414011258c8542713070321807838160a83210068280224d188a44e250d8642e0f0682c13064200d0500449632168a84e261007032180a848220f0702c14884220d04a934622c1489c4a1f0d8642e14090401e0d05825108441a095268c45829138943e1b0c85c28120803c1a0b04a210883412a371b0904622108803e1e83010068280c00f180bc5c281208c44160a85027064200d0500406e30168984821100582a1208c190803414010178b04a231087c2c14090420c8401a0a0079386a30158a85027130903a1c0b0541e0e4421106824c9a34178ac522813894461d0d858280f0) else (0x7835108441a089148984a0f05a210883411228138981c0d0602c14884220d0460a04e2507034180b04a210883411829130941c0d0582812884220d046070361a0a8502612088400c0340800d0e06430150a04c2411080180681001a1b0c85c2a140984822100300d0200343c1c0d8682a140983c1c0d0621e0c8481a0600887838190c054241107838160a43c19090340c0110f06c32170a048200f0682c128783212068180221e0e06c34160a8502687832120681801c1e0e06430160a8482287832120681801c1e0d8642e160a0482087832120681801c1c0d8681e0e068300c0340800b0e064300f0702c140601a0400586c32170783416090300d02002c401a09848220f07034188641a00c0f86826120803c1c0d062190680303e180a044200f0702c148641a00c1006026120883c1c0b052190680303e1709848200f0682c128641a00c0f85c28110803c1a0b04a19068030401c09848220f072190680283e1b09848200f06a190680283e190a044200f05a19068028401809848220e06830160a4320d00687c2e13090401c0d0602c128641a00d0f85c2811080381a0b050250c83401a150a04d1e8e46a3011060200c0500341e0e46a3010040180880783518080200c0438701e0e46a300c0300101b07a381a8c0300c0040f072291306c3014088381a8c05828d150a4502612a3d1c8d460220a0401808e110542813088411e8e46a300d0401c080078f4501c0a83c1c8d4602c15088240e0470f0501b0a03c1a8c05826110481c08d0d0542813088411e8e46a300c0380800e1e8a838180983c1c8d4602c150681c00e1e0a436170983c1a8c058260d03801a3c1c0a44a1b0b850200e06a30160934783a1489c36190a0481c0d4602cc150a4502612a3d1c8d460140803011a150a04c221047a391a8c030100400341c0d060200803010e0f07235180b05020080301140f06a301609040100602242a1409844208f472351806018040068681c0d0601806001c3818078391a8c058280c0300161b0b83c1a8c058240c0300143b1c8a04c1a0c04c220e06830160a347638140943417098401c0d0602c1268f070291286c2e14080381a8c05828127054241147a39168a04418080301400d07839168a040100602201e0b450200803010e1c07839168a0300c0040641e8e05a280c0300103a13a983298092441c0c05a28b150a04e2612a3d1c8b450220a0401808e100542612088411e8e45a280d0401c080078f44c1c0a83c1c0d0622d15088240e0470e84c190903c1a0b45026110481c08d0c0542612088411e8e45a280c0380800e1e8a8381a4c0441e0e06831168a8340e0078e84e190b8441e0d05a28130681c00d1c89830110602c1438e87027128642e12080381a0b45024d150a04e2612a3d1c8b450140803011a1509848221047a39)) else (if j<12 then (0xc200d058241087432160903811833170a852280421d0c858240e0460c85a2a138981087432160903811831160a44e250421d0c858240e0460ec501a098381a0c4421106822c76280d04c1c0d06221088341163913060220e05829108441a08b1d8681c0d06419080341400a1c8601c0b05419080341400a1c05c1a0b04c19080341400a1c89830110702c14884220d0458e04a170803416094421106822c70250b8401a0b04a210883411649110803e1e83010068280c00b208882a1409c19080341400a200802a1208c19080341400a1f87c281208419080341400a1e8a8381507839108441a08a1e0a4361407835108441a08a1d09c32120782d108441a08a1c89830110602c14884220d0458e04a170803016094421106822c70250b8401a0a04a21088341163b14068260e068310f064240d03003472260c0441c0b0521e0c8481a060068e04a1708034160943c19090340c00d208b844150a04d0f064240d030030802d10054241143c19090340c00c1f8b03e14090410f064240d03003076280d04c1c0d0621906802876280d04c1c0d0621906802872260c0441c0b0521906802872260c0441c0b0521906802870250b8401a0b04a1906802870250b8401a0b04a190680289833150a45024118882c150a04d0d0401c0900892c642a138984821100582a1208a1a0803812011268c452271288c421f0b050241043410070240223d150702a0f0721906802478290d8501e0d4320d0048e84e190903c168641a0091c89830110602c148641a00a1c0942e100602c128641a00a1c0942e1006828128641a00a1c898301107034160a2070250b8401a0b048e4b190b45427130903a1c0b0541e0e844120702449a31160a44e251187436160a03c1b088240e0489246c221007c3c1c0d8682c150a04e0f068240e03004c802d100702a120883c1d0681c00c1f8b03e1b0a048200f06c1a07003074270c8481e0e0682c81c0942e1006828123930662e150a45027130903a1c0b0541e0e8441207024c9a31160a44e251087432160903c17088240e0489246c221007c3c1c0c8602c15090460f068240e03004c822e110702a1409848220f0741a0700387e2c0f86428120803c170681c00c1e0e852270d864281207834165930662e150a450271288c3a1b0b0501e0d8441207024c9632168a84e26128843a190b0481e0b844120702489236110803e1e0d8642e160a04821078341207018026411708836150a04c2410078360d03801c4016880321509044200f05c1a0700347a3a1509c38190a8481e0e0682cc1409c4c0f0703418884220d0458a04e25078381a0c4421106822c52261283c1c0b052210883411628138981e0e05829108441a08b1409c4a0f0682c12884220d0458a44c250783416094421106822c50271303c1c884220d0448a04e25) else (0x5a208c05426120883a170a4320d0070fc581f8b85026120803617094320d00710c6024100702c150a04c2411078390c834020421788c3e1b0b05026120803c1a8641a00f200b4411809848220c85c290c83401a3f1607e2e1309040190b84a190680347427928662e128803c1c0d05c24c1c898301107030160a207427928662e1288038180b8496381285c200d0602c12404c1c0d0621e0c8481a06005054281343c19090340c0091d8a03498088381a0c45a2a0d03801a40168813013090441c8b4541a07003476280d25c200e0683116898340e0068fc581f4b84c241006a2d130681c00d110803e1e0a8502612088400c0401a0a02004044150a04c241108019080341000c100542612088400c8401a0800587c28130904420064200d04002c40150984822100300d0200283e140984822100300d020028340e068300c03000e1f0a048200f06818060024300e058280c03000e170682c12060180071c0942e100602c128641a00a1d8a0341307034180601800a1c89830110702c140601800a1c0942e100682c120601800a1c0942e100602c1238dc602f170b4580642c1007020018371b0904622108803e1e03010068280800f180bc5c2d1609046220b0542813032100682002237180b44821100582a1208819080341000f178b046210f858281208019080341000e1007c3c1c0c8602a140984822100300d02004044200f87836190b854281309044200601a040089286e24108803e1e0e06430160a84822870321006810028231087c3c1b0c85c2c14090410e064200d020044441e0a85026110803c1a0601800c210bc461f0d8582813090401e0d0300c00784c1c0d0601806001c30110702c14060180080b8401a0b0481806002054291409c4c2504214080301162a138984a084281006022452271309410850200c0448a84e260b054241104218080301200d1489c4a160a0482008430100602401a0e0683010040180871489c4a0f06820080301120e0582810040180870682c12080200c0438e04a170803016094421106822c76280d04c1c0d06020080301163913060220e05828100401808b1c0942e100682c12080200c0458e04a170803016091c6e30178b85a2c040190a040180a0069389a4c1a8d06630178b8562a148a0108743214080301284e258dc6a32180b4562a13898108743214080301244d1a0c45e2c158a44e250421d0c850200c0480dc482311084401f83010060240c00d1b8c05a2a138984821100582a1208a180803012012178b052271288c421f0b050241043010060240222a148a01e0d040100602249a34178ac522813894461d0d858280f0682008030126280703418080200c0440981c0b0502008030110250682c12080200c044068260e06830108743216090381181808838160a0421d0c858240e04605))) else (if j<15 then (if j<14 then (0x783a170a0300c00406c1e0d85c240c0300103c1486e2e10078381b0b84a190680349c35158aa4f260e8701e0e434100702401e4d1a0ac532792874360f06a1a080381200f100702a120883c1c0601800a0f86c28120803c1a0601800a1f0ac3a1b8c8481e0e06c2d0c83401a3c1486e2e1007036170a84a190680343c1c0d8682a140983c1c0d0621e0c8481a06008888401f0f0682c150a04d0f064240d03003c72260c0441c0b050e381285c200d058247260cc542914070361a078381a0c832100682802230178b84823110582a1409c19080341400f230cc441c0d8682a140983c1c0d0621e0c8481a0600989046221007c3c160a850268783212068180203913060220e058287248d844200f87a0f068240e0300307a2a0e0682a0f07034190681c00c218c048200b0542813090460d03801a3c1486c3414078381a0c8340e0061085e230f8582813090420d0380184e269306a34198ac5429142200c854200d0500449837180bc5c2d162200c854200d0500386a3419874381b0d4190803412060068dc66241188842200fc19080341206007088401f0f07438190c04e25118841a06818020221007c3c1d0d8642e1389446210681a0600811464200e06431128883a170a43c19090340c011220c43e1b0c85e251006c2e128783212068180224a1b89042200f07438190c056251143c19090340c013118843e1e0e86c32170a44a208783212068180221c0c8601d0b8541a068180141b0c85c1b0b84c1a06818014221007c3c1c0d8682a140984822100300d02004444200f8782a140984822100300d020038802d1007e30150a04822100742e148641a010200802a120883a170a434100702401a3f0f850241006c2e12868200e048034401e8c0542612088401d0b850180600383e1e0a04c24110803617090300c0068fc581f8b85024110803617094320d0070dc602d1549e4c24108802c15090450d0401c090090bc582993c9446210f85828120821a0803812011100782a1309044200601800a0f878281309044200601800a1087e32160a85024110803e168641a00e1f8b03f170a044200d85c2a128641a00e271349846208f4783b1a8d06630178b8562a148a0108743216090381324c198b854291409c4c220e06c34150a04c1e0e06831108441a097260cc5c2a148a04e2511070361a0a850260f0703418884220d04b930662a148a0381b0d03c1c0d064190803414011180bc5c2a148a04823110582a1409c190803414012270d4602b150a45027130903a1c0b0541e0e442110682509a34178ac522813894461d0d858280f06a210883412624118883c1c0d8682c150a04d0f064240d030044381b0d03c1c0d0641a068180164117088401a0a85026120883c1c0d06219068044822e1107c34150a04c2410078381a0c4320d008900) else (0xd04485022104321104801c2893090442086422090048381a8c4421106821c1e0e06a31108441a0880a044208641a050038512612088410c8340a0090d8381a8c4320d00386c1e0e06a310c8340100e05829108441a08707838160a44211068220300e058290c83400e1907838160a4320d0040e44c1808835180b05103a138983218090441a8c05828b0682c12884220d04383416094421106821c2e0d058250c83400e170682c128641a0071c0942e1006a3016092070250b8401a8c0582481d8681c0d06419080341400a208882a1409c19080341400a1d8a03413070341887832120681801a41170882a1409a1e0c8481a060060883c1a0a85026110803c1c0d0601806003c76280d04c1c0d0641a070028822e110802a1409848230681c00c1d8a0341307034190681c00a208b8441f0a85026120841a070030341307034180843a190b0481c08c198b8542914088381b0d0542813078381a0c0421d0c858240e04b8ec501a098381a0c4421106822c76280d04c1c0d06221088341163b0d0381a0c832100682801441110542813078381a0c832100682801c3d150702a0f0703418884220d0460f0521b0a03c1c0d06221088341183b14068260e068310f064240d030034822e110542813078381a0c43c19090340c0100d0381a0c8340d03002076280d04c1c0d0621906802876280d04c1c0d062190680287a2a0e06a3011078381a0c85c290c83401e3c1486c35170803c1c0d0642e128641a00f1e8a8381a0a83c1c0d0621906803078290d868280f07034188641a00c1d8a03518088381a0c85c290c83401a3b1406a2e1007034190b84a1906803472260c0441c0c0582881d09e4a198b84a200d0602e1258e44c1808830160a1c7427928662e128803017092870250b8401a0c0582481c0942e100602c123878381b0d0542813078381a0c43c19090340c011110803e1e0d0582a1409a1e0c8481a060078e44c18088381a0b0510491b088401f0f070361a0b054281383c1a090380c0131e8a8381a4c0441e0e06831168a8340e0079005a204c054261208839168a8340e0070f0521b0d25c200f07034188b44c1a07003c7e2c0fa5c2813090401a8b44c1a070038381b0d265309743c18068240c00c110803e1a4ca612e878300d0481801a1e0a850260f0741a068180141e0a850260f06c1a068180143d150602a0f0742e1487832120681801c3c1485c280f06c2e1287832120681801c43180802c1509c4a220f0721e0c8481a060081085e1f0b05027128803c1a878321206818020180783a170a8340d0300242e0f06c2e130681a06004870361a0a8502612088400c0340800d110803e1a4c054281309044200601a040078f4541c0dc60220f07036170a4320d0070f4380f0742e14868200e04802c781b07836170943410070240161c)) else (if j<16 then (0x90da68280e06a310c8340163c1486d3414078381a8c4320d0060e44c1808830160a1c52261283c1c0b0522108834116295409c4c250782d108441a08b0f86028110803c1c0b052190680303e190a24c24110803c168641a00c1e0e452260d860281107035180b051a3c1d0a44e1b0c850240f07035180b3470250b8401a0b048e29130941e0d05825108441a08b14aa04e261283c1a0b04a210883411a1f0b85022100783416094320d00607c2e144984822100783416094320d0070f070291286c2e14080381a8c05824d1e2ec702954094369a0b8512610078381a8c058252258c85a2a138984a200e0643015090441e0e05829108441a0961589c4a210e8642c120782d108441a08e200b440180a848221007838160a4320d0078843216090401e0b4320d0050f4722a1307030150883c1c0d05828d1f0e856270e8642c12078341658e04a170803416098441207022c70250b8401a0b04c1a07002870250b8401a0b048e381285c200c0582472692c6e34190c45e2d160a85227130951087432150883412a4d6612c6831178b05629138951087432150883412437178b458231007c2a140904420864220d0480445eae168b046210f8582812082190883412010268d05e2a14aa04c251187036150a03c1c0d442110682509a34178ac54295409c4a230e86c2c1407835108441a094250dc46200fa7836180b8542812088410e864220d02805046a2108803e9e0d8642e160a04820874321106814026421788c3e1b0a85126110803c1c0d4320d0081085e230f86c2c150a24c2410078350c8340203b140983418098441c0d0602c1461389645200f474391b8d46430168ac5427130210e8642c1207025c9632168a84e261288038190c054241107838160a4421106825896321509c4c1c0c8601e0e0582a0c8401a0a00892c642d1509c4c200e0643015090441e0e05829108441a0951b8c05a2a138984821100582a1208c190803414012270d4602b150a04e261207438160a83c1c884220d0498ac542713094421d0c858240f05a21088341204a1b89042200f07032180b054241143c19090340c013200b440180a848221007838160a4320d00788432160a84822100782d0c8340183d1c8a84c1c0c054220f07034160a347c3a1589c3a190b0481e0e0682cc1c0942e100682c1409209a31160a44e250f86c32170a048200f0682c12884220d04a934622c1489c4a1f0d8642e14090401e0d05825108441a0951f8b03e170a048200f0682c128641a00e1f8b03e170a048200f0682c128641a00e1e0e052250d85c28100783416093078381489436170a0401e0d05824c0702c14884220d04383c16884220d0430601c0b0521906801c320f05a1906801872260c0441a8c0582881d09c321206a301638a44c2542a1106821c52a8138984a854220) else (if j<17 then (0x803414091c78291286c2e14080381a8c05824c1eaec54a81387134190aa4c240f07035180b4072260c0441c0b050e3b140943417098401c0d0602c1260e44c250c05c221007034160a04984d220fc783a1c0d0622f160ac5227128210e8642c120702549a311489c4a1b0c85c1e0d058260c8401a0a008934622c1489c4a1f0d8642e14090401e0d05825108441a095268c45829138943e1b0c85c28120803c1a0b04a210883412a2f160a44e25118843e160a04821064200d0500449a34178ac522813894461d0d858280f06a21088341262b1489c4c251087432160903c16884220d04808c421f0f06c32170b050241043c19090340c0111f8b03e170a048200f0682c128641a00e1087c32160a04822100782d0c83401a381285c200d4602c1240e87027128642e1208039180b04983913060220e05829108441a08b1d09c32120782d108441a08a1c89830110702c148641a00a1d09c32120782d0c8340123913060220e0682c1440e84e190903c1a0b1c74391c09c4c250c8602e12088401e0e0682c14094852261285428120884110864220d04803852a8138984a160a0482088432110682401e29130941e0e06a2108834114295409c4c2507835108441a08b0f86c28110803c1c0d4320d00587c3614498482210078350c8340183b1c8a04c1a0c04c220e06830160a3476280d04c1c0d060e1808838160a0421d0c858240e0460c85a2a13898401c0c8602a120883c1c0b050210e8642c1207025c72260c0441c0b0522108834116390c038160a83210068280143913060220e05829108441a08b200802a120883c1c0b05419080341400e1e8a8381507838160a4421106823074270c8481e0e05829108441a08c1c89830110702c1487832120681801a40168802a120883c1c0b0521e0c8481a060080e44c1808838160a4320d0050e84e190c0481e0e058290c8340183913060220e0682c1440e84e260c8602411078381a0b0518381285c200d058281240e04a170803414091c70250b8401a0b04a2108834116381285c200d05825108441a08b1c0942e100682c128641a00a1c0942e100682c128641a00a1c0942e100682c1238e04a170803416091c52261283c1c0b0522108834116295409c4c250782d108441a08b0f86028110803c1c0b052190680303e190a24c24110803c168641a00c1e0e452260d860281107035180b051a3c1d0a44e1b0c850240f07035180b3470250b8401a0b04c2209038116381285c200d058260d038014381285c200d0582471c0942e100602c1238a44c254421508834110295409c4c2544215088341141f0a24c221043211068240141f0a24c241108219088341200b1e0a436140703518884220d0458f0521b0a03c1c0d46221088341181f0a24c22104320d0280243e144984822104320d028028782) else (0x1b8d85c2d1648a411f8f2200c850200d050180224c180bc5c2d160a852288ac5226880321508034140131b8c05a2a1389a2b1288a200c854200d0500405e2c1489c4b1489441100642a100682801e4b158a85227130961f0b442150883411c37110803e87032140903812060060c05e2e94054281343216080381200d1b8c05b260a848228642c100702401a2f164942812082190b0401c090060e9722b13c941e0b0421609038118331208c44200f870361a8ac5227064200d04818024231087c36190bc52251083210068240c00f168842c150a048221087c2d0c8441a0900789d4c210b04a200f05c19080341400d174a04823112782a1409a180803812050078bc5925118843e9e0a04820860200e0481402027928842c124883c16868200e0480347638140943417098401c0d0602c1268ec501a098381a0c1c7238130943017088401c0d058281268e44c1808838160a1c2e100682c120843a190b0481c08c188b052271287c36190b85024100783416090421d0c858240e04b8e02e0d058260c8401a0a0050e04a170803416094421106822c70250b8401a0b04a21088341163f0f8502410078341609832100682801c3c1486c280f0682c12884220d0460e84e190903c1a0b04a2108834118381285c200d058250f064240d0300347e2c0f850241007834160943c19090340c0101c0942e100682c128641a00a1d09c32170903c1a0b04a1906803072260c0441c0d0582881c0942e100602c1238e04a17))))))
def genIndex9 (j : Nat) : Nat := if 7 ≤ j then 0 else (if j<3 then (if j<1 then (0x2cd5156f8003c001622d81ec78003c7eaecd7f0003487fc001c39dd0cb18ce1a6ade000d6254043e01a22224413278000c4730d56624368a9389208050f000780022830017790a8ec233c001c3d0513a909652a9144bbf163607c9c7c96312f00078003c000e3eca4e9e8f37c000f3ba5a6a8f5cbc000a4cda843d019893b16d1ff000381c15ac14353e1591c1e89615e000f000633c7c001e000512a5b4bfc001e000213cc8db7c0010cf3f000780028a7f83e7c0d9f800345280391f00078003c001e000166f78002043022acf0005110e443633daf00078003c001227024ee2895b984ca08950a6f8001c9c5e000c05f8b01c99c76370b24a3050e695de000f0001952843c1c1ebc0ee233dbc001a212f00078003c00020e8f911400cbc0008122f288d8ea14790e3b0b10e395cfc001e00080d620e5685f86340020c24b29c5c7e000f00078003c001e000f00078003804200567173f80029acf4043f00070de2596de000f0003a0dbc001e000e0de780000429a39636b9ac86fc001e000a0b878000c8f3e0004a55f8000c12fe000a9848082008ad0237824cb03edaa84d523124c7800145408c8ff13e792be5ab162985a342336486f8355df00050a6a413041e8b42178003005fe000f0004b2ffc0004330f00078001243be000f000100af0334ecfff00078003c001e000264ed07d55aae9003008b70d67c0000331da6df80038ac412c6f00008ee099efc01e7839f800256afa835a8817800256476cc2f16ec135449f6c139f00078001c23ac134e40178000e599404bd086c880a8017e0001204002000c80910984020a04c03002c2840a2400c100c687102ca801830386080418c10185843e282840000e0b420404b00187111c40200041cd062600080240c18004805830040104101400000082873c0430932044080800301002830402003820430416022c1a51a040000600005000408a020c5890204107285808302080913e00b832500c820608ac20010981121840c062c00108100000420002003c1800cb818e0c007830420012140110606246040008b8008044000c001840608009180c181282000014202970228080003c004020c0000c002a0260070304045800404d022408118200481b300830c0410086001c0110200704020438000003050a1052d3e0c080000c8000068500143c000581c1880c2c1833c0c2851a1418a083410c0630582027440520000050c0408606241030c6010606041120c242812e0c00e0200181260c00006041820a0000c1c2030200206860c007823e080870a0020a0e00084120408308242000208183100400000140040200287020c2850400380021008a3228287001458400004810010283001438000047020404781003400020644000204002021000000107800018011021080000140030800080) else (if j<2 then (0x35703f342dc8419f800383c5c124f00008ca9c1f801d6d0befc873c001418a5024f1016868e638f727b7859943e8d5683247d0426105e8d046a9878001c9e7e56c7008f800141536016f0004d2a66aa0000cf00078003c0009ce3c666e909b88abc519c5922345bc00165170ab2411ff030be000613f780010423a0d4f00030e820a40c11cf00009427c0010b74da5d093abc000e30bc18f7800359f9e000d1eb52113c001e000d41778003c00043b6f0007800185c3c37af62378003c001e000f000001ffc001e000f0007800106ad8336ea7f2114b06a4c3d9f00078001d8d3624cf00078003c001e000f00078003c001e48db0d18816ea8f3e0a2304678000c5bd43d52014c025bc001e000008d786dcc95c8374f00078003c0010297f00043523c000a52df670f8003c001e000f0004cc8fc000ecb930b3d54a7c000c030325d70d9bc001e000f00078003c001e000716b7800108132565f00078003c001e000f0004f3f7c001e000f000021031a31084db66ff8003c001e000f00040dd9c9b5eb19f00058a07c001e000f00078003c001e000f0006d4b3c000a26ef0001213fc001e0eaf00078001c9b1e000f42611340423de000f00078003c001e000f00078f5089d1e000415b3950140b5e000821758a781a4be0007144d0e73c00162a7c0f71c1f6006b755470124146208e3e000017bc9317c00013639186b81e5c4c7e000c22e58f3c082de0007021780038adc4451503de072de6b1e0cfa65d78000c3fd441f421878003c000422af000691ca6a0fe000822078003c001e000f000781a1e9ba647a1095512dbc001633a114208331464b61f62167f8002442c5076f00078000853fe0004211411d3a785c54ce66378003c00163c750fc7800044c1e000f000780034769c35af00058a6c6aa6cd0ff00048f8319580137f00078001c5e5e000f00078000c5c98323d68338c729949e000725478003c001e000700ce13c88005e000b20cf8000a84be2fdf00078003c00120e1f1a278003c001e000413ff82ccc0f1e000baae780025653417b9660c05b3c001e000117524242405c930bf00078184c4d2e510f00054ef08a1f638da8627800107c7e000f0005a0e7c000a80901c3701f7c000c131f00042c37c001bce4b62778003c00141d5e0577800088b4052c0917cc85f0372638b512e80ecf817023fd316d789c846bde088f000241cbc00081a9f00028cadc66734cd292b78003c000e4f5f00078003c001e0004e5af800309f9e000f0005a78bc001e00052aeb89dfc000906d892e08fd847b660a0d25e780000ab22c80f00040a0883182b2ef0006136e0971b20651e8f80004a11f1fe142958cbbc00113a8d1aa50b60485f033ee1184c23bc001c0a3197fd001fc000e41260b21b5738a18a11121c81b3b7097c41c8a05428cdd1998c) else (0x871963e354f09d2e55cf0007800088c5e000f0004855cc85a51066255209e10297e000107bf8003a96fb089f0005558c86c02b28da9440e9f4ab1e40d2174095c74191022270a959417c001e000a20b89075434383e116a6f8000498fe000c1e9f8000c87fe000d114f800329fa61a6418b78000e5cbe000f000780010753e000f00078002c5fd8ad19e4e78003c00064084681f80001997e000f00008ad7c000ac7cc196f8002245de000f000653c7c001326eb23f780020aade000f000780032183e000f0001ac964988232f34f0d947cc7370253814eb869105dde000ee8c7800100e5cad05031f8002c1e1e000e846e8747c000ad0cf9e7ed56d0246755292256d365c19aa0df46590d247c001e000198ef800207be0ccaf000780008a89e000c2b21001ac31d607af0f24120bc4ae41c5800bf0e8ec9f06288b58fc05d4dab3602c7080f8003c83703dee13430b57475de000d29af80004642e3eb1a5b38e93c0014438368ef8003c001e000b013391d5d8d4a543c226780038a82c3e2b0a3d109041d9028cd88a68603092c9216f0007800284e3db51e16cd0a708351e000f0006958fc00043f8365380483c000052826a7f8003c000ccf9ea49f8003446721c441fd20c0fc0000009f00068769a122833cf0002aecbe8c3034a3595a100aa6a300ca30a250c3c805b81e64916f8003c001e0006e6ec342b9a9ca0658047f8003c00060db1915c06fbc001e00001cc3cdff08292d4b89f1f800145af2ab3b09778003c001e4f1f000103d3c000acd4f0007800044cfe000e1a1f8003c001e000295aa95a3c001a29252abf8003c00124ff915878003c001e000f00078003c001e000f00078003877e4b224027f44070447e000f000300f7c001e000968708201828de0008a3ef80000393e000f0007042bc001e000026c915afc001d32a424f7800319bb6c9b925ff800180a7a9d7c2458035c4891834591fcf839243f520bdd12c41540002be0005298794c953a4a50e90e0253cc830450a9f0000a83b411bc421a686a8afbc0018115f00078000e42be000821caca7f42f9e0004a56f800348e640b2f00078003c32ab47f7074a05e603e320b520a078989043582ab82ad1829753b6b5203184a5305c04ea1d310d8cc217c001e0002230f2737c000826f8058b876fc001e000a91091107c0016403d1883039607e12512109678002c03fe00071b3c8bb4e7b3a2a5c194f80014a686199f00031436c99321eaf000180e182000404217178003c001e000f000352bdea97e000f0007930569258539d0c7f8001611f4132f00078003c00033cdc60cf8001051e609901530486bc000c4582a537800141bde000f0007800348b3e000f00078003da2fe000f0002b1ee0a8a4c55e1a0f8003c001e000f000509ee9ad3e000f9a6f8002c8fbc1c2050490))) else (if j<5 then (if j<4 then (0x32ac283fc758ef8003c001e0005188f85cbc001e000e22ff924a191de000d096f8003c001e00080ecf8003c00044a7e073a0627c0012040413a780000637e000f000402abc001e0002011a14bb290522f690db186f49a39a2bbd4efda769028b413ad224e099bc00160590a34834aa8732549a4e5b7800206c4006cba8eaac63c00001b2f00078000139682a392210052bc000c05fba4e82b950677c1fcb142d913bc001034bd213f90eaa7c5e000f00020ca3c0004cf03018973370765c045f00078003c001e000b16390fc6ea43e178f00078003c6ebe000f000280e7c001e000f000003380293e00042822800fc00104ecf90382d478a38c005e148e344bc001e000323078e97088f03ced64d70696c72454ce40dfe0043a9e9a16f70a0b076281074c2cf0000151bc001e000f00074853c001e000f00030aaac331e000f00019225899670c8f0004f42fc87860f201210074a801de000f0006953983c3e000f0000c2214340a2dbf00078001aa01e9caf00078003c00083c3666b31153c000ad2d94e630ba5468c83b19273634c7c000707ce26350e6905d86b26914af8003c0018062f0003d0ea85e9e308f6903d55d2a06a8373418a0171e8b6307b5ea16107bc001e2a2f000780024972646926035937d6a17fcd7e641f8000012800719964f8002462fe000f0005b41ec58292cbf000695a7c001e0003a9cf80001093e000168cad4bb5a56c171265e9d32f0137e00099598d1eae104034ff26e081afc001a0c9a901d211750a30501f000152ed09dc7077f00078001c26bc521f00078000d9ca0551211648707c000a35d704ec8994017de000f0006896fc00160baa41a2866fc077e000bab5e88030041e000f0002af23c000e35fe189d89282652d31fa208f80002a1024f4526720c3284ab62b4f082e0133c001e000207cf8000559e0041b1487800088529224406c14dcbc001207ef000089f5e3ffe000a842408144574a25ef0007c20fc000626b44e7f8ace4649e000f00022fa2988b306c59d389201a450a48e51913844d9074d48d71d61b45089bbe13ed59078002056f0335e0487079fc00022e0a90278003c001e0004218c8df7c000c24bf0006893a4034735fb4ef78003c000f364a207283b589cf6b3d16adf8001c705e00074e478003d09c63cbf0003c8abc0004174d28378003895a14041eb4d035a42f46183f000203dbc000131bf00078003c001e000f00078001644c4446718d7800189f5e000e0499340bc001e0002a2a78003c0dbe15915504015fc001e000f0003129309ee14a2f000273f3c001419ef00078003c00021cdc193981dfea45e000f00078000047de000f000686ed02c5e000f00078003c001e00070c5f800082c024f0f000021049a64e128f000686bfc001e000905db4e03c0011429f0001d2f3c000a3) else (0xdf000211b3c001237142af31199c7e94245925a894cd8602a4e0c9e72104344ede00001931108fc0006087a6b0a856b00a4d4b2f0007a75539e1438cf0002856fc00072d4426a780008727e000f00060d87c001e000f00078003c001e00062b0f800042db4830e2604096bc000e435c1c44032c4793531ea18e913f885a19219c24d38689562de000c1fd9a12982bb9d2d10aaad4e3c001e00010bb741fc08dba296f0005069fc0010516712328fa7c00101edf0006b2c6987d80852a6ff8003c000603a302f78003c001e000b685f80018492a2139085ca10fc001e000265e6b4cfe446609fda794a0ffc000437e828de421b19b7b22c9251188c9d0780156bea1dc200810dc248f00020c03c00080a47232206b7d39d406f4165ca0b56ac1e000f000709a8644e813cf0000873ce1038d50a242f80009a85e000a0a9ed4db051b44326083a91ee4adfe000f000781f2816ee350621f3934a42bd2491015f9422fc001e16e92ba3040ec8f1c3af8126e14ec1096c42b80a72159ac86de0007123f80005727c2502ab6948a7c001d5180269f8de7c00114f5a6a678defc001e000f00078003488be000f0007d43ac417e0007034b2777c001e000f00078002c079e0006002082b3c799e000510878389567fe000f000454dec48821c771e318b32830d00ef507ef80013abfe000f00019228244a5513c0e6100fbc001e000f00078002c47b4168f00078003c001e0005136d2c9fc001e000f00078003c001e000186bf84fc166ea377f0000839a00abe0001117f8003c001e000f0005889bc001e000f0001901fc000e04dd1ebf800240ce246781b4f8003c001e51df000006abc001e000f0004f2f99a3de0d9ca92993bd884bcba4f24ef8003c001e000c0af991ab0838a4c36058794a7c00121de708720ef7c6af0560167268605c479c495d0d58b2bf8a5ed4b83110906ba0157050aa1f7791da9a26844b3182f80029a6bb39e7a7e14c6b430f0cd5f00078003c00020b4f000775004755e000f00068901a0fcc570a29c78003c001e000f000382d909bd214c128135189697ce209f0003834e19522207669a7954d663964cc12329147902b101d0a693d55d2965a2d514272b05a8c33f2832865a80a87c00169d1d00a72d5bc000a56df00078647e9f5e00091d12b3bbc001e000018aaab23c001e000266e78003c000a54fc0c240193c0008d408837c8e2726b33231d14708dba4aab6cd1b69300c80c5a3646ba077072cb47fec204d2b3ca11f057be000c9d2f8003c001ad22f0000b5b9c581e000f0000120feab0e4d7ca4e18a2e4450406af0003003cc9c2e3bb92b9420e00a9a14ec521bf8003c00102c2fa3f0827326938133e19ee350c0010148920862ccbecad40036f292f05ffc001c46f31062070d4699e0004a509940e61bf857500aa780)) else (if j<6 then (0x402404fdf0006d50fc00100466293e152369a9e3fe6121f8001401443baf000780025ae4c252d29178000c91063e66057f0b23a58ac4ebf0004072941802108f00016d5947e5e1424118f8003c000d4f8409b7800387efe000da58802b7c0016413013638f12485544ab729350207c001e000800c12e045a95635bf0005a140a75ba2c33243f138d844b22aee06ed0a1bc001e000a18a7800000dd8307f00008ac4241a5205f00078000e6b5e0009039f80006737e000a09df8003c001e000f000013082947ad49f000388e803e7e000b18378002020560bc40ee9cf328588556ff000780031668e0a6f000780008477e000c00de8648aa75e00081bff1456418b23979aa61b4b3c000f48a022db8fce81168463f26b6807345a8c27a5838ab3d25659023ff000006d3c001e0000254c0b4d88e18219f0b1f92cc082bc444319650ed64783852a6e5fb0d0bc001e0001901654c7c0896000f00078001c926046eb106e00ff0709609ac4ea5b4bbc0018542325888da34571e00051a75b2fa9601e000f00078003c001a0a7f0000020bc001e000d602b2743c6ca22f5924bf8003c001e2037a3538097c43be000f25948edc06a3e000f0ae70e87e43d41fbf00078c7fc0014cc5f00078003c1d75524b0ff952fc071ca2e5ca654535d475a8332006d2085780666165229ba089fe757e00081e978003c000c49ff00078003c0006c08c11c0b237c0001070f00070b4948f9e000a268f14f4c108c1c6a67d40a1c4969e000c59578003c000236a0205d41d2829f84c83251953ac806fe000f00047547c001e000f00078000833bc10401e55d3958069033fd0bf78003c001cd5ff00078003c001949bf00078003c001e000f00060463c001e273f00078003c001e000f0002038ea9c281b58eb75941fc5958013305cfaf9d93b3c481f00040af14a740ce9f00019297c00163c0662b9af5dd63de000a08bf800246c60047f1c2a0448d3c1e000f00078003c001e000f00078003c001e000a060f8001d66d9d73e11a78003c001c106f0007800085e7e000841df8003c0002d41218c78003c001e000f000780024a578ace004a891a3c00060549aa69049fc3fa4299f15cc92b3c000939dda33f8000c7db654b308cd549e43bfa0a1a6a913443c001e000207d783fe443f028380b9a0d248756d56752adf8003c99421d7009878003c0003078f00062e2bc001a14871aaa33bfc001e0001154c0bc3c001e000b120c0c2b9a226547f0007849bc000a12fd292510efc001e000328a78000c943e000f83cc00744773e000f00028f76c32fa848f02eb4842e8b3653ef000614d8c43de000f00078001ea13e0002a5a3831dc7de44e401f4286509981e000c06e585afc0012188a802951ed9855b4d3111b780008819c55f22467800341f1e0008229c117a089e818) else (0x99d1e000f00078003c00044bda28060b39412463da167ec0d23c001011481c0f800268f822eb84e3a07c2674df075ba26ad4abc0019cc5741f387514593e450f0007800281c123eaf00034a22a94be00071b588973c001439f50f2c4e6bc669e000f9b8f0986069b7551c182404a4d63962ff008dc915d024b650bee72e8bbfc001e000f0003897fc00061b8716fe064fc00062c5f00078000d667e000611078003c001e000f00018dc9c045e0004078f800024af0ce01276f8003c001e000c063780038859e000906800c67c0018be98291f8003c001e000127cf8002ba0de000f00070e0fc000f53df00078003c001e000f00078003c001e000f000004afc001e000f00010bea3a82a4a0a2a4f8000a99fe000f000780024784230ef00030e7bc715e000917d954cfc000883d90144555602d2c0fe9a8278003c0000433907af84848003c41af000235c7c001e000f00078aa3c001628a70617903fc001a04ef00001003c001e000b19cf8003c001a552f00020671478be000f00001175aa0d2358f00078003c001e000f0007800003df6b52f00060e9bc000ecd319477800155abe000d128bc86001e7ccbbb2057882a4090a3be221a08a4fc001c420624d807a4085194e772aa08147c000a3bc410778003442f34e4f00078001c701a1389869f80004321c22bfa7b62cbd401be1f78845308d4c3d9c401561ed0804d9ebe000f0007144c67289526f0001c1b9c7cbe000518178003c001620fe0252331329c1e000f000052d681a5e000f00078003c001e00022031030d83c702f974237800189394cdaf00078000ca346075f00078003012322f1a0154f4a7c001e000814019299c5f11ca2f00078003c001e000f00078003c0016150f0000047e813ca4cf7a78306c246c8243d911778003c001e00051033aadbc6d85104f00041135855fe000f0006073b46e76531503b78003c001036f623bf8003c001e0001661f8003472801ba61ae7b28b05cd224ff0006d407427be000d2581ce1edacde0002045501604221e000c030780039661e000225be8239a7838484403a08f717ae22161929e4031))))
def genData10 (j : Nat) : Nat := if 1 ≤ j then 0 else (0xa8a4a09c98942018100c0800c2a29282726250804030228a8a4a09c989420100c08a2a2928272625080403022888807c7854504c484440180c00d22201f1e1514131211100603003488807c7854504c484440180c00d4c46413d3c3b332e2a2928221c1b1a1514130f0e0d0c59311904f4f0ecccb8a8a4a088706c6854504c3c38343164b45403d3a39322d2a2726201c19181512110f0e0b0a58a8a4a09c98942014100c08b22201f1514131211100604030200391904f4f0eca8a4a088706c6854504c3c38343020100c09745403d3a392a2726201c19181512110f0e0b0a080403025d10fcf0e8e0a49c947c6c645c5048403c342c2420100c09722201f15141312111006030100353118f4f0eccca8a4a088706c6854504c3c383430180c0174b453d3a39322a2726201c19181512110f0e0b0a0603005d3510f0e8e0c4a49c947c6c645c5048403c342c24180c0174b45403d3a39322d2a2726201c19181512110f0e0b0a593510fcf0e8e0c4b0a49c947c6c645c5048403c342c2564d443f3c3a38312c2927251f1b19171412100f0d0b09593935312c201c1814100c08b37302f2e2d2c06040302002d393530d4d0ccc0bcb8aca8a4a020100c0914e4b373532302d2b2a2726080403023d34d0c4bcb0aca49c9420100c08d4a49373624232221201f1e070604030100450d0904c0bcb8908c885854504c180c0104a434037302d242120161512110603004108fcbcb08c847c58504840180c00e4e48433e3d35302b2a241d1c16150f0e41351d08f8f0d0bcaca48c746c58503c3503e3a2b27211d1916120f0b2ca8a4a09c989414100c08a15141312111006040200283c38343020100c0880f0e0b0a08040302203c342c2420100c0881514131211100603010028706c683c383430180c00a1c19180f0e0b0a060300286c645c3c342c24180c00a4b45403b3a39322d282726201a19181312110e0d0c0b0a5d3110fcece8e0c4b0a09c947c68645c4c48403834302c2574b443f3c3938312c2926251f1b18171411100e0d0b0a095c000180c0030603000ee9d6f8b515932bbd570a81513272d2e0941483229d0907e93d91d4cde869531d177cb08555293137c9404692110f7c73836118f0b6c55828112b08cc4201ed0e1065c2d8141071020c04802100f003c000ffd4fff52ffd47ff50ffccbff31ffcc3ff21ffc83ff10ff997fe53ff94bfe51ff943fe43ff8cbfe31ff8c3fe21ff883fe10ff597fd53ff54bfd51ff543fd43ff4cbfd31ff4c3fd21ff483fd10ff197fc53ff14bfc51ff143fc43ff0cbfc31ff0c3fc21ff083fc10fdc43f510fb8cbed32)
def genIndex10 (j : Nat) : Nat := if 5 ≤ j then 0 else (if j<2 then (if j<1 then (0x926ee137687392b8f000134476480185122a924f2250f000b4aef000f000f0000670f000f000a33df000652952b9f0008350c993c00db2fc60e7f000f000f09591d9209eb120f09cf000e202063d066612602224c02f2275924da66f1647f000617dd717f000b1271050f000d6acf000f000eadda057f000c3132754b133f000f000f000f0000a7bdaeee04a235cf0009363f000f0007a5390fef000b35df000f000f000f000f0dfe30560a17b42f000f00050b4f000f000cab90056311bf000b302640a223e2a7a5b55b031d2a09a5280c8f40bf000f000e2be202cb23ff000f000b21635eaa817c51b42b47304f000411742e5c28e7751f2a1f000f000325850fdf000f000f000f00012c9716cf00061aed04412a2031df000f000f000c2817182e1e05282f000f000e159f000b1e306e2f000f000b1444160620121346052540c632c022df00056b2916e412b90f5664051c8b1abc102310d8641f000f000f000f000e19fc760f000a331a01ef000f0005762c4b31025213ff000f000d0cfa1e5719df00029f766c7181ff214f8a809e7972df000f0e5f0000152f130f000d210f0005055f00040d1b2e3d0fcb02302d27195f0004330021dfa43f9c376d5f251f0004268300595e8f00000a34b65f000b520789bf000c2a4f0001192f0008a47f000f29970adbb4df5e025ab6a4c92df25aab342d1a220777010f0007b16f000e0caf000f000935504b02818587eb730f021e0465218f00097618186729e09caf000f0004125e167e08616cd35de606e93212a17151f4233d292029f6a95f1dd4228a6158187f0d9912474adc2aa70bf674191883617f0008a82218f098e20bef00039e6f000a1a5f0009ab5a5fc521f926215dff0007acb1208f000f00062a3f000d197a27e0320e908e2d160e1d04b81b2a0f2c290f000a1e91706963f451e063e52bb2045326cea5c81a851325108ba938138898aa2443149f00094abf00022e1803ab73ef000431cd091b1f3f000f1dce100f00084aaf1b3e81cf00000a81030600081641018d0e000041c05a9170100042a0911538081010010100089c90122004080004f10080c38128208260011004000400003601820000081ac0c09300040842808099240028922503831a000003e186000a301850c107020224a1e04502000800083402908004841003a300080c1c189023c00000440070200002061c708000441304842871204280086c3b3020c10600040120204400180038220140910020284000018600041051818083000400c0010c01060028202184230404006161470508042020a040031008d9d0400a01004c90004080024c143801208b8d04080011c0490d04000070a002830038208060030202680010200d070400000040810108142a2041c004080000b08001000c1400018303820824b80) else (0x72cdf000b68260090156f000f000f000f000f0005317b721c34180987006f000620fa354e28736f6b0bc9b66f000908ef000f00030b1f000f000f000711080ee30c9f000a179ea3510f795dbf000c36bf000f000c231014ef000f000f000f0007aff4191f000a1adf000f000f000f00015d9f00015a3c1a9713bf000f0005068f98cf000f000f0004a37f0005a58f00026fdf000f000133eea80f000f000311a1ebff000f000c131f000f000f351f000e13af000000cf000f000f000f000f000f000d223f0eff00010d50170b0ebc280f00062f32171f0e379c9f000f000f00010abc037f000f000b2fdb0f6b255f000f0006206703df000f00052ba0369f0004242f000f000f000d3118093b47f0b6af000f000f000014b989aaae3f000c067f000f000a01bb16be1fdd718f000f7220a194a3876bf1753b2f7228cf000fb01e89d76ef2169415aeade0528f00041aaf0006a394ad741459101c314f000c0ccf000f000428ff000f000f0005724f000f000e30636f0f000a40f82f0f000f00038a2cabaf000433af000f000f00030ff9114f000a0288a6bf00025fb0252f000f00061c08279f000f0004172f000f000f000912f42e6f04d52c61a6f1343f000b05361ecf000fa74f00041c5f0008a32f000f0009015f756f00012ca7b3f031ea2292f058763f00052b1d0c5f000f000f000f000f000f000f000f0007107f000f0001f60f000f000d994b1eff000f000f0005b5290c0f000134ee085a106375ff81deb5f40a53174f000714c51ee61c6f000f000f000f00081998081f000f000951cf000e359f000f00011b1f000f000f000e03c912c49cff000f000d196e1e4b22ef20391d6f000e2ac972eb148f000f0006674f000ea06f00060ced6d95afaf000d64ce23b223deac6f000c236520d00b78264f000890b7a9a362592e0a266f000c627529502d3b2e496a2f3258263f000e9905a99f000f00076daf0e0f000f000f00049cef000e104e0a411d3e06b32049a11027fca3ae122f000f000130df00055e1f000d98dda48a1fce2bf90e80b341013a0b357402035902b052616ce93265a71d25c30e695dcf000f000f875425b811cb181f000f47c20bbf000c1cd01acf0003f2ffdfcf000a2931234f000024b9273f000f000f337f000a19ea98f7acc218ce310a30ef0002253587bf000d6d7804ebb3b0523f00021a448a736f5327670e4703e104f42c5069cf000f000672782406088c1c29ab67020a241f000f323620920494366a24ef00022e2f000f000f000310af000f000201ce226f000c9cbf000302af000f000f004d2a6f000f0001194f000f000f00062bc11fbf000f000f000c1d1a2c326fcf000f000d0b0009df000e89e20f17265e327cb06f000220c8060b1504230f000f00082e8729df000f000f000709625a55a120246f0)) else (if j<3 then (0x16535ef000d35ac34af000f000f000f000f000f0003665a05bf000c1dff0007a94f000f000f111f011f000f00071e6f000846ee527352ae07676b8f0003a27507340d63b5c6184515c0136515fda96ea1001f23261025482a725fdf000609f314df000120e818e05e7ba59901d59e52155b1e89a4ff32af000a193f000932913457991e17762ffa816f00023621725b9c701b5f000c9018008e3127b2b474258a6234941b7e2b0da57e319b0ddc05c31ed0069e81ab5e3f05fd2ddc2ecb9d19a4d7616b0c6b1199364e12d427d72ceb3409334f0005318581eb7268368f000507c11d5d2f5307f6a7fa146c92395dd9353c16d9059ab4ec703a10cf00061f900f8f000f000f000f000c2d5c898f000f00010d2f00030a8fa98f000302ef12979c4a34b7b00d8fbf000a162da97f000f00091c9636152e9f0003a1d711857122707f5a2f0002a3ef000f000c02df000f00af00017237752a0ac82c112cbd1268153508cf000927a0b0fc0b6f00028fee9990225f0001ec0f0001a91dabf518a510ff0009227f000f000f000218bf000a328e5a9c73795a6f000f000f000f0001ad2f000f000f000f000f000523cf00021e1f151d922f000f000f000f3605766d1f6114f81b02141375e990af000b614c5acf000f00049d07525221b12ab31c1b20a9b4c62f4628801bff000aae4f00088fd76c0f000f05120d481dbb207a5da85e2726be24349955087fb02e27476e371bc8041c1be7247a9cd417f99fcb64d026fb31a2409f000467501610084317802d60079524cf1d73168f000f000f000f000f000f000b11e30aa9121f000f000f000a06561d2f000ba77f000d1bbf000051df000f000f0007166f000f04362d8321ea219e06ff00052b2f000029b729ad903f000cad9f000115790faf000f000f0002335e524f00085e960d357117a9e4a33f000f000d215f000f0006217f000f00055e6f0002f06f000f000000b91a6f000b2116a70f000f00041f4daf3f000f000f000f000f00026abf000f000d1a1f000f000f000f000f000c003f000f0008128f000d13d01f820f3f000f000325a6a6930ea325ea29cb73ff000f000aa4480d7c13ce307c2edf000f000f0004074514ab27b95fa906a22fa46c8e039b0625afbf0b58163c52f0070d34ca0a9a259f00035f920a2f000f000f277f00020e2f000f000f000f000133c23678278f000f000f000f00076b7f0006034f000b249e075f000f0004271f0005072990738ff3a07f000f000411f7078f000f0006347f000808b05e4a34f220b363cf000f000f0003012f000f00011cee2c0f00060dcf000f000f000f000f00061d4f8762681a0edf000e2aff2c8f46ce13ef000d4a9918d604811423082f0009094910b225f21b9f000f000f000e2cfd356f000f0003f30a338f289104291d000584e17b357f0) else (if j<4 then (0x1fd213f000f0005aedd909f1a3f00050f0f000f000e0c4428506d8f000f1c3f00095ad71fef000e22186bef00032f2032e81afd09b11cc316f107da05d04b2927cd00f206c6176e2222324a5d8734830012a5001b4ca138b25998bf000f000f000d17ef000f000f000f000319c50aef000e038f00092a9f000a0f4f00010b91147f0aff000f000d2356294f2b6f000f000b3362a75f0002a51f000f00051833175a301f000f000f0000029f00052a530fb416ad2bdf000d28b3237c2e7cb6b72ae32b3c296c69df28d6303b339eb6092209a56507af000c9c6d17b2a7e1007e2efc659565af00071ebf000133fd81b602201baf000f000f0000332f000f000ba79f0008019f352f000f000f000f000f000f000835ff000f063b0b2f000f000ba3ff000c9f6532bf9c8f000f750f6e192eaa24a3272f000f000f000f000f000f000f000f000f000f000f000f000a19af000f000f00060b8f000f000f000c047b00095a8f000009ad099f000eb64f000f0007b2cf00048970626323822d9f000d2de20cdf000f000e30bf000c297d2f66300e298332ff0005239f000f03bf0003309315bf000f000f0008103f0003b62f000f00046b170c7f16572dcc7047b3546a115e562eb26a0d1c4f000f000f522e365f000817cc2da6b158061f0003900601fa72f4064d2fe608f4016029131a0f00040db390c121271f14a78c4b4a40df000f0004624b1fa7b1f7232f04cf0007090a0c364b1d1a72708703ff000f000f000e36a82c2533bf000f000c35812cc84af736cf000f000f00011e7411df000093422d7f000dac0f07ba054625db115f00092dbd12a45a41ad38139f000f000f000d2d0c30fda92f000f000ca36f00081e23026f00007059030301a0a9f61cba60170a7003600f9022bf000f000f000f52e4112005ea1daf0006190331bf000f000f000f000c135889f523a5b69f000f0009b1df00068a1722cc899f0006819e21a026a7269cee321f771899080f000c736d027f109e30c72d4f000606d62a8fa6ac1d82aaff0008164f33376e4f0c1412ef00007557284889c10a0ea81373d3a6cf09710bd62eee033bb2ff99b30c2a315569f1346d0ecc69ef000d1dec248c158f000a002f0005270f000c7650b23a992d92101ff1040c15df000f000f000a066f0009b3ac0a6f000f000f000f000f0001071f000f00086bdf000f000032da2c4515ec140676432f1f000b75cb0324a5bf0006154b0cb52f8475df000a1f5f000f000835bf521d1bda26d12451a34b10edaf424acf00091b602562205f2671083fb10f000f2b529cccb6130def000f000f000f000cac51a5441c7aa7cf000312381b8f000a8a0621c930aa1ea31f0e308f000f0004089f283f000f000d180f000f000200e540e72adaa4ec10565a7628a22fbe0daf000f000d08ac11368fc51) else (0x508da0d89b1ee34df000f000cee4f00090172ab06257d02432004a5a11cab0ba9143899ac322a6d6722fc408d9c5c1981173bb05b0e9a316f000ba493a760014f0009e27817a3902e1cfbb30f00050d052f98530f000b19b82b75872f05af000f0004286f0006a556092fa7df000f000807ef000d2c7f0001018f3))))
def genData11 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def genIndex11 (j : Nat) : Nat := if 1 ≤ j then 0 else (0x78060f780213f8000ce532a63827803f8f807806326d67b812d608580018217d8632be144407801a5f8008df807801b1dd1780226f80780180bb378078040af80780780780791947108e152097802377804967cd7107499d6a81010f1121680d287587f80281acaf0fd8c785d98d03f58b4a343f80684e7378064470e78002732cdd5dd038438ed37f80095f8068b038f805ed213140cb3f8078078078078004ff807807801c4c2c267780780592582f80594c9778000bf800057807807d0f80409992f32c83206d0a7800462019690002600424480a8093a2)
def generatedLevels : Nat → Packing
  | 4 => (9,7,7,0,0,7,0,genData4)
  | 5 => (110,6,7,0,0,10,0,genData5)
  | 6 => (442,5,7,0,0,13,0,genData6)
  | 7 => (681,4,7,0,0,16,0,genData7)
  | 8 => (1398,3,7,0,0,18,0,genData8)
  | 9 => (877,2,7,0,0,17,0,genData9)
  | 10 => (50,1,7,0,0,13,0,genData10)
  | 11 => (1,0,7,0,0,0,0,genData11)
  | _ => emptyPacking
def generatedIndex : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 7 40 3 10 4 2 genIndex5
  | 6 => lookupWord 72 433 6 13 7 2 genIndex6
  | 7 => lookupWord 250 1501 6 15 9 2 genIndex7
  | 8 => lookupWord 336 2012 6 16 10 2 genIndex8
  | 9 => lookupWord 508 3046 7 17 11 2 genIndex9
  | 10 => lookupWord 328 1966 7 16 10 2 genIndex10
  | 11 => lookupWord 23 135 5 12 6 2 genIndex11
  | _ => fun _ => none
def qF_ : Forest := ⟨509,11,fun i => generatedSamples[i]?.getD (0,0),generatedColumns,[[], [118], [84], [84,118]],generatedLevels,generatedIndex⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP4_0 : block qF_ 4 0 9 = true := by
  apply cellsBlock (ar := 5) (rows := 0) (d := 1)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB4 : block qF_ 4 0 9 = true := genP4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP5_0 : block qF_ 5 0 1 = true := by
  apply cellsBlock (ar := 5) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP5_1 : block qF_ 5 1 96 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP5_97 : block qF_ 5 97 13 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 1)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB5 : block qF_ 5 0 110 = true := (@block_merge qF_ 5 0 1 109 genP5_0 (@block_merge qF_ 5 1 96 13 genP5_1 genP5_97))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_0 : block qF_ 6 0 4 = true := by
  apply cellsBlock (ar := 5) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_4 : block qF_ 6 4 26 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_30 : block qF_ 6 30 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_126 : block qF_ 6 126 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_222 : block qF_ 6 222 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_318 : block qF_ 6 318 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP6_414 : block qF_ 6 414 28 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB6 : block qF_ 6 0 442 = true := (@block_merge qF_ 6 0 126 316 (@block_merge qF_ 6 0 4 122 genP6_0 (@block_merge qF_ 6 4 26 96 genP6_4 genP6_30)) (@block_merge qF_ 6 126 192 124 (@block_merge qF_ 6 126 96 96 genP6_126 genP6_222) (@block_merge qF_ 6 318 96 28 genP6_318 genP6_414)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_0 : block qF_ 7 0 96 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_96 : block qF_ 7 96 72 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_168 : block qF_ 7 168 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_264 : block qF_ 7 264 51 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_315 : block qF_ 7 315 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_411 : block qF_ 7 411 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_507 : block qF_ 7 507 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP7_603 : block qF_ 7 603 78 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB7 : block qF_ 7 0 681 = true := (@block_merge qF_ 7 0 315 366 (@block_merge qF_ 7 0 168 147 (@block_merge qF_ 7 0 96 72 genP7_0 genP7_96) (@block_merge qF_ 7 168 96 51 genP7_168 genP7_264)) (@block_merge qF_ 7 315 192 174 (@block_merge qF_ 7 315 96 96 genP7_315 genP7_411) (@block_merge qF_ 7 507 96 78 genP7_507 genP7_603)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_0 : block qF_ 8 0 13 = true := by
  apply cellsBlock (ar := 6) (rows := 0) (d := 1)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_13 : block qF_ 8 13 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_109 : block qF_ 8 109 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_205 : block qF_ 8 205 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_301 : block qF_ 8 301 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_397 : block qF_ 8 397 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_493 : block qF_ 8 493 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_589 : block qF_ 8 589 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_685 : block qF_ 8 685 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_781 : block qF_ 8 781 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_877 : block qF_ 8 877 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_973 : block qF_ 8 973 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1069 : block qF_ 8 1069 96 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1165 : block qF_ 8 1165 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1261 : block qF_ 8 1261 70 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP8_1331 : block qF_ 8 1331 67 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB8 : block qF_ 8 0 1398 = true := (@block_merge qF_ 8 0 685 713 (@block_merge qF_ 8 0 301 384 (@block_merge qF_ 8 0 109 192 (@block_merge qF_ 8 0 13 96 genP8_0 genP8_13) (@block_merge qF_ 8 109 96 96 genP8_109 genP8_205)) (@block_merge qF_ 8 301 192 192 (@block_merge qF_ 8 301 96 96 genP8_301 genP8_397) (@block_merge qF_ 8 493 96 96 genP8_493 genP8_589))) (@block_merge qF_ 8 685 384 329 (@block_merge qF_ 8 685 192 192 (@block_merge qF_ 8 685 96 96 genP8_685 genP8_781) (@block_merge qF_ 8 877 96 96 genP8_877 genP8_973)) (@block_merge qF_ 8 1069 192 137 (@block_merge qF_ 8 1069 96 96 genP8_1069 genP8_1165) (@block_merge qF_ 8 1261 70 67 genP8_1261 genP8_1331))))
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
theorem genP9_706 : block qF_ 9 706 96 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 4)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_802 : block qF_ 9 802 58 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP9_860 : block qF_ 9 860 17 = true := by
  apply cellsBlock (ar := 9) (rows := 0) (d := 2)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB9 : block qF_ 9 0 877 = true := (@block_merge qF_ 9 0 418 459 (@block_merge qF_ 9 0 130 288 (@block_merge qF_ 9 0 96 34 genP9_0 genP9_96) (@block_merge qF_ 9 130 96 192 genP9_130 (@block_merge qF_ 9 226 96 96 genP9_226 genP9_322))) (@block_merge qF_ 9 418 288 171 (@block_merge qF_ 9 418 96 192 genP9_418 (@block_merge qF_ 9 514 96 96 genP9_514 genP9_610)) (@block_merge qF_ 9 706 96 75 genP9_706 (@block_merge qF_ 9 802 58 17 genP9_802 genP9_860))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP10_0 : block qF_ 10 0 4 = true := by
  apply cellsBlock (ar := 7) (rows := 0) (d := 0)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genP10_4 : block qF_ 10 4 46 = true := by
  apply cellsBlock (ar := 8) (rows := 0) (d := 3)
  simp only [cells, boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem genB10 : block qF_ 10 0 50 = true := (@block_merge qF_ 10 0 4 46 genP10_0 genP10_4)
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
theorem lowGenerated : Lower true (varsX 509) (qG_ 509) 12 :=
  lower_forest (g := qF_) (i := 0) (hints := 1027)
    (before_sound generatedKnown generatedPrior) genGeometry genTables
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.L_meta_55663.ForestCore
namespace PEqualNP.Outside.L_meta_55663
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds ForestCore
def graph (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0,3,1,3,0,4,1,4,2,4,0,5,1,5,2,5,4,5,0,6,2,6,3,6,4,6,5,6,0,7,2,7,3,7,4,7,5,7,6,7] : List ℕ).length / 2,(List.ofFn x).getD (([0,3,1,3,0,4,1,4,2,4,0,5,1,5,2,5,4,5,0,6,2,6,3,6,4,6,5,6,0,7,2,7,3,7,4,7,5,7,6,7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0,3,1,3,0,4,1,4,2,4,0,5,1,5,2,5,4,5,0,6,2,6,3,6,4,6,5,6,0,7,2,7,3,7,4,7,5,7,6,7] : List ℕ).getD (2 * i + 1) 0) false = true)
def coding : Fin 8 → Nat := ![0,1,2,3,4,5,6,7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def roots : List Sig := List.ofFn (fun i : Fin 8 => inputs.getD (coding i) zero)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def codedGraph : Sig := 0xfffffffffffffffffffffffffffffffafffffffffffffffafffffefefefeee00fffffffffffffffffffffffffffffffafffffffffffffffafffffefefefeee00
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem wholeBound : Lower true roots codedGraph 13 := by
  have h := lift_ok (u := true) (ms := fixRows 2 0) (raw := roots) (T := codedGraph)
    (xs := [(inputs.getD 1 zero,8,10)]) (by decide +kernel) (qP_ _ (by decide +kernel))
    (qP_ _ (by decide +kernel)) lowGenerated
  have count : (([(inputs.getD 1 zero,8,10)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by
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
def upperGates : List Gate := [⟨.or, [2,0]⟩, ⟨.or, [6,4]⟩, ⟨.or, [7,5]⟩, ⟨.or, [5,4]⟩, ⟨.or, [11,3]⟩, ⟨.or, [7,6]⟩, ⟨.or, [13,1]⟩, ⟨.or, [14,0]⟩, ⟨.or, [13,11]⟩, ⟨.and, [12,15]⟩, ⟨.and, [8,16]⟩, ⟨.and, [9,10]⟩, ⟨.or, [17,18]⟩, ⟨.or, [20,19]⟩]
theorem upper_shape : ∀ g ∈ upperGates,(g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [upperGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem upper_sem : ∀ x : Fin 8 → Bool,
    Circuit.eval ⟨upperGates,21⟩ (List.ofFn x) = graph x := by
  decide +kernel
end PEqualNP.Outside.L_meta_55663
open PEqualNP.Outside.L_meta_55663 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_55663 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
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
