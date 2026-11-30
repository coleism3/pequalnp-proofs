import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114448

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def scr (_ _ _ : Nat) (_ _ : List Nat) : Bool := false
theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat} (_ : RunD dm y s zs) : scr dm y s pool zs = false := rfl

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def mixWord (w : Nat) : Nat :=
  let p := ((w ^^^ (w >>> 30)) * 13787848793156543929) &&& 18446744073709551615
  let q := ((p ^^^ (p >>> 27)) * 10723151780598845931) &&& 18446744073709551615
  q ^^^ (q >>> 31)

def hw256 (seed w : Nat) : Nat :=
  let lo := mixWord ((w &&& 18446744073709551615) ^^^ seed)
  let hi := mixWord ((w >>> 64) ^^^ lo)
  (hi ^^^ (hi >>> 32)) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat :=
  let k := seed >>> 32
  let m := if k == 0 then 4294967295 else (2 ^ k - 1)
  hz (seed &&& 4294967295) zs &&& m

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

abbrev SliceFact := Nat × List Nat × Nat × Nat

def cutAt (facts : List SliceFact) (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match facts[hint &&& 255]? with
  | none => false
  | some (d, stock, _, bound) => checkCutEntry d stock bound s ws hint

theorem cutAt_sound {d T : Nat} {facts : List SliceFact}
    (sound : ∀ e ∈ facts, e.1 &&& mask256 = e.1 ∧ e.1 &&& d = e.1 ∧
      T &&& e.1 = e.2.2.1 &&& e.1 ∧ isConstB e.1 e.2.2.1 = false ∧
      Lower e.1 e.2.1 e.2.2.1 e.2.2.2)
    {s : Nat} {ws : List Nat} {hint : Nat} (hit : cutAt facts s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  unfold cutAt at hit
  cases he : facts[hint &&& 255]? with
  | none => simp [he] at hit
  | some e =>
    obtain ⟨hd, hs, ht, hc, lower⟩ := sound e (List.mem_of_getElem? he)
    rcases e with ⟨dm, ws', goal', lower'⟩
    rw [he] at hit
    exact checkCutEntry_sound hd hs ht hc lower hint hit

theorem certifiedLower {d T L : Nat} {roots : List Nat} {pairs : List (Nat × Nat)}
    (hd : d &&& mask256 = d)
    (hnc : isConstB d T = false)
    (hp : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 &&
      !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    (hnd : (roots.map (· &&& d)).Nodup)
    (proper : ∀ zs ∈ (roots.map (· &&& d)).sublists, zs ≠ roots.map (· &&& d) →
      unorientedCov pairs zs = false)
    (excluded : ∀ s < L, ¬ RunD d (T &&& d) s (roots.map (· &&& d))) :
    Lower d roots T L := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  obtain ⟨s, ws, hs_le, hnd', hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  obtain ⟨zs, hsub, hpz⟩ : ∃ zs, zs.Sublist (roots.map (· &&& d)) ∧ ws.Perm zs := by
    refine ⟨(roots.map (· &&& d)).filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd' (List.Nodup.filter _ hnd)).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = roots.map (· &&& d)
  · subst zs
    exact excluded s (by omega) hrun'
  · have hcov := unorientedCov_ok hd pairs hp hrun'
    rw [proper zs (List.mem_sublists.2 hsub) heq] at hcov
    contradiction

def readState {α : Type} (dict : Nat → α) (width : Nat) : Nat → Nat → List α
  | 0, _ => []
  | n + 1, code => dict (fld code width 0) :: readState dict width n (code >>> width)

theorem readState_map {α β : Type} (dict : Nat → α) (f : α → β) (width : Nat) (n code : Nat) :
    readState (fun i => f (dict i)) width n code = (readState dict width n code).map f := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih => simp [readState, ih]

def rootCheck (pairs : List (Nat × Nat)) (f : Nat → List Nat → Bool)
    (ws : List Nat) (s : Nat) : Bool :=
  !coversP pairs s ws || f s ws

theorem lower_weaken {d T L L' : Nat} {roots : List Nat} (h : L' ≤ L)
    (prior : Lower d roots T L) : Lower d roots T L' :=
  fun p bank reaches available => h.trans (prior p bank reaches available)

def smallExcludes (d T : Nat) (pairs : List (Nat × Nat)) : Nat → List Nat → Bool
  | 0, ws => ws != [T &&& d]
  | s + 1, ws =>
    !coversP pairs (s + 1) ws ||
      !(nextD d (s + 2 - ws.length) ws (fun zs => !smallExcludes d T pairs s zs))

theorem smallExcludes_sound {d T : Nat} {pairs : List (Nat × Nat)}
    (hd : d &&& mask256 = d)
    (hp : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 &&
      !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true) :
    ∀ {s ws}, smallExcludes d T pairs s ws = true → ¬ RunD d (T &&& d) s ws := by
  intro s
  induction s with
  | zero =>
    intro ws hc hr
    have e := zero_done hr rfl
    simp [smallExcludes, e] at hc
  | succ s ih =>
    intro ws hc hr
    have cov := coversP_ok hd pairs hp hr
    have child := nextD_complete hr s rfl ws (List.Perm.refl ws)
      (fun zs => !smallExcludes d T pairs s zs) (by
        intro zs h
        cases he : smallExcludes d T pairs s zs with
        | false => rfl
        | true => exact (ih he h).elim)
    simp only [smallExcludes, cov, child, Bool.not_true, Bool.or_self] at hc
    contradiction

structure ExclusionData where
  dom : Nat
  goal : Nat
  roots : List Nat
  pairs : List (Nat × Nat)
  wireCount : Nat
  wireBits : Nat
  wordBits : Nat
  stateBits : Nat → Nat
  hintBits : Nat
  hashBits : Nat
  seed : Nat
  words : Nat → Nat
  firstTags : Nat → Nat
  secondTags : Nat → Nat
  stateCodes : Nat → Nat → Nat
  stateCounts : Nat → Nat
  stateHashes : Nat → Nat → Nat
  cutCounts : Nat → Nat
  cutHashes : Nat → Nat → Nat
  cutHints : Nat → Nat → Nat
  facts : List SliceFact
  symmetries : List (List (Nat × Nat))
  checkZeroCuts : Bool

def ExclusionData.stock (c : ExclusionData) : List Nat := c.roots.map (· &&& c.dom)
def ExclusionData.target (c : ExclusionData) : Nat := c.goal &&& c.dom
def ExclusionData.aRows (c : ExclusionData) : List Nat := c.pairs.map Prod.fst
def ExclusionData.bRows (c : ExclusionData) : List Nat := c.pairs.map Prod.snd
def ExclusionData.word (c : ExclusionData) (i : Nat) : Nat :=
  if i < c.wireCount then fld (c.words (i / 8)) c.wordBits (i % 8) else 0
def ExclusionData.tagA (c : ExclusionData) (i : Nat) : Nat :=
  fld (c.firstTags (i / 4)) c.pairs.length (i % 4)
def ExclusionData.tagB (c : ExclusionData) (i : Nat) : Nat :=
  fld (c.secondTags (i / 4)) c.pairs.length (i % 4)
def ExclusionData.tagsOK (c : ExclusionData) (i : Nat) : Bool :=
  (c.tagA i == projBit c.aRows (c.word i)) && (c.tagB i == projBit c.bRows (c.word i))
def ExclusionData.tagged (c : ExclusionData) (i : Nat) : Nat × Nat × Nat :=
  if i < c.wireCount then (c.word i, c.tagA i, c.tagB i) else (0, 0, 0)

private theorem projectZero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢
    rw [ih]
    rfl

theorem ExclusionData.tagged_eq (c : ExclusionData)
    (ht : ∀ i < c.wireCount, c.tagsOK i = true) (i : Nat) :
    c.tagged i = (c.word i, projBit c.aRows (c.word i), projBit c.bRows (c.word i)) := by
  by_cases hi : i < c.wireCount
  · have h := ht i hi
    simp only [ExclusionData.tagsOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [ExclusionData.tagged, hi, h.1, h.2]
  · simp [ExclusionData.tagged, ExclusionData.word, hi, projectZero]

def ExclusionData.code (c : ExclusionData) (s i : Nat) : Nat :=
  fld (c.stateCodes s (i / 32)) (c.stateBits s) (i % 32)
def ExclusionData.state (c : ExclusionData) (s i : Nat) : List Nat :=
  let code := c.code s i
  readState c.word c.wireBits (code &&& 15) (code >>> 4)
def ExclusionData.decorated (c : ExclusionData) (s i : Nat) : List (Nat × Nat × Nat) :=
  let code := c.code s i
  readState c.tagged c.wireBits (code &&& 15) (code >>> 4)
theorem ExclusionData.decorated_eq (c : ExclusionData)
    (ht : ∀ i < c.wireCount, c.tagsOK i = true) (s i : Nat) :
    c.decorated s i = (c.state s i).map (fun w => (w, projBit c.aRows w, projBit c.bRows w)) := by
  unfold ExclusionData.decorated ExclusionData.state
  rw [show c.tagged = _ from funext (c.tagged_eq ht)]
  exact readState_map c.word (fun w => (w, projBit c.aRows w, projBit c.bRows w)) _ _ _

def ExclusionData.stateHash (c : ExclusionData) (s i : Nat) : Nat :=
  fld (c.stateHashes s (i / 64)) c.hashBits (i % 64)
def ExclusionData.cutHash (c : ExclusionData) (s i : Nat) : Nat :=
  fld (c.cutHashes s (i / 64)) c.hashBits (i % 64)
def ExclusionData.stateIndex (c : ExclusionData) (s h : Nat) : Nat :=
  bsr (c.stateHash s) h 20 0 (c.stateCounts s)
def ExclusionData.cutIndex (c : ExclusionData) (s h : Nat) : Nat :=
  bsr (c.cutHash s) h 20 0 (c.cutCounts s)
def ExclusionData.loggedCut (c : ExclusionData) (s h : Nat) (ws : List Nat) : Bool :=
  let i := c.cutIndex s h
  decide (i < c.cutCounts s) && (c.cutHash s i == h) &&
     cutAt c.facts s ws (fld (c.cutHints s (i / 64)) c.hintBits (i % 64))

def ExclusionData.zeroCut (c : ExclusionData) (s : Nat) (ws : List Nat) : Bool :=
  c.facts.any (fun e => checkCutEntry e.1 e.2.1 e.2.2.2 s ws 0)

def ExclusionData.cut (c : ExclusionData) (s h : Nat) (ws : List Nat) : Bool :=
  c.loggedCut s h ws || (c.checkZeroCuts && c.zeroCut s ws)

def ExclusionData.SlicesValid (c : ExclusionData) : Prop :=
  ∀ e ∈ c.facts, e.1 &&& mask256 = e.1 ∧ e.1 &&& c.dom = e.1 ∧
    c.goal &&& e.1 = e.2.2.1 &&& e.1 ∧ isConstB e.1 e.2.2.1 = false ∧
    Lower e.1 e.2.1 e.2.2.1 e.2.2.2

theorem ExclusionData.cut_sound (c : ExclusionData) (hf : c.SlicesValid)
    {s ws} (hit : c.cut s (hk c.seed ws) ws = true) :
    ¬ RunD c.dom c.target s ws := by
  simp only [ExclusionData.cut, Bool.or_eq_true, Bool.and_eq_true] at hit
  rcases hit with hlog | ⟨_, hz⟩
  · simp only [ExclusionData.loggedCut, Bool.and_eq_true] at hlog
    exact cutAt_sound hf hlog.2
  · obtain ⟨e, he, hcheck⟩ := List.any_eq_true.1 hz
    obtain ⟨hd, hs, ht, hc, lower⟩ := hf e he
    exact checkCutEntry_sound hd hs ht hc lower 0 hcheck

def ExclusionData.permute (c : ExclusionData) (ws : List Nat) : List Nat :=
  pickMin 0 ws c.symmetries ws (hk 0 ws)
def ExclusionData.symmetriesOK (c : ExclusionData) : Bool :=
  c.symmetries.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms c.dom == c.dom) && (applyMoves ms c.target == c.target))

theorem ExclusionData.permute_ok (c : ExclusionData) (hsyms : c.symmetriesOK = true)
    {s ws} (h : RunD c.dom c.target s ws) : RunD c.dom c.target s (c.permute ws) :=
  pickMin_runD 0 ws h c.symmetries ws (hk 0 ws) hsyms h

def ExclusionData.check (c : ExclusionData) (s i : Nat) : Bool :=
  bar c.dom c.target c.pairs c.aRows c.bRows (maskP c.pairs.length)
    c.decorated c.state c.stateCounts c.stateHash c.stateIndex c.permute c.seed [] c.cut s i

def ExclusionData.root (c : ExclusionData) (s : Nat) : Bool :=
  rootCheck c.pairs (fun n ws =>
    let ws := c.permute ws
    c.cut n (hk c.seed ws) ws ||
      foundH c.state c.stateCounts c.stateHash c.stateIndex n (hk c.seed ws) ws) c.stock s

theorem ExclusionData.lower (c : ExclusionData) (L : Nat)
    (hd : c.dom &&& mask256 = c.dom)
    (hnc : isConstB c.dom c.goal = false)
    (hp : c.pairs.all (fun p => c.dom.testBit p.1 && c.dom.testBit p.2 &&
      !c.target.testBit p.1 && c.target.testBit p.2) = true)
    (hnd : c.stock.Nodup)
    (proper : ∀ zs ∈ c.stock.sublists, zs ≠ c.stock → unorientedCov c.pairs zs = false)
    (hsyms : c.symmetriesOK = true)
    (hf : c.SlicesValid)
    (tags : ∀ i < c.wireCount, c.tagsOK i = true)
    (checked : ∀ s ≤ L - 1, ∀ i < c.stateCounts s, c.check s i = true)
    (rootChecked : ∀ s, c.stock.length - 1 ≤ s → s < L → c.root s = true) :
    Lower c.dom c.roots c.goal L := by
  apply certifiedLower hd hnc hp hnd proper
  intro s hs h
  change RunD c.dom c.target s c.stock at h
  have hlen := run_len h
  have hcov := coversP_ok hd c.pairs hp h
  have hr := rootChecked s (by omega) hs
  simp only [ExclusionData.root, rootCheck, hcov, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hfound
  · exact c.cut_sound hf hcut (c.permute_ok hsyms h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hfound
    exact bar_all hd rfl rfl rfl (c.decorated_eq tags) hp (c.permute_ok hsyms) (c.cut_sound hf)
      checked s (by omega) _ hfound.1.1 (Run.perm hfound.2 (c.permute_ok hsyms h))
namespace Restriction0
def dom : Nat := 0xf0f0000000000000f0f00000
def goal : Nat := 0xe0a0000000000000a0800000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (21, 23), (21, 29), (21, 85), (22, 23), (28, 29), (30, 31), (30, 94), (84, 85), (86, 87), (86, 94), (92, 93), (92, 94),
  (20, 23), (20, 29), (20, 31), (20, 85), (20, 87), (20, 93), (20, 94), (21, 95), (22, 95), (28, 95), (30, 95), (84, 95),
  (86, 95), (92, 95), (20, 95)]
def dictW : Nat → Nat
  | 0 => 0xa0a0000000000000a0a00000a0a000000000000000000000a000000000000000a000000080800000000000008080000050500000000000005050000030300000000000003030000000f000000000000000f000000000000000000000f0f00000
  | 1 => 0xe0e000000000000000000000e0c0000000000000e0c00000e000000000000000e0000000c0c0000000000000c0c00000c0c000000000000080800000c0c000000000000000000000c080000000000000c0800000c000000000000000c0000000
  | 2 => 0xf0a0000000000000f0000000f0a000000000000000000000f080000000000000f0800000f000000000000000f0000000f000000000000000a0000000f00000000000000000000000e0e0000000000000e0e00000e0e0000000000000c0c00000
  | 3 => 0xf0f0000000000000f0000000f0f0000000000000c0c00000f0f0000000000000a0a00000f0f0000000000000a0000000f0f000000000000080800000f0f000000000000000000000f0c0000000000000f0c00000f0a0000000000000f0a00000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xfeffff1abff25ecff9c7c7ff07f
  | 1 => 0x10000e00000000000000000000
  | 2 => 0x20006004000c002000300400060
  | 3 => 0x20006005400da02000301500368
  | 4 => 0x40018008003000ac01b79500368
  | 5 => 0x4c018e080030013006382600c70
  | 6 => 0x7001f00e003e01b807bc2680c77
  | 7 => 0x7c01fe0f403fa1c407c3b800f80
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x8148000a925800c8c6800703b
  | 1 => 0xff7eb7ffee1613fd32197f95129
  | 2 => 0xffab6d3ff42d03feadb4ffc4a60
  | 3 => 0xfff1f89ffdfdefff37397fd5b69
  | 4 => 0xffcdce5ff83903fffffffffdfed
  | 5 => 0xfffdfedffe3f13ffbfbdffe6e72
  | 6 => 0xfffbfdbffe3f13ffbfbdfffffff
  | 7 => 0xfffdfedfff7fb7fffffffffeff6
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xfc9874e51874d51274d51c74dd1874d35874b51874d52244f51474d4d874a3d874d55874ed1864d51874d51674d52074d65074d5d874d61854
  | 4, 0 => 0x1aa30e05d518a3aea8c391759a30ea0a30e04d522c3af75461d75461c6baa30e15d518732ff5461d754930ebaa30e5506a8c3a7b5461d41aa1c49ac51875d518712834c38501aa3069aa31075
  | 5, 0 => 0xd51874
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xfec36bf4fe4f415bfce01156fa624418f0200ee0e27378c6e009bcf3dcd3a419d6d23b69cce76747a083f39e94e1f7ae65ee0ed24d74d3a448a2d2a515dbc1b4156c403f143f64790c3596a1
  | 4, 0 => 0xf96f67a8f29d45b2eda817cde57a1903e45388bfe26e883ce05a0a42cecbfbc5c0ddb82691c12cf3863aa73f6da443b15ff08b3d4d74d3a442f75aba392554a035e1214d355707162e52ebb7252f85ef0c2379c5
  | 5, 0 => 0x4d74d3a4
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 24
  | _ => 0
def NN : Nat → Nat
  | 3 => 19
  | 4 => 21
  | 5 => 1
  | _ => 0
def CN : Nat → Nat
  | _ => 0
def facts : List SliceFact := []
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 32, 5, 96, widthAt, 1, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  exact (List.not_mem_nil he).elim
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 24 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 32 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 8 24 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 32 → dat.tagsOK i = true := (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 19 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 7 12 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 19 → dat.check 3 i = true := (range_split z3_0 z3_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 21 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 9 12 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → dat.check 4 i = true := (range_split z4_0 z4_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 1 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → dat.check 5 i = true := z5_0
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_3 : ∀ i, 3 ≤ i → i < 6 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 3 = true)
private theorem rootChecked : ∀ i, 3 ≤ i → i < 6 → dat.root i = true := rootChecked_3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 6 :=
  dat.lower 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction0
namespace Restriction1
def dom : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def goal : Nat := 0xe0e00000e0a00000e0c00000a0800000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320260870234428168145122390149808783360, 22, 54)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xf0f0f0f000000000f0f0f0f0
def goal : Nat := 0xe0a0e00000000000a080a000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74566544553830327499919196160, 7, 23)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def goal : Nat := 0xe0e0e00000000000e0c0a00000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (37, 45), (38, 54), (39, 47), (39, 55), (44, 45), (46, 47), (46, 62), (46, 110), (52, 54), (53, 55), (53, 61), (53, 117),
  (60, 61), (60, 62), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (108, 109), (108, 110), (116, 117), (116, 118),
  (124, 125), (124, 126), (36, 45), (36, 47), (36, 54), (36, 55), (36, 61), (36, 62), (36, 109), (36, 110), (36, 111), (36, 117),
  (36, 118), (36, 119), (36, 125), (36, 126), (37, 127), (38, 127), (39, 127), (44, 127), (46, 127), (52, 127), (53, 127), (60, 127),
  (101, 127), (102, 127), (103, 127), (108, 127), (116, 127), (124, 127), (36, 127)]
def dictW : Nat → Nat
  | 0 => 0xa0a0000000000000a0a0000000000000a000a00000000000a000a0000000000080808080000000008080808000000000505050500000000050505050000000003030303000000000303030300000000000f000f00000000000f000f0000000000000f0f0000000000000f0f0000000000000000000000000f0f0f0f000000000
  | 1 => 0xc0c0c0c0000000000000000000000000c0c0c00000000000c0c0c00000000000c0c0000000000000c0c0000000000000c000c00000000000c000c00000000000a0a0a0a000000000a0a0a0a000000000a0a0a0a000000000a000a00000000000a0a0a0a0000000000000000000000000a0a0a00000000000a0a0a00000000000
  | 2 => 0xe0e0e0e000000000a0a0a0a000000000e0e0e0e0000000000000000000000000e0e0a0a000000000e0e0a0a000000000e0e0000000000000e0e0000000000000e0c0e0c000000000e0c0e0c000000000e000e00000000000e000e00000000000c0c0c0c000000000c0c0c0c000000000c0c0c0c000000000c0c0000000000000
  | 3 => 0xf0a0f0a000000000f0a0f0a000000000f0a0f0a0000000000000000000000000f000f00000000000f000f00000000000f000f00000000000a000a00000000000f000f000000000000000000000000000f000000000000000f000000000000000e0e0e0e000000000e0e0e0e000000000e0e0e0e000000000c0c0c0c000000000
  | 4 => 0xf0f0c0c0000000000000000000000000f0f0a0a000000000f0f0a0a000000000f0f0a00000000000f0f0a00000000000f0f0000000000000f0f0000000000000f0f0000000000000c0c0000000000000f0f00000000000000000000000000000f0c0f0c000000000f0c0f0c000000000f0c0f00000000000f0c0f00000000000
  | 5 => 0xf0f0f0f000000000a000a00000000000f0f0f0f0000000008080808000000000f0f0f0f0000000000000000000000000f0f0f00000000000f0f0f00000000000f0f0f00000000000f0f0000000000000f0f0f00000000000f000f00000000000f0f0f000000000000000000000000000f0f0c0c000000000f0f0c0c000000000
  | 6 => 0xf0f0f0f000000000f0f0000000000000f0f0f0f000000000f000f00000000000f0f0f0f000000000f000000000000000f0f0f0f000000000c0c0c0c000000000f0f0f0f000000000c0c0000000000000f0f0f0f000000000a0a0a0a000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xf3d3ffffe1fe235d9ffff33f3c3e78ffffe1fe07fc0fffffc003fff
  | 1 => 0x800000001c000000000000000020200000600067abafffff331f2
  | 2 => 0xa8a0000199c1a14000000330000280000006600000400000000e00
  | 3 => 0xc0000001e0000004000000003800000000000000001000000000e0
  | 4 => 0xc2c00001e01dc0040000000038030b0000078077060000000f0000
  | 5 => 0xe8a00001f9c1a1c0000003f00002a2800006670680400000000e00
  | 6 => 0x500000066000008200000c00c0003ab800007e777871600000fc0ee
  | 7 => 0x5bba000679fdfab400000cf3000144c000198187828000003300000
  | 8 => 0x60000007800000c000000f00000174f00019f987f289800033030f0
  | 9 => 0x6c0000079e0000d794000f33fc358700001e01f8030e00003c03f00
  | 10 => 0x71c00007e07e00e260000fc0c3c1c000001f8000036f60003cf3fee
  | 11 => 0x7e000007ff8000fc10000fff0031f800001ffe00038f80003f03ff0
  | 12 => 0x7f000007ffe000fc58000fff03b9f800001ffe0003f450003ffce0d
  | 13 => 0x1ff00001ffff803f980003fff0f0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x928aa1b8220000e0c32a2c2800003861aa05a800000fc00377f
  | 1 => 0xfffed0c2913c11fffd15345150d7fff921406011600009292a321c2
  | 2 => 0xfffedadab9bc7bfffdb5357370d7fffb680ae64007fff6d6d5cde3d
  | 3 => 0xffff6c055e0101fffedaeabc8fbbfffd8594511a57fff868a2520e4
  | 4 => 0xffffefff7eefffffff1f3cd5d3d7fffdb5d5791f77fffb6b2af23ca
  | 5 => 0xfffffedfffbd7bfffffc0fff2203ffffeffef7fbffffff8f3cabf4a
  | 6 => 0xffff8e066a8101ffff030c00d103fffffffffffffffffffbbffebee
  | 7 => 0xffffdfdefbfdfbffffbc0df72203fffe3e79aba7affffc74f3554b5
  | 8 => 0xfffff167955695ffffe00f2a2003ffffbffdfbbfffffff7ffbf77ff
  | 9 => 0xfffffc07df1101fffff7ff7bfdffffffeffef7fbffffff8f3cabf4a
  | 10 => 0xffffffe7ffff95ffffff3ffff3d7fffff81ffe4407ffffefbefbfee
  | 11 => 0xfffffe9fffb96bfffffcafff2ab3fffff81ffe4407fffffffffffff
  | 12 => 0xffffff87fff981fffffeefffafbbfffffd9fff5e57fffff6fffdebd
  | 13 => 0x3ffffff9ffffe57fffffcffffcf5
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x8dd5ceb44a3a902ce47183
  | 3, 0 => 0xd6a44b491e4464cec44b4ba4759491c4494c24758491b44a48dd3cb489d40b4d2b44b49dd34b4ca47574
  | 4, 0 => 0xca474f2d7589d44b5b6484c2d7091d4495b647512d6e91d44b591e7512d6d75444b5b644912d6dadd44b5b657512d6791d44b5b6a9112d6d99d4475c647512d6991d44b5b64757456da1d34b5b647582d6d91d38b5b64751216d91d44a5b637512d7391d44b5be47512d6d92044b5b64755457491b44b5b647d1196d91d645591d5912d6d91c44b5
  | 4, 1 => 0x2db1a44b5b647502d6d91d4cb5
  | 5, 0 => 0xb6891d44b6b647dd44b602d91d2c35b6691d44b602d91d44450247512c05b6475134b6d2d91d44b6b647512c3602d91d44b5b647512c76cad91d44b6b647512c66b647512c96b6475b44b6b647512c46b6475a44b6b6475130b6b6489d44b602d7512c15b6475944b6b647512c06d6d91d44b6b647513cb6b647512c26b647512c16b6485d44b6c2d91d44b602d9112c25b6c91d44b6b647512c56
  | 6, 0 => 0x2d91d44b5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xc9a123abbdbdbd4e9eabb4d19b5cd0d7
  | 3, 0 => 0xf6ebec06dbf2bfd5cc3ccd8ec667e9b4ba811a28ae233925a326b78988adf755825fb69230646dc02c81953e1bf27593
  | 4, 0 => 0xf645cf1af4d53d09ef3e06c3daff493dda9fedc7d3ec800ecd478276cc3ec187be6942b6bb47c92eb8270531b61cd340b5644985b46c4983a52a35a19c0a38e99513f7da911f7cef85d9443c85a53f0d8421de51818df49a7e476f277691c5676c46750069791bb85d306b744cd6234d2cc46dcd1ec08ed015cd67fb12c0c8d70d2394ce0b8a136a069c9761
  | 5, 0 => 0xfcca7eb4f215d230f04fd54fecc0dc2ce4ef721ce2b367bbe0a84dafdeed2572d07da691cc3ec187c8f48dcabbca6da0b305a8d9a0b23deb9acd43c08c6dc76887396d00833acd957fbe3aaa6effb40f5be98f135bc40c0c4d15743e44b212b72a04e86d1be40f581bbbe0a11962ffaf0b674d0e06cd1a490524edd0
  | 6, 0 => 0xcc3ec187
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 34
  | _ => 0
def NN : Nat → Nat
  | 2 => 4
  | 3 => 12
  | 4 => 35
  | 5 => 31
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | _ => 0
def facts : List SliceFact := []
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 54, 6, 128, widthAt, 1, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  exact (List.not_mem_nil he).elim
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 24 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 36 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 48 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 54 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 54 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 4 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 4 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 4 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 35 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 11 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 35 → dat.check 4 i = true := (range_split z4_0 (range_split z4_12 z4_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 31 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 7 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 31 → dat.check 5 i = true := (range_split z5_0 (range_split z5_12 z5_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true := z6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 4 = true)
private theorem rootChecked : ∀ i, 4 ≤ i → i < 7 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction3
namespace Restriction4
def dom : Nat := 0xc0c0c0c000000000c0c0c0c0
def goal : Nat := 0xc080c0000000000080808000
def roots : List Nat := [226854911280625642308916404954512140970, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (7, 15), (7, 23), (14, 15), (14, 78), (22, 23), (30, 31), (30, 94), (70, 78), (71, 79), (71, 87), (86, 87), (86, 94),
  (6, 15), (6, 23), (6, 31), (6, 78), (6, 79), (6, 87), (6, 94), (7, 95), (14, 95), (22, 95), (30, 95), (70, 95),
  (71, 95), (86, 95), (6, 95)]
def rootAt (s : Nat) : Bool := smallExcludes dom goal pairs s xs
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_3 : ∀ i, 3 ≤ i → i < 4 → rootAt i = true :=
  span_ok (by decide +kernel : span (rootAt) 1 3 = true)
private theorem rootChecked : ∀ i, 3 ≤ i → i < 4 → rootAt i = true := rootChecked_3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 4 := by
  apply certifiedLower (pairs := pairs) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro s hs hr
  have hlen := run_len hr
  change 4 ≤ s + 1 at hlen
  exact smallExcludes_sound (by decide +kernel) (by decide +kernel)
    (rootChecked s (by omega) hs) hr
end Restriction4
namespace Restriction5
def dom : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def goal : Nat := 0xc0c0c000c080c000c0c0800080808000
def roots : List Nat := [226854911280625642308916404954512140970, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(256212605621993638375572339883398660096, 22, 54)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0xf0000000f0000000f0000000f00000
def goal : Nat := 0xe0000000a0000000c0000000800000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xf000f000f000f000f000f000f000f0
def goal : Nat := 0xe0000000a0000000c0000000800000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1246151246338500827622384115368591360, 7, 23)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xc0c0c0c0c0c0c0c0
def goal : Nat := 0xc0c0800080808000
def roots : List Nat := [226854911280625642308916404954512140970, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0xf0f0f0f0f0f0f0f0
def goal : Nat := 0xe0c0a000a080a000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(13889313184910721216, 21, 23)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xcccccccc00000000
def goal : Nat := 0xc8c8880000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa, 15), (0xf0f0f0f000000000f0f0f0f0, 28), (0xff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction10
namespace Restriction11
def dom : Nat := 0xcccccccc00000000cccccccc00000000
def goal : Nat := 0xc8c8c80000000000c8c8880000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(272225893473368240759288215870579408896, 46, 110)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def goal : Nat := 0xe0e0e000e0a0e0000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction11.lower
end Restriction12
namespace Restriction13
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0e000e0a0e000e0c0a000a080a000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (5, 13), (7, 15), (7, 23), (12, 13), (14, 15), (14, 78), (21, 23), (21, 29), (21, 85), (22, 23), (22, 54), (28, 29),
  (30, 31), (30, 62), (30, 94), (37, 45), (38, 54), (39, 47), (39, 55), (44, 45), (46, 47), (46, 62), (46, 110), (52, 54),
  (53, 55), (53, 61), (53, 117), (60, 61), (60, 62), (69, 77), (69, 85), (70, 78), (71, 79), (71, 87), (76, 77), (76, 78),
  (84, 85), (86, 87), (86, 94), (86, 118), (92, 93), (92, 94), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119),
  (108, 109), (108, 110), (116, 117), (116, 118), (124, 125), (124, 126), (4, 13), (4, 15), (4, 23), (4, 29), (4, 31), (4, 45),
  (4, 47), (4, 54), (4, 55), (4, 61), (4, 62), (4, 77), (4, 78), (4, 79), (4, 85), (4, 87), (4, 93), (4, 94),
  (4, 109), (4, 110), (4, 111), (4, 117), (4, 118), (4, 119), (4, 125), (4, 126), (5, 127), (7, 127), (12, 127), (14, 127),
  (21, 127), (22, 127), (28, 127), (30, 127), (37, 127), (38, 127), (39, 127), (44, 127), (46, 127), (52, 127), (53, 127), (60, 127),
  (69, 127), (70, 127), (71, 127), (76, 127), (84, 127), (86, 127), (92, 127), (101, 127), (102, 127), (103, 127), (108, 127), (116, 127),
  (124, 127), (4, 127)]
def dictW : Nat → Nat
  | 0 => 0x50505050505050505050505050505050404040404040404040404040404040403030303030303030303030303030303000f000f000f000f000f000f000f000f000c000c000c000c000c000c000c000c000a000a000a000a000a000a000a000a0005000500050005000500050005000500000000000000000f0f0f0f0f0f0f0f0
  | 1 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000a000a000a000a0a0a0a0a0a0a0a08080808080808080a0a0a0a0a0a0a0a00000000000000000a080a080a080a080a080a080a080a080a000a000a000a000a000a000a000a0008080808080808080808080808080808070707070707070707070707070707070
  | 2 => 0xe000e000e000e000e000e000e000e000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000c000c000c000c0c0c0c0c0c0c0c08080808080808080c0c0c0c0c0c0c0c00000000000000000c080c080c080c080c080c080c080c080c000c000c000c000c000c000c000c000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
  | 3 => 0xf000f000f000f0000000000000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0e0e0e0e0e0e0e0e00000000000000000e0e00000e0e00000e0e00000e0e00000e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0
  | 4 => 0xf0a0f0a0f0a0f0a0f000f000f000f000f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0f0a0f0a0f0a0f0a00000000000000000f080f080f080f080f080f080f080f080f050f050f050f050f050f050f050f050f030f030f030f030f030f030f030f030f000f000f000f000f000f000f000f000f000f000f000f000a000a000a000a000
  | 5 => 0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000c0c00000c0c00000f0f00000a0a00000f0f00000a0a00000f0f00000a0a00000c0c0000080800000f0f0000000000000c0c0000000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f000f000f000f000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 6 => 0xf0f0f0f0f0f0f0f0a000a000a000a000f0f0f0f0f0f0f0f08080808080808080f0f0f0f0f0f0f0f00000000000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0c0c0c0c080808080f0f0f0f080808080f0f0f0f080808080f0f0f0f000000000f0f0f0f000000000f0f0f000f0a0f000f0f00000a0a00000
  | 7 => 0xf0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xc98188800000003c38e001c1818285451300000000cc03670681c7a4c88883ffffff30c3c202041802000ffffffffffc000001fffffff
  | 1 => 0xf5eaebb3fffffffccff263e5f8e012212a80000000030e080717630f367a557fffffffc3c71fe222726bb76733ffffffccfcf3e78787c7
  | 2 => 0x810100800000003000c001800180000000000000000000000000000810100800000003000c0018001bdfbfbfdffffffff3ffcfff9fff9
  | 3 => 0xa15144c00000003300d9c1a071c285000000000000cc03600000000a14100800000003300d80180018285000000000000cc0360000000
  | 4 => 0xc98000000000003c38e00000000204148a00000000c003007670360000422000000000000001c1c0c3edded57ffffffffcf1f7f8e89cf
  | 5 => 0x422000000000000001c1c0c032616aa00000000f0e3807776360c98422000000003c38e01c1c0c0326040200000000f0e380060006
  | 6 => 0xe9c000000000003f38f8000000002040b00000000000e0070077c00c985aa800000003c38e01ddd8d8285559b00000000cc036776f1f7
  | 7 => 0x51200000000000cc0c30000000003a757bb00000000fce3e777f7f70e9c5aa800000003f38f81ddd8d83a7451300000000fce3e70681c7
  | 8 => 0xf5eaebb3fffffffccff263e5f8e3cd9f9ddffffffff0f1c7ff8f9f951226330000000cc0c3061e1e0e1448000000000033030c00000000
  | 9 => 0x5b366330000000cf3c3de1e1e0e16cd451300000033cf0f670681c75b340000000000cf3c3d8000000164c9cce00000033c30f187e783e
  | 10 => 0x60000000000000f000000000000176e9eee00000033f3ef987f7e3e5dba6330000000cfcfbe61e1e0e16cddddf00000033cf0f7f7ef9ff
  | 11 => 0x61c383c0000000f00fc07e01ff0187000a00000003c03f00000760060038040000000f000007e00070180000000000003c000000000000
  | 12 => 0x7e145808000000fff00d81dc0019f84ff020000003ffc031fff80067e03fc00000000fff0007ffe0001c48e0100000003f030c1f8001c0
  | 13 => 0x7ffc0000000000ffffff80000001fff04020000003fffffe00600067ffc0000000000ffffff80000001f85ff130000003ffc037fff81c7
  | 14 => 0x1fff98cc0000003ffffff87878387ffc5aa8000000ffffff81ddd8d9fff45130000003fffffe70681c7
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xc0818422828806141910000000028304104883245040344000000004000802082000204100000000000001ffc000001bbfbedf
  | 1 => 0x24a1480a8cb224385908000000009285202a32c890e1642000000001254a29543451b822262400000003830610ca8b245850744
  | 2 => 0xfffffffd95ab7f47149cac7a6b7ffffffff454a9ed145052a1a989bfffffffc90a15603008c045849580000000dbd7aa7f3fdcfee9eda9
  | 3 => 0xfffffffdb5eb7f5734ddbc7a6f7ffffffff6d7a9ed5cd376e1a999bfffffffdb5e9565734dd94584d5bfffffff6d7a0015cd3764000100
  | 4 => 0xfffffffedab000abcbae01010083fffffffa6ad55a2d26b91767276fffffffe1a345289492641c9c0cbfffffff6d7adfd5cd376f1e9bdf
  | 5 => 0xffffffff1f3e7bcd5d36e9ebe2effffffffb6ad75aaf2eb91f77676fffffffedab452abcbae41c9c0cbfffffffb6ac55aaf2eb81565276
  | 6 => 0xfffffffffff800ffffff91010483ffffffff8f1e73cabf25fa57fc4ffffffffdfbfffefdfbeeffffbfffffffffefffdff7df7fff7efbff
  | 7 => 0xffffffff1f3800cd5d3681010083ffffffffffffffffffffffffffffffffffffffdd6ffffffd7dddddbffffffffffedfffffffef5edbff
  | 8 => 0xffffffff5f3efbeddf36ebeff2effffffffcfdf9ef75f5dfe7af9bbffffffff1f3e7bcd5d36e9ebe2effffffffc7ce9ef3574daa5ad8bb
  | 9 => 0xffffffffbffe7bdf7dfff9ebe6effffffffeffedff7df7fef5edbffffffffffbff800df7dff91010483fffffffe7efdff3d76fbb7efaff
  | 10 => 0xffffffffe00580f2a20056949003ffffffff7effffbf7efbbfffeffffffffffdfbe7befdfbee9ebe2effffffffefffdff7df7fff7efbff
  | 11 => 0xffffffffe3c79cf2afc97e95ff13ffffffff8f1653cabf255a57744ffffffffe1c79cf2a6c97e94ff13ffffffff871653ca9b255a53744
  | 12 => 0xfffffffffdedd6fff6ddd7dcdd5bfffffffff29fdbffca31fffb656fffffffffc07e0fff2007ffe9003fffffffffffe73fffffffe57fe4
  | 13 => 0xfffffffffffa7bffffffb96b66efffffffffffe55bfffffe5565376fffffffffff800ffffff91010483fffffffff7bfffffdb77fffbfdf
  | 14 => 0x3fffffffffff9efffffffe7af9bbfffffffffffdd6ffffffd7dddddbffffffffffedfffffffef5edbff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x3058e3b2170ed81d3
  | 3, 0 => 0xb214cf4e6d85c4b5f58e4cef85c4b6058c4e2d85d4d2e85c4dad85e4d2f81d4b6558a4
  | 4, 0 => 0x36caf85e5d2e8533d71be074f5e74be17174bdf58e5d2f8163178d2f85d5db4be17974be558a5c6e85c3d6eae14cf5
  | 5, 0 => 0xdb1be178f6c6f9563ca6e71be170f6db1be17896c6f7d63ce6c6fa2558a6c6f8163cc6e31be174f6031ba14cf5c6e85f58f6
  | 6, 0 => 0x35c6f8593db5c6f85648f7d71be158f21c0e71be14cf6035c6fa1629b5c6f92158f7d71be98563dc0c6f84f1406e71be17d63df5c6f85640f7037c6f8563db5c6f85c58f7035c6f85e2580e31be158c6031be15870180c6f85b58f6d71be158f19c0d71be058f6035c6f84715b5c6f8563c27d71be15943df5c6f8563ce7d71be158f05f5c6f8563c37036c6f8563db5c6f8563cb7d71be78563df5c6f85654f7031bd63c401bac6f8564cf7035c6e8563d80d71bcf1446
  | 6, 1 => 0xc6f96158f6c6fa258563dc0eb1bdf58f6d71be158f35c0d71bd61c46db1be158f25f5c6fa163ca7d71be38563df5c6f9a158f7035c616963db5c6f8a158f7d71be16163df5c6f85e3c97e31be158f31c0d71be174f6035c6fa913d80d71bd758f6
  | 7, 0 => 0xd71be158f25c0d71bd63c46e35c6f8563df5c6faa158f7eb5c6f8563df5c6f8563ca7d71be158f11f5c6f8564cf7d71be158f15f5c6f8563c77e75c6f8563df5c6f8563c07031be158f0180d71be13c56d71be17963dc0d71be15876d71be17d63df5c6f8563cc7d71be88563df5c6f85644f7
  | 8, 0 => 0xd71be158f6
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xbd8792d46c687d82265bff43
  | 3, 0 => 0xeb8378f0c6953779b87094d2ade2de21a4f564e99b49c5c855db04a74c0d7bc920371062141baad0
  | 4, 0 => 0xf3a1890ed4f60015d0f049ebc0704898b24ba5f19ed076089524d6e745e88ce80df6bbef06943e30022b7209
  | 5, 0 => 0xf6a1c671beaff578712982216891b0786304df7a61c0316d4f89af9145de107029793a6209bc623d
  | 6, 0 => 0xf715c242f65bfd73f2f95674f278ba32f0db5d0fedb0bbf3e841ecead6c405c1d671cb08d437d8c0d394cfd8c7b3dd99c69e5b87c4777616ab72c8e0a78fc8c6a74e9660a4c07990a3b0cf3fa17dfb94940e7e538c0bedae81858ed27e3c94b97b1bf91d7451a62e7044ff2c6d861f7b6bed8ff56a685c4b684176da60aabfb25d379fad5924b5e4578e8d7c5547de66425197732f2e213f24f7b921230430f020551e271f8ad2b01dd9247519ea93151854e48016af77c611adafd1102f97640b4c967a
  | 7, 0 => 0xef8767c6e420c9d3cc7c5401c1b8cce1b4ec301ba47b56399fa06e538ed28c278c0527e28a5210fb7ac4db55649fba6453f02c76488d4b2a3bf04efc2e1c11bf2b9dd74a2a0c2e8620a7b9b4062ffba0
  | 8, 0 => 0x21617e83
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0x8cd3b9f988a6ac0485a06a0d8447112682dc9734810be4048033e6ef7fca979e7fb49e737efb43797ef0ead378c09489743e7f987236ede16d912cb06d861f7b6d59aeb76cf1171a65d715b1632d017561baa9e35ebe490e5d379fad5b02b0265a7797f657f7b96e578e8d7c56ef8e9356e20c0f56d84623530c8e7952cb5c13503d3f4342f92c2f41d5ff023f8b44063a28c8503788b3613681123b350db5d5346a136b33181193328d9fb830ae02862e7133ea2aaff97d2aad916d2483a30623d72c6821617e831f8ad2b01d3eb6881902e52e160fe9cf15e521fe14858ce614404a2513be3c8d127dcc74122dac990f6ae8bb08b4656007b2b2ce030b532f
  | 5, 1 => 0xfb97f9e0facd411df715c242f6d8a0cef252c137f18740e0f0557428eba931c0e8e1cf0be748ea0ae7468b25e6eaa656e4ec1e52e307a63ce2c673d6e0385706dc4772eada9ffbc2da8b1014d8308ea6d702ca49cf865bc9cf834f62cefa45f6cbf8f31ccb079863ca6e9633c961ac67c783cb24c64fe0ebc39e1e24bbac5d17bb34566cb7a226dfac39911cab72c8e0aa9adef4a8fdfcf1a74e9660a63e7d75a5e039c1a4ff93b9a4c07990a3b95450a3b32e74a29287f5a0425c609e761c279e6e85d398ba18fa98af7d2395b111379383886693066af28e9210ee8e4c261f
  | 6, 0 => 0x43269d9042452c1041a7d9163f9fce3c3ebe51233ce4d3aa3b3da7703a4f51da38a2ea3a3781ed95362481db35ced6ae340fe26e307a2050303a609e2f7d21a42db549582cafb2b02c9a27132aff453c29d7c05927f1f26d27da5146273a3a002641a10825a0638d2540c8dd24bc8e0923ad838a2398f95f21617e83202176121f98a7491ee615ee1dbcaf0a1d359c9c1b0258cd18acc3bb18553b8c184fcb0e175955b216588644163fb4f0161a602115c6c192153022e51450d44e133ca9a813187b23130e31fc10ed2a9c101c8017100213b80e61c1c20e2bd19d0aa499fb0a9ed7bc082865d507f4317707c550300588174603a8e46202a962fa015f8259
  | 6, 1 => 0x860e3ae1859ac60384c7bc74840528a081d39afc816e918b7f27a5697f152dd87e35ad697cde99cd7a97405c78f104c877f919b477d9125877c6702677682c7274f14f0f7404c03473d308457366f22670de9d9d702406916fb8f9b66e85bcab6de72d9b6d680c466d35929469c05b056993ef356992f4366958bb2b6715b4c065840bfc649fba64630f6d4662ce3ae06068f5ce60576bfc5e48bb355c7bad3e5c1f972a5bc527de5a47aacc5a2e9eb55868c69c582ac46757fa88fe55c21ee5544789b252e21d42523f547751dbcf164ff81bec4fbc72aa4f5777ab4d3ec8c24c6f6acd4b1d340649482c7b48bd299f478b922e47481d1c47388f2c439e6ad8
  | 6, 2 => 0xcf9489d7cdca2ed6ccf50fe2cc247f67cafb155bca4a699dc7fb9287c7f88532c77d0558c5c9ee71c3ee0afec3d496f2c3abd24ac2b17fe5c1dd66d9b74e9e99b63cb8cbb41d78e3b1acc153b1973da2b10c4c0fb0e6c908af255eecae78faf4ade03903ad333348acf264dfaab1a26ba995dafaa9274582a4d37abca4be0c41a411e386a118210ea01797da9fc96e289fa06e539f80acc99cdd652e9cbe108f9b042d799a5f2ab999d4cfb399a722fc98cfc0a298cd81f597fbbb5c976c1094976aac0496d86763964c511d957824069536cf7b90cfbd668f9d8f868f690d238f6809ec8e4441b08c0527e28a5210fb89fac1b78784d4ca878338a386cdae3c
  | 6, 3 => 0xff721fcaff6cf229fd93df96fd30aa57fc0982adfac67b51fab67884f9ca245af913646af8e4099bf8e1e3b5f6a7a4ccf5d4fae7f40a10ddf3380a80f32151eaf09ff731f080d66ff0640d91eff15e8eeff000bceeeaa598eec6a939ee67430eec03be2feb07a57eea223379e9862ec4e9727c69e8385648e76d14afe406dc63e1d77d20e1908464dff333afdb184bc9da962453d998d772d9149909d85d8a91d7865b0bd71a9cfdd5b9d23bd588f439d3f609a3d3610dd3d300a97cd21f4ea1d1c3e9cf
  | 7, 0 => 0xfe5c5798f93d9d98f079d4bbeb47f42fd2dd2e01d21051c1ce45d9ccccde4436c8dfd3cfc82dd68ec73b7667ab3067579a7222d494d6bacd9022d1f27258b1b57033902c671875095cd95bf948f420993fff19e23e4ac20938a7f43a21617e83026c869b018f4fc5
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x20000000c0000001800000050000000600000008000000280000001a6082404000000100000001d4440202a0212404000000160a8210000000004000000060000000ea0409008000000684a104020000000c0000001d4440200a2202402000000140000002515002020000000a000000090a4210152041202a29004040000000c0000002415042020000000c812008080000001800000050000000c00000012a0409000000000684a10400000000140000001800000020000000800000000000000300000003a89004040000000c822010152041200000000090140080800000010000000300000009501048080000002d2101202
  | 5, 1 => 0xa6082402812008040000002800000040000000a00000018000000180000004a620a4020000000c0000001d15002000000000685210802902090051480200a89004020000000800000010000000480a00403054108000000001d1081201000000075110080aa020900000000064090040148404804822010153105202a0a08404000000100000002000000030000000d5120080000000018000000320880400000000140000001c050020000000009502048080000003425082020000000c0000000ea020900521012000000000348404800000000354440201
  | 6, 0 => 0x42080000000010000000a000000000080880801041020000000400018408000000100002102000000020000000c000000300000004000000080000001000000020004010000014200000000000000002000000040020a204000000040000000000000030021220200000014000000000080100000142000000001400000030000a10000000004000000140000001000411000000000c000000000000003000000050000000a000000180000000000801010000000c00000010000000080012102000000040002840400000020000000300202200000000040080880000000050021220000000014000000300000004
  | 6, 1 => 0x6000000140000002800061000000000c000000080000000800000030000000c000084040000001000000050020220400000008000000180041100001082020000001000010800008410000000002000000040000001800000010000000a00000000004288100000005000042000000000c00000000010810000200200000000140000002000000040021220400000008002008080000004001022000000000000000008000000300000000000000100000002000851000020a20000028404000000100000003001002040000000c0000003000000060000000c000284080000000000401020000000800000014000000080081100
  | 6, 2 => 0x80000001000000028008110200000006004104000000001000000040000c2000000840000000010000000400000004000484040000001800061010020a20000000014004208100000003000000020000000400000028000000400000006000000080000000000000030000000400104400000000180000005000000000000000000090800000000300000008000000040001080800000050008020400420404000000080012100000000060040040400000018000000400000008000000000000001800000000000000c0000001000050810008110100024200000184000000001800021000001420200008400000308100000005
  | 6, 3 => 0x10002420400410404004288000104100000000060000000c00090808000210100000006000000080000001800000010000c204000000100000000000000040000000400424400000000100000001000000060000000c000308080000002000000060000000c000000180000002000000060010440800000030000000500000002002004000005080000000040000420400008404000000080000003002102040000000c0080081000021010002420200100400008088000000002
  | 7, 0 => 0x80000000000000000000000000000000000000000000000000000080000000800000000000000200000000000000080000000000000020000000400000000000000000000000000000000000000800000010000000200000000000000080000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def NN : Nat → Nat
  | 2 => 3
  | 3 => 10
  | 4 => 11
  | 5 => 10
  | 6 => 49
  | 7 => 20
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 120
  | 6 => 241
  | 7 => 26
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 7), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 7), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 7), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 5), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 5), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 5), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 59, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 24 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 36 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 48 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 59 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 59 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 3 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 10 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 10 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 10 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 11 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 11 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 10 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 10 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → dat.check 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 49 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 49 → dat.check 6 i = true := (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_12 : ∀ i, 12 ≤ i → i < 20 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 8 12 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → dat.check 7 i = true := (range_split z7_0 z7_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 1 0 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true := z8_0
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 9 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 4 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 9 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 9 :=
  dat.lower 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction13
namespace Restriction14
def dom : Nat := 0xffff000000000000ffff0000
def goal : Nat := 0xeaa8000000000000aa880000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74566544553830327499919196160, 81, 85)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xffff00000000000000000000
def goal : Nat := 0xeaa800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f0, 12), (0xff000000ff000000ff000000ff00, 8), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction15
namespace Restriction16
def dom : Nat := 0xffff0000ffff00000000000000000000
def goal : Nat := 0xeae80000eaa800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(340277174624079928635746076935438991360, 86, 118)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction15.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0xff0000000000000000000000000000
def goal : Nat := 0xe80000000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (113, 115), (113, 117), (114, 115), (114, 118), (116, 117), (116, 118), (112, 115), (112, 117), (112, 118), (113, 119), (114, 119), (116, 119),
  (112, 119)]
def rootAt (s : Nat) : Bool := smallExcludes dom goal pairs s xs
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_2 : ∀ i, 2 ≤ i → i < 4 → rootAt i = true :=
  span_ok (by decide +kernel : span (rootAt) 2 2 = true)
private theorem rootChecked : ∀ i, 2 ≤ i → i < 4 → rootAt i = true := rootChecked_2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 4 := by
  apply certifiedLower (pairs := pairs) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro s hs hr
  have hlen := run_len hr
  change 3 ≤ s + 1 at hlen
  exact smallExcludes_sound (by decide +kernel) (by decide +kernel)
    (rootChecked s (by omega) hs) hr
end Restriction17
namespace Restriction18
def dom : Nat := 0xff00000000000000ff000000000000
def goal : Nat := 0xe800000000000000c8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1324035698926381045275276563951124480, 53, 117)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xff000000ff000000ff000000ff0000
def goal : Nat := 0xe8000000a8000000c8000000880000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1324035698926381045347052683012341760, 22, 54)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction18.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0xffff000000000000ffff000000000000
def goal : Nat := 0xeae8000000000000eac8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953138925153547608845486851159490560, 49, 57)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction18.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0xcccccccc00000000cccccccc
def goal : Nat := 0xc888c8000000000088888800
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(59654145879203835124050346176, 74, 78)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction21
namespace Restriction22
def dom : Nat := 0xffff0000ffff0000
def goal : Nat := 0xeac80000aa880000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc, 14), (0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction21.lower
end Restriction22
namespace Restriction23
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeae80000eaa80000eac80000aa880000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (17, 19), (17, 25), (18, 19), (21, 23), (21, 29), (21, 85), (22, 23), (22, 54), (24, 25), (26, 27), (28, 29), (30, 31),
  (30, 62), (30, 94), (49, 51), (49, 57), (50, 51), (50, 54), (52, 54), (53, 55), (53, 61), (53, 117), (56, 57), (58, 59),
  (58, 62), (60, 61), (60, 62), (81, 83), (81, 85), (81, 89), (82, 83), (84, 85), (86, 87), (86, 94), (86, 118), (88, 89),
  (90, 91), (90, 94), (92, 93), (92, 94), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (16, 19), (16, 23), (16, 25), (16, 27), (16, 29), (16, 31), (16, 51), (16, 54),
  (16, 55), (16, 57), (16, 59), (16, 61), (16, 62), (16, 83), (16, 85), (16, 87), (16, 89), (16, 91), (16, 93), (16, 94),
  (16, 115), (16, 117), (16, 118), (16, 121), (16, 123), (16, 125), (16, 126), (17, 127), (18, 127), (21, 127), (22, 127), (24, 127),
  (26, 127), (28, 127), (30, 127), (49, 127), (50, 127), (52, 127), (53, 127), (56, 127), (58, 127), (60, 127), (81, 127), (82, 127),
  (84, 127), (86, 127), (88, 127), (90, 127), (92, 127), (113, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127), (16, 127)]
def dictW : Nat → Nat
  | 0 => 0x555500005555000055550000555500004444000044440000444400004444000033330000333300003333000033330000222200002222000022220000222200001111000011110000111100001111000000ff000000ff000000ff000000ff00000055000000550000005500000055000000330000003300000033000000330000
  | 1 => 0xcccc000088880000cccc000088880000cc880000cc880000cc880000cc880000bbbb0000bbbb0000bbbb0000bbbb0000aaaa0000aaaa0000aaaa0000aaaa0000aa880000aa880000aa880000aa880000888800008888000088880000888800007777000077770000777700007777000070700000707000007070000070700000
  | 2 => 0xeeee0000eeee00000000000000000000ee000000ee000000ee000000ee000000eaea0000aaaa0000eaea0000aaaa0000e0e00000e0e00000e0e00000e0e00000e0e00000e0e000000000000000000000e0e0000000000000e0e0000000000000dddd0000dddd0000dddd0000dddd0000cccc0000cccc0000cccc0000cccc0000
  | 3 => 0xff550000ff550000ff550000ff550000ff330000ff330000ff330000ff330000ff110000ff110000ff110000ff110000ff000000ff000000ff000000ff000000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000c0c0000080800000f0e00000f0e00000f0e00000f0e00000eeee0000eeee0000eeee0000eeee0000
  | 4 => 0xffff000000000000ffff000000000000ffee0000ffee0000ffee0000ffee0000ffcc0000ffcc0000ffcc0000ffcc0000ffcc0000ff880000ffcc0000ff880000ffcc0000aa880000ffcc0000aa880000ffaa0000ffaa0000ffaa0000ffaa0000ffaa0000ffaa00000000000000000000ff880000ff880000ff880000ff880000
  | 5 => 0xffff0000ffff0000cccc000088880000ffff0000ffff00000000000000000000ffff0000aaaa0000ffff0000aaaa0000ffff000088880000ffff000088880000ffff000033330000ffff000033330000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xd952a287ffffffce0c8864405008e3c787fffffff07f07f83fc0ff8c383057ffffff07807c00700c48a14682fffffff06700b83cc03b
  | 1 => 0xfdfbb7d7ffffffff8ffc7c73fc424a915500000003183741833ac4db56eaafffffffce7c8be7cc53b02044828000000007003838c03b
  | 2 => 0xfffffffffffffffffffffffffff49326660000000c60c7863c3cf8
  | 3 => 0x240110000000003180001830000208105000000003003001803a00db56eaafffffffce7c8be7cc53b02044828000000007003838c03b
  | 4 => 0x2000000000000000700000000000040000000000000000380000fdfbb7d7ffffffff8ffc7c73fc424a915500000003183741833ac4
  | 5 => 0x26ac000000000031f3778000000208105000000003003001803a0002044828000000007003838c03b0020446000000000007003838f8
  | 6 => 0x49326660000000c60c7863c3cf849300000000000c60c78000000041224660000000c00c706383cf826ad5d7800000031f3779bbfaff
  | 7 => 0xfdfbb7d7ffffffff8ffc7c73fc4fbd7efaffffffffe7f8bffcff3bf9d3a787fffffffe0f887c43f0071c38780000000f80f807c03f00
  | 8 => 0x74039000000000f980007c3000073c7cfa8000000f87f83ff8ff3b73c40000000000f87f83800000071c38780000000f80f807c03f00
  | 9 => 0x7e03f800000000fff0007ffc00077efdff8000000f9fff7ffbffff75eb97d0000000f98ff47c33fc475c39780000000f98f807c33f00
  | 10 => 0x7ffc0000000000ffffff80000007e07f828000000fff003fffc03b7e03f800000000fff0007ffc000ff57faaffffffffffc8bfffc53b
  | 11 => 0x7ffd1000000000ffffff9830000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x70e1c307b05d82f40ed000000004000800500400060080000000002040000220090200020
  | 1 => 0x4481080a50a60506308000000004481080a50a60506308000000002a54a144a648b270853200000002a54a144a648b2708532
  | 2 => 0xfffffffb97af7f58d596ad9cf5ffffffff912a56b1091148894a4d00000006ed5a94ef6eeb776b5b2000000066c5890e72e6973634b0
  | 3 => 0xfffffffd52b5ebb59154d8f5acdfffffffd1ab56bb09b34d897a4dfffffffbb7ef7f5af59faf9cf7ffffffffbb7ef7f5af59faf9cf7f
  | 4 => 0xfffffffe6cc000e72e790202020fffffffe601980e7204073e1080fffffffd5ab5ebb59b74d8f7acdfffffffd5ab5ebb59b74d8f7acd
  | 5 => 0xffffffffffe000ffffff8202020ffffffff8f1e3cf84fa27d0bf12fffffffff7fffffff5dffffdffffffffffe6cd9b2e72e7973e3cf8
  | 6 => 0xfffffffe6cd9b2e72e7973e3cf8fffffffe6cd1a2e72e7952e38e8fffffffe6cd9b2e72e7973e3cf8fffffffffffffffffffffffffff
  | 7 => 0xffffffffcf1ebcfd4fe27d6bf92ffffffffaf5e3cfa6fab7f0bf32ffffffff8f1e3cf84fa27d0bf12ffffffff8f1e3cf84fa27d0bf12
  | 8 => 0xffffffffd7bffffdd5d6fdfdfdfffffffffbfff7ffaffbfff9ff7fffffffffbfe000faffbf8202020ffffffff9fbf7ff8dfb6fd9ff5f
  | 9 => 0xfffffffff01fc0fff0407ffd080fffffffffffffffffffffffffffffffffffdfbffffddff6fdfffdfffffffffdfbffffddff6fdfffdf
  | 10 => 0xffffffffffe000ffffff8202020fffffffff7fffffff5dffffdffffffffffff2bfebfff154fffdacdfffffffff55fd4fff4cb7ffd5b2
  | 11 => 0xfffffffffff5ebffffffdaf7aed
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x7154d0491a40c4
  | 4, 0 => 0xadc50f316b9e050c5713490316b9d650a59e16d02d6b9dc50b5b246d0315c6d73cc5
  | 5, 0 => 0xae759440c6ae771b60b6ae781b60a69dc6d85ca6ae46d03cc6aa171b40c6ae771430a6ae789b40b6ae371b40c6ae771850a6adc6d83cc6ae971b60a6aea71b60a6ae781b60c69dc5d440c6ae771940c6ae775b40c6ae76d858a69dc51340c6ae981b40c69e585b40c6ae795c50c6aea81b40c6ae77103086a9c6d740c69db5d640c6ae795b38c6aea71440c6
  | 6, 0 => 0x2b9e06d031809dc6d740c6ae771b40e31eb9dc6d030b702b9db40709ab9db61640c7ae771b61029eb9e06d030a7ae771b40d31eb9e671b40c702b9dc51031ab9dc6d0304702ba9c6cc15aba1c6d03057ae771b60c29eb9dc6d140c7ae771b40c0dc0aea71b4076ae971b40c29eb9dc6d0306702ba9b40c09809e171b40c6aea71b40c29ebaa271b40c7aea71b40c15eb9dc6d03007ae771b40c25e771b61740c79e285c6d031eb9df71b40c7ae781c6d031eb9de71b40c7
  | 6, 1 => 0xae771b40c05eb9e571b60c702b9dc6d829ab9dc61440c702b9dc6c71580ae76cc142602b71b40f31aba9c6d0307702ba1c6cc15aba9c6d840c7aea95c6d031eb9e589b40c7
  | 7, 0 => 0x2b9dc6cc1580ae771b407602b9db40c09ab9dc6d030a7ae789c6d031eb9dc6d0305702ba9c6d031ab9dc6d03077ae771b61031eb9e571b40c7
  | 8, 0 => 0xae771b40c6
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x1169d4d307bcb323
  | 4, 0 => 0xd3fbadcfbe826467a4521b94a0e09e8535f82aff3248c3b605a7b3fb0263e727
  | 5, 0 => 0xecf4231ae86bef0fd1a446bbcdcd2a01ca4a42bbc20d70eab624cbcba91180dba6068aec9f64f0a98a1ed92885a7886e75858ccd74a58fc063bd833d62d2646d60e9a4a45703c9de4f95096a4dd737bc42f3f95c3f4492133db53c1b3c0bc6b639de1f611b5c5c720bece35f0b75e609
  | 6, 0 => 0xfdc30c3ff567bd6cec8e966ceb78753ee1003e93d8ed9437ca378f22c6ee5cc6c39e6dfcc1991162be7769c7b60d4f38b4be45bab0e72900ab21a01ca83e05c1a4c0cb93a3174e7395a0d1fc91765d6d8d9907e28bd273e7827eefa8801c4edc7b61c4b26cb0a98c6c47f724636e543d5b9ba6e74734fc0e45799f204359bc503f2251b239167a893557a37f3526c6c6247400421fc8264b1fbdc34719e0ae96159db583115e33c410b8a4e20aae3053
  | 7, 0 => 0xf26ace51be3e05adb62b5b51ac60ad1eac2fd0659b7d09e1589f8bcc3df7666538a21b0135807366
  | 8, 0 => 0xcfa8956b
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x8b9a8704898c6b73
  | 5, 0 => 0xd6be88a2d1d426d0d0b7bc4bcfecbee6cfa8956bce2a4e5dca311a19c8d64e11c8ab757ec69c8d01c314bf3ebe12da5abc5add68bc00178eb4be45bab235319db0c29d1fae24e45fa979ed4ba94d3ccea6afaec2a2e00155a1fd4a4ea0dc3516a07828459cbeaf2d9981db6998d9959491a45f8188d4fad1855b249784bafdfe84596426826b6cee81b740a67c2391617499025d6d5a78f46bdba8b2656942b1620c6a5c5f60395c5a8b97a159497588589f8bcc540333964d453a574c7f628c4c51b1774b1d9f6249e6eff446921792445340af407c23f537717544324204782e8a99a422bb46ef148160c51213ea9d10aa440b0ba20ccb09b7ced108880cfd
  | 5, 1 => 0xf6e36b48eba0eccadb06b9d1
  | 6, 0 => 0x6d5a78f46b57b44d6a90906f68c1876d687fdf596782d3a76565e8885d9d8f445befe9365a8f8d29566bce1953de769e5366afe7522de95c4f80656f4dd300a24b54058b49f68550495cc415482f11ef480f95284642d24445c056464189575841587a9f4132070b3fdf57b03df766653da596a03d1d0b143bf5a8133bc4cb5a3a1dc8dd393ea90935d822fd35cbebb2353e449e3496633331d68e2b30a5b41b307baae12fb9fe4a2ec37e512e502a012b1204d627aacb1021bac3111e0120b81b539ccb1a5dae53190653ed15ee765c1340f26f1250f81a1225ba790c23c8290bf2eb700a265eef09df7847094e5f0a07441b0a04dbb4f0040935cd01d8795e
  | 6, 1 => 0xedfd7554edc83606eba20bfcea6c402ee9ad79e2e1fa5474e141ded1de8bdd46de8417b6dba949eeda5a398fd6e72c01d3bd75f4d320109fd3031cfacfa8956bcdcac53bcd8c615acba1d0b0caa91da0c85a23afc83715f6c802d2f7c696e1f6c5156e5bc404fa9ec23c6dadc2188f7dc0676b24bfc5b081bf98b868ba7bb932b7da9a1cb5e2c7abb3fd44ccadcd8bd0aab1b972a7b0cd67a7719d75a5bae174a1bab023a12cd959a0dc3516a04fc5c19df378f99dba81709bd9b6d89b7d09e19b1cb0da9865360c9775080c9618280595438e718f625db08793788b874afb4f81ffc9468147c06480af2ef880526c497cdc9e1275ee80797500b315731c419b
  | 6, 2 => 0xff6be3d7fe33a901fd463b17fb4024ecf74efe0ff2bfe1f8f2bc500cf1e581c0f080f998ee4e1997
  | 7, 0 => 0xfe5404eeecf78a18dc6ef227d4a698e3cfa8956bcae7803dbf381b8eb83b10aaac5ed09eac474e3da8df97caa784b480a5c0cc0a8e412908895a01b9805768a97c8cf0b479df6cc778e182fd7674ed7672f4d2be6a1bbd5f678a033764d13fa55f3d90605163432e3f0bdc963d852d2f3d535d983b0e043d2f6bb0762cbe2c892bfaa42a2460cc0d1e7aa71414fc82981225ba79
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x28860901d10c1203
  | 5, 0 => 0xa88804054430480292201000000000100000001481048040000002000c1103a818240200404408006088190440201a48804000000000e922010000000001000000020000000400000020010010300000003444048080060881800000040000000a00000014000000154081200a21824020000001400000025344020000000005501048048220100104402010018220000000004000000280000000000000094430480082201010000000200000003481048068880901001001032088040000000002922010000000001a6880403501048040000002d10c12000000000b4d10080a922010052041201a80824014c104806886090190440200
  | 5, 1 => 0xc000000200000003
  | 6, 0 => 0x200000000000000280000004000000040000001000608800010110200004202000000040000001000c1100000042000001840000030808000210100014200000000080000001801011020000000200018400000708080040100001022000030440c00000018000210000000004002144000020080800c11010000000600000008006288080002100001822000000001000608800000610000182200000000000000002000000050000c2020000000c000000200002100000042020010040800000018000a1000001c2020040440800000018004010000102200001044040000000800c11000000000000000010004288000101102
  | 6, 1 => 0x800304400000000000000004001822000001840800000008000000400000006000084040080881000000000000000600008400000000100000000000822000000840400030800008510000080200001044040060881800411000018a202004044080000002000000030018a202000000100000001800000010000000a00000010002008000002102000000080000000400608800000e1020000000800000004000000200000004001822000000840000000018000610000182206001044000001080000000030010a200000284000003080001011020000c202001004000000000000000030000000800304400000000180000000
  | 6, 2 => 0x60880000000040000000a000184000000001000000050000000a00204400008088100000001
  | 7, 0 => 0x2000000000000000000000010000000000000000000000080000001800000010000000000000000000000000000001000000020000000800000000000000000000002000000080000000000000000000000200000008000000000000001000000040000000c00000008000000100000004000000000000000800000010000000200000000000000000000003
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def NN : Nat → Nat
  | 3 => 2
  | 4 => 8
  | 5 => 28
  | 6 => 44
  | 7 => 10
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 2
  | 5 => 67
  | 6 => 138
  | 7 => 37
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 7), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 7), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 7), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 6), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 6), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 45, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 24 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 36 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 45 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 9 36 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 45 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 2 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 8 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 8 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 28 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 4 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 28 → dat.check 5 i = true := (range_split z5_0 (range_split z5_12 z5_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_36 : ∀ i, 36 ≤ i → i < 44 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 8 36 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 44 → dat.check 6 i = true := (range_split (range_split z6_0 z6_12) (range_split z6_24 z6_36))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 10 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 10 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 10 → dat.check 7 i = true := z7_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 1 0 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true := z8_0
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 9 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 4 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 9 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 9 :=
  dat.lower 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction23
namespace Restriction24
def dom : Nat := 0xff00ff0000000000ff00ff00000000
def goal : Nat := 0xe800000000000000c8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1324035698926381045347052683012341760, 35, 51)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction18.lower)
end Restriction24
namespace Restriction25
def dom : Nat := 0xff00ff000000000000000000000000
def goal : Nat := 0xe80000000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(1324035698926381045275276563951124480, 99, 115)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Restriction25
namespace Restriction26
def dom : Nat := 0xffffffff000000000000000000000000
def goal : Nat := 0xeae8ea00000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(338958310939602478766428906920565800960, 97, 105)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction25.lower)
end Restriction26
namespace Restriction27
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeac8aa0000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f0, 28)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction9.lower
end Restriction27
namespace Restriction28
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeae8ea0000000000eac8aa0000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (33, 41), (35, 43), (35, 51), (37, 45), (38, 54), (39, 47), (39, 55), (40, 41), (42, 43), (44, 45), (46, 47), (46, 62),
  (46, 110), (49, 51), (49, 57), (50, 51), (50, 54), (52, 54), (53, 55), (53, 61), (53, 117), (56, 57), (58, 59), (58, 62),
  (60, 61), (60, 62), (97, 105), (99, 107), (99, 115), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (104, 105),
  (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (32, 41), (32, 43), (32, 45), (32, 47), (32, 51), (32, 54), (32, 55), (32, 57),
  (32, 59), (32, 61), (32, 62), (32, 105), (32, 107), (32, 109), (32, 110), (32, 111), (32, 115), (32, 117), (32, 118), (32, 119),
  (32, 121), (32, 123), (32, 125), (32, 126), (33, 127), (35, 127), (37, 127), (38, 127), (39, 127), (40, 127), (42, 127), (44, 127),
  (46, 127), (49, 127), (50, 127), (52, 127), (53, 127), (56, 127), (58, 127), (60, 127), (97, 127), (99, 127), (101, 127), (102, 127),
  (103, 127), (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127), (32, 127)]
def dictW : Nat → Nat
  | 0 => 0x55550000000000005555000000000000444444440000000044444444000000003333ffff000000003333ffff000000003333333300000000333333330000000000ff00ff0000000000ff00ff00000000005500550000000000550055000000000000ffff000000000000ffff000000000000000000000000ffffffff00000000
  | 1 => 0xaaaa000000000000aaaa000000000000aa88aa8800000000aa88aa8800000000888888880000000088888888000000008888000000000000888800000000000077777777000000007777777700000000707070700000000070707070000000005555ffff000000005555ffff0000000055555555000000005555555500000000
  | 2 => 0xe0e0e0e0000000000000000000000000cccccccc00000000cccccccc00000000cccccccc000000000000000000000000cccc000000000000cccc000000000000cc88cc8800000000cc88cc8800000000bbbbbbbb00000000bbbbbbbb00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa000000000000000000000000
  | 3 => 0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000c0c0000000000000eeeeeeee00000000eeeeeeee00000000eeeeeeee00000000aaaaaaaa00000000eeeeeeee000000000000000000000000eeeeaaaa00000000eeeeaaaa00000000eeee000000000000eeee000000000000e0e0e0e000000000e0e0e0e000000000
  | 4 => 0xffaa000000000000ffaa000000000000ff88ff8800000000ff88ff8800000000ff88ff0000000000ff88ff0000000000ff55ff5500000000ff55ff5500000000ff55ff0000000000ff55ff0000000000ff33ff3300000000ff33ff3300000000ff00ff0000000000ff00ff0000000000f8f8f8f800000000f8f8f8f800000000
  | 5 => 0xffccffcc00000000ffccffcc00000000ffccffcc00000000ff00ff0000000000ffccff0000000000ffccff0000000000ffcc000000000000ffcc000000000000ffaaffaa00000000ffaaffaa00000000ffaaffaa00000000ff00ff0000000000ffaaffaa000000000000000000000000ffaaff0000000000ffaaff0000000000
  | 6 => 0xffffffff00000000cccc000000000000ffffffff000000008888888800000000ffffffff000000000000000000000000ffffff0000000000ff00ff0000000000ffffaaaa00000000aaaaaaaa00000000ffff000000000000ffff000000000000ffff0000000000000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8e3e3c3ffffffe0fe0ff83fc0ff18203023fffffc1e006000e004207f80ffffffff8007ffe000fffc000ffffffffff0000003ffffff
  | 1 => 0x7c01d800000001ff00007c7000049211520000000c60c6030674436ffddffffffffe73ffff9f3fffeda5baa5ffffffce7c8673e6289
  | 2 => 0xffdbffdbffffffffff3cfffff3292326630000003183078c787863f7ff6ffffffffffc7ffff1cffffee8ede8ffffffff8f983e39f90
  | 3 => 0x200240000000000e000038c0000048004800000000018600001980090009000000000030c000033000000000000000000000000000
  | 4 => 0x20a482a40000006006c31803acdb6deeadfffffff39f39fcf98bbc08b890b800000003833e0e303781170000000000007067c000000
  | 5 => 0x3800000000000000fc000000049691568000000c60de630675d892d000000000018c1bcc000000120044000000003180000c18000
  | 6 => 0x26be000000000063e6ff80000004c5d585c000000c7c19f37781bc9802b0000000018f80006ef000001c111c00000000007e01c1c78
  | 7 => 0x493933380000018c18fc63c3cf0927000000000031831f800000009afabaf80000018f9bfe6efebf935f121700000031f37fc1c606f
  | 8 => 0x7dc1dbc0000001ff1f007c73f01f797ef97fffffff9fe19ff9fe25c7070f00000007c07c01f00fc0249e999e000000c60c7fb1e1e7e
  | 9 => 0x7201e400000001f0e0007f8c000e3cb87c8000003e03f86f807f99c7070f00000007c07c01f00fc07ee8ede8ffffffff8f983e39f90
  | 10 => 0x73efe7ee000001f0ffcfff8ffdee7df8780000003e1ff9ff807e01cfb80000000007c3ff3e00000039e0f3e0000000f87f803fc7f80
  | 11 => 0x75f5cbf4000001f31ff37c33fecebeb8780000003e63fe6f807e01d7072f00000007cc7c01f0cfc03a00e400000000f980003e18000
  | 12 => 0x7fc1c3c0000001ffff007c03f00fc5c485c000003ffc19f07181bdf807f000000007ff8001fff0003f000000000000fff0000000000
  | 13 => 0xfffd1000000003ffffff3060001fff80090000007fffffe0000333fff0000000000ffffffc000000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x1e00e00f60aa02f40a80000000010008014004000c00400000000007c078007d56000bd5800000000007ff0000003efefff
  | 1 => 0x10808414a0020506102000000002111082942860a0c60400000000297d47a537d769c2bd580000000522a854a64865384289
  | 2 => 0x1acdd4bdedd3cf76b532000000031998939cb878e6c68600000000427e17d287dd7418fdd80000000844420a50a182831810
  | 3 => 0xfffffffef607a0b5e08a2f9c089fffffffde6ef7d63578f5b39fbffffffff94c8ad0848b0c2252b37fffffff290150109041044a044
  | 4 => 0xffffffff53aab56136d35897acdfffffffdeeef7d6bd79f5f39fbffffffffbdddefad7af3ebe73f7ffffffff7bb8005af5e7c100000
  | 5 => 0xffffffff9dc001ce5cfc0202001fffffffeb755ead66de6b1ef5dbfffffffd6e8005acdbcc0008007fffffffad0570b590512c7a854
  | 6 => 0xfffffffffff001ffffff8202001fffffffffeffffffd7dffffbffffffffffff83f87ff82a9fff42a7fffffffcee66ce72e7e39f1e78
  | 7 => 0xffffffff9dccd9ce5cfc73e3cf1ffffffff3b91839cb9f8a5c6143fffffffffffffffffffffffffffffffffffffbdfffffffd7cf7ef
  | 8 => 0xffffffffe9ff5ffa9f75fd6bf77ffffffffcbfe3fe9bebbfe17eafffffffff87fc7fc27d57f42fd5ffffffffeff77ef7bf7fbdfbf7e
  | 9 => 0xfffffffff60fa1f5e08a7f9d089ffffffffe7ff7fe37faffb3ffbfffffffffcffeffc6ff5ff67ff7fffffffff4ffaffd4fbafeb5fbb
  | 10 => 0xfffffffff7ffbff5ffdfff9ffdfffffffffeffe3febffbffe17eafffffffffdfc007d7ff7e0808007ffffffffbffdffaffefffcffef
  | 11 => 0xfffffffffbfffffbbff7fdffffffffffffff7fe3ff77feffa17eafffffffffefffffeeffdff7fffffffffffffd07f0fdd0513efe854
  | 12 => 0xffffffffffff1fffffffff0bf57fffffffffeef7fffd7df5f39fbffffffffff83f87ff82a9fff42a7fffffffff0000fff0550100000
  | 13 => 0x1fffffffffff5c3ffffffb5ee153ffffffffffcad7fffffe2a5ab37ffffffffff800ffffffc101000
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x34c6d6115d718607571b5e5915
  | 5, 0 => 0xc616175916d7185f74d6d3185844d6d3195f5916c617965116d318585116d31b5f7516d217da58f6c617db5116db1b5f5916d318df5916d3185644a6
  | 6, 0 => 0xd3185f59125f4c617d64477d3185f59139c0d217d11016d3085f59445f4c6d85f5917d32c617d645c0d1f5910c16d31b217d645f4c617dd44d703485f6564580d217d62016034c5f4440d80d3185f2046d3185f75445c0d317d62036c6ba617d645f4c617d64917d318a17d645c085f5910406d319217d645f4c617d644b7d3185f59131f4c6885f591703185f44401b4c617d644270317d644301b6c617d65117d33c617d645c0c617d62006d319a17d645f4c6e85f5917
  | 6, 1 => 0x34c617da5917031a617d645b4c617d64467034c617dd35b4c6a85f5917d217d65113dc0d31b5f5916d3185f59115f4c617d95917034c6161645b4c617dc5917d3185f59345f4c6785f5917d3185f55445f4c6d7d6511703185f6d645b5c617d644d7
  | 7, 0 => 0xd3185f59545c0c617d64406d3185f59135f4c6f85f5917d3185f59121f4c617d65117d3185f75645f4c617d64507d3185f5913dc0d217d64416d31ae17d645f4c617d64447034c617d11180d317d64436d31c217d645c0d3185f5886
  | 8, 0 => 0xd3185f5916
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0xf78fd70ec43d28ba13cb6e13
  | 5, 0 => 0xfc409a44e9615275d6689962d1435f0dcee17170b2a5da6bafd5edd2a27b572891d641b45c67fff257d9a22e18f8fa0e
  | 6, 0 => 0xf705e969f34f654aefaf99b9ecd2362fe7590d47e49803dcdc3018c9dbdaf687d935651fd8ce30acd8b2f9c3d26dd2e8cc292a59cbe7bab7b8e653fcb7fe97f5b797f763b75cb608a56304baa09d8f6da03bdded9edd128a9e8da3a49417ac69940c3b55929818ef8eaeb0268c1424e1830b2e7d7f297c2d6e286f556aebf12f61f8ccbd61ea4e0f5d64167349cf3cfa456a31b43ef1b8f8384f1a1532f6e0b030b204d93087728c2eab5df92457cff4177e034f16b6795a1356c31c11aac323002688e5
  | 7, 0 => 0xf21010f8c822d3a3bb08db1db0082ee7a7a04a6397461c2691144770900c449e550308e737d73f04292ac9b825d3115022f47fdc16c4dd440f48179505c3d06c
  | 8, 0 => 0xba8fe0f3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xe4bb6d78e1f58add
  | 5, 0 => 0xf57048fbf3b27a28f34f654af341f159ea40ed31de024a8bdc3018c9d683eea5d3a044bed266ea7fd0f94de4d07ff94ccede9774cec05004cb67ed2cc970063bc827069ec27a30f2c057307ebe567a1dba8fe0f3b97f5897b7fe97f5a9f943a4a96c1139a78268b49c95c38398d32c6c9273cda88ea395d38dc0004f8c862e668c1424e18523d82a82862620776956db76d0e121703b3c966fdb79656f6966ad6e80ecfc6bbc70986ae5f6905f4629c052b7bbf44b76cc42440a63ed425ebe803eb88a0a3e95247f3bf333d43826581d2eee9a222d57ff572c61477726f40b5a23e3a3eb0b1085e8
  | 6, 0 => 0x753b5f2574d8460474955bf474335c53732eda756ec621686eb3081d6e0f5a166ca9e2366ab693a76a720b9f696f06ca68bb60c367d8023363a1519562988b5e611b6f955d0c603f5ccf6fc85b4adcf858fbee485449f3d351a3f4524ece9cde4ce824914c0889d54a3aae7f49cb1aa94992bee946940634450acf6a43cfd3314039db873bcd63ee3b555e7e3ac7c81c392a209c356b34db3303322332a2e8072bb750ad287578d626e501e026c2ecaf25d311501bfe56b91a4162ba1a3f1ecd1953233711c80ed310a29b5f0f6349030e97636a0d51e16d0d0947820a0d000d09fa290507512f350728b395072719b9071b979105ee353c056597f303afae04
  | 6, 1 => 0xe066f19cdac2610cd923722bd922681fd63728add330ab63cfb154b8cef96d1bcc31e2f9ca56ebf2c440b303bf09cfc1becec5fdbaf2f5d1ba8fe0f3b811106bb745ad36b71efd39b52b9edcb4c623f2b2022089b1debafeaffea9a2af529729ad20182eab6fee9ca928bfdba9052d8ca7a04a63a7100393a6ac874aa2a24f87a20d68ad9f2ff2d29bb856859bae2c8b9a175040997e2075997cf4e19904c33c98f132b798581aeb97545e3a969e636d965dab8c95e4b162950ea796942f469c9242a45e91f9ee3e8fde6e568f035d578e82fe728d576eb58bc762188838f1e685d9a3b384f87f4283ae03f07e9303417d5080ac7b6d33db7abee6d4770d1121
  | 6, 2 => 0xfcc18ecffcac44e6faebf4f9fa41586cf7093731f579c4a0f4c6c3cff3760d3cf36f2f4af1e2c537efb0c7a3e9eae821e532ba34e1ca837b
  | 7, 0 => 0xd92d7c52d922681fd40c56a0d00fc450cd4891edc81ff03ec00b9db5bb114368ba8fe0f3b09211dea6e5ab919eb6f8a89abdb23589c414e38920ad4484f87f4267743c3c666231c8620e363f5d0c603f5bdc141a5bb345d65984793133a0854432e3d0e3283aa9202069aead004b94bc
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x29082901000c4101
  | 5, 0 => 0x1801001010000000a0000000c0000002000000050018a2040031040400868810000000420880400000000140000001000c510200000008000000008220100000c0101a4988400000000100000000524c420000000008000000040000000800000030018a20400000016a220100000000050000000a003144080000002000c41010000000a00000014000000153041200000000000000000c0000002000000020000000400000014000000180000001000000060000000c000000100104105a4988400000000100000002001051020000000a00400404000000180000004
  | 6, 0 => 0x8220000000000006208000000005000000000000000c000000200000005000000080000000c000000080012100000000080000000c000000100000004000000040000000c00000008000000200000002000000080000000000000010000000a0000000c0020880000000050000000a0000001400000028000000400188202000000040000001800000030018020000000008000000280000005000000060000000c0000001000000000000000800038400000000100000001000000040000000400000018000000400000008002044000000000000851000000c200000000000000001000c51020000c20000000000000000200000003
  | 6, 1 => 0x102200000000000007080000000010000000a000000100000001800c41000000000400000014000308000000001000000080000000400000000000a100001802000000000c0000001800c01000000000400000014000000100000004000000040000001000600808000000200004200000084000000002800000010000000a001004000000002800000020000000600000008000000080000003000000060010040000000000000000100080200000000000000000800851000000000400000004000000180000005000000080021440000010800000000500000006000000080000002000000050000000200310400000108000000000
  | 6, 2 => 0x180000001000142000000000800620800000000000000008001004000000002800000030000000800008400000000280000004
  | 7, 0 => 0x4000000100000003000000000000000c00000000000000000000000000000040000000000000000000000000000004000000180000002000000000000000400000000000000300000000000000080000001000000000000000000000004000000100000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 4 => 34
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def NN : Nat → Nat
  | 4 => 3
  | 5 => 12
  | 6 => 49
  | 7 => 16
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 2
  | 5 => 58
  | 6 => 142
  | 7 => 28
  | _ => 0
def facts : List SliceFact := [(Restriction3.dom, Restriction3.roots, Restriction3.goal, 7), (Restriction24.dom, Restriction24.roots, Restriction24.goal, 6), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 6), (Restriction26.dom, Restriction26.roots, Restriction26.goal, 6), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 5), (Restriction27.dom, Restriction27.roots, Restriction27.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 55, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction26.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction27.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 24 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 36 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 48 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 55 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 7 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 55 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 3 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → dat.check 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 49 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 49 → dat.check 6 i = true := (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_12 : ∀ i, 12 ≤ i → i < 16 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 4 12 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 16 → dat.check 7 i = true := (range_split z7_0 z7_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 1 0 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true := z8_0
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 9 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 4 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 9 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 9 :=
  dat.lower 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction28
namespace Restriction29
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeaa8ea0000000000aa88aa00
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74567682349004793905062932720, 74, 78)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction29
namespace Restriction30
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeae8ea00eaa8ea000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(340277174703306882224190799899808235520, 67, 83)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction30
namespace Restriction31
def dom : Nat := 0xcccccccccccccccc
def goal : Nat := 0xc8c8880088888800
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction21.lower
end Restriction31
namespace Restriction32
def dom : Nat := 0xcccccccccccccccc0000000000000000
def goal : Nat := 0xc8c8c800c888c8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction11.lower
end Restriction32
namespace Restriction33
def dom : Nat := 0xcccccccccccccccccccccccccccccccc
def goal : Nat := 0xc8c8c800c888c800c8c8880088888800
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (3, 11), (3, 19), (7, 15), (7, 23), (10, 11), (14, 15), (14, 78), (18, 19), (22, 23), (22, 54), (26, 27), (30, 31),
  (30, 62), (30, 94), (35, 43), (35, 51), (38, 54), (39, 47), (39, 55), (42, 43), (46, 47), (46, 62), (46, 110), (50, 51),
  (50, 54), (58, 59), (58, 62), (67, 75), (67, 83), (70, 78), (71, 79), (71, 87), (74, 75), (74, 78), (82, 83), (86, 87),
  (86, 94), (86, 118), (90, 91), (90, 94), (99, 107), (99, 115), (102, 110), (102, 118), (103, 111), (103, 119), (106, 107), (106, 110),
  (114, 115), (114, 118), (122, 123), (122, 126), (2, 11), (2, 15), (2, 19), (2, 23), (2, 27), (2, 31), (2, 43), (2, 47),
  (2, 51), (2, 54), (2, 55), (2, 59), (2, 62), (2, 75), (2, 78), (2, 79), (2, 83), (2, 87), (2, 91), (2, 94),
  (2, 107), (2, 110), (2, 111), (2, 115), (2, 118), (2, 119), (2, 123), (2, 126), (3, 127), (7, 127), (10, 127), (14, 127),
  (18, 127), (22, 127), (26, 127), (30, 127), (35, 127), (38, 127), (39, 127), (42, 127), (46, 127), (50, 127), (58, 127), (67, 127),
  (70, 127), (71, 127), (74, 127), (82, 127), (86, 127), (90, 127), (99, 127), (102, 127), (103, 127), (106, 127), (114, 127), (122, 127),
  (2, 127)]
def dictW : Nat → Nat
  | 0 => 0xcccccccccccccccc0000000000000000cccccccc00000000cccccccc00000000cccc0000cccc0000cccc0000cccc0000cc00cc00cc00cc00cc00cc00cc00cc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c088888888888888888888888888888888
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x61c307800000007807e03c01fc02891633000000033030c19e0f1c03262d54000000007871c0ee76d81428503000000003300d806c00f
  | 1 => 0x1fff00000000001ffffff0000000fc07f000000000fff0007ffc000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffffffffc78f9e7957e4bd2dfc57fffffff1f3e3cf3574db9e9f1d7fffffff6d5ad5557975caee76d9fffffff6d7adff5734dda9ecdbf
  | 1 => 0x3ffffffffffc001ffffff0804081fffffffff01fc0fff2007ffd200
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 6, 0 => 0x2c6886
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 6, 0 => 0xf6deb6b
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0xfe9be8b1fad13800ecbd2b39e945952a6154692449696c2537fbbf410f6deb6b
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x1518
  | _, _ => 0
def widthAt : Nat → Nat
  | 6 => 22
  | _ => 0
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 8
  | _ => 0
def facts : List SliceFact := [(Restriction5.dom, Restriction5.roots, Restriction5.goal, 5), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 5), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 5), (Restriction31.dom, Restriction31.roots, Restriction31.goal, 5), (Restriction32.dom, Restriction32.roots, Restriction32.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 6, 3, 128, widthAt, 3, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction31.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction32.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 6 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 6 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true := z6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z6 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 2 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 7 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction33
namespace Restriction34
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal : Nat := 0xe8000000a8000000c8000000880000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1324035699234657129348783122579128320, 3, 19)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Restriction34
namespace Restriction35
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeac8aa00aa88aa00
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(14757395258967641292, 17, 19)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction31.lower)
end Restriction35
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeae8ea00eaa8ea00eac8aa00aa88aa00
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 9), (3, 11), (3, 19), (5, 13), (7, 15), (7, 23), (8, 9), (10, 11), (12, 13), (14, 15), (14, 78), (17, 19),
  (17, 25), (18, 19), (21, 23), (21, 29), (21, 85), (22, 23), (22, 54), (24, 25), (26, 27), (28, 29), (30, 31), (30, 62),
  (30, 94), (33, 41), (35, 43), (35, 51), (37, 45), (38, 54), (39, 47), (39, 55), (40, 41), (42, 43), (44, 45), (46, 47),
  (46, 62), (46, 110), (49, 51), (49, 57), (50, 51), (50, 54), (52, 54), (53, 55), (53, 61), (53, 117), (56, 57), (58, 59),
  (58, 62), (60, 61), (60, 62), (65, 73), (67, 75), (67, 83), (69, 77), (69, 85), (70, 78), (71, 79), (71, 87), (72, 73),
  (74, 75), (74, 78), (76, 77), (76, 78), (81, 83), (81, 85), (81, 89), (82, 83), (84, 85), (86, 87), (86, 94), (86, 118),
  (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (97, 105), (99, 107), (99, 115), (101, 109), (101, 117), (102, 110), (102, 118),
  (103, 111), (103, 119), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118),
  (116, 117), (116, 118), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126), (0, 9), (0, 11), (0, 13), (0, 15), (0, 19),
  (0, 23), (0, 25), (0, 27), (0, 29), (0, 31), (0, 41), (0, 43), (0, 45), (0, 47), (0, 51), (0, 54), (0, 55),
  (0, 57), (0, 59), (0, 61), (0, 62), (0, 73), (0, 75), (0, 77), (0, 78), (0, 79), (0, 83), (0, 85), (0, 87),
  (0, 89), (0, 91), (0, 93), (0, 94), (0, 105), (0, 107), (0, 109), (0, 110), (0, 111), (0, 115), (0, 117), (0, 118),
  (0, 119), (0, 121), (0, 123), (0, 125), (0, 126), (1, 127), (3, 127), (5, 127), (7, 127), (8, 127), (10, 127), (12, 127),
  (14, 127), (17, 127), (18, 127), (21, 127), (22, 127), (24, 127), (26, 127), (28, 127), (30, 127), (33, 127), (35, 127), (37, 127),
  (38, 127), (39, 127), (40, 127), (42, 127), (44, 127), (46, 127), (49, 127), (50, 127), (52, 127), (53, 127), (56, 127), (58, 127),
  (60, 127), (65, 127), (67, 127), (69, 127), (70, 127), (71, 127), (72, 127), (74, 127), (76, 127), (81, 127), (82, 127), (84, 127),
  (86, 127), (88, 127), (90, 127), (92, 127), (97, 127), (99, 127), (101, 127), (102, 127), (103, 127), (104, 127), (106, 127), (108, 127),
  (113, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0x7700770077007700770077007700770055005500550055ffffffffffffffff00550055005500555555555555555555005500550055005500ff00ff00ff00ff0055005500550055005500550055005500440044004400440044004400440044003300330033003300ff00ff00ff00ff0000000000000000ffffffffffffffff
  | 1 => 0x111111111111111155555555555555550f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000ee00ee00ee00ee00ee00ee00ee00ee00cc00cc00cc00cc00cc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa00880088008800880088008800880088
  | 2 => 0x333333333333333333333333333333332222222222222222aaaaaaaaaaaaaaaa1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f115511551155115511551155115511551111ffff5555ffff1111ffff5555ffff1111ffff1111ffff1111ffff1111ffff111111115555555511111111555555551111111111111111ffffffffffffffff
  | 3 => 0x5544554455445544554455445544554455005500550055005500550055005500507050705070507050705070507050704444444444444444cccccccccccccccc4444444444444444444444444444444444444444000000004444444400000000337733773377337733773377337733773333333333333333ffffffffffffffff
  | 4 => 0x707070707070707000000000000000007070707000000000707070700000000066666666666666666666666666666666557755775577557755775577557755775555555555555555ffffffffffffffff555555555555555555555555555555555555555555555555000000000000000055555555000000005555555500000000
  | 5 => 0x8888888888888888888888888888888888888888888888880000000000000000888800008888000088880000888800008800880088008800880088008800880077777777777777777777777777777777777777777777777700000000000000007777777700000000777777770000000070707070707070707070707070707070
  | 6 => 0xaa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa00aa00aa00aa00aa55aa55aa55aa55aa55aa55aa55aa55aa22aa22aa22aa22aa22aa22aa22aa22aa00aa00aa00aa00ffffffffffffffffaa00aa00aa00aa00aa00aa00aa00aa00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a08888888888888888ffffffffffffffff
  | 7 => 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb3333333333333333bb33bb33bb33bb33bb33bb33bb33bb33aaffaaffaaffaaffaaaaaaaaaaaaaaaaaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000aaaa0000aaaa0000aaaa0000aaaa0000
  | 8 => 0xcc88cc88cc88cc88cc00cc00cc00cc00cc88cc88cc88cc888888888888888888cc44cc44cc44cc44cc44cc44cc44cc44cc00cc00cc00cc00cc00cc00cc00cc00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c888888888c8c8c8c888888888c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000c0c0c0c000000000
  | 9 => 0xcccccccccc88cc88cccccccc88888888cccccccc88888888cccccccc88888888cccccccc00000000cccccccc00000000cccccc00cc88cc00cccccc00cc88cc00ccccc0c0c8c8c0c0ccccc0c0c8c8c0c0cccc0000cccc0000cccc0000cccc0000cccc000088880000cccc000088880000cc88cc88cc88cc88cc88cc88cc88cc88
  | 10 => 0xdddddddddddddddd5555555555555555dd55dd55dd55dd55dd55dd55dd55dd55cceeccee00aa00aacceeccee00aa00aaccee000000aa0000ccee000000aa0000cccccccccccccccccccccccccccccccccccccccccccccccccccc000088880000cccccccccccccccc8888888888888888cccccccccccccccc0000000000000000
  | 11 => 0xe0e0e0e0a0a0a0a0c0c0c0c000000000e0e0e0e000000000e0e0e0e000000000e0e00000e0e00000e0e00000e0e00000e0e00000a0a00000e0e00000a0a00000e0e0000000000000e0e0000000000000e0c0e0c0a000a000e0c0e0c0a000a000e000e000e000e000e000e000e000e000dddddddddddddddddddddddddddddddd
  | 12 => 0xeaeaaaaaaaaaaaaaeaeaaaaaaaaaaaaaeaea0000aaaa0000eaea0000aaaa0000e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e88888888888888888e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0e0e0e0e0e0e0e0e00000000000000000e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0
  | 13 => 0xeeaaeeaaeeaaeeaa0000000000000000ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00aa00aa00aa00aa00ee00ee00aa00aa00ee00ee00aa00aa00ee000000ee000000ee000000ee000000ee000000aa000000ee000000aa000000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaa
  | 14 => 0xeeee0000aaaa00000000000000000000eeee000000000000eeee000000000000eecceecceecceecceecceecceecceecceecceecceecceeccaa00aa00aa00aa00eecceeccaa00aa00eecceeccaa00aa00eecc0000aa000000eecc0000aa000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaacc00cc00cc00cc00
  | 15 => 0xeeeeeeeeaaaaaaaacccccccc00000000eeeeeeeeaaaaaaaa0000000000000000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eeee0000eeee0000eeee0000eeee0000cccc0000cccc0000eeee0000eeee00000000000000000000eeee0000aaaa0000eeee0000aaaa0000eeee0000aaaa0000cccc000000000000
  | 16 => 0xf0a0f0a0f0a0f0a00000000000000000f070f070f070f070f070f070f070f070f000f000f000f000f000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
  | 17 => 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0c0c0c0c0c0c0c0c0f0e0f0e0f0a0f0a0f0e0f0e0f0a0f0a0f0e0f0e0f0a0f0a0e0e0e0e0a0a0a0a0f0e0f0e0f0a0f0a0c0c0c0c000000000f0e0f000f0e0f000f0e0f000f0e0f000f0e0f000f0a0f000f0e0f000f0a0f000f0c0f0c0f000f000c0c0c0c000000000
  | 18 => 0xf0f0f0f0f0f0f0f0e0e0e0e0a0a0a0a0f0f0f0f0f0f0f0f0e0e00000a0a00000f0f0f0f0f0f0f0f0c0c0000080800000f0f0f0f0f0f0f0f08080808080808080f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0a0f0a0f0f0f0f0a0a0a0a0f0f0f0f0f0a0f0a0f0f0f0f000000000f0f0f0f000000000f0f0f0f000000000
  | 19 => 0xfafa0000aaaa0000fafa0000aaaa0000faf8faf8faf8faf8faf8faf8faf8faf8faf0faf0faf0faf0faf0faf0faf0faf0fa00fa00fa00fa00fa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f88888888888888888f8f8f8f888888888f8f8f8f888888888f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 20 => 0xfefefefefafafafa0000000000000000fefef0f0fafaf0f0fefef0f0fafaf0f0fefef0f0fafaf0f00000000000000000fe00fe00fa00fa00fe00fe00fa00fa00fafafafafafafafafafafafafafafafafafafafafafafafaaaaaaaaaaaaaaaaafafafafafafafafa0000000000000000fafafafaaaaaaaaafafafafaaaaaaaaa
  | 21 => 0xff33ff33ff33ff333333333333333333ff33ff33ff33ff330000000000000000ff11ff11ff11ff11ff55ff55ff55ff55ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ee00ee00aa00aa00ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff000000000000000000fefefefefafafafafefefefefafafafa
  | 22 => 0xff88ff00ff88ff00ff88ff00ff88ff00ff77ff77ff77ff77ff77ff77ff77ff77ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff00ff00ff00ff00ff55ff55ff55ff555555555555555555ff55ff5500000000ff55ff5500000000ff44ff44ff44ff44ff44ff44ff44ff44ff33ff33ff33ff33ff33ff33ff33ff33
  | 23 => 0xffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000ffaa0000ffaa0000ffaa0000ffaa0000ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff00ff00ff00ff00ff88ff88ff88ff888888888888888888
  | 24 => 0xffe0ffe0ffe0ffe00000000000000000ffccffccffccffccffccffccffccffccffccffccffccffccff00ff00ff00ff00ffccffccffccffcc0000000000000000ffccffccff00ff00cccccccc00000000ffccff00ff88ff00ffccff00ff88ff00ffcc0000ff000000cccc000000000000ffbbffbbffbbffbbffbbffbbffbbffbb
  | 25 => 0xffeeff00ffaaff00ffeeff00ffaaff00ffeeff00ffaaff00eeee0000aaaa0000ffeeff00ffaaff000000000000000000ffee0000ffee0000ffee0000ffee0000ffee0000ffee0000cccc0000cccc0000ffee0000ffaa0000ffee0000ffaa0000ffee0000ffaa0000eeee0000aaaa0000ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0
  | 26 => 0xffeeffeeffeeffee0000000000000000ffeeffeeffaaffaaffeeffeeffaaffaaffeeffeeffaaffaaeeeeeeeeaaaaaaaaffeeffeeffaaffaacccccccc00000000ffeeffeeffaaffaa0000000000000000ffeeff00ffeeff00ffeeff00ffeeff00ffeeff00ffeeff00eeee0000eeee0000ffeeff00ffeeff000000000000000000
  | 27 => 0xffff000000000000ffff000000000000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00000000000000000ffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffaaffaaffaaffaaffeeffeeffeeffeeff00ff00ff00ff00ffeeffeeffeeffeeccccccccccccccccffeeffeeffeeffeeaaaaaaaaaaaaaaaa
  | 28 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000ffffffffaa88aa88ffffffffaa88aa88ffffffff88888888ffffffff88888888ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffaa0000ffff0000aaaa0000ffff0000aaaa0000ffff0000aaaa0000
  | 29 => 0xffffffffffffffffaa00aa00aa00aa00ffffffffffffffff8888888888888888ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff00cc00cc00cc00ccffffffffffffffff0055005500550055ffffffffffffffff0000000000000000ffffffffffaaffaaffffffffaaaaaaaaffffffffffaaffaaffffffff00000000
  | 30 => 0xffffffffffffffffff00ff00ff00ff00fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffeeeeeeeeaaaaaaaaffffffffffffffffeeee0000aaaa0000ffffffffffffffffee000000aa000000ffffffffffffffffcccc000088880000ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaa88aa88aa88aa88
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8c10382030202803fffffffffff07801801f002000e00400c400008205040204050000000000000003003003a004000c008018800228285051e1f0f0ffffffffffffc19c01900b80641fe07f03fc1fc0000001fffffffffffffffffff80000000000007ffffffffffff
  | 1 => 0x8e1a3c3478343c17fffffffffff07f01e41fe03907f80640ff01318207047ffffffffffffffffffe0f003003e0041ffffffffffffe3040e08ede8faf0fffffffffffc1e006007c0083e39f90ff13e046081c103c3e1e1ffffffffffff83c00c00f801003fc0fe07f83f
  | 2 => 0x63e2c7c587c3c3c0000000000001f07fc1de0ff07781fc0ff07e086850d020d05050000000000000300f303a01cc00c03b01880d808b81171217050f00000000000001c19f003837c1c606f00ec1f801200240024001400000000000000030c00006300000cc000036
  | 3 => 0xd9415283b7a3ebc3fffffffffffce0c803221900f8e7e43fc4f816d8d9b1b3319999fffffffffffe73e7039c3ce0e70f0c3860e31e38f8f1f1e1f0f0ffffffffffffc1fc1ff07f83fc1fe07f03fc1f871f1e3e000000000000000000003f83fe0ff07f8000000000000
  | 4 => 0xd9fffbfea7ffebfffffffffffffce0ffffff1fffc887ffffc4fffb3fea7fd4ffa87fffffffffffff9c1fffe443fff910fff8a01fff6507ee8a8a0faf0ffffffffffff383200ffc7c83220280ff13e06ca0a941fffffffffffffffffffe706401910c807ffffffffffff
  | 5 => 0xdb4b5696ea955557fffffffffffce7c86722f919cf98a2453b2920414082890b828780000000000000e00c801c0320e303780760ffff1f7e3eee37373fffffffffffffffe07f8ffc1fe3e3871c1ce3eea8bd515950b4a1fffffffffffe7c64c19f8c9064705202e2140
  | 6 => 0x2490a9211522aa80000000000003183180dd06203067443ac4d00492000022a40000000000000000630630000000060ce8800000037d6dfadbead5f55ffffffffffff3ff279cffe4e73fe29917fca4eda5ab4bfffffffffffffffffffe73e433917c8cfffffffffffff
  | 7 => 0x75d1eba397a3ebc000000000000f98f983fd1f20f867e43fc4f80e38387070f07878000000000001f01f007c03e01f00fc07e01f012464c8c998cccc4000000000003183078c7860e31e1e18f3e384124854908ab555540000000000018c18c06e83101833aedd626b6
  | 8 => 0xfdd1fba3fffffffffffffffffffff8f983ff1f20ffffffffffffffba3f7476f47d787fffffffffffff1f307fe3e41f1cfc87f89f01f747ee800000000000000000003fe3e60ffc7c800000000000003ee80001dbd00000000000000007fc7cc00000007c73f20000000
  | 9 => 0x491932300000000000000000000c60c1e31e1838000000000000092300004cc600000000000000018c183c00000018f0f0c00000009a6ab4d574dafa5000000000000c7cc7937798e4ddfd19ebff44ffedffdbffdbffebfffffffffffffffcf3ffff9cfffff33ffffc9
  | 10 => 0xffdbffb7ffb7ffd7fffffffffffffff9e7ffff39ffffe67ffff92ffb7ff680000000000000000001ffff3cffffe720000000000001ff68000ffed0000000000000003fffe790000003ffff99000000248c9919331999880000000000063060f18f0c1c63c3c31e7c708
  | 11 => 0x240048004800280000000000000006180000c6000019800006c0048009000000000000000000000000c3000018c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 12 => 0x80000003fffffffffffffffffff0000000000000ffffffffffffe0000000000000000000000000000000000000000000000000000000a00141014040c00000000000000019800003601c006800e01c40120025fffffffffffffffffff800030c0000637ffffffffffff
  | 13 => 0x240048004800280000000000000006180000c6000019800006c0048009000000000000000000000000c3000018c00000000000023040e080c080a00fffffffffffc1e006007c00800380100310000105020a240a0a0a00000000000003803200700c838c01201d809
  | 14 => 0x63e2c7c587c3c3c0000000000001f07fc1de0ff07781fc0ff07e045c08b890b828780000000000000e0cf801c1be0e303780760fc08b81170000000000000000000001c19f003837c0000000000000100020024000a00000000000000038000007000038c00001d800
  | 15 => 0xdb6f56deeadd557ffffffffffffce7ce7f22f9dfcf98bbc53b2ffb6deadbdd52aaaaffffffffffff9cf9cfe45f3bf9f31448a765276d2d5a5baa55555ffffffffffff39f219c8be4673e628914eca4871f1e3e242e0a1e0000000000003f83fe0ff07f838c0de01d83f
  | 16 => 0x342068046a22280000000000000007981c00e600071db8c0c6c0068009008d00050000000000000000f3000018c000e3b00000d800c0818011888880000000000000001e00700380001c70e3031800180000023000000000000000000003c000000000038e0000000
  | 17 => 0x20a4814905028280000000000003003618c006c63007403a00d004149029000900050000000000006006c31800d8c00003300000d89242a484548aaa0000000000000c60c603741880c19d10eb134010404080828141400000000000018018006003001803a01d00680
  | 18 => 0x24302061146222200000000000031807801c00e030671c38c0c604801500220055000000000000006300001ba000060c0007588000900000044000000000000000000c600000000000c18000000000105240a482a54154000000000001801b0c6003631803acdd006b6
  | 19 => 0x24b4814915680028000000000003183798c006c630675d800006c496800922ad00050000000000006306f3000018c60cebb00000d892d0000455a0000000000000000c60de60000000c19d76000000124040808a8141400000000000018c18006003001833a01d00680
  | 20 => 0x24b4a969156aaaa8000000000003183798dd06e630675dbac4d6c496952d220000000000000000006306f31ba0dcc60c000000000092d2a5a0012000a000000000000c60de63741b9800006600001b125a54b4000000000000000000018c1bcc6e83730000000000000
  | 21 => 0xfdf5fbebb7a3ebc3fffffffffffff8ff9bff1fe6f8e7e43fc4f81fba3f7476f47d787fffffffffffff1f307fe3e41f1cfc87f89f009af8117575f050f000000000000c7cdff003837cddfd7f00ec1f93000200ac000a000000000000018f80000070001bbc00001d800
  | 22 => 0x4000000000000000000000000000000007000000000000060000008c00000000000000000000f00000000000e3800000000000000010080800000000000000000000000000001c00e003007efafdf5dbf5f5f5fffffffffffffc7fcdff8ff37c73fedfe27f6
  | 23 => 0x380050046000000000000000000007e00000d800071c00000000070000088e00000000000000000000fc00000000e0e3c0000000000080010008c0000000000000000000007000001c0000e3e0000000000020000800000000000000000000000000038000001c000
  | 24 => 0x382070447232300000000000000007e01c00f807071e38f8c70007040e008c44440000000000000000fc03801f0000e3871818c000e081c000000000000000000000001f807003e0000000000000001c0028223808180000000000000003f000006c03838f001c038
  | 25 => 0x22e045c485c143c00000000000007067c00e0df07181bc03b07e04000800900028000000000000000e000001c0000e3000007600000f081e111e8c8e0000000000000001fe07003f81c1c7ee3e31f001e103c002400140000000000000003fc0e007f00000cc000036
  | 26 => 0x2000800100028000000000000003000000c000003000003a000004000000200000000000000000006000000000000600000000000008f891f131f8d8f00000000000001c1ff07383fc1c7c7fe3ef1f811f022e263e0a1e0000000000000383fe00706f838f8fe01d83f
  | 27 => 0x22ae855c0000000000000000000307367cc0e6df0000000000000410102020a050500000000000006006001800c00600e807401a00820204000000000000000000000c00c00300180000000000000010400000828000000000000000018018000000001803a00000000
  | 28 => 0x24b400011568000000000000000318379800000030675d8000000480000022000000000000000000630000000000060c00000000008aba1575357a5af000000000000c1cd9f3039b7cdc7d6fe8ef5f915742ae82814140000000000001839b3e60736f9803a01d00680
  | 29 => 0x26000400000000000000000000031f000000e00000000000000004c000002b00000000000000000063e00000000006ef000000000092d2a5a455aaaaa000000000000c60de63741b98c19d76eb135b125a54b4000000000000000000018c1bcc6e83730000000000000
  | 30 => 0x2600ac011002a8000000000000031f0000dde0003060003ac40004c015800000000000000000000063e0001bbc0000000000000000980010056000500000000000000c7c0000038000dde00000ec0013000200880000000000000000018f80000070001830000000000
  | 31 => 0x26be045d156800000000000000031f37fc00e0df30675d80000004d7c08b8000000000000000000063e6ff801c1be000000000000098b81175617050f000000000000c7c19f003837cdde06f00ec1f93005600ac015e000000000000018f80006ef0001bbc001d7f800
  | 32 => 0x26bead7d156aaaa80000000000031f37fcdde6ff30675dbac4d6c4d7d5af890b828780000000000063e6ff9bbcdfe0e303780760fc9afab5f00000000000000000000c7cdff3779bfc000000000000135f022eaebe0a1e0000000000018f9bfe00706f9bbfafe01d83f
  | 33 => 0x412902500000000000000000000c00c6630018d8000000000000092326464cc666620000000000018c183c63c30718f0f0c79f1c2104040808180c0c0000000000003003000c006003001e00f00380135f56beaebf5f5e0000000000018f9bfe6ef37f9bbfaffd7febf
  | 34 => 0x413902500460000000000000000c00c7e30018d800071c0000000820244048c0666000000000000180180063830018e0f0079f1c0104040809180c4c0000000000003003000c0060031c1e00f0e38020988100023000000000000000060063c1800c0000038e0000000
  | 35 => 0x413922724673333000000000000c00c7e31c18f8c7079e3cf8e70827244e008c44440000000000018018fc63831f0000e3871818c104e4094919cc4cc0000000000030031f8c0063631c1e78f0e39c209c8128223808180000000000060063f1800c6c03838f001c038
  | 36 => 0x493932700000000000000000000c60c7e31e18f80000000000000927204a4cce02060000000000018c18fc60031b18f0f3c00700e124e4094999c00000000000000031831f8c0063631e1e78000000249c0001333800000000000000063063f000000063c3cf0000000
  | 37 => 0x493932704470103000000000000c60c7e31e18f807071e0038070927264e080002000000000000018c18fc63c31f00e0000007000124e4c9c000000000000000000031831f8c7863e0000000000000249c9938002000100000000000063063f18f0c7c00000c0000030
  | 38 => 0x493d327a667b333800000000000c60c7fb1e18fec7879fbcf8e7c927a64f000900050000000000018c18ff63c31fc00003300000d924f0012999e000a0000000000031831fe000031b1e1e7e00001b249c9939333999980000000000063063f18f0c7c63c3cf1e7c738
  | 39 => 0x4a0004026800140000000000000c67000000e000c79800003b000927a64f4ccf66670000000000018c18ff63c31fd8f0f3f79f1cf924e4c9c999ccccc0000000000031831f8c7863e31e1e78f3e39c2080810103018180000000000006006001800c006003c01e00700
  | 40 => 0x4b3f367e6e7f373c00000000000c67c7ff1ef8ffc79f9ffcfbe7e967e6cf890b82878000000000018cf8ffe3df1fe0e303780760fd2cfcd9f0000000000000000000319f1ffc7be3fc000000000000259f022f373e0a1e00000000000633e3fe00706fe3cfcfe01d83f
  | 41 => 0x6fbf367c0000000000000000000f7ff7ff1ef8ff0000000000000de726ce6fce66e6000000000001eff8fc63df1f1efff3c79f7ce1bce4d9c00000000000000000003dff1f8c7be3e000000000000030c0810183818180000000000007807801800c007803e01e00700
  | 42 => 0x71c1c3810500000000000000000f80f803e01f003007400000000e38387000000000000000000001f01f007c03e000000000000001c7070e000000000000000000003e03e00f807c0000000000000037df9b3fbfbf9b9e000000000007bffbff8f7c7ffbffeffe7df3f
  | 43 => 0xfbcbd796ea955557ffffffffffffe7f867e2ff19cf98a2453b292f797af280000000000000000001fcff0cfc5fe320000000000003e7074e0ede8faf0fffffffffffff83e00f887c03e39f90ff13e038e0e1c1c3c1e1e0000000000007c07c01f00f807c03f01f807c0
  | 44 => 0xfdd1fba3b7a3ebc3fffffffffffff8f983ff1f20f8e7e43fc4f80fba000076f40000000000000001ff1f300000001f1cfc80000001d747ae8e5e8faf0000000000003e63e60ff47c83e19f90ff13e07de5ebcbf7cbebebfffffffffffff3fc33f17f8cffcff13f9dfc9
  | 45 => 0x71c1c3838783c3c000000000000f80f803e01f00f807e03f00f81ffb7ff6fff6fffaffffffffffffffff3cffffe73ffffccfffff27f747ee8ede8faf0fffffffffffffe3e60ffc7c83e39f90ff13e03ee8fdd1c3c1e1e0000000000007fc7cc1ff8f907c03f01f807c0
  | 46 => 0x7201c403c803d40000000000000f870003e0e000ff18003f3b000e3cb87970f9787d000000000001f01fc37c03f8df00ff37e01fd9c7970f2e1e0f0f0000000000003e03f86f807f1be01f80fc03e038f2e1e400240014000000000007c07f0df00fe300000cc000036
  | 47 => 0x73efc7dfcfdfd7fc00000000000f87fe7fe0ffdfff1ffbff3bffee7df8fbf0f07878000000000001f0ffcffc1ffbff00fc07e01f01cfbf1f71217050f000000000003e1ff9ff83ff7c1c606f00ec1fb9f7e3ee00000000000000000007c3ff3ff07fef8000000000000
  | 48 => 0x75f5c3811568000000000000000f98ff9be01f0030675d8000000eb8387072f07878000000000001f31f007c03e01f0cfc07e01f01d00700044000000000000000003e60000f800000c180000000007df7ebeff7efebfffffffffffffff3ff3ff17fefffcffdff9dfff
  | 49 => 0x71f9e3f00000000000000000000f80ffe3fc1ff80000000000000ebebd7d72fd7d7d000000000001f31ff37fa3fcdf0cffb7f89fd9d7d7afae1e0f0f0000000000003e63fe6ff47f9be01f80fc03e03afaf5f400000000000000000007cc7fcdfe8ff30000000000000
  | 50 => 0x7601ec011002a80000000000000f9f0003fde0003060003ac4000ec038807b007a80000000000001f3e0007c1c001fef0007e76001d80710056000500000000000003e7c000f838000dde00000ec0038fcf1f9e3f9f9f8000000000007c07ff1fe0ffc7f83ff1ffc7f8
  | 51 => 0x77c1c783df83d7c000000000000f9ff803e0ff00ff7fe03f3bf80ef838f02b000280000000000001f3ff007c1fe006ef0000076001df071e000000000000000000003e7fe00f83fc000000000000003b00f601ec01fe00000000000007cf8001fef0007fbc001fff800
  | 52 => 0x77ffc7dc0000000000000000000f9fffffe0ffdf0000000000000ef83df07bf07ff8000000000001f3ff007fbfe01feffc07ffff01df07be05600af00000000000003e7fe00ff7fc00dde000ebfc003be0f7c000000000000000000007cffc01feff800000000000000
  | 53 => 0x77ffeffc0000000000000000000f9ffffffdffff0000000000000efff8fbfbfffaff800000000001f3fffffc1ffbffefffffe77ffddfff1f7575f050f000000000003e7fffff83ff7cddfd7f00ec1fbbffe3ee8ab40000000000000007cffffff07fef9833aec000000
  | 54 => 0x77ffefffcfdfd7fc00000000000f9ffffffdffffff1ffbff3bffeefffdfff0f07878000000000001f3ffffffbfffff00fc07e01f01dfffbff455aaaaa000000000003e7ffffff7fffcc19d76eb135b3bfff7fe242e0a1e000000000007cffffffeffff838c0de01d83f
  | 55 => 0x7e000003f800000000000000000fff0000000000fff8000000000f3f3e7e7cfe7e7e000000000001fc1ffc7fc3ff1ff0ffc7ff1fe1e7e7cfc00000000000000000003f83ff8ff87fe00000000000003bfff7ffeffffffe000000000007cffffffeffffffbffffffffff
  | 56 => 0x7ffe0003fffc000000000000000ffffffc000000ffffffc000000fc03f807f007f80000000000001ffe0007ffc001fff0007ffe001f807100fe000500000000000003ffc000f838003ffe00000ec003f000201fc000a00000000000007ff80000070007ffc00001d800
  | 57 => 0x7ffe045ffffc143c00000000000ffffffc00e0dfffffffc03b07efffc08bffff8000000000000001ffffff801c1bfffffff8000001fff8012ffff000a000000000003ffffff000031bffffff00001b3fff0025fffe0014000000000007fffffe0000637fffffe000036
  | 58 => 0xfffffffc30202803ffffffffffffffffffffffff00e00400c4000fffffff80000000000000000001ffffffffffffe0000000000001ffff1f7ffff050f000000000003fffffff83ff7fffffff00ec1fbfffe3effffe0000000000000007fffffff07fefffffffe000000
  | 59 => 0x7ffffffc0000000000000000000fffffffffffff0000000000000fffffff80090005000000000001ffffffffffffe00003300000dbfffffff66633333ffffffffffffffffffffffffce1e1870c1c63bffffffe08341414000000000007ffffffffffff80300ec062036
  | 60 => 0x7ffffffd0000000000000000000fffffffffffff3000000000000fffffffa2000000000000000001ffffffffffffe60c0000000001fffffff1217050f000000000003ffffffffffffc1c606f00ec1fbffffffe00240014000000000007ffffffffffff80000cc000036
  | 61 => 0x7fffffff8783c3c000000000000ffffffffffffff807e03f00f80fffffffccce6666000000000001fffffffffffff8f0f3c79f1ce1fffffff575f050f000000000003ffffffffffffcddfd7f00ec1fbffffffeac000a00000000000007ffffffffffff9bbc00001d800
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x10000008000050010010000000c00400800000000000000000000200000100000a0020020000001800801000000000000000000000200200700c0088010009004017a05403b4120000000000000000000000fffff80000000000007dfdffefefbff
  | 1 => 0x18008008000072014012401004c00400a00000000000000000000200003ffffe0a00200200001f7f7ffbfbeffc000000000000000040000420000140040040000283081042000000000000000000000800000e018028008008000000f40a8066824
  | 2 => 0x3c01c01c03007b055017609405e81500ed0480000000000000000680280380600b20a202a410803d02a019a0900000000000000000b00700500c00ac11401d825014a04401b41200000000000000001200a00a01800482080290420094088026824
  | 3 => 0x1080000000000000000a0c2041080000000000000000000188cc8cc99a631a3038c3460e3070c3860e31c0000000000000000f00700700c01ec15405d825017a05403b41200000000000000001e00e00000003d82a80bb04a0200000010000
  | 4 => 0x3f03e03c0f000faae881f6b0005eae000fb6000000000000000007c07c0781e001f558003ed6000bd58001f6c000000000000000000404000000000000a2050800000008002000000000000000000000000fffff80000000000007dfdffefefbff
  | 5 => 0x148aa8aa15454a6486522c9194e10a245322920000000000000002915515efffe94c90ca459232be73f79efeffc00000000000000031199199334c6346071868c1c60e1870c1c6380000000000000000800000400002800800800000060020040000
  | 6 => 0x211101108000a50a182981420a0c60430808000000000000000004220002100014a14300200001418c082100000000000000000000562aa2aa55153d92594cb24653b429916c8a48000000000000000a45545fffffa53243291648cfffdffefffbff
  | 7 => 0x211101108000a50a182981420a0c60430808000000000000000004022022000014014105102841400c0060010000000000000000008644244200029ca870a6950c2931810c282000000000000000001088808af55d52850c14c0a1058f7aedd66eb6
  | 8 => 0x2111011fffffa50a182981420fbffffffdfffe0000000000000004222022100014a14305302841418c086101000000000000000000844404000002942860a60508000100080020000000000000000010880008400052850c00800005063020840000
  | 9 => 0x319989800000e72e1e39a5c380404002020800000000000000000633000312001ce5c3c0200001cd8d0c2100000000000000000000d66ea6ea5517bdba79eeb74e7bb5a99d6caa480000000000000010c88488400053950e14d2a185263021850400
  | 10 => 0x359ba9ba9545ef6e9e7badd39eed6a675b2a920000000000000006b3753400001dedd3cf75ba720808004041000000000000000000d668006a5003bdba790400003bb5a9942000000000000000000018ccc4cc488273970f1cd2e1c7363431a58508
  | 11 => 0xfffffffffffffffca6456456aba10916184522c61129598a4d56dfffffffffffffff94c8ac8000002122c308a458c0000000000003fffffffffffffff290150150ac0424104114821044a0442934127ffffffffffffffe4122122154508009042001210800a44500292
  | 12 => 0xfffffffffffffffdc2ee2ffffff5845a2d608b4bfbfbffdfdf7fffffffffffffffffb85dc5dc7f9eb08b45ac11696b423d59e24f6ffffffffffffffff4aa26a24ccb108919841923611c066831e19c7ffffffffffffffe5322b2fffff8848b0c2291637dfdffefefbff
  | 13 => 0xfffffffffffffffde6ef6ef7fff58d5e3d65abcf5b39fbcf5f7fffffffffffffffffbcddeddc7f9eb1abc7acb579eb423d59e24f6ffffffffffffffff74bb8bbaff3d7516cb5c22d2d6b47bb3e49edfffffffffffffffee5775771fe7ad32d36b165adaf08f567993db
  | 14 => 0xfffffffffffffffdfeefeefffff5ff5f7d77ebdf5ff9ffcfff7fffffffffffffffffbdddfddefffeb5ebcfacfd7bebe73f79efeffffffffffffffffff7bbbfb8000016bd79f59faf7c1000000080007ffffffffffffffef607e07a1f82d78228b3f04a2f9c0887bf824
  | 15 => 0xfffffffffffffffdeeefeef7fff5af5e7d67ebdf5f39fbcf7f7fffffffffffffffffbdddfdd42a8ab5ebcfacfd7be9c21448a64527fffffffffffffff72bbabb8ff3d69969b58b2d6d7847ab3cc9edfffffffffffffffeff77f77bfffaffafbebbf5efaf9cfde7bfbff
  | 16 => 0xfffffffffffffffeb755755eabab59b79add36e6b1ef5dbacdd6dfffffffffffffffd6e8acabd5756b36f30aa458d63debb359aadbfffffffffffffff8cc44c4688a29429e0a705382871c70e323187fffffffffffffff1980008d00052853c008000050e38e0840000
  | 17 => 0xfffffffffffffffea7557542a8ab09b69acd36e6b00748ba00d25fffffffffffffffd4eaae8ad5756136d359a6dcc225ab3549badbfffffffffffffffa4d50d52aa2ad42ce2b60598ac31d32ea03497fffffffffffffff41aa1aa15455805945640b315803a45d00692
  | 18 => 0xfffffffffffffffeb715715e2b8b59a792dd34e4b1ef1d3acdc69fffffffffffffffd682a82b85616b20a25ba410963d42a759a093fffffffffffffffad0150570ac2d641441548212c7a8546b34127fffffffffffffff53aabaab55d584db4d669b735897acdd26eb6
  | 19 => 0xfffffffffffffffeb755755eabab59b79add36e6b1ef5dbacdd6dfffffffffffffffd6e8acabd5756b36f30aa458d63debb359aadbfffffffffffffffadd00057a002d66de60400002c7bd764200007fffffffffffffff5baabaaf55d5acdbcd6e9b7358f7aedd66eb6
  | 20 => 0xfffffffffffffffeb755755eabab59b79add36e6b1ef5dbacdd6dfffffffffffffffd6eaaeab85616b36f35ba6dcd63dc2a759b093fffffffffffffffadd55d15aaead66de6b74db9844b566a9375b7fffffffffffffff5baaba000005acdbcd6e9b730002001000400
  | 21 => 0xfffffffffffffffeb7557508000b59b79add36e6a0c6043080801fffffffffffffffd26a86a955156a16715b02cc5618e997501a4bfffffffffffffffafd07057a0c2deedf605d8252d7bd7643b4127fffffffffffffff5e00e0ae0185bd82a80bb04a5af50a8876824
  | 22 => 0xffffffffffffffff38000198000e720540100000e7c2141080001fffffffffffffffe67105336619ca1cf42201091c78f3c3920c63fffffffffffffffc0e60e60cc338038a8e2071a3881e28f0438c7fffffffffffffff5baabaaf55d5acdbcd6e9b7358f7aedd66eb6
  | 23 => 0xffffffffffffffff3b89a91a000e72e7e11648d8a5c71c10a0001fffffffffffffffe77000336001ce5cfc0200001cf8f3c2100003fffffffffffffffce0660660c839c8150e7902439f0850f3e0107fffffffffffffff9c04c0cc19073902a08b204873e10a0e7c020
  | 24 => 0xffffffffffffffff3b99b99b32ce72e7e39e5cf8e7c79e3cf8e71fffffffffffffffe77337234451ce5cfc73cb9f14b8e3871d18c3fffffffffffffffcee66e0000039cb9f8e7973e01010008082007fffffffffffffff9dc4d4cd99673973f08b246c73e3cf0e7c338
  | 25 => 0xfffffffffffffffffeefefffffffff5f7d77ebdffffbffdfff7fffffffffffffffffff81f83f87e1ffe0aa2efc129fff42a3ffe093fffffffffffffffeff77f77eefbdefdfef7dfbfbdfbf7efbf7df7fffffffffffffffdfeefe2b55d7bdfbfdefbf7f0a96acd536eb6
  | 26 => 0xffffffffffffffffc01e01e03c0f840003e88000fa12003f12001ffffffffffffffff801c03c0781f080002c10001f424003e24003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f7fffffffffffebbf5efffffffefffbff
  | 27 => 0xffffffffffffffffeffffe00000faffeffefffff0404002020801ffffffffffffffff87fc7fc7f9ff09f55fd13ed7f42fd5fe25f6fffffffffffffffff0ff8fb8ff3fe13eabfa27dad6857abbc4bedffffffffffffffffe1f717f1fe7fc27d56b045a5fd0bf56f893db
  | 28 => 0xfffffffffffffffff7ee2ffffcffddffbd708b4bfbffffdf927b7ffffffffffffffffe81c03f8781fba0a22e10001f7f42a3f24003ffffffffffffffffbfffffdffffebffbffbffffffcffeffdfffffffffffffffffffff7ffffa15457d7ff7ff7ffffda03a45d10692
  | 29 => 0xfffffffffffffffffc0fc000000fff055177e0940400000020001fffffffffffffffff80003f8001ffe0aa0200001fff42a2100003ffffffffffffffffdffdffffffff77fefff6ffbfefffffff7ffffffffffffffffffffbffbf71fe7feeffdffedff7ad0af577897db
  | 30 => 0xfffffffffffffffffc1fc15c2b0fff0553ffe094b5ea153aed049fffffffffffffffff83f8000001ffe0aa7ffc1280800004040003fffffffffffffffff03f07f0fc3ffc1545df8253ffe8547ffc127ffffffffffffffffe07e0ae0007ff82a8bbf04a5af50a8850000
  | 31 => 0xffffffffffffffffffefef5e800ffffffd77ebdfb5ef5d90a0001ffffffffffffffffffdfdc00001ffffffaefd7be0808000040003fffffffffffffffffbbfbffffffffd7df5dfaf7fffefff7ffdfffffffffffffffffffe0fe0fe1f87ff82a9fff04a7ffd0a9fff824
  | 32 => 0xffffffffffffffffffffff5eabafffffffffffffb5ef5dbaedd6dfffffffffffffffffffffdeffffffffffffffffebe7bf7deffffffffffffffffffffffffff800003ffffffffffffc1010008082007ffffffffffffffffff7f7fffffffffffebbf5efffffffefffbff
  | 33 => 0xffffffffffffffff2b99b800000e22e6e38e5cf80404002020801fffffffffffffffe37317316619ce5c7c734b8f1cd8f1c7961c63fffffffffffffffc0e60e60cc338038a8e2071a3881e28f0438c7ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 34 => 0xffffffffffffffff3b99b91a000e72e7e39e5cf8a5c71c30a0801fffffffffffffffe77337336659ce5cfc73cb9f1cf8f3c79f1ce3fffffffffffffffcee66e66ccb39cb9f8e7973e39f1e78f3e39c7fffffffffffffff99cc1c8d00072873d1cc0e3450e38e1840400
  | 35 => 0xffffffffffffffff3b99b99b32ce72e7e39e5cf8e7c79e3cf8e71fffffffffffffffe77337234451ce5cfc73cb9f14b8e3871d18c3fffffffffffffffcee66e66ccb39cb9f8e7973e39f1e78f3e39c7fffffffffffffff9dccdccd99673973f1cf2e7c73e3cf1e7c738
  | 36 => 0xffffffffffffffff3b99b800000e72e7e39e5cf80404002020801fffffffffffffffe77337336659ce5cfc73cb9f1cf8f3c79f1ce3fffffffffffffffcee66e66c0039cb9f8e7973e39f1e78c282007fffffffffffffff9dc000cd80073973f008000073e3cf0840000
  | 37 => 0xffffffffffffffff3b99b99b32ce72e7e39e5cf8e7c79e3cf8e71fffffffffffffffe77337330641ce5cfc73cb9f1cf8c2879f1083fffffffffffffffcee66e4608839cb9f8e7973e2971850e3a2107fffffffffffffff9dccdc0911473973f1cf2e7c02828c1434630
  | 38 => 0xffffffffffffffffbfddfddfbbef7bf7fbdf7efef7efdfbefdf7dffffffffffffffff7fbbf8ad575ef7eff7befdfc2a5ab354dbadbfffffffffffffffeff15977eaebdefdfe1548b1bdfbf7e6b355b7fffffffffffffff9dccdccd99673973f1cf2e7c73e3cf1e7c738
  | 39 => 0xfffffffffffffffffc0fc1fc3f0fff055177e094fffa151fff049fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffeffeffbffdbffbffb7fefff5ffbffebfdffffffffffffffffe1ff1ff1fe7fc27d57f44fb5fd0bf57f897db
  | 40 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdeffffffffffffffffebe7bf7deffffffffffffffffffffffffff800003ffffffffffffc1010008082007ffffffffffffffffff7f7fffffffffffebbf5efffffffefffbff
  | 41 => 0xfffffffffffffffffffffe00000fffffffffffff0404002020801ffffffffffffffffff3ff3fe7f9fffcfe7fff9f9ffff3e7fffcf3fffffffffffffffffe7fe000003fff9fcffff3f01010008082007fffffffffffffffe1ff1ff1fe7fc27d57f44fb5fd0bf57f897db
  | 42 => 0xffffffffffffffffc3fe3fe3fcff84faafe89f6bfa17eaff12fb7ffffffffffffffff87fc7dc7f9ff09f55fd13ed6b42bd5de25f6fffffffffffffffff0ff8f800003e13eabfa27dac0010008002007ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 43 => 0xffffffffffffffffcbfebea1545fa6faefeadf7b4e14a26532a93ffffffffffffffff97fd7c00001f4df5dfd5bef60808004041003ffffffffffffffff0ff8ffaff3fe13eabfa27dafeb5fbbfe4bedffffffffffffffffe1ff1ff1fe7fc27d57f44fb5fd0bf57f897db
  | 44 => 0xffffffffffffffffd3fe3f08000fd4fbaff89f6ba0c6043080801ffffffffffffffffa7c003d7801fa9f758200001f5afdda100003ffffffffffffffff4ff8ffaff3ff53eebfe27dafeb5fbbfe4bedffffffffffffffffe5ff5ff1fe7fd37d77f56fbdff0bf57f997db
  | 45 => 0xffffffffffffffffe7ff7ff7ffff8dfebfedbfeffb3ffbff5ffffffffffffffffffffb7fd7fd7f9ffedf7dff5bef7fdafddff65f6fffffffffffffffff4ff8ffaff3ff53eebfe27dafeb5fbbfe4bedffffffffffffffffe9ff1ff1fe7fea7dd7fc4fb5fd0bf57f897db
  | 46 => 0xffffffffffffffffec1fc1f43f0faf0453efe094ff3a113f7f049ffffffffffffffffcffeffefffff1bfd7fdb7fdff67ff7febffffffffffffffffffff9ffdff8ff3fe37faffb6ffbfe85fabfc4bedfffffffffffffffff3ffbf2b55d7c6ff5ff6dff78896acd526eb6
  | 47 => 0xffffffffffffffffeffffff7ffffaffeffefffffff3ffbff7ffffffffffffffffffffdfffffc7f9ff5ffdffdffffffc2fd5fe65f6fffffffffffffffffbffffbdffffebffbffbffffd7cf7efbdfffffffffffffffffffff7ffff000007d7ff7ff7ffff8202001010400
  | 48 => 0xfffffffffffffffff7fe3f5e800fddffbff89f6bb1ef5db080801ffffffffffffffffeffeffffffffbbff7ffb7fdff7ffffffbffffffffffffffffffffd0780570003f74144fe20002c7a854c200007ffffffffffffffff7fffffbffffd7ff7ff7ffffff9ffdffbffff
  | 49 => 0xfffffffffffffffffbffbe00000ff6ffeffedffb0404002020801ffffffffffffffffeffeffffffffbbff7ffb7fdff7ffffffbffffffffffffffffffffdffdff8ff3ff77fefff6ffbfe85fabfc4bedfffffffffffffffffbffbf000007eeffdffedff78002001000400
  | 50 => 0xfffffffffffffffffc1fc15c2b0fff0553ffe094b5ea153aed049fffffffffffffffff83f83f87e1ffe0aa7ffc129fff42a7ffe093fffffffffffffffff07f07f0fc3ffc154fff8253ffe854fffc127ffffffffffffffffdffdffdff7ffb7ff7ff6ffdffebff7ffd7fb
  | 51 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff87e1ffffffffffffffffc2a7fff093fffffffffffffffffffff800003ffffffffffffc1010008082007ffffffffffffffffe0fe0fe1f87ff82a9fff04a7ffd0a9fff824
  | 52 => 0xfffffffffffffffffffffe00000fffffffffffff0404002020801ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0fc3ffffffffffffffff854fffe127fffffffffffffffffffff000007ffffffffffff8202001010400
  | 53 => 0xfffffffffffffffffffffe00000fffffffffffff0404002020801fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaf4007ffffffffffffdaf7aed850400
  | 54 => 0xfffffffffffffffffffffff7ffffffffffffffffff3ffbff7ffffffffffffffffffffffffffc7f9fffffffffffffffc2fd5fe65f6ffffffffffffffffffffffd7aaebffffffffffffed7bd76ebb75b7fffffffffffffffffffff7bffffffffffffffffaf9efdf7bffff
  | 55 => 0xfffffffffffffffffc0001fc000fff0550100000fffa151080001fffffffffffffffff7ff7ff7fdffedffdffdbff7ffaffdfff5fefffffffffffffffffeffef800003fdbffbffb7fec1010008082007ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 56 => 0xffffffffffffffffffe001ffc00ffffffc100000ffffffd080001fffffffffffffffff83f83f87e1ffe0aa7ffc129fff42a7ffe093fffffffffffffffff07f07f0fc3ffc154fff8253ffe854fffc127ffffffffffffffffe07e0fe1f87ff82a8bbf04a7ffd0a8fff824
  | 57 => 0xffffffffffffffffffefeffffffffffffd77ebdfffffffdfff7ffffffffffffffffffffdfdfff801ffffffaefd7bfffffffa140003ffffffffffffffffffbdbffffffffffff5d6af3fffffff7f7dfffffffffffffffffffff2b2fff5d7fffffe2a91637fffffed66ab6
  | 58 => 0xfffffffffffffffffffffe08000fffffffffffff04c40420a0801fffffffffffffffffffffc00001ffffffffffffe0808004041003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe007fffffffffffffffffff850400
  | 59 => 0xfffffffffffffffffffffee3fcffffffffffffff5e15eaef32fb7fffffffffffffffffffffcad575ffffffffffffe2a5ab354dbadbfffffffffffffffffffff99334fffffffffffffc70f1878c9e63ffffffffffffffffffffff0e0187ffffffffffff82f60a9076c24
  | 60 => 0xffffffffffffffffffffffe03c0ffffffffffffffe16003f32801fffffffffffffffffffffeb8561fffffffffffff6bdc2a75db093fffffffffffffffffffffbdffffffffffffffffd7cf7efbdffffffffffffffffffffffffff7bffffffffffffffffaf9efdf7bffff
  | 61 => 0xffffffffffffffffffffffe3fcfffffffffffffffe17eaff32fb7ffffffffffffffffffffff36659fffffffffffffcf8f3c79f1ce3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1f87ffffffffffffffff0a9fffc24
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x9f8753324e2ac68644
  | 4, 0 => 0xe2aca25f535ac937c67535ea987948325bc9f9853325e2ac9a80415e2a08753325ac9579533a5e2ac68612f5e2ac6761535eaac5c4b3a5e2ac61423a5e2ac645e3a5e2ac9994845eee0ac9b845ac6661533a5ac9877523a5ac9379433a5
  | 5, 0 => 0xeac9ac98533a6e0bfbc9853326eacf986a533a6eaa49879533a6eaac6663533a6bcac9879533a6eaac9b79533a6eee7e2ac9b846e2bca09853326e2ac9490842f6eae28d6c533a6e0ac986f533a6e2ac63614e3a6eee4e2ac9b846e3e2ac64633a6eae3987c48326e2ac615b533a6f6ac9379533a6e2ac98824e396eaaca65c533a6eaac9879483a6eae3e2b7633a6eaac8979533a6eaab9879533a6eae3e28f48326eee0ac98842f6e2ac9a9880536e3e2ac69612f6edac9879533a6e2ac8753403a6eade8579533a6e2bdac9253396
  | 5, 1 => 0xaca19879533a6eaac98794c3a6e0ac988253396e2ac533a27266ac93795c533a6eaac9d79533a6e2ac615e3a2f6e2ac6861533a6aca59879533a6e2bc91533a326eae3cc9848326eae2ac8b533a6ac937960533a6eae2ac68632f6eaceac98533a6ac937c5b533a6e2ac6160533a6ddac9879533a6eae2ac63423a6eac29879533a6e2ac9348403a6eaac9779533a6eaac9879523a6dfbc985338326eaac9879433a6e2aca2987f536eae3e2ba63326e2bdac984f396d3ac9879533a6cdac9879533a6eabf987953326f7a99879533a6
  | 5, 2 => 0xe1bdac9853396e2bfbc9153326e0bc98533a326ac937953413a6eaac9879513a6ea9c9879533a6eee3e2ac653a6e3ac615d4a3a6e2ac986f4e3a6e2bcac8b533a6eae2988048326eaaca37953316eaac9679533a6eaac9854533a6aca39379533a6eaac98794b3a6aca79879533a6dfbcbb9853326eaaa9879533a6e0ac98533a2a6eae3e26348326e2bc984d48326e0aeac98533a6efac9879533a6f4ac9877533a6e0ac6361533a6e29087533a326e2bf935340326e0bdac9853396eee2ac9998846eaac8d79533a6e2ac935a533a6
  | 5, 3 => 0xf3ac9879533a6e2ac615e4a3a6e2bf908753326eee2ac9b80536f2ac9879533a6e0bea998533a6eae0ac533a286eae0ac633a2f6eae2ac8c533a6e2ac9380412f6eeac9879533a6f1ac987953396
  | 6, 0 => 0xeaac987953413a7eae2ac9872533a7eae3e2ba98842c7eee3e2ac9b843a7e2aeac9890533a700eaac98793a176e3ccbcac98533a700eaac987953226eae2ac9855533a700e2ac615e533a6eae2ac98824d2f7eae2ac9b80532f7e2bdac989053397eae2ac635e4a3a7eaac9879533a2f7eae2d5ac98533a7f0e5e2ac98533a7eae3e2ac633a2d7eee7e2ac98842f7eae3e2ac633a0a7eae2d6986c533a7eaac9879533a397eaac987977533a7eaac988079532f7e3e2ae98533a327e2dfac98533a2a7e2bea998534d3a7eae2ac534d3a287ac98937c76533a7e2ac98908253397eaaca39879533a7eee4e2ac98842f7
  | 6, 1 => 0xe3e2bcac63533a7eae2ac9880483a7e3e2d7bf9853327eae3e2ac982f257e2ac986f534d3a7e7e2bfbc9853327e3e2bc985338327eaaca89879533a7eaac9879533a317e2ac9887534d3a700ac9879533a006eae2ac9880412f7eae3e2988448327e2dfbc98533a327e2ac98533a2a297eaac9879533a117eae2bf984d48327e7e2ac986f533a7e3e2ac9894842f7e2ac63615e533a7e9e2bdac9853397eae3e2ad98533a7eae3d1ac98533a7eae3ac8a7c533a7eae3e2ac63483a7eae3ccbf9853327eaac9879533a137ac98938079533a7e2ac9890533a2a7eaac987953493a7e2bcac984d483a7e3d0ac987c533a7
  | 6, 2 => 0xeae2bf988053327eae3d2986b533a7eaaca69879533a7eae2ac9880502f7e2bea99890533a7e3e2ac615e533a7e3e298826d53397e2c3ac9893533a7e2bcac9880533a7f6eaac9879533a7eaac98796a533a7eae2ac9880442f7eadeac9879533a7e3e2ac9b533a2a7eee3e2ac533a287eee2dfac98842f7eee3e2ac633a2f7eae6e2ac62533a7ead6ac9879533a7eaac987953503a7e3e2ac63613a2f7eae2ac615e533a7e2bc9890533a327e8e2bfbc9853327eae3e2bf6353327e2bfbc98534d327eaac987953443a7e2ac987f53503a7e2dfbea998533a7eae2dfac533a287eae2ac9888533a7eae2dfac633a2f7
  | 6, 3 => 0xe3e2bf988153327e2ac98934d483a7f5eaac9879533a7eae3e2ac533a1d7e3e2bcb598533a7eaac987e79533a7eae3e2ac8f483a7e7e2ac6361533a7e2ac9882534d397f0e3e2ac9e533a7e7e2bdac9853397e3e29887533a327eae2ac635e3a2f7eae2ac6863533a7e2dfac986f533a7f1eaac9879533a7e3e2c7ac63533a7e3e2bcac8e533a7eee2ac9890842f7eae2d4ac98533a7e3e2ac533a28277e3e2ac98842f2a7e2ac989380532f7e3cbbcac98533a7eae3e2dc9848327ead2ac9876533a7e7e2ac988253397eaac9879533a007eae2ac533a29287e3e2ac986f4a3a7e3e2ac533a2a287e2d3ac9880533a7
  | 6, 4 => 0xeae3e2bf8f53327e2bfbc989053327eae2ac8d80533a7e3e298816d533a7e3e2bcac98842f7e3e2bc985348327eaac987960533a7e3e2bcac9853377eae2ac985f533a7e2ac98534d3a2a7eaac9879533a0e7e2aca9987f533a7e3e2bcac8f533a7eaac9879533a0d7e2ac98906f533a7e2ac989373533a7eae3e2ac86533a7eae3e2bf9853357f7eaac9879533a700ac989379533a6eae3ac987c483a700ea9879533a0d6e7e2ac98533a2a7eacaac9880533a7e2bdac98534d39700eaac79533a0e6e7e2aeac98533a7e2dfbfbc9853327e4e2ac98533a2a7e3e2bcbb9853327eaac9879533a227eaac988579533a7
  | 6, 5 => 0xeae4e2ac533a287f4eaac9879533a7eae6ac987b533a7eae4e2ac633a2f7e2ac98937f533a7eae2ac98714d2f7e2d4bcac98533a7e3e2ac63614a3a7eae3e2ac63322f7eae2ba984d443a7eae3e2ba9884327e2dfac988253397e7e2bc98533a327eaac98796c533a7e3e2ac615d533a7eae3bf987c53327eae3e2c859533a7eaac987d7c533a7eae2ac985a533a7eae3e2ac842f287eae2ac984d463a7eae2ac533a28267eae3e2baac633a7eae2984d483a327e3e2ac98824a397eabfac9879533a7eaac98795c533a7e3bcac987c533a7e2bf9893534d327eaaca99879533a7eee3e2ac9b842f7eee2ac9880532f7
  | 6, 6 => 0xeae3ccac98483a7e2dfaeac98533a700eaac98533a136eee2ac9b534d3a7e3e2bf988753327e8e2bc98533a327e7e2bea998533a7eae7e2ac533a287eaac989379533a7eae7e2ac633a2f7e2dfac6361533a7eacfac9879533a7e2dfbdac9853397e2bc98534d3a327e3e2bc9853322f7eae2ac9878533a7eae2c1ac98533a7eaac9879533a327
  | 7, 0 => 0xeae3e2ac987522700e2ac98532220007eae2ac98534d3a0c800eae2ac987f533a7eae3e298826d533a8eae3e2bf98533222800eae2ac984d2217700e3e2ac98533a2a700e3e2bc98533a0d7eae3ac987c7a533a8eae2ac98806c533a8eae3e2ac63533a158eae3e2baac98842f8e3e2ac9881533a0d800e3e2aeac98533a7eae3e2dcac98483a8eae3e2ac98753a398eae2ac98534d3a1b8e3e2bcac98533a228e3e2ac98716f533a8e3e2beac9853503a8eae2ac9871534d3a8eae2bfac9880533a800e3e29881533a0d7eae3e2ac9871532f8eae3e2c6ac983a1b8eae3e2b9ac98533a8eae2aca99880533a800eae2bf98534d327eae2ac98534d3a188eae3e2ac63533a328e2ac9853504d3a398
  | 7, 1 => 0xeae2ac9882534d3a8eae3e2ac9882532f8eae3e2ac98533a1f800e2ac984d3a1700700eae3e29822170d700eae3e298842f0d7eae3ac987c533a228eae3e2ac98533a048eae2c5ac98534d3a8eae3e2ac98533a078e3e2bfbc98533a32800eae3e2ac6353227eae2ac98534d3a21800e2ac98534d22007eae3e2bfb598533a800e3e2ac98533a30700eae2ac635e533a7eae3e2b5a998533a800e3e2ac98533a107e3e2dcbcac98533a8eae3e2ac9857533a8eae3d2ac987c533a8eae3e2ac98842f228eae3e2c698443a398e3e2bfac9881533a8eae3e2ac9874533a8eae2ac9880533a328eae3e2b1ac98533a8eae3e2ac63533a398eae2ac98533a201e8e3e2bebcac98533a8eae2ac98533a21208
  | 7, 2 => 0xeae3e2afac98533a8eee3e2ac98533a2c8eae3e2bfac8f533a800e3e2ac98533a067eae3ac987c533a0d800e3e2aeac983a177eae2bdac98534d3a8e3e2bcac9853483a800e3e2bc98533a327eae3e2daac98533a8eae3e2ac6361533a8eae2ac9880533a2f8eae3e2ac98533a168e3e2ac9881533a328eae3e2986e533a228e3e2ac98533a2f2a8eae3e2ac9853473a800eae3987c533a0d7eae2baac98534d3a8eae2ac9880533a398eae3e2ac98842f0d8eae2ac987f533a398eae3ac987c6b533a800e3e2ac98753a00700eaac987c76533a7ebe3e2ac98533a038eae3e2ac6359533a8eae2ac98533a1b1a8eae3e2dcbf9853328eae3e2ac9853453a8eae2bcac98534d3a800eae3e2c69844227
  | 7, 3 => 0xeae2ac9880533a118eae3e2b4ac98533a800e3e2ac98533a337eae3e2ac98533a1c8eae3e2baac98843a8e2aca998534d3a398eae3bfac987c533a800eaac988079533a7eae2ac98534d3a238eae3e2ac98533a058eae3e2bf985332178eae3aca9987c533a8eae3e2ac98533a14800e3e2bea998533a700eae3e2ac533a28700eae3e2ac633a2f700e3e2c698443a007eee3e2ac98533a2b800eae2ac98803a17700e3e2983a170d007eae3e2bfac98842f8eae3e2bf985348328eae3e2bfac9853378eae3ac987b533a398eae3e2aca998842f800e3e2ac63533a007eae3e2ac98533a01800eae2ac988053227e3e2bcac98533a178eae3e2ac98533a028eae3e2ac98533a34800e3e29853220d007
  | 7, 4 => 0xeae3e2bc98533a328eae2ac988053443a8e3e2daac9881533a8eae3e2ac533a2f28800e3e2bcac983a177eae3e2ac98842f2e800eae2985322200d7eae2bf98534d3a328eae3e2bf9853322f800e3e2bcac9853227eae2ac98504d3a2f8e3e2bdac98533a398eae3e2dbac98533a8eae3e2bf985339328eae3ac987c533a328eae3e2ac9870533a8eae2b5b2ac98533a8eae3e2c0ac98533a8eae2ac98534d3a0a8eae3e2ac98533b3a800eee3e2ac98842f7e3e2bcac98533a2f8eae2ac984d443a2f8eae3e2ac9884322f800e2ac9880533a00700e3e2ac988153227eae2ac98533a2b298e3e2ac9882533a398eae3e2ac9856533a8eae2beac98534d3a8e3e2ac98533a2b2a8eae3e2ac98533a368
  | 7, 5 => 0xeae3e2bf985332038eae3e2ac63533a228eae3ccbfac98533a800e3e2bf98533200700eae3ac987c5322700e3e2bfbc9853327eae3e2986e533a398eae2ac9858533a208e3e2bcac98533a038eae3e2b098533a328e3e2d9bcac98533a800eae2c3ac98533a700eae2984d3a170d7eee3e2baac98533a8eae3e2ac98533e3a8eae3e2ac98843a0a800e3e2ac986f533a700eae298534d220d7eae3e2ac98753a228eae3ac987c533a398eae2d6ac9880533a8eae2ac988053503a800eae3e2ac98842b7eae2ac98534d483a8f0e3e2ac98533a37800eae3e2bf9832177eae3e2c6ac98483a8eae3e2ba98533a328eae3e2ac9884392f8eae3e2ac98533937800eae3ac98533a127eae3e2ac98533a088
  | 7, 6 => 0xeae3e2ac62533a398e3e2d7bfac98533a800e3ac987c533a007eae2ac98807e533a8eae3e2ac63533a0d800eae3e2985332037eae2ac98534d3a098ece3e2ac98533a0a800e3e2ac982217007eae3e2ac98842f2b800e3e2ac98842f007eae3e2be98533a328eae3e2ac98533a198eae3e2ac983a2f1b8eae3e2ac9884483a800eae3e263533a0d700eae2ac9880532f700e298534d3a0d007e3e2b0aeac98533a8eae3e2ac98533d3a8eae3e2c8ac63533a8eae2bfac984d483a8eae3e2c698443a22800eae3e2986e53227eae3e2b6ac98533a8eae2ac98534d3a2e8eae3e2ac98533c3a8eae3e2ac98842f2c8eae3e2ac98583a1b8eae3e2ac533a2b288eae3e2b59853443a8e3e2c6bcac98533a8
  | 7, 7 => 0xeae3e2bfbc9853328eae3e2ac9853463a800e2bcac98534d3a7eae3e2c59853443a8eae2ac98533a201b8eae3e2bf988453328eae3e29853483a32800eae2ac98533a11700e3e2ac988253397eae2ac9880533a0d8eae3e2ac98533a0b8eae3e2b3ac98533a800eae2ac9873533a70000eaac9879533a6eae3e2bfac63533a8eae2b5ac98533a208e3e2bcac9884533a800eae29880533a0d7eae3e2aca963533a800eae3e298533a0b700e3e2986e533a007e2bfbcac98534d3a8eae3e2b598533a1e8eae3e2bf985350328eae3e2ba98533a2c8eae3e2b8ac98533a8eae3e2ac98533a248e3e2ac988281533a8eae2ac9880533a228eae3e2d8ac98533a8eee2ac98534d3a2f800eae2ac984d483a7
  | 7, 8 => 0xe3e2ac6361533a7eae3e2ba9853443a800eae2ac982220177eae3e2986d53503a800e3e2bdac9853397eae2ac98534d3a038eee3e2ac98843a2f8eae3ac987c533a128eae2b5ac98534d3a8eae2ac98534d3a2b8eae3e2ac98533a0f8e3e2ac9881533a228e3e2bdbcac98533a800eae3e2ac983d3a700eae3e2ac533a157
  | 8, 0 => 0xeae3e2ac9853503a22900eee3e2ac98533a2f800eae3e2c698533a0d8eae3e2ac98533a322f9eae3e2ac9853443a229eae3e2ac98533a3932900e3e2ac98533a0d008eae3e2ac98533a3917900eae3e2ac98533a09800eae2ac9853504d3a800eae3e2bfac983a178eae3e2c6ac98533a22900eae3e2aca9983a178eae3e2ac98533a221b900eae3e2ac98533f3a80000eae2ac9880533a700eae3e2bfac98532280000e3e298533a0d00700eae3e2aca9985322800eae3e2ac98533a2e8eae3e2ac988253503a900eae2ac98534d443a8eae3e2c5ac9853503a9eae3e2b5ac98533a22900e3e2ac98533a22008eae3e2bfac98533a2f9eae3e2aca998533a2f900eae3e2ac983a170d8eae3e2bfac98533a399eae3e2ac98533a3217900eae3e2ac9853220d80000eae3e2c698443a7
  | 8, 1 => 0xeae2ac98534d3a22800eae3e2ac983f3a17800eae3e2ac98532f2280000eae3e2bf985332700eae3e2ac98533a18800e3e2ac9853503a39800e3e2ac98533a3200800e3e2ac98533a1700800eae3e29884533a0d800eae3e2ac98533922800eae3e2ac98533a03800eae3e2b5ac98533a800eae3e2ac98533a2b800eae3e2ac985853228eae3e2c6bfac98533a90000e3e2bcac98533a7eae3e2ac9853503a0d9eae3e2ac98533a221e9eae3e2ac9884533a229eae3e2ac98533a392f9eae3e2ac98533a2221900eae2ac98533a2220800eae3e29853503a0d8eae3e2ac98533a2f2e9eae3e2bfac98533a03900eae3e2ac983a321780000e3e2ac9881533a700e3e2bfac98533a00800eae3e298533a0d0c800eae3e2ac98533222800e3e2bfbcac98533a800eae3e2ac985322178
  | 8, 2 => 0xe3e2ac983a1700700eae3e2c5ac98533a800eae3e2ac98533a21800eae3e2b5ac985322800eae2bfac98534d3a80000e3e2ac985322007eae3e2c6ac98533a39900eae3e2c4ac98533a800eae2aca998534d3a8eae3e2ac98533a220d90000eae3e2986e533a700eae3e2ac9881533a8eae3e2ac9853503a329eae3e2bfbcac98533a9eae3e2ac98533a2f2b900e3e2ac98533a2f00800eae3e298533a220d80000eae3ac987c533a7eae3e2bfac9884533a9eae3e2aca99884533a900eae2ac98534d3a0d800eae3e2ac98533a0c8eae3e2ac98533a2f2c90000eae3e2ac98221770000eae3e2ac98842f70000eae298534d3a0d7eae3e2bfac9853503a9eae3e2ac9884533a0d900eae3e2ac983a2f17800eae3e2ac98533a1b800eae3e2ac9871533a800eae3e2ac983a39178
  | 8, 3 => 0xeae3e2baac98533a2f900e3e2ac9853443a00800eae3e2ac985322218eae3e2dcbfac98533a90000eae2ac98532220700e3e2aca998533a39800e3e2c6ac98533a008eae3e2ac98533a3222900eae3e2ac98533a238eae3e2ac98533a2217900eae3e2ac98503a178eae3e2ac9884533a39900eae3e2ac985350228eae3e2ac9883533a39900eae3e2b0ac98533a800eae3e2bf98533a0d800eae3e2ac98443a17800eae2ac98534d3a328eae3e2ac9853503a2f900eae3e2bdac98533a800eae3e2ac985344228eae3e2bfac98533a229eae3e2aca998533a22900eae3e2c6ac985322800eae3e298533a0d0a800eae3e2ac9853221b800eae3e2baac98533a8eae3e2ac9884533a329eae3e2ac9853443a2f900eae3e2bcac98533a800eae3e2ac9882533a8eae3e2ac9853443a399
  | 8, 4 => 0xeae3e29853220d7eae3e2ac98533a2f0d900eae3e2ac9853483a800eae3e2ac983a2217800eae3e2ac98843a2f800eae3e2ac98533a378eae3e2ac98533a390d9eae3e2beac98533a399eae3e2ac985350443a900eae3e298533a2f0d800eae3e298533a0d09800eae3e2b0ac983a178eae3e2bfac98533a17900e3e2ac9884533a008eae3e2aca998533a17900eae3e298533a390d80000eae3e2ac98753a7eae3e2ac98533a2f229eae3e2bfac9853483a900eae3e2bf98533a3280000eae2ac984d3a177eae3e2ac98533a392290000eae2ac98534d227eae3e2ac9858533a22900eae3e2ac98533a0a8eae3e2ac98533a170d900eae2ac98534d3a2f800eae3e2beac98533a800eae3e2ac9853221e800eae3e2ac98845322800eae3e298533a170d800eae2ac98534d3a398
  | 8, 5 => 0xeae3e2983a170d70000eae3e2ac63533a70000e2ac98534d3a007
  | 9, 0 => 0xeae3e2ac98533a328eae3e2ac98533a178eae3e2bfac98533a8eae3e2aca998533a8eae3e2ac98533a0d800eae3e298533a0d7eae3e2ac98533a22800eae2ac98534d3a7eae3e2ac9884533a8eae3e2ac9853503a8eae3e2ac9853443a8eae3e2c6ac98533a800e3e2ac98533a00700eae3e2ac983a17700eae3e2ac9853227eae3e2ac98533a2f8eae3e2ac98533a398
  | 10, 0 => 0xeae3e2ac98533a7
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xb62537971f60ce29
  | 4, 0 => 0xddc8bc31a248b27791905ebf8241ca3c6de712cd68f4129661e1773c5c722e4b5c605e7b58b72cfa5256af56403be2f6376ee011340d851428b4437603350c7001bc03d1
  | 5, 0 => 0x89023865815f57ef81484c4a8136a363811e838b7eef6b6a7d4d43187ce82a907bb101747b102c1978cb30eb755b6845746ffbae709738336f62c2b369068deb67d350d8675a5f5a667bb93e658dae4663b23ef85cd8c5c8534cf8a74efd6df44e439ba24e0b01cb4c40c7c64c2b8eb6477f5c5446cab18f46c6260e46b3b2c545a531e64279bed040f4018b3ef779a03cd94d5e38bf1c36382974d2365778b43510a53b345e9f4633f3e217329eeb0e31cd5ea32bb68ca625deb603259ad805231e39ef218be0831f5819491ea89c92187ed18715883e8113a0931d121c17c7103321e00a82e47409628f4c084f7e3b073ceb77045d8ed3033eb20a007e91c2
  | 5, 1 => 0xfcd1bbc9fb368819f8ec83cff47e724bf44d429af31faf65f2e177abf0a4a5a3efd63d10efb6a165edcb36d1eb7980fde613a81ce1881077dc01da72da66228ad7a7036dd6c77706d67c8874d5fdc6c8d0aeb80dcaa4a6d8c756d9dfc44b5befc3d0e6f2be37e49fb66fd8efb55008e9aeb90ebaabcb4836ab7ac178a912db1ba74ff620a14562c69fe183599f9ac60c99d24a3193bd91a492749f7191f9937f91e852d390227ce38e9863148bad059a
  | 6, 0 => 0x4e7eb3974e454ca74b70758c47d1545946a0565344c3b27043d60e4641b42bc93fabdcdf3e298c3d3d5ec3023c3e39363a9fb2983a45f48137f4ee0e375e6ed4363adf6634e8deae34cc2ecb348b390132f2058f329bfaab31e614d72fc0b5f22e3e68e82e00f83a2cbdd3052c42ca2a2ba232bf2b2617982833d58e272f828b26edba5b258753cd24ead63723b605da2270dafd22266e891ff9ee621bdbf6f71a3f948319fc68881872d48115520fac1477aa770f5b92010e9ed4320e68b36b0e3df4520e1570b80cccd8140ba6589d0b84697009b983c80927b6630911447d089b91570756f52a07211aaa06e2e2f005fab05c03d7a3ee02f770c0022bec06
  | 6, 1 => 0x9e0369889d7e3c629d0d9da99b12a1099a7aaf889a660234972194a8960785449549b78f94a2b1a99432467392e22ef691724d00910d347890e3051d8f189a348e7c1c1f8e1109f68d123c188cb3bbc78c3c59a68b41d8808b321de48a282aee847cb0cc83ce0a3e83923fea837aab8981c38a9e7fbab4907df5c4e57d45d7747c8ca12e7b65002c7b4178817ad41d8d75af070974bb38a8741eb4db6f7c39666e8597566e1378546e0ee3bc6b94e68f69cc336269a81c3b69187aca68c6fe8366dba8c266681df76628ea6d65839eb262f016256018510f5e9132165e537f4a5c85bd6f567b2a15564467b4549be8735163c974512591ba4fee21664ee8bfb2
  | 6, 2 => 0xea8a7f3de9ea3668e963a048e84dad35e33db552e3285fe5e1fcfa5ae0d95b26e089c56cdfb80a12df90843edf8c6659de4bce12dc361146dbfeb7a7dad09f54d94a4139d9364fd2d8349d6bd5107510d49fe431d3d9e86ad32f3a8ecfc2fb08ce6415cccdb498d6cda61b5cccc9957ccbc590e9cb8371c4cb182594caf3d1abc568e92fc5091674c45ede34c1a7dfbdc15873cac0fdbd71c0f7937fc0aeb367bf830789bd144660bcb82c41ba9bbb85b761df57b69bd3eab52e42b2b30b2304b1dc3436b047ca80afb3efcbae09830aac894acdaba9eb4aab5ccebbaa71d490a5e9be18a59cef09a22b76f9a0bdd8dfa0bbe2ada0a3e8889fa2cdcc9ef58223
  | 6, 3 => 0xffb9a3b3fe259d68fd0ff695fcea9374f95a1354f7db9aecf569a305f52b6b4bf4256b91f2ee9943f201abb3f0fac082f02c6ce2f00345b7ef45a41deef80c94ed47471feb402a50
  | 7, 0 => 0x38e8d0c6382b2f2c3800f4be367b195c350c99a4344342de33ad471233767a94332a70c6330403b132223f96319b8e583103762a3030a1ca2f702c282f4f2c872e2172702d3f05162cae01982bab6e43297e16b128e0dbc8283c25602721cb3224f1dc5021ed6a532106a57020dd86871f791b291ee382d91d4ad4ef1b354e261aa236cf1a6279c618fe202b18aa0feb17bdce12153f1a5714f84d5114f4850c133f2dfd126851ed11fc8c66104452cf0de116c00dd917640bc32d4a0b6b2394087fc3a007b3e0e10738107f043d4e1203f36ee4039e5c2a037b13f602e72ec402e0ba9002d3c166025cc3ca0149ece40131eb820111579c00ffc1b1001721c4
  | 7, 1 => 0x6d24e9f46c161d8868fa4e1e67391c72667ef7066616f4d661bf121c61af24c3619f9f0f60a8a3165f9ad7135f8deb0a5f756e6e5f0159565ec3219c5c864f945ac70a6c5a209ca257ece9a9568f65af564df06a55f33a1155a43007556ef416541cc958531e5a635225176251a272175193cd3b511de90f50c5ceda5044ee1d4eb3af8c4d3bd9974c575bf74aff6f9f4aa64d304a73be304988d74f47ec303947e38463460a73a645bb241c44654f5243fc7531427d6dca4081ec12401d7b9b3fec11323fb464903fb384a03f7ffee83f352b7e3eedb6103defe9833c2502da3b670af53b59da763aa2316139f5083339b2781b396b28413946ca3139443e61
  | 7, 2 => 0xb5e96c33b562652db4ef6b02b2fb0f8dafe6703dae5b68c1aa98a20ea951e926a7e2625ba5c4a36da51acb18a4e893ffa4c641a4a1e91c7aa08895d69ef615159e8094ff9e7bca129e690da49dc3fd0e9bef658d9b4a19d29aefa0599ac2b2fa9a4814b497c2bb1495e2937f946c27599252db5c91a91af990b632b390303d078dff6cea8c0ae2d48afbb30089ec182b89bbb13c895da1b288ada20e84f8c257843b20bd837139aa83403eb68190d39980a5aaf87f55d0537f4aa3967dc55c0979c6617a7918dfa5782aa2af76dd4c2976648e65763416e5740107b873d981e473253e2273193a7172cbac7670f0cd107054cce2702157b06efde6bd6d76ab4d
  | 7, 3 => 0xf4775148f4583edcf32ae1aaf2e750e3f1e5b8ddefd579e7ef7b55b3eeeba2d4ed29f63bec624f0aea4945afe9455b71e8777d9de375dda3e3743037e274f2e5e1ce700fe170666ae1430925df575d0fde3de148dd699cdddc0178bbdb1feb3dd9c67952d917c14ad7ddf75dd5ba4eccd56948ecd3d5048cd35ff2d4d2ea96fbd27371c5d25ee854d1693c48d02c7d54cc5b6b4bcbaab100c8985108c700112ec6c1715cc61896e8c5f81a96c4d9fa69c3db4fa5c2e4fa1dc18e2560c16982abc09e787dbffe961dbeed8ae7be7edff3bd5e3df5bd29522ebd0b1536bcbb153dbbaef544bb300f92bb1d61f3b933d3ddb8fa71a1b8cc834db7fffb06b622de2e
  | 7, 4 => 0xff9f3b95ff7064bdff2a254dfec46172fdc9fcc4fab8e51cfa2b653af9afb849f8431ae9f7eb04c8f7cc406ef6e01146f6b2548ef6a6c3f4f5b58256
  | 8, 0 => 0x5a0e934059ffe03c5950f1a659122a2e58f1964857f76070577513cf5633740754b93f23546ba13c529923c8502359954fcb43744f66692a4b185ace4b0b20564af5991948bed9b248b221a5472e7e774510a4ff44406b3c4003b0793e3944cd3cd7defb3c3cbf563ab3211d39e9825539126c7e35f247c43549db8934b0a7fc33fc92fb2b403180290dad4228b524ff24bd5bfd23cfd49522d0bd69228e34cd20788fb41fef64261eb12ddc1d068fc41c8006ca1bc10fb61b4f4f56193c58c31866b64a17ded4c916358f3813104e3e12d6d08110b02d280d1870810c5049be0bd7b74b0b29938508f86c73079868f00644431b0414db55014df15e00de250d
  | 8, 1 => 0xc2bcb9dbc2795133c149ce2ac0a0eae3c0799467bdf73382bac284fab9b91e99b97fddbbb8777ed1b68033b8b2c8d7a1b035bc26af19a873a8ec3f60a834aa9da740fcbaa5abefc4a2f89961a16915fba0f685289c2d8d1f99fc660d993fb8ef983eef0297fa38e19793c34c944f7e2993b96263912708dd90c90f728ed411f98e5b58088b0aaf7288e3b4d6888972e988205e4a8810e076871d45c086afaf7385ef37388514c8338454fbe980cf09a47f99ef7f7b65c4107af43a037ad3bdb17a22df93778056e976c3ecaf7492c59d7107995e70de5ed76e0f76f86cd88bfd6c0f35376615b0be620e5e055fab27c35f9b69385f941f8d5b7e9ad65ab618ce
  | 8, 2 => 0xfca68050f9357504f7ca8876f65c08bef410ce99f2a2f1a6f09f62d2efd60c0cef2c4ba9ef2b7e2fee453c81ea9e2ce3e91ee5f9e8ac9d5be79cd046e68949dbe66e16dbe45822c9e439958fe23c1d7bdd17c87bdce1acd9dcd90103dc9233fdd8327811d647bc6bd32d3fffd00ae15bcf7084efc90a99a6c801965cc4f802ddc4eb4ad0c47e9c4fc425493c
  | 9, 0 => 0xfd8c2e70fc4a8ea8e0009cf6ddcf75e4c8e7d80abdf5ef6ab1eed1ec9de1a3178c85317c77cfa2d268906bd460d99f9b4faac722347272a92e27fb1720ead8521c0587e8
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xecde224c68fd0951
  | 5, 0 => 0xfa248293ee9220ede7e6befbe375dda3dd3d60cbd6de66b7d3942ef7cff0195bc4b2401cbd3c0a61ba0f36b3b9079b8cb584a122a700ec16a1a60a1c95a85977745b3e9572fb6fb86c2f541f6a7f6c3e5d7d5cd159c33117598ead454c5efafa442373b53965ba1d37e1e1c82bfe71382813e54c22cd8a481eba601103668995
  | 6, 0 => 0x3641fce3353d282c345dc01b33a53f5231b8a940314005223035eb552e9a84e02d13af252c74bd3d2c363dbf2a1e2e3f28c57a80288847d428341da0272d5cd52723a02226b795122647878e26274fe124d661b724589c0d2391b1f123720907233b19cd2317a3f32209032a213ffc1d20adb34520937b081f27ef961e844fb91c7488231a7aa333193c58c31933a8e416a695391644530715f878e614fafc6e14f4850c14d842f4137f2f1c134a7c851310042b1308d9f212f9e4b011a144451042728a0c64a4c40bc32d4a0b679bc60b377db409d1f039090a40b708e1c8670788c2fe05b6947b04f7a88b036b254801e3968a0139185e00de250d00173af1
  | 6, 1 => 0x7bf138417a392d5c79d821a6778056e97644e57b748db6cb73bd7efa70b712896fc3e1c66fbf6a1f6f1da0ba6defeff26da85ce86c0f35376a7c7744688a045165e686ec648e9ac163fa92a16386af436367835c632f3e5b62c84bc1626ca155602ea8bb5f0159565cde5e015c734a265c67ea155ac23af05a5f207d59f17cfe59122a2e562763a05456817a529bc7185226e617521934a750541f0e4e8d9b7b4e19aff94d53ea184bc7c6084b0b20564a7578f249d4f68847e38463474aaeba46f7299b44e8d1614487b702436756db435a7a1e4329ea8741d2e0dc3e8d4e403d4e8d263ab3211d3a50a88e383aecd0378bb1ae374343d7372ef14b36a17960
  | 6, 2 => 0xb039d6c9af21e4cdadc5c15dadbda74ead3bae9eacc240baaa539b54a9fdc5e0a9ccfe54a891584da7befce9a7624892a699f79ea697e303a6906c04a50f802ba4780543a46f7760a2dedd6ea053e50f9feaa6ac9fbeb7859e8094ff9dee83369cab79499c746fd29b58f90c9ad5a4799abe8ee296d78af096c5df8294e2c35d94d6d2ea932fbe5d9212c8e18f89ac378f5528658f0f9e398dd311948d57e6868c589f438b870e548abcdee08a74927889f0f8678779e3608723381686a259c586809db8848574248454fbe9842f2cb18402420b807cead0805f0186803329217f83fa437ea8dd3d7ea476267e30e3f57d4edb4a7cb6a0637cafe9627c7a2de5
  | 6, 3 => 0xe23c1d7be18203d5e105752fe0e12135dfb7c72bdfa4e046de829871de812b50de1949eedd5cb9a6dd0a36a0db099541dabe2c0bd99e3a7cd9731042d72ef6e7d6d27df7d62caee4d561412cd4f1b955d4d7c08bd490280ed401be7cd2ea96fbd1611449d07a2178d022ca69cf4d0a59cf2af9d0ce445665cd04ba6dcd028b69cb9ecbfdcb64db5bc988b09fc6d0b6b3c5cee099c584537bc56f0db3c38f61cbc29a6487c21c0661c04e7bc0c02daa4bbf0ce950bdc6c598bdbedf54bd56d3ebbb167764ba6b2ae2b8911905b8024f1bb7617735b58e25bcb55a5d6db553d069b4b5e68ab4336efab3e2ee9eb36dc75bb31fce6ab2768138b1e6ca2cb07b4b1d
  | 6, 4 => 0xfea9f313fe60ce87fdc9fcc4fc34b974fb49b15dfaa260d1fa1d79fef99f0792f977c1fcf9357504f823038bf75025d5f5c1e1c3f32ae1aaf2cf7005f24da73cf22a24c2eeeab952edac273aed29f63becf88216eb63c37eea3fc0d5e9fe8a88e87ed830e8202d21e62a6f4be5c49e2ae5afb0bce574f0bce56c7199e4d987cfe35d122ae2d2e271
  | 7, 0 => 0xc1d10880c14031d0c1160d90baa8f740ba6f52d0b52b0bb0b3bd35f0a4144e70a213c2209facd5b09b0777e09ab27d409509f5909497580091214980888e3bd085b89c9083b34ba080cdba907e1879e0746a88606f1334506e1df1406d2358f06d1bb8e06c2c24006a2691b068ac4d60683b9bf06803eec0662bcf80650b1ea060d47000608ea1905d9f95c05ac8f29059437fd058fd1ca0572be5c055b819c04b4e6bf04b487c50462846804568e5a044e3202040e5ca103b055c9039700730340d5ac032d829d02777ee60228c48d022465be021df19a01bdb098012983b701237f14011f783900f8c1d300e895ab00b1157500a225d60090351b0078c86c
  | 7, 1 => 0x17375353171ac17917004fd616eb391316b1fab3158c472c15691a6115371297152ca70e1506159014f694e3146806c514614921142ef68b13fa72b913f56fbb13e4fa9313cd792e135fda7d13542e0313499a661349309913338405131eb463131c2d1513104e3e12f01a7d12e846a912daffd212d00a7112bb919d12a98699122fb2c71215a896118db2fb1185bfaa1153d7dd107091000f8420790f05de770ef2969a0ed410a30e7608f60e56e9ba0e43a6a20e26a0940e08a63a0debaf2e0de8a0980db1bf740da7baf50d9fd3b80d8891350d68ab310d65140a0d6481e50d44ea420d3231bc0d1c33200d09b6710cd1d9140c69e3850c3074110c23d422
  | 7, 2 => 0x20ead85220cf081220c374842094afe12092927920788fb4205fb82a1fc505a81fb992581fafd28b1fa0183d1f9c50da1f76c7011f64e9a81f4bfe851ed6cacc1eaa68df1ea79a7d1e792a251e31169d1dbe30d51da2a19e1d9b6f391d65a76c1d2cc92f1d17f9221c2092e71c0fb0121c0a6ed91c0587e81bed40ae1ba8805c1b88a15f1b51e3ea1b4f4f561b42ca1e1b3b6bdc1b393b941b184ba21b11f1f21af1175f1acca5451abd45981ab6fefc1a7aa3331a6c4e421a5ee8db1a3e6ce019b9ac9d195cd0e0193e88851938115718d92e5018c3fe3f18c24ac518b431491836527517b1f1c8178bd2c0178524cf175f07ad175e4431175adcd11749327e
  | 7, 3 => 0x2b24a47e2b2088962afb64332ae9ea8e2ae19a892ac7ade82ab45bb72a50a5182a402f702a27c4f42a07838229ebe6b129e9720629bdfbf129ac1d462983a40328eecaf828ee7bac28548799283cc2242807a18e27febf4327ac4ba727925b50278f528c278ed9b7278b3f9c27315921270736e426c39e57265ae11626540fc9263b382c263175e02612403d25b89ca625a9f644256c8bd3253321d42521cb51251e1cce2508085d24c3a1b724a238a7249e80f8245e6b932459c9cf244d6ef423dc589723a5cf9523853baf2377a26e235f876f235b20ed233364fc2323137a22c8be2b22c0b53e2291ce80228b0e172172f921214878cf212869e120fb7acd
  | 7, 4 => 0x35c310e3359965283549db8934d68d1334c74b6634b4342534b1aadd347272a9345ab6b3342e4ebe340ebf0c33f48b3b33e63cff338480583345dec23318b47732fffb6932ee024532d2fa1d32d2070032830d13325478cc32205f0231fcfd0931d896dd31d487173194c6033192220f316ef2033166996e3160f2ae30f5c3a230c77cab30b1df7b30a95625308aa7022ff7b87a2f94fb292f5d5db92eff9d632efc43592ed020992ecf70c72e8c827c2e6cc0122e4bc83a2e36469d2e27fb172dfc0cfb2db468492da9671b2d886a662d8519242d6737792d15913b2c859eb52c74bd3d2c642ac12c15a4272c071b9c2bda3aec2b8a005e2b4a4e712b34244c
  | 7, 5 => 0x404df3353fed5a7d3f54890f3f00a7ac3ec7cbd73ea822ed3e721cb73e3caa643e367ca33e3190923dfe63583df485a33de670fd3dccf7ed3db62f8d3d91b2913d82cb9a3d6d90743d0bda083cea84683cb8ba673cb234363cad51bc3c7616033c323a253c015fe63b9b3ec53b72043e3b5889b53b0fa0343ac5c8833ab3211d3a620c8d3a5e6a4e3a50a88e3a351e7a39e79f7b39e3637339dde1c439dba33c39bb85c739a7684f3964f400395b30de39318001392bae5638bdebe038a753a0387d5445385dab5b384d475f38230e6f381ed65a37e605ea37d15faa3777801c376c3164375dd30e37263d6736f7317136ed612f36d1f13a36a2da9e36320cbc
  | 7, 6 => 0x495c473748ea353348c74cea48aa19e5487d37fc486f84c248571b9b47e2ad1447bc68df479cd0a6475281cd473b60c047283cfd46f21f0746bd83d3467c0d4f4656b54245d70f9f4593a561458c65e6455183d5451fcc844515633a44fe3b4944fb93e644f6175b44d9160e44c6df6844ad6e6744aa5a5f44a5626c4489a33b4479810c44406b3c441dd76e43eb415443e5e54b43be691143aa0fef4364f08c435aad05433afac8430e54a542e6806942939bb44292da054285c9b3427126774260e6af424790db42416ab5422db3924213fc504203259341eddf3341d70fd741d261ca413bce0241257d8b411f1f6640e9e11440ce3f1e40857079407a3118
  | 7, 7 => 0x5233face521bf6f451f68fab51ece33051df15d151da77505160ced0514354da510c00b450c2a5875082dc9f5082696e50766e16506903bc50649d0c504788ba502359954fe8276a4fd18c854fcb43744faac7224f145b194ee8a1504e56d92c4e4c84dc4e02c3b34dff654b4de9b1ca4de10af44dccae254dcc3b0c4dc1f63a4d86e37e4d70a06b4d685fb34d53db534d0a336f4cfca4db4cdcc3f34caf83244cac3a044ca84fc04c2f4baf4bf7893c4bc2fb7b4baaa2144b749a4c4b62af0b4b5406664b28d3ed4b0b20564adf431d4ac48e834a96d7ad4a86aa064a82eae24a59d08e4a515b874a3943fd4a37f1dc49f055c549be667849bd4d0b49b3f3ec
  | 7, 8 => 0x5d4c408d5d4600cf5d364f065d26f5c85d1424495cb4357b5c8c952d5c6eff7f5c0843a55bf0bba25bc633535bbaae445b80d3265b7e9ad65b5cb4d95b52fb1e5b39715a5b113d475b106d935adfb81d5a6e77535a34b43a5a165b405a0e93405a068b8059fdd49e59e0776659950c41594eb5f8592c1d5f59281fb458af6d3e5858655f5856fee3583ad9c058375ac257cb02fc5799db11577af2305708ed1a56fb893d5639aba456196c9855e5f21255c206ff559e54d9556b7440552fd42c54cad22054c64f7654af35ab5471a31a54697659545f7d3153a89b4e53775a3d535b62e8530297df52d56d0352b403b1529cf7f9529923c8529562f8523fc59f
  | 7, 9 => 0x69c1b81c6996d3856987dcfe697308a8696df9d06946d17b691825b8690b727468dd42f568c8685b68a770b86892733a68906bd468265af367df3f5967d4028067c3e56d6724af5766d76d1166d1074866b6030866b0a071669ade206678f12766732b0a66378b7b6637286665dc17ac658f1b7a656f9e186553fbb5646e80116469f7f4645dfdf3644d32dc644a63586449de8a63fd87e863e3b2ba63860eb863550b826347da726340cef5633e770663222b47622768b36209293561f8080961f57e3361d0d82d61b8ce09616c43e960f6c74260d99f9b5fd290335fc6e0f75fc392f65f941f8d5f8863ca5f3afc1b5e71a5555e69e00b5d974a875d544b11
  | 7, 10 => 0x734361d373414ab273322296733179c273257ecf72e5c50272cef55872c9ea1f72523646724aa2e0724a97ff722c488972032f037194813271536bb0714ec67b711e73cf7107995e70de5ed770d6026070cf37a170b91f1770940f2e703f952b70210f346fbfd7e16f9f43fb6f82c8786f5099bd6f46cdfd6f37b74a6ea50e236e93b71c6e6ea3746e42b25f6e3f76c96e226ce36e13ba556e034ace6e0167f06d07ac776cfd5b806cf887006cd9b82c6c882f616c6e429e6c62900a6c3d1a506c38737f6c2724436c12a7fd6c078c5a6c03ff156bfcbb626be60f586bc7fa976b9ba2696b671e1f6afc6bc16acc98926acc0c626a8cb37369f341f669dd5ec9
  | 7, 11 => 0x7d6d1f907d5fabb07d5cc7cc7d4e3ecd7cbec3257cb6a0637c84e8077c338f427c0843e67bc120417bbf1d587bafe2927b9d69ad7b8112ca7b4624f47b4336137b014f6d7ac1bb6f7aba1aca7a99baca7a7350947a6bd4a37a68de117a5ee85d7a23b9c8797f6a02797a3d157963b2037951c4cd79121f9178ff6d3478fb506d78eed5bc78d3a26a78a4672a7893bd4b7884c77f787e554878528eca782f85d9782e41c17811327f77ea602e77cfa2d2777aa6e97725aa1776b76c07766140c37641cd4076019a3e75de5ed4757c15b8757257ff7536b7eb752a1edb75094d6674cd3335747ad45673a4fe1273a18ccc73811ae5737fe4c773789424736faf3b
  | 7, 12 => 0x8738d03587338d5d86f5c24386afaf73869e05b086741e5686540f02863e55bb85a8baae85949558854738588544ff7b85013dca84fd1b7984a390ab84745de58454fbe98454169b84502a518428ad74841897728413832283f1de89838978fb838639b0832b7f9083202a6182fb2f9282ebe61c82db924682c79b4582bce2ea82b0203482a0a5cd8246702b8240eb618239e8b38224fc008205531681eb8bae81e5b85481c607048194aac78128399080cf09a480bdc826809785c5808534468048861c803cd03a7ff3c8af7fc4b4a77f8399837f0a18a97ecb136b7eb4f5b57e81f1047e6926327e5b4a077e2afdd57e0903ce7dbe2f727d9ba1ab7d7f0bff
  | 7, 13 => 0x911b582690d9a5a890c90f7290a9dcc7903f32ba8ff8c4bd8ff8b37f8fddc7c08f9dbeb38f5263cb8f46e4898f278ce78f2312a48eb8eea38e9c27f88e82fd0e8e2e049c8e1f01a08e0b8e0d8ddeda0c8dd70b388d22f46a8cf628208cc4526d8cada8398c91e9898c85317c8c6253df8c4fba928c1f48968bfb86068bde98928b90c8548b7bbfbe8b66b5888b0d39ce8b0aaf728adda8ce8a5bdecf8a1fa94789f6336a89d8701989cdb43289c62730896a4d9689538c11892609d8890b3b5588e3b4d688e0429088d6024e88ceeab78890e7bd8867d581882fe4d7881a256188137b1387f609b987eaf21387d4615b87a88903878c0c8a877cfac687772c9e
  | 7, 14 => 0x9c8a06e69c7516dd9c1440d99be584ea9bde15109b97a2e19b9120009b4eaf7e9b3fdaf09b11eefb9b03f6719b02a99c9a9e86c29a38ef4d99b78c50993a42ea98fde96c98f5b97b9896174398869346986ecdd1982c609498274bf397f5cd6097cb7a5497cb1e4597c41c6f97b047cb979a17989793c34c977cb757974c0cfd97466ebc9703a7f49701ea0696e9205996bb812f96bae1c096ad804596ac7d719643fb8f9625db159609cae995c7b1a9950489d794d482c194caaeb9948cf6609488d4d693cb861993bb4a76939e3f0d939830d893893a0a937e4a1c937ce30e930ec9ff92953bc392507cfc92262b7c91cbf2bd919600d69165d039912708dd
  | 7, 15 => 0xa50905bba4d83195a4c3cf8da4bdf210a499a856a47edaa3a47c058ca46a4ffca4632ee1a45e5e51a440cab9a4153c0da3f8c248a3d9f374a3d68f06a3a7f6f7a2e24365a2dfa68fa2ba9f04a2a94d78a26f773ea247b094a2371ff7a1b85d25a19e79a7a181d8fda174890aa16915fba1652d30a1649e54a1553658a135736ba0f68228a0e2f2f3a0ddaacea0db61d2a0ba0d73a0a330f8a05e3d60a05d76a8a02274079fcac03f9f92ae829f9162899f774fc09f5f5ee89edca78e9ed7abdf9ed10ad89ebe8e299eb945639e750f609e7032bc9e5a9d419e417a089dfcf2fb9df9cae89de1a3179dbbc1fb9d5d5d269d35dab59d2a1c7c9d27de489cc33239
  | 7, 16 => 0xaf2b46b4aedb2019ae7a2fa3ae572138ae4bbe9eae471e78ae4170ffae1212eaadac4067ad81ab2eacd0375faccfc2e2acb075e2ac80e19eac1f9ef0abe24dd9abdee781abcdda4aab79b9f2ab246901aad22e48aad0809aaa788568aa702b22aa315f39aa14397aa9ed9174a9d4e243a9bfe6bfa97897eda972df1ea9474064a912f540a9076dbca8fde661a8ec3f60a836fc45a81dfbdea817535ba7f53318a7d4b690a7cce589a7c72573a776bd25a76ca66aa7411f92a725d964a7057f7ea6dff239a69bfac8a68c531aa67a042aa659d974a64eca2ca6433eaea636c8d4a6336a6ca6118dc7a602856ba5e7a40da5e54671a5cadef5a5b9f84ca51d41dd
  | 7, 17 => 0xbacf978fba878c7cba6c81d5ba69b173ba64067aba0e23c3b9f27546b9f199dcb9ef58b8b9e173cbb9bff110b9a6091bb986d308b94d5161b94126a9b9307575b8b59a7ab8831a24b87e425eb86f7711b816c3aeb7c480c7b7bb2979b7a5259ab77f15afb7078f21b6e0d963b6bf05bcb6a98743b69b3de7b682e0ffb669ddbcb63fa346b630e7cfb5bf950cb588f7a8b573dd42b56213c2b558bfa2b548296ab508f8ebb4eb1f3db4a304a0b3efcf01b3b2543ab396fc39b3768a53b357d096b33c71a2b2dedc73b23489c8b21c4d0db1eed1ecb1cb238cb1b79905b1007491b0bfab86b07896a6b059a3a0b0272785b01f662aafffa87cafe1a008af7df278
  | 7, 18 => 0xc79b7410c7828ffac75c3958c73a25b7c720e6cbc6c40bf9c5f992c4c5c1b846c596c520c573872cc56f8aa2c550bbcec52d6ad5c4df1554c4c7dad6c4a247bfc49044c6c446ad1ec429e806c37fa2afc37d09f1c36f10aac36af2b6c32f05ffc3058ccfc3053673c26d5179c24e9453c1fff3ebc1def2d7c1a87b2fc1a68b30c10976dcc0efae25c0c2cc66c039d04abf99ed13bf20112abf180a8ebecd91b6be3c6e5fbe3c4ebebe177f63bdf5ef6abde0fb67bdd9aa67bdc6c598bda31b53bd440303bd36970dbceef793bcc0e22cbc8076ecbc779e29bc646619bc442b1abc32fae8bc248230bc191cc2bb92ffdfbb7e6c19bb354a2ebb1842c4baf833a1
  | 7, 19 => 0xd3148922d3015bddd2e5c032d2e2a991d2d418c9d2bd1f97d22edb02d1a23235d17670d6d1763c27d1617615d1417936d13aec74d11b6accd10ca061d0eb7b64d06ef585d02d8b6ed022ca69d00ae15bd00539b6cfec0070cf9cadb9cf3b7121cef3967bceadde0ace575219ce3d2434ce0f4bffcdc741a8cd18e165cd0b64bbccedc630cc833a01cc7ad8aecbb22538cb85007ecb71ca74cb705d7fcb174e05cac4810ecab0ee13ca7ea801ca49b19cc9a188dec9952817c9533cbbc8e7d80ac8e178ebc8c153a4c8b8ae38c8757159c86cee37c869666fc84b4898c8453473c837a256c80da0edc809945fc801965cc7d58360c7ccd8a1c7ad12f3c7a00fa9
  | 7, 20 => 0xde829871de4c52cade24c371ddf3e674ddcf75e4dda3f3a5dd7bb30add3f697ddd0fc0bbdd03dc07dccf52a4dca48874dc8f9b14dc39dea7dc2c01e4dc25b370dc07128adbe709b0dbd28eb8dbcf903ddba68761db92a115db91d9d1db7224c3db636a29db43d28fdb232aa9dac26012dab7ef03da6f9495da2073abda05e62fd9d20713d9aa06f4d958914ed8de9e1cd8cb8ae6d82a7051d7de099ed7d7737ad7b3785ad79f52c8d743b827d6ea5755d6911ec6d66532e1d6622fb0d64f8305d5c789dbd5a8bb07d59b1c21d5634330d561d31cd519c844d50c2b14d508bacdd4bbfd43d4a4e135d49e8d99d490280ed3dd1137d3b65625d363374ad33d3138
  | 7, 21 => 0xe9016d77e8ecd4bce8d2789de8c4ca60e8be78dce8604d6ee824cf12e805f7eae8044050e7d4cb94e70eb147e6f99355e6b88f0ee69d68b2e68ba344e66496b9e655ddaee65151e6e6338d23e5eb8390e5e2f4bde5d790e5e5aca22ae57d8201e57a6aebe54bf9e6e541f212e50561c4e4b4cb75e49c7d86e3e22f13e3cffe2ae3c55cade3afc4dfe3a1bae8e310747ae2f15284e2d2e271e2b4d9d9e29814c1e2977cfee23c1d7be2387c2ae1fc6072e18ebbc7e17e72fae1736a05e11028aae0a3a690e08afb25e05ec825e025f828e0009cf6dff54367dff4acf2dfe5d65bdf8210aedf567410def9d15adeddbf48deaf440fdea93b76de976f2dde866314
  | 7, 22 => 0xf18de29af1752124f1040d8bf0c1ff70f0975b12f041ca4af023c18fefe5197aefc820d0efc3069eefaea7f3ef96a41eef897ed9ef7a73ddef59dff7ef47fe51ef2c4ba9ef08f06eeed0b7eeeecde0fceeaac500ee5faa1fee52e4ccee4af655ee1cf646edff6cf6edfbb6caedcdaa5ded4b8663ece79a4decb71196ec475a7bec39a0e7ec26dcdeec012ef8ebc895efeb97e522eb560f11eb2454e9eb1ed58ceb1ce040eb0fee3ceb0c351beb0641bdeac532dcea87d6e7ea83098dea7ac361ea6444f6ea5c8ed3ea55f624ea4ee0faea4ce380ea2724d2ea11b4fcea066a28e9fe6699e9ec327ae9c5e798e9a7d1e6e986e89ee970a04ce933e515e909a268
  | 7, 23 => 0xfc4a8ea8fc2ba854fc140678fbf81131fb34881dfb0336dffaeea425fae20524faac9a6ffaa24f5dfa488ef3fa3d2e5bf9c70de5f98e17f8f97cb620f955dcebf916f814f8e9cb2ef886cc74f7e316d2f7d692d8f7897856f7649430f739b7a1f72722b6f72385faf71c5d18f6cb9ebcf6be0e9ff6addce7f6accfe8f6624c0df6567301f632c59df5fc693cf5c1e1c3f5c179bcf4cf34e1f4b58167f48bb7f5f4659731f45c888cf457c975f41d5be6f3cb98b0f386aeb6f379ffa3f3499f4df340952bf32b38ebf2ebab69f2cf32d9f2b1d04bf2a6b244f2a2f1a6f2953a46f27ea761f2658af6f23987b5f2143535f2053edcf1ea4cb9f1e6e485f1e08101
  | 7, 24 => 0xffbe21e9febe3caffe89611bfe86355efe84e19ffdf1cc73fdd6aca8fdb0a701fda3859cfd90e0f1fd8c2e70fd5bd256fd4113eafd3ea3f4fd10abf8fcefbed7fcda3283fc76d98afc7133be
  | 8, 0 => 0x1050b23c1024013e0fbb5b380e92f28b0e8372e60e67f8060e43a6a20e417f3f0e3bbc5e0e37ec810e24d1280e01e1400de931140db4c1470da7baf50d7fac5e0d2ca1b70cffca580cfa1c960cc041780cb92f6e0c7c5c2c0c5fb4c20c3e92340bd00dad0bb3c2ec0b64fd180b2a6ba20b172fa80ad60ace0ab9043a0a6ce5cb0a3be3dd09facd5b09ebdb2b08f960ef08c9408a089539ba0872c606084ac7d907c1deb407710613076a49b5061a0db80488589004131c0903e47f3b02b61992028c0c57026d3d8302432c68020de1b8016dcc220130edf901045c7a00de6d8100cd92f600c1da4c00b084d1008213cc00731478006abfe40046e71f00173af1
  | 8, 1 => 0x21e7683221d7fc3b216ebe182163d27c2147529c20e1de62209b60c6208a6b35203da2e62017e1021f4f14e61f46ec6e1eeb40381ee4195c1e956fe91e32c8bd1e049b011d9b03cf1d7eef7d1d2354dc1d0dc18d1cf87dfd1c59441b1c1aea371bcc21c51bba68451b3864871b28d11a1b184ba21adf64641a83070a1a2beea619f04e9219ac1cc91986c9dc17d470b81792595d17419b011722cc2d17004fd616091848158359ff15777e8b149f3611148bf6d11462bca9145468ef1439dc2314332865137204e11350c6a7134d4870132c00b912f83c5b12db873b12a84d06125528501211f221120851fd11d1d88811a2a764111f9f9510b499f8105cc852
  | 8, 2 => 0x30fcaa5f30dc582130c4797b30270e302fe0b9ca2fc4d3552fc44b4a2f9ab8592f626d3d2f35d11e2e9f1a022e61ab732e402b722d4211c82d21dd342d17b1c32cfe8baa2ce940be2cb515d62c91b97a2c89ff622c7b3ab82b8df1b82b6d45022af0b6222aedf6af2ab77d3a2a9d5e432a68081829860cfb292a725a2921b7e228ed15c0289e0c9c287f3dc8284f34312773853726d4e2c7265fbc962625bb48260a344226090c9525998c78251dd74624e2373224b037eb2478b27c2437f8d6242c3cd824188f442410105423d7257f23c969c6237879ae23725f63235b4fbf2342f58f23372a762300b10122ed7b2b22e9eb6b22cc87d8226b37b72239d343
  | 8, 3 => 0x40f323c340d1e0f1406c6b6f406280f6405819523fc26b603f6e3bb83f1d96c23f16798a3ed789053e9dade73e7b4a083e3190923de670fd3daf50223cab3b713c8c6c9d3c369c323c34df3a3c0c633c3bfafc1e3bb6621b3b9177683b871b053b66303d3acd28b63a5455dd3a2fa8e23a2d2dad3a1bee393a05752039f6b43839c9d50c396050563953f463384527ab383f06d13827ee0d37b85b4337b3d72f379886053751041d367185c235976d0c34ce7dfc34a4f2d034a00cf7347c53183477f59b341c5afa33ff95e233e7513633b2cd64334f47523324113b32b3359b32a2a9f731edeaf831a832a4319a664031790a4131695f9d31608b2231068c8b
  | 8, 4 => 0x505e63cd4faa22814f82b7604f55b1994f3e2dc94f3bf3b74ef289aa4ee2bc574eac42e24e9b85bb4e5a13424da98e344d5ee8f14cb984ea4c45d5dd4b90ba874b351fe64b20205c4b11b40a4ab0cd164aad6eae4a7578f249f9e12749e056d749ca8b6549b3f3ec49845fa8496bcee6495f937549555fd04903f8d448e733bc48b258ef48a9effc48a138c248938a1b48571b9b4804d5fc47283cfd4726c7da46f3dea746d85e88465818dd46332378462e98eb45fbdd3f4522009744e8257944d5a8ca44890725444c4529440db4fa4404551e43e16da443df43f543078f8a42e6806942634839420d374041d2ba7241a420be4179ed88411423c141040b28
  | 8, 5 => 0x6008b47d5fdd36f35fd269615fb9fdae5f7d64a05f5021b95f3bbf1d5edbf8195ed172ca5ebb67595eb2743b5dfabd505dd164a65d918e7d5d88d69c5c51b5f85b99bfbe5b945d275b010d7c5af2dbf25a44098159c22dac59b785a359868d9859614797591d08e25909c26358ffb6e558c8d45758c343a45894d29f58808de45844edd057e926fa57db691a578b0a865760eeba5718d6e356f1b81f5651ed8f54d0b2f8545e3919543b020353f405c653cb4be353a4418f538572bb537264d1533f63ac533c0fb95309ffe252ec2ba852df7c0652cf270752caad67528958965200b96a51f39fd2519ed554516d1ac9515cf4cc5122e7135111f170509dfff5
  | 8, 6 => 0x6bd1d05a6b98395b6b6efd486b4019296afc6bc16ac452016abd067b6a9e37a76a8f7eed6a3212f06a1fb53f69f1443a6998abfb6926c826691c4c0168f6bca168eca5f068c0b16068a3ec48688bdf696875487e686d10956850cfac67daac3967c29c5a678dbf05677f119867624c8067082afa66ee380766c6fe0366a025b8665874d56656f2b56637286665c7801a65a7f1b46568cfe165266fab652528ee6502caa064b99d7b648737326462b50a645cca886425cba3641b04216410b2bd640412ce63f19f8563b8310f63b6c3346332ef67630997f96303779762d8b2b46190b62a617824c86105122060df28fb607c867160658b22602079f2601d7a36
  | 8, 7 => 0x7b1107587aae34467a97de4a79ceb5eb79c4b23d797593ea79544009793ff9c27908a88d79061ea478dbb97978bf78cd788a64f7783b872477ffe71077ea4f6177b94cd6779f56d97796625a77874d4e777c8f8677623a57773e5d8b7723f1b57668e6a575ee6d47759e6f8174ec57d074ea2992748a949b744c5cc77437bf937415e3527400d193737894247332229672b9028072903af6723fed657212fac571fa139a719fd7cf71892d8971877820715c1a07714f526b70f3e5f97099da54708e54b0705ab8816f2c5a3f6f1918b96ef8ac436e0c18906dbf510d6db70c7b6d6e766c6d6be3226d257f696cef759b6c9eb5a46c4845716c078e116bdab165
  | 8, 8 => 0x8a05908d8a02fe1089b8d5898976aa1c897232758912d88688d6024e889f072c888994d1887f30c0886b0ac988553b9e884897f5884555a28829c92188137b138811fef18795a579873a0ad88706f82d86e8295986e1b17486bb7f7b864bd7ce85544cfb84abef3184677c8a83e2842f839a5b0b8339980b82a0e46782913f7981ff527c81dd16ed8193b2e7818c5bf281893f64811e8cb680f3754e80a60626805b32b880537a45801d00d080056adc7fabefdb7f3e19877ee7a19a7e584fb77e2ce4147e0f74597dfe730f7dfb273f7dd443ca7dac4b4b7d458f287d20d78e7ce5377a7c8277537c7bb2c47c03ef607b803d507b55b4627b493b557b30e2e5
  | 8, 9 => 0x99aa0465995c7e07994f1a64994468d69905bc379778dd53975135ef97383e0897188d8f9619302195c6afa99525ea32951e0f4d94f7792d9429c94c93f4781f93c2b970937b7d71932e2af59322a3da930dde6192e9030392e66b1392b2d8579299023c9276b2049275bb0c9257562592085614918d9c9d913dc06e913b6f8a91341b4490a871e5907b5f97906cd1d19067db2a90034d1b8ff8c4bd8fc696028f63c2f08f46e4898e8c43ab8e8444958e7d50858da34f8f8d7205bb8cb9acb98cb225fd8cacbb188c91e9898c7af5e38c1f5b428c02962a8be55dee8bdcf9e08ba359878b4f7ecd8b4562e58b31208a8b0ee9708a5dfa538a3401928a225a3f
  | 8, 10 => 0xa7ed4b39a7412e11a71401f5a6c1f16da6a32299a69e6a00a603838ba5def07ca55cca38a4f191e9a49f26f7a46a4ffca4517c53a451420aa3a58a7da36c5929a332df2fa330d7a2a315ebbba2fe22daa25e27d1a25bdda7a22a26a8a227ae5ca219cce5a1f99f92a1943298a0ccfbc8a0bf54d2a0a4390aa05d76a8a02d00bfa002903a9ff6874a9fe0b6309fb5a3069fa6f5999f9478ea9f8a30819f68a8679f1b9f6c9f161c089eff3b5c9e62666b9e5a9d419e27089f9e1348f79e0f73929d90fc569d73e40d9d34bf6a9d000b309cfae44c9ccc07609c8a990b9c76cc119c4f5c8e9be095859bbee8a09b9120009b8041769ae4f72e99b818a899b2a076
  | 8, 11 => 0xb8e4649cb8c595c8b7ca3328b7b85af0b7ae280bb7532201b73595dfb711c482b5f3f617b5d464eeb5b50a7ab5b1ac12b5303672b4cd6360b47e50d6b42bd361b3ede505b3e6f5b4b326933db26dd197b1f699ecb1eed1ecb1e6ca2cb1de8627b0f56c2bb0ef1484b0585f88b02493b6b020f96faffa341aaf74ec45af4fd2d7af1d0939aee2f3eeae913105ae19ea50adfadfd9ade15bcfad03a9d4acc67250acb235f3aca85e22ac3eaf1eac103e19ac08488cac06c499abe0c65eaba741d7aba5264aab887303ab5c56b6ab3ba194ab1fcc83aab81ef7aa94425daa242e2caa14397aaa0d880ca9df1707a92eeb01a9015c32a8839fd4a8631b4ba856acc2
  | 8, 12 => 0xc81fd3d7c81f031ec80e3117c7a84479c6de340fc6b17d96c5c03c17c517c378c4f615b3c4f0e310c4c66b10c49044c6c48acafcc43dfd1ec4214646c404dde1c3e7cb06c343b155c31187b3c2c75249c29e5fdac26484bcc1965639c13753f0c11744f5c0efa638c0d480dec089b454c01a211ebff50283bfe9b94bbfd55b2dbfb33fd6bf48148cbf2edc2ebf100d5abed9bcd6bea81983be71a00ebe17ca27be0d633fbde8fa0cbde201dfbd633634bd392e7ebd0f9ed7bcd3fec3bc87d7f0bc6a7a0dbc23e9e1bc0a55cebbe79520bb664d64bb4a4828bb477f8abb3ae4b3bb354a2ebadf4a12bac8c868ba9b8db4ba0ef1d9b9b116d9b942eb94b90bd2f0
  | 8, 13 => 0xd64eeca0d63dda3fd6011ce1d5aeef57d58cdd46d561d31cd4a39d1dd477408fd4208965d413cdeed405a20ed3ca01fad3c4eec4d3a829acd3833d98d3607d44d2e92712d279f976d2630d14d2491cbdd2461d6ed1d2e95ad1b88831d17670d6d1706509d127b6c5d0b224b7d09d23cad031e602d004750ecffd0e34cf6427dacf511c5ecef68fb3ced11fdccea57d58ce9ded2ece95a019ce6ba23ace62e738ce4d24e7ce2cc8fdcc9ff8cacc8d94e3cc69bd2ccc464840cc293c90cc0e228bcbecae11cbc6697ecb4a3c75cb3e456ecb35c262cae6eb23cadabc58c9fd13e2c9ca4098c99bcf93c95bff45c8e7d80ac8b6410cc89c7f9fc888a0d0c85a2fcb
  | 8, 14 => 0xe61310d1e5ccaf69e599c291e540b076e53efb9de4435d46e3e85e36e35fc063e348632de342017ce311e9b8e30425c2e3016284e2e760aae2df2e6ae2d24b33e2cd795ce2a2ceeee1ffb00fe1f99565e1adf2dee1597fcfe110da6ae0c0605de0ae0758e0ad8df9e0930053e0152f3adfce88fddfc383e0df9585bddf46d827df030dccdee2234fde6312c3de545d02de2c994eddab8c32dda5b298dd84ae39dd778287dc887696dc796054dc6a7cd2dc6412d0dc480f84dc3068fddb975fd1daff5757daa7d9f1da943fc1da905ee0da6730a7da41b0e6d9fce9a7d9cab7a8d9a671bad99765f8d95d8adad905b277d7852c68d73a36a7d6ce7d0ed6622fb0
  | 8, 15 => 0xf32e0685f2e4351df227466ef1da161cf1c76d4bf191ebe5f1874119f181eb93f146191bf12580fbf0b02ae4f08585f2f0764fc6f04f0c7df04a7ac4eff21729efee9e8eef10c195eefcef24eee6c193eeb3483feeacfec6eea9ec6cee7f03d2ee4528b4ee1bda18edfdd747ed71a877ed4dda38ed28ea7aecfa7975ec6d350cec5cb156ebc412aeeb960920eb7e7db9eb773a4ceb5d21baeb3a2fb7eb1b118eea066a28e9a79f97e9763f82e93c20a5e8bb30b8e89d74d2e87f90a4e8696b27e849cc8ce8439a10e8160beee815290be8131133e80bceabe7d16286e7cae9a3e7b2ef8fe77a5f36e7752a62e732a277e72ff55ae70ad7efe6ca4e6ce6992d4f
  | 8, 16 => 0xff823013ff53bb8dff29201cff10122aff061810fef8b583fe6c91c6fe49a1c1fe25f891fdfe216cfdf1cc73fdf1af4ffdc5851dfda2f005fd79f870fd5bd256fd510901fc4a8ea8fc3801bbfc1f0c10fb931d6ffb3c6364fb16699cfabfe53bfa660d3ffa577413fa379c3afa2d26f0fa17a253f9dc023ff99bd50cf98a5095f97eb853f9727d89f8e3b4b4f8bd02b2f8bba07ef8154f0df802b2b3f7b9b46cf79cef54f789038af76ff88df741e94af6cffd84f6ae4aa9f699840ff63adbedf606c43af5c32c37f5c1e1c3f57eb712f566aea4f547d686f5081cf4f4babccef4b8a790f47d2397f419416bf3b6c504f39e85fbf39b6382f38e5f5bf34cd559
  | 8, 17 => 0xfffe3a8afff79207ffeb6acaffccff60ffc21532ff8bf32eff8b4189
  | 9, 0 => 0xf9034649f8a07337f7c0f4dcf5c1e1c3e82451e1e6e8fb92e49264a9d5db65ebcf043061c1fff3ebc1d182e6c055872ab8bf67a7b81f6c9eb7e8f329b1418643af6b4932a85a4709a1649e549ed41d53979e5bba95c6afa98c2a2b728aab6e5f807e4b48805f7c747c183782757b427b672e5f966151ff5460f664b351f7e0ff51bc40eb5152bc3542e3220139d9d4113939be7b388dcca529120b7428166d1d2675dec5154374e00c6f8f7606716fb106379493
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x29080101d2100203
  | 5, 0 => 0xc80824058c404817028210080100103c60824059010480400a4083e31012050020820f444108171880902e05042010020020600000014822010064041202609804098052080c0080081d11042050020820f8c4048171880902e3101205000000040040040f202090151104205c620240a0052041c00a4083e3148203
  | 6, 0 => 0x40000000c00a008364041204c8082404000000100000003b04c02020028020c0000001400a088290440204ca0824000051041482201020000000560980408000000148220101000000040020820c0040441702a2102605042010000000f9510080f102090160544204c0a88409943048080000003801411052088040000000018000000190440200c60824060000000f0a60102605042010000000e0000000c0000000304c0202001822080000000b18209000014410500000006005044140000003801041060000000b9010480d8260101314c4204208804000040441400a0882e20412010000000588104810000000280000004
  | 6, 1 => 0x822039010480800a088280000005208804038530080f2020902001401060028020cc13008100020880e0504200000822040000001400000039044020400288209814108040000002e5041202609804080040040c002088200144104000000040000001c00a008362041204000000040000000f2020901800411010000000c0050041b2a201008000000500200206005004180082083631012050000000b88104808008208300000007000000000050041800a0083620412030000000f94104807102090080000002000000099510080982601026304120200000008000000140000002e40412020000000f8810480f202090200000005
  | 6, 2 => 0xc218240641100809024010064041202ca8804018430480c000000380144102000000060000000c00a2082800000076098040800000017086090180000005000000059430480c00a2082e404120200200207942048000000003800000040020820d8530080800a008300140106001882058d10080400000031044020200288208c531080c00a2082001011050020220a4110080c000000100141105c60824098810480c000000300000005ca182406000000000000002001441040028020c000000180000002e10c1203c4082408000000080000001650c1202c8082408411008000082082e05442040028020c00000018008208360544204
  | 6, 3 => 0xa0000000f1020902634402010000000e0000001c0000002304c0203000000079430480c0000003b04c0203c808240800500418000000380140106ca1824059410480302a21020010410660980406000000180000003e10c12020020820b9430480c00000019044020460980408000000132820901e50c1203c8082404000000080082083e50c1203001822098430480f02a2102631012050020820c001044008220100904402020000000e00000010000000180104106629884044110080800a008300000007208804039010480f102090200000005c0a084018810481000a4082e20412020000000ec130080c000000200104100
  | 6, 4 => 0x2104402030000000f8c404814006088200140106ca8804040000000c0086082800000050028220a411008000000000650c1202c60824080000000800a0882e20412020020820c0000001c00a0083304c0203c29804098c4048140000001000000050000000b9430480c0000002e31012050028220ac130080800a008300000005
  | 7, 0 => 0xe4110081000a2082304c02010000000d4441080302a21008580e2010028820600000014008208062041202c21024000000001c00000028000210300000000000084130282100800c0104ca01c404001044100020882410022000700440594104800000108000140106208804000001840400000028000000200004205942048030042900000000060000000a00300413282010080002103609804080000001f1820900605442010000c2098c1048040001081001441020300440400000010822010100000005609804038c1048030a40100511042010018a20800510410822010100144104c4804400000000032a2010100000002
  | 7, 1 => 0xca08240594204800000000280041104c001440185300808000000300000006000042080000001b02a610080104100ca182402000000140000002e5041200000000060000000400820808280620000000002005104031220100000000070000000a0000001f0a6010080000005c001c4020000001982601008000a1000000000e0000001d0a42100000000016298840400410400000000300002104c4082401900088000000003801041060000000a0000000b286090090440202c8082405810188040000002800000030020820c005004180000002800000060020820d942048001c03101028022000018a2099010480a080110080104106
  | 7, 2 => 0xa000000000000003800c11030000000a000000190a42100001011050000000e000000000000002d1104201000000000000000f28011010004110300000004411008042c011010014010682080401951008040005080000401040d1024019431480a0805100304c0201c80044020000001328209008694420000280206004104180000002800000050020220a812008000000002800c510200080204000000171820901624022000000000c000000043420100000021030000000b9010480b1820901000000040000000e0000001400000018000000700000006411008110a4210064041204000042078d1008040000002800c1104
  | 7, 3 => 0xca10240000100404000000000000002000000060052041400000038000000700004207840088000000002e0504200c40824039410080000a2082650412010000000a001004102c071014100a20000004208001044032860900e50c1201ca182404411008000000003605442020000000781410804000000261480200002802038c10480b0242100104402010000000e00000018000b081204802000000c205853008042c031014100220000000008000000171820902650812000d182402812008000000003e50412020000000f8d1008080000003e4041204001882040000001c000000280000003c6a8840400000004008208000104106
  | 7, 4 => 0xa0208402c13008072840900000000050000000a002044000082083000000050000000ac53108080007082000000040000420600100400000000380000007c60824000000000000000026354020100290200812008000000001e040620082004402000000000003082314c42010000000e00000010000000080000005c680c40200000016080510000006102c60824080000001f0a60100818022000000000a0000000000000028580a2002088040400000014822010000002100c68804040000840f0860901000c1104c2004400000000172820900e20412020000000a00000004000000280000005ca08240400000014000108200000006
  | 7, 5 => 0xc0a884000003840f1a031010000e1040000c208000184070a40100001411050000000c0000001b1820900e50412020002c205853008040001081000000050000000f94304804000000380041100c098840200000014000000280006104ca182405881048060805100000000070000000600000008006208180000005000000040000001c0000002904402000000000a000000072020901650c12010001c2078c104800006088180104100a2280402812008030282100000000050000420800008404822010241006201208804000000001702a610163402201030044000000840f0005100650c1201c60824038d100804822010000000007
  | 7, 6 => 0x1c205814108048220100800411040020820c000000180001081304c02010000000c000184040000002801441040000000c00000004002088162041200c40824021a10080400a20820000000620880400004104040000003304c02010d1824028521080000a0081000021040001c2070410080302031001044020000000008000084080000001000401030000000f901048118a621008000e1030000000e0000000b0aa0101000000060000000a000000171a0110080000006030044040000001c000000206840201c60824000000840f2a201000000000100288208000000140082083000000070000000784008804000000000144103
  | 7, 7 => 0xa000000170801100838022010000000e0000001b2820900000000070000000b8c104802908210005806200002082000001840b10209000000e103c48044001a500808000000286840200000000080000001b10209000000e103ca182404000000198a62100e50c1202c0988403881048070a4010063544201ca004409853008080001080000000050018220800018410000000180000005000822080000840c0000002650812000002c207840288018260100800000070d2884039410480b28409000000e1030000000c0000000c00a008180000006a228040394204801826010105802200c0a0840200100408000708100000003
  | 7, 8 => 0x1822080001840882201010000000442908401814108030062901314c4201c0a08402c1300808006088180000007ca1824040000001b02a2100000000060001c206c13008100000003904402010000000194104800000000280002102002882080000000c000b0808014c1030000000a0000000000000038000e103409004000000001b28209008380620100004206000000140000003000000050000420400410418006088262440200ca18240589510800002088062041201ca880401881048040007081000000060000000f4c50080b0a40100000000070b2084020000001400a008341081200c4a884001a204800822010100080100
  | 7, 9 => 0x40900400005304098260101610022010000000c1a2048000000002000000070018a2098101880b2020901000000060000000a0000001c000000280000005ca080401901048080000003e24022000000000a00000018000000306840200c201c40400000014000000300000005c60824020030440c000108100000005c4082404000000000000002e100e2010000000a001004082c0310100104101002882080000001b28071008014c10300000005891008032820900800c1103c29804020041041b2840900000000070000000e0000001400000000014c1032088040384008800000308201802201208804038d50080b102090060504200
  | 7, 10 => 0xc1300808000000365041201c608240200310410000000000000007001822068521080302a6100e0484200c0a88402000000140000003000000070000000e000384080000003000000050000000a00500400006208241080200002982068120080034a21000000000520880404001004080000003d11402000000000d8c1048030840900000000050000000e000084100020882000411020000000a00000000000000361480200208804048521080000000030004010100000008000084098a62101410402000000000b815208032a20100000c11020000000a001044100000002e5081200c010a4019420480000a008300000003
  | 7, 11 => 0xc6a884039430480800208808180220220880400000000188220101001041000000000a00000014006088200000000208804040000001b2801100800000050000000d901048080060881c10402010b00440200000012086090080000005000000060000001400010808000000500180207943148040000002e04c4201c4082402812008030a6010120480200c0a08400000584080000003000000070001c20584204800000000080000004c0a084018530080b182090080000002c200440000000014342010063041202c0a0840181410804002008080040102c0a084020000001c006008210440200000000078901880000000028580e201
  | 7, 12 => 0xe000000140000001000000050000000a004104180000002904402020000000580314808000000200000007000000060000000c0000003800021040000000a00404414008208300040104c29804040000001f1020900e50c120103004401815108040007081000c01030000000a000084000082083104402000020820d900088000001081614c0204c6a804040000001000a2080800061020000000c0000000c0001081800000020000000a160188058a6210080000007ca1024000000000f2a2010000006101001802060000000f2820900000000040000000a000000140060882000000050000000a00000008000000265041201
  | 7, 13 => 0xe001044100020882000000070000000a000000140060881000c0103c408240400410404000000280000004ca102401404108000003081e5081200c6082401881048080000000e14c0204ca1824020000001c0082083038022020000000e000000180000002b04c020200004206000000180000002e544020220880400852108018260101640022000018a20800000014000000280000006c68804020000001c0082080b04c02010000000c003004080003080610c12020000000f881048080000002800000060000c20400000007182090000000003000000079010480b2020902650412010000000d94028800000000100002102
  | 7, 14 => 0x40900400000000170242100614c020160980402000000140000002e3406201000042098810480800a208262041200c2014400003044080000003620412040000000d814108040000001858022028200440194304807102090200000005000000080050040c000308000006104c40804018910080328209000000000562988404000000171820900650412000001c20600104407282090080000005ca0824039010480b2840900314c4202c40824018530080718209010010410000082209815308040000002c1040200000042060000001c0007081511042010700c405895008000000001001041060000000a00410404000108200000007
  | 7, 15 => 0xb00c401881048132820900000000050000000c1a100800000000300000005c290040000058400000108200000004c0a084038141080310209000000000500080206004104198a62101000000050000000400000014000000162544200821804020000001800a0081800000062088040200000010000000280000005c001c402c53108100000002410022000000000200510408000000380000006002882080000000b02821006500220000000004411008080000001650402020b00c404160088020803100000000060001c2040000000c00000030014010300000004000000080000003650852000000000c81200802084090010440201
  | 7, 16 => 0x241100804000000300140103c29004001603880b1220100000c11040000000a000000140000003e14802000000000cc5310813282090006940201c001c40588104804000000362402200c0a90401901048080000003000000060000000c00000014000108180000005000000019410080834a0100869442010000000a0000000000000028000000500288208004104180082080e2406200ca1024000050040800a6081e05442004090040194204802080310000140106ca8804019430480680821000014c103000802060000001328209000000000660980402005104100000002650412020028820800000014000000100000007
  | 7, 17 => 0x28020cc5310807282090090440200c6a804020003840c000108205904200000042040001840f0042900650c12020000000a0050041b02a2102104402010000000c0a008800000000300006104c0a90400003004080000003e3041202002802019510080b0007101001401030000000b94204800000308100006103ca182404000000140000001800c11020000000600000018002088120480200c608240200038411826010080000005c080c4020000840d8a621008014c10200080207881048040000000800000050000420000000013020310100000005000000000000001698a0100904402000000420600104408008208300000005
  | 7, 18 => 0xc010a4000000001b286090102806200c60824020001840c0007082000000060000000d881048132820900800411040000000d815108100000002a048020000004204c130080800000030000000000080206000000140000001800000050000000a852108030807100e0504201000000080000000b2a201014100e201ca0824000a008800822010000006102c480c40000000014000000082806200000000020000840c0000002800000060000000400500418000000200104100001082018420480320011008000000520880409942048000020080000021040000000a00008405826010262041202c290040000000010000708200000005
  | 7, 19 => 0x1802040000000f028210080000005c0a88408004104041c03101000161030000000b8c104807284090000104106c21824039410480b0a601008000e104002082021a50080000000018000000600182208000184000000003b04c02010000000b8c10080b0062900e5440200000802000000001400000038000000742908400005104000000003650c12020000000285210800000b08180000002ca18240381410805024010000000006000042000000001c0000003000000060000420600304410000000200000006c40824000600880400070821044020000208202000000008220100800c11040000000a00000015826010110440201
  | 7, 20 => 0x80000001c000000080000007000000080000001c82201000000000300080208000000172a2010080000006ca082404004044140000003000000070000000a000000080000002800000030000000a1a100808000108180016102c0a08401042108000020081000021020000000f881048050a421000580a200000000000000001800000010000000060980402000000108220100000411010000000c41100800822010100000003c0a9840400038410000000280000006ca182402003044100000003b04c0202000000060005840c000000280000005c0a08401485008030a6010080000006c21824038c1048030a601010000e104
  | 7, 21 => 0xd1824058c10480000000038000000507004402000084080000002620412010018220800000014000000300000004c20144019510080b1a01101000000070008220800410418342010100000005c080c4000000001c000000300000006c0a88409814108032860901610c12010000000e0000001c0000003e05042000000000a812008002c01100e3041200c010a400000000172020901000000050000000200000014822010080016103c018a4020000001728609010000000200082205881048020807100800000070000000c000000140000003e30412010000000c0000001c002008200000005c4a8040000000017200110000000002
  | 7, 22 => 0x280204005104132001100000000010000c2080041041b1020900e204120000000004001044118a6210080000004c6082404c130080834a2101001041060000000a0e0188040000000800000050000c2054450080800a2082625402000000000a0031040d826010100000005ca08240394304808000000262440200000000040000001400a208210440201c40824020030040c000b080600c52010000000c0000001f0005100001041060000000e0031040e8882100000000070002c20788104808006088200000005000042081a5008000000003000000060000000a160188040000002e54402000000000000000018008208080000003
  | 7, 23 => 0xb941048000000002800000070000000b943048098260101000c410300000008000000140000002800000070028820600000016988210080101105609804098520080000000030000000420880404000000183440900000411010000000800000014000000290440201c0a08400003044108220100640022010000000b94104803080110100000000c40824000000001f080510000000006002082000000001c0062081650c1201ca88040281200800000000200000005629884020031440f0a4010000000005c29804040000000b084090000104100c0a08400411008030042900620412026298840504310807026210120480200
  | 7, 24 => 0x1400000030000000200000002000000180000002630412000000000b943048040000001800000060000000a0000840400a2081e50412020000000b94104803102090100000007
  | 8, 0 => 0x8220000530408002008080000005000000080050040400000028000210000100200005104080001080000c01020000420200018400000000280002101002802040002840000030800000610200000008003144100005080000411010000000c000384040000003000161000001c202005004040000001000c41020000000a0001840800000028000000500288204003104100001080000000050000000c0010040800010800000000300000006000000100000002800c51020028820200000010000b0808000a10000014200000000140000002800c51040000000c000384040003082000061000001c20200300408000000280000004
  | 8, 1 => 0x29020000000014002088100040102002902000051040400a60808000210100004202000000040001081001401020000000400500408000000100002102000000080041040400010800000210200100200000084040000003000000030000c200000584000001081000c41010000000a0000840000628808000a1000000000c005104080007080800000040000000a001044040020880000000050001c202000000000000001000401010000000a0000001800000018008010000188208003144040060881000401010000000c000184000020880000161010018220400100408000b081000161000018820200000010006088080000006
  | 8, 2 => 0x280204003004080000003000021040018020400000014000b080000061020001420000000018000000280041102001802020000000c0060880800c51040000c202002144000000002000000050008220800500408000000280085100002982020000001800420800000000100288202000284000007081000000060002c200004104040082080000000010000000a000184040000003000000050000000a0000000800030810000a1000000000c0000001c000708080104100000802040020440000000030000000500080204002044000000002000021000000c202000000180042880000411020000000a003044040000003800c4101
  | 8, 3 => 0xa0005840800200800000610000180202000000140000003000411010000c202000084000001081000161010000000c0051041000070808000210100004200002044000005080000000050000000c000000180060880801401000000000c00000014000508000000005002882040021440000a4080001441000000000c005304040000003800021000001c2020010441000000020000610200080200000184080000002800000050000000c000000140042080000000060001420000038408000000300000005000000080051040000420800014010000000008000000180001080800401000000000800008408002008100002102
  | 8, 4 => 0xc003144040000002800000040000000c00520400000000300041102000822000030440800a0081000021000000000c0000001000000000008110000182204000184000000002800000060018020200000000000000280000002001882020000000c00a208200006101002902000000001000a6081000000060001c2020000001400070808000a10000004204001044000000003000000060020820200008408000000300000004000822020000001800030800000610200004200000000040005080000000040000000c0000001000a2080000c11040000000c00510400000b080800841000010020000000014000000080080100
  | 8, 5 => 0x208200000000100007081000c11010028020000038408000000300002101002802020010440400010800000e1040001c2040000841000a6080800c11020018a202000000080001080800c41010000000a00200400006208100000006002082000030040400a20808000000400000008001044100020880000061000000c2020000001400030808010410100188202001044000000002000000050000000a0003840800200810000610000004204000000180005080000000040000000a003144040000003000161020001c204000000180000002800161020018a20400008410002008080081100002982020000001800a208000000006
  | 8, 6 => 0xc000084040062081000000010000000a000384080060880800811000000000a0051040400a2082001041000001c208005004040040080001441020001c2080030040800000030000000600208200000000100000000000061000000c204000000140003081000000050001c202000000140000002801441010002c200002044000000003000411000000000c00000018000308080000006000802000001840800010808004010000000006000000180062881000021010000000c00000010000000280040101002882000000001400010808000000500000000000084080000001800000050000420400000014000b08100140100
  | 8, 7 => 0x288204005104080000001800000040000000a0000001800000010008410000000000003104080000003000000050000c2000050040000a008080006100000000060003840400a00808008510000288202000084100003080801041000018220400000010002008000002101001822040003841000010810014c102000042000002840000000028000000600000008000000140001080000000020001c2020000840000428800000000300080208003144080001080800000060001c20200000018000b080000000050010020000100404002088080006100000042000000001c0000002800000060000000a00000000000000200000004
  | 8, 8 => 0x1420000000014000108080000006000000080030440400000028000000100014200000000100000003000000050000000c00510408004008000000003001082000050040000a0081000061010000c2000053040400000010000000600000000000084000000003000000060000000c0001840400030800000e1010002c2040030440800030808000000400000004000000180007080800000060010a200000000180005080000c11040029820400210400002088080000005000042080000000c000108000000005000000080010440800600808004010000080202000084000020080800061010001c20200104404000108080000003
  | 8, 9 => 0x182202000084080000003000c41010000000c0000001000a20800000a10000004200002144000000002000000060000000e000284000062881000c01020002c200000284000000002800161000000000a00000010000000300006102001822020005840400600810004010000004200003144040000003000000000000c2040001840000000018000610100298202000184040000002800411020000000a00000018000000300000005002882000050040400a0080000401000020820200000018000000300040100000802040000001400070808000000500182208000000100000003000021000001420000008400000708200002101
  | 8, 10 => 0xc2080010040000000028014010100000008003004040000003000061000000000a002144000000001000000050000000a0000840400628808000000100082200000000180001081000c11010000000c005004000005080000811000000000a0000840800000018014c10100004202001004040000003000000060000c200005204000000002800000050000c204000084000000002800c01020000000800000014000108100000004000000060001840800000020000a100001802080000001000208800000000100082204000584040020080000021010000c2080031040800a0080800000050000000c00000014000108000000004
  | 8, 11 => 0x42020000840000030800000e1010000000a001004080060080801481000000c202001004080000003000c41010000420400008408000108000006101000042080000001c00000030014010200000008000084000000002000000060000000c000000100007080800c01010000000c000000080000002800000070001c204000184040082080000000060018a2020000840400000030000e10100080204002104000060882000811000010820000104400000b080000401010002c2020010040000620808001610100000008000184100040880000000050000000a0000001000a4080000c0104000142000000001000a408000000000
  | 8, 12 => 0x100200000000140000003000000040000c2000000001400000030014010100000006005104040042080000021020000000c000000180062080800061000008020000500404000108100040102000042000000840800000028000e1020002c200001004100007081000c0101001022000003841000000030004110200100200000000140003080800061000000000a00018408000308000000005000000040052040000a00810010410000082202002144000000003000c11010018a20200000018000000200144100000000020003840400a20800001610000000008000584080003080001441010001c20400000018004088000000006
  | 8, 13 => 0xc20400500408000b080000000040000c2000000000c000508000006104001082000000000000a208000144101001882040000001400200808014410100000006001004040060880800c11010010a2000000001400000020000000500004200003044080000003000411000029820200008408000000280016101000822020053040800608808000a10000280202004104040007081000000060000000c0000841000a6080800401040010a2000000000c0000003000c510200182202000384080000001000000030000000a000384100003081000401010000000c002004000003081000000060000000a00008400000308200006100
  | 8, 14 => 0x2c204000000080000003000000070000420400008408000000280144100000802040030440800200800014410200000008000000140060881000000030000000c0000840400608820010410000000002004104000000003000021010029820400410404006288080006104000000080000001c000508000081100002802020000001000a008100000006002802000000001800400800000610100014200000384080042880000401000000000a000000080000003000000040000000e000000180020080800000060002c2020000001400420800000210400082202000284000007081000000060028020000008404004008000000005
  | 8, 15 => 0x108200000000100000002000000030000000a00000000000b081000000070001c2040000840400408800000210200182204000084000007081000061000018020200100400000000300000006001802040001840400070808000000400298204000184040000002800061020028820200100410002008000000000001802020000000c0062880800401000010a200005104040000001800061010000000c00008400000000080144100000822000000001800208808000a1000018820200000010002088080140100000000060000001800010808000000600000000000000180000002800000010010a20000018404000108080140100
  | 8, 16 => 0x102200000000140000002800021010000c2000031040800a0080000000050028820000000010000000200041100000000080010040400620810000000500290200000000140007081001401000000000a0003840800a20800000000600004208005004000001080000401000020820000410404000708080000007001802020041040400000020001610100004200001044000000002000411020000000a005104040000002800c51020000c204002044000003080000000030000420000314408000000000000005000042000050040000408800000210100000006005204000000002000000050000000c00008410000000300000006
  | 8, 17 => 0x180000000800000040000000c002044000003081000c0104
  | 9, 0 => 0x200000004000000100000000000000010000000400000004000000000000000000000080000000000000000000000100000004000000000000000000000010000000200000010000000080000002000000080000000800000010000000100000000000000000000000800000000000000000000008000000000000001000000020000000400000000000000000000002000000080000001000000010000000000000000000000000000002
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def NN : Nat → Nat
  | 3 => 2
  | 4 => 17
  | 5 => 108
  | 6 => 210
  | 7 => 271
  | 8 => 163
  | 9 => 17
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 2
  | 5 => 32
  | 6 => 290
  | 7 => 1555
  | 8 => 1095
  | 9 => 45
  | _ => 0
def facts : List SliceFact := [(Restriction13.dom, Restriction13.roots, Restriction13.goal, 9), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 9), (Restriction28.dom, Restriction28.roots, Restriction28.goal, 9), (Restriction29.dom, Restriction29.roots, Restriction29.goal, 8), (Restriction30.dom, Restriction30.roots, Restriction30.goal, 8), (Restriction33.dom, Restriction33.roots, Restriction33.goal, 7), (Restriction34.dom, Restriction34.roots, Restriction34.goal, 7), (Restriction35.dom, Restriction35.roots, Restriction35.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 248, 8, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction28.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction29.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction30.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction33.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction34.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction35.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 24 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 36 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 48 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 60 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_60 : ∀ i, 60 ≤ i → i < 72 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_72 : ∀ i, 72 ≤ i → i < 84 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_84 : ∀ i, 84 ≤ i → i < 96 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_96 : ∀ i, 96 ≤ i → i < 108 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_108 : ∀ i, 108 ≤ i → i < 120 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_120 : ∀ i, 120 ≤ i → i < 132 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_132 : ∀ i, 132 ≤ i → i < 144 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_144 : ∀ i, 144 ≤ i → i < 156 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_156 : ∀ i, 156 ≤ i → i < 168 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_168 : ∀ i, 168 ≤ i → i < 180 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_180 : ∀ i, 180 ≤ i → i < 192 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_192 : ∀ i, 192 ≤ i → i < 204 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_204 : ∀ i, 204 ≤ i → i < 216 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_216 : ∀ i, 216 ≤ i → i < 228 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_228 : ∀ i, 228 ≤ i → i < 240 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_240 : ∀ i, 240 ≤ i → i < 248 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 8 240 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 248 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48))) (range_split (range_split tagChecked_60 tagChecked_72) (range_split tagChecked_84 (range_split tagChecked_96 tagChecked_108)))) (range_split (range_split (range_split tagChecked_120 tagChecked_132) (range_split tagChecked_144 (range_split tagChecked_156 tagChecked_168))) (range_split (range_split tagChecked_180 (range_split tagChecked_192 tagChecked_204)) (range_split tagChecked_216 (range_split tagChecked_228 tagChecked_240)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 2 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 17 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 5 12 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → dat.check 4 i = true := (range_split z4_0 z4_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 108 → dat.check 5 i = true := (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 (range_split z5_84 z5_96))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_204 : ∀ i, 204 ≤ i → i < 210 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 6 204 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 210 → dat.check 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 z6_36)) (range_split (range_split z6_48 z6_60) (range_split z6_72 (range_split z6_84 z6_96)))) (range_split (range_split (range_split z6_108 z6_120) (range_split z6_132 z6_144)) (range_split (range_split z6_156 z6_168) (range_split z6_180 (range_split z6_192 z6_204)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_264 : ∀ i, 264 ≤ i → i < 271 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 7 264 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 271 → dat.check 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 (range_split z7_36 z7_48))) (range_split (range_split z7_60 (range_split z7_72 z7_84)) (range_split z7_96 (range_split z7_108 z7_120)))) (range_split (range_split (range_split z7_132 (range_split z7_144 z7_156)) (range_split z7_168 (range_split z7_180 z7_192))) (range_split (range_split z7_204 (range_split z7_216 z7_228)) (range_split z7_240 (range_split z7_252 z7_264)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_156 : ∀ i, 156 ≤ i → i < 163 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 7 156 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 163 → dat.check 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_12 z8_24)) (range_split (range_split z8_36 z8_48) (range_split z8_60 z8_72))) (range_split (range_split z8_84 (range_split z8_96 z8_108)) (range_split (range_split z8_120 z8_132) (range_split z8_144 z8_156))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_12 : ∀ i, 12 ≤ i → i < 17 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 5 12 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 17 → dat.check 9 i = true := (range_split z9_0 z9_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 10 i = true :=
  span_ok (by decide +kernel : span (dat.check 10) 1 0 = true)
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → dat.check 10 i = true := z10_0
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_6 : ∀ i, 6 ≤ i → i < 11 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 5 6 = true)
private theorem rootChecked : ∀ i, 6 ≤ i → i < 11 → dat.root i = true := rootChecked_6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 11 :=
  dat.lower 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Top
def target (x : Fin 7 → Bool) : Bool := (312248710041321345646754085110765103616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [6, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 1]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [13, 0]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [15, 3]⟩, ⟨.and, [16, 14]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, Top.dom.testBit r.val = true →
    Top.roots.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    Top.goal.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ Top.roots, Avail mask256 Top.roots v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates Top.roots hfan 0 Top.roots Top.roots rfl hsup0
  set out := (execN C.gates Top.roots).getD C.output 0
  have hout : out &&& Top.dom = Top.goal &&& Top.dom := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : Top.dom.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : Top.dom < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates Top.roots r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates Top.roots).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates Top.roots)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates Top.roots).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : Top.dom &&& mask256 = Top.dom := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& Top.dom = Top.goal &&& Top.dom := by
    rw [Nat.and_assoc, Nat.and_comm mask256 Top.dom, hd63, hout]
  have hncT : ¬ IsConst Top.dom Top.goal := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst Top.dom (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail Top.dom Top.roots w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 Top.dom, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach Top.dom Top.roots 0 Top.roots from rfl) hwsD
  have hL := Top.lower q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.L_meta_114448

theorem PEqualNP.Outside.L_meta_114448 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312248710041321345646754085110765103616 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312248710041321345646754085110765103616 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312248710041321345646754085110765103616 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312248710041321345646754085110765103616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114448.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 1]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [13, 0]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [15, 3]⟩, ⟨.and, [16, 14]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
