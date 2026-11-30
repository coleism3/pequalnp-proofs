import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115024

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
def dom : Nat := 0xcccccccccccccccc
def goal : Nat := 0xc8c8c800c888c000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (3, 19), (6, 14), (7, 15), (7, 23), (10, 14), (11, 15), (11, 27), (11, 43), (18, 19), (22, 23), (22, 30), (22, 54),
  (26, 27), (26, 30), (35, 43), (35, 51), (38, 46), (38, 54), (39, 47), (39, 55), (42, 43), (42, 46), (50, 51), (50, 54),
  (58, 59), (58, 62), (2, 14), (2, 15), (2, 19), (2, 23), (2, 27), (2, 30), (2, 43), (2, 46), (2, 47), (2, 51),
  (2, 54), (2, 55), (2, 59), (2, 62), (3, 63), (6, 63), (7, 63), (10, 63), (11, 63), (18, 63), (22, 63), (26, 63),
  (35, 63), (38, 63), (39, 63), (42, 63), (50, 63), (58, 63), (2, 63)]
def dictW : Nat → Nat
  | 0 => 0x88880000888800008800880088008800808080808080808044444444444444440c0c0c0c0c0c0c0c00cc00cc00cc00cc0000cccc0000cccc00000000cccccccc
  | 1 => 0xc0c0c0c000000000c0c0c000c0c0c000c0c00000c0c00000c000c000c000c0008888888888888888888888888888000088888888000000008888880088888800
  | 2 => 0xc8c8c8c888888888c8c8c8c800000000c8c8c0c0c8c8c0c0c8c80000c8c80000c888c888c888c888c800c800c800c800c0c0c0c0c0c0c0c0c0c0c0c0c000c000
  | 3 => 0xcc88cc88cc88cc88cc88cc00cc88cc00cc00cc00cc00cc00cc00cc00c000c000cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0
  | 4 => 0xccccc000ccccc000cccc8888cccc8888cccc888800000000cccc0000cccc0000cccc000088880000cccc000000000000ccc0ccc0ccc0ccc0ccc0ccc000000000
  | 5 => 0xcccccccc88880000cccccccc80808080cccccccc00000000cccccc00cccccc00cccccc00cccc0000cccccc00cc00cc00cccccc0000000000ccccc0c0ccccc0c0
  | 6 => 0xcccccccccccc0000cccccccccc00cc00cccccccccc000000ccccccccc0c0c0c0ccccccccc000c000cccccccc88888888
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xf373ffffe1e3e35d9ffff33f3c3e78ffffe1fe07fc0fffffc003fff
  | 1 => 0x40000000038020200000600067aeafffff33f12
  | 2 => 0xa2a00001981da140000003300002800000066000001000000000e0
  | 3 => 0xc0000001e000001000000003800020000000070000000000000000
  | 4 => 0xa2a00001981da004000000003803230000078707060000000f0000
  | 5 => 0xe2a00001f81da1c0000003f0000323000007870700400000000e00
  | 6 => 0x500000066000008200000c00c0003ab800007e777874600000fce0e
  | 7 => 0x5b3a000679e1faa260000cc0c3c144c000198187828000003300000
  | 8 => 0x60000007800000c000000f00000176f00019f9f7f2e0000033f0000
  | 9 => 0x61c00007807e00d7d4000f33ffb5a800001e6600030e00003c03f00
  | 10 => 0x71c00007e07e00e260000fc0c3c1c000001f8000036e60003cf3f0e
  | 11 => 0x7e000007ff8000fc10000fff0031f800001ffe00038f80003f03ff0
  | 12 => 0x7f000007ffe000fd18000fff3839f800001ffe0003f150003ffc0ed
  | 13 => 0x1ff00001ffff803f980003fff0f0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x92a2a1a3820000e0c32a2c2400003861aa05b000000fc00377f
  | 1 => 0xfffed0e2912693fffd1524514393fff921406011600009286a32c12
  | 2 => 0xfffedaf2b9a7dbfffdb5c5734f27fffb680ae60407fff6d795cd3ed
  | 3 => 0xffff6c055e1001fffedababcb8fbfffd8514517047fff868e252436
  | 4 => 0xffffdffefbefffffff1f3cd5d3dbfffdb5757971f7fffb68eaf2c36
  | 5 => 0xfffffef7ffb7dbfffffc0fff2203fffff7ff7dfbffffff8f3cabf49
  | 6 => 0xffff8e066a8101ffff030c00d103fffffffffffffffffffafffeebe
  | 7 => 0xffffdffefbefffffffbffdf7dffffffe3e79aba7b7fffc78f3564b6
  | 8 => 0xfffff0e7953693ffffe00f2a2003ffffbf7dfbf7f7ffff703bf4880
  | 9 => 0xfffffdffdf7efffffff7ef7bffb7ffffe81ef64407ffff8f3cabf49
  | 10 => 0xffffffe7ffff93ffffff3ffff3dbfffff81ffe4407ffffeffefbf7f
  | 11 => 0xfffffee7ffb793fffffcafff2ab3fffff81ffe4407fffffffffffff
  | 12 => 0xffffff87fff981fffffebfffbafbfffffc7fff65b7fffff7bffdbed
  | 13 => 0x3ffffff9ffffe4ffffffcffffcf6
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0xad02ce47173a9128e37583
  | 3, 0 => 0x91b40b48dd449491c3cb4cec44b4d2b44b4d6a44b489d44a4ba4759495d4474c24758492030b4ca47574
  | 4, 0 => 0xb647912d6d91c44b5b6484c2d7191d44b5b5d5112d6d99d4475b6a9112d6da1d34b5ba47512d6d91d44a59647512d6d8dd44b5b677512d6d91244b5b647552d6d91d44b5b64759156d91f4465b64753456d91d60b591d5912d7091d4495b6b7512d6d91d4485b6c6912d6991d44b5ca474f2d6d91d5d15d627512d6f91d44b5b647502d7391d44b5
  | 4, 1 => 0x2481d44b5b6474e2d7491b44b5
  | 5, 0 => 0xb6489d44b6d6d91d44b6b6c91d44b6b6891d44b6b6475134b6b647512c26b6691d44b6b647512c76b647512c0602d91d44b5b647512c36b6475a44b6b6485d44b6b6475b44b602d7512c15b647512c56b647dd44b6b647512c16b647513cb6b647512c96b647512c46b647512c6602d91d44450247512c05cad91d44b6b6475944b602d9112c25b6475130b602d91d2c35d2d91d44b6c2d91d44b6
  | 6, 0 => 0x2d91d44b5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xdaedcdd3cc33f08c84486c4914f5c0d3
  | 3, 0 => 0xf7f75a15f2135900ed4fb66bd8e9af4bd8d0ec2bd60daf71c0846c0eb986413fae77f7658e67f8a76ffb2b5810bc500d
  | 4, 0 => 0xfe0c3a35f6b62c75f5da786df51e18b1e9afb4dee965675fde729ac9d4ea191ccf5a7d66b8159ffcb2221453a0e1a2d59b3f20a88f81fe308bc2db3482f5ab5b824ba0627f7221e17b951e1b7aeb88b578bd900f77cd2841713065596f51f8b36b8590d4546cb85752fb89f34d435c2f393d2d1931d815ec30d563e21249af3611e9cadf07c3db1d03e17cbe
  | 5, 0 => 0xf4519fc1ed0463d0ebf4bc2ccda0e5d4c87c1ab1b6d42b39b06484319c9d3ced96a3fc397b951e1b7b24ad67783b29a27776763c717644996532469b6246ea4b5aa7db3059c2c3ba51f129c14e4dfd864e3aa1c14df369dd40b8f94337bd43182e38145f1590b5fb100d3cd408204e9b074f5c6f05a6f97505351308
  | 6, 0 => 0x7b951e1b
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
  ⟨dom, goal, roots, pairs, 54, 6, 64, widthAt, 1, 32, 0,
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
end Restriction0
namespace Restriction1
def dom : Nat := 0xcccccccccccccccccccccccccccccccc
def goal : Nat := 0xc8c8c800c888c800c8c8c800c888c000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(272225893536750770755942290686446927872, 11, 75)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def goal : Nat := 0xe0e0e000e0a0c0000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (69, 85), (70, 78), (71, 79), (71, 87), (76, 78), (77, 79), (77, 93), (77, 109), (84, 85), (86, 87), (86, 94), (86, 118),
  (92, 93), (92, 94), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (108, 109), (108, 110), (116, 117), (116, 118),
  (124, 125), (124, 126), (68, 78), (68, 79), (68, 85), (68, 87), (68, 93), (68, 94), (68, 109), (68, 110), (68, 111), (68, 117),
  (68, 118), (68, 119), (68, 125), (68, 126), (69, 127), (70, 127), (71, 127), (76, 127), (77, 127), (84, 127), (86, 127), (92, 127),
  (101, 127), (102, 127), (103, 127), (108, 127), (116, 127), (124, 127), (68, 127)]
def dictW : Nat → Nat
  | 0 => 0xa0a00000a0a000000000000000000000a000a000a000a000000000000000000080808080808080800000000000000000505050505050505000000000000000003030303030303030000000000000000000f000f000f000f000000000000000000000f0f00000f0f0000000000000000000000000f0f0f0f00000000000000000
  | 1 => 0xc0c0c0c0000000000000000000000000c0c0c000c0c0c0000000000000000000c0c00000c0c000000000000000000000c000c000c000c0000000000000000000a0a0a0a0a0a0a0a00000000000000000a0a0a0a0a0a000000000000000000000a0a0a0a0000000000000000000000000a0a0a000a0a0a0000000000000000000
  | 2 => 0xe0e0e0e0a0a0a0a00000000000000000e0e0e0e0000000000000000000000000e0e0c0c0e0e0c0c00000000000000000e0e00000e0e000000000000000000000e0a0e0a0e0a0e0a00000000000000000e000e000e000e0000000000000000000c0c0c0c0c0c0c0c00000000000000000c0c0c0c0c000c0000000000000000000
  | 3 => 0xf0a0f0a0f0a0f0a00000000000000000f0a0f000f0a0f0000000000000000000f000f000f000f0000000000000000000f000f000c000c0000000000000000000f000f000000000000000000000000000f0000000f00000000000000000000000e0e0e0e0e0e0e0e00000000000000000e0e0e0e0c0c0c0c00000000000000000
  | 4 => 0xf0f0c000f0f0c0000000000000000000f0f0a0a0f0f0a0a00000000000000000f0f0a0a0000000000000000000000000f0f00000f0f000000000000000000000f0f00000a0a000000000000000000000f0f00000000000000000000000000000f0c0f0c0f0c0f0c00000000000000000f0c0f0c0000000000000000000000000
  | 5 => 0xf0f0f0f0a0a000000000000000000000f0f0f0f0808080800000000000000000f0f0f0f0000000000000000000000000f0f0f000f0f0f0000000000000000000f0f0f000f0f000000000000000000000f0f0f000f000f0000000000000000000f0f0f000000000000000000000000000f0f0c0c0f0f0c0c00000000000000000
  | 6 => 0xf0f0f0f0f0f000000000000000000000f0f0f0f0f000f0000000000000000000f0f0f0f0f00000000000000000000000f0f0f0f0c0c0c0c00000000000000000f0f0f0f0c000c0000000000000000000f0f0f0f0a0a0a0a00000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xf373ffffe1e3e35d9ffff33f3c3e78ffffe1fe07fc0fffffc003fff
  | 1 => 0x40000000038020200000600067aeafffff33f12
  | 2 => 0xa2a00001981da140000003300002800000066000001000000000e0
  | 3 => 0xc0000001e000001000000003800020000000070000000000000000
  | 4 => 0xa2a00001981da004000000003803230000078707060000000f0000
  | 5 => 0xe2a00001f81da1c0000003f0000323000007870700400000000e00
  | 6 => 0x500000066000008200000c00c0003ab800007e777874600000fce0e
  | 7 => 0x5b3a000679e1faa260000cc0c3c144c000198187828000003300000
  | 8 => 0x60000007800000c000000f00000176f00019f9f7f2e0000033f0000
  | 9 => 0x61c00007807e00d7d4000f33ffb5a800001e6600030e00003c03f00
  | 10 => 0x71c00007e07e00e260000fc0c3c1c000001f8000036e60003cf3f0e
  | 11 => 0x7e000007ff8000fc10000fff0031f800001ffe00038f80003f03ff0
  | 12 => 0x7f000007ffe000fd18000fff3839f800001ffe0003f150003ffc0ed
  | 13 => 0x1ff00001ffff803f980003fff0f0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x92a2a1a3820000e0c32a2c2400003861aa05b000000fc00377f
  | 1 => 0xfffed0e2912693fffd1524514393fff921406011600009286a32c12
  | 2 => 0xfffedaf2b9a7dbfffdb5c5734f27fffb680ae60407fff6d795cd3ed
  | 3 => 0xffff6c055e1001fffedababcb8fbfffd8514517047fff868e252436
  | 4 => 0xffffdffefbefffffff1f3cd5d3dbfffdb5757971f7fffb68eaf2c36
  | 5 => 0xfffffef7ffb7dbfffffc0fff2203fffff7ff7dfbffffff8f3cabf49
  | 6 => 0xffff8e066a8101ffff030c00d103fffffffffffffffffffafffeebe
  | 7 => 0xffffdffefbefffffffbffdf7dffffffe3e79aba7b7fffc78f3564b6
  | 8 => 0xfffff0e7953693ffffe00f2a2003ffffbf7dfbf7f7ffff703bf4880
  | 9 => 0xfffffdffdf7efffffff7ef7bffb7ffffe81ef64407ffff8f3cabf49
  | 10 => 0xffffffe7ffff93ffffff3ffff3dbfffff81ffe4407ffffeffefbf7f
  | 11 => 0xfffffee7ffb793fffffcafff2ab3fffff81ffe4407fffffffffffff
  | 12 => 0xffffff87fff981fffffebfffbafbfffffc7fff65b7fffff7bffdbed
  | 13 => 0x3ffffff9ffffe4ffffffcffffcf6
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x8dd60e47173ad02cea44a3
  | 3, 0 => 0xd6a44b4ba47594c247584d2b44b4ca4757491b40b492030b4cec44b489d44a48dd449491c3cb495d4474
  | 4, 0 => 0xb667511d6d8dd44b5b6a9112d6d91f4465b6b7512d6d91d60b59647512d6d91c44b5b647552d6475644b5b5d5112d6d91e44b5b64753457391d44b5b64751216d91d44a5be47512d6d91d38b5b644912d6d91d44b5b647502d6d91d6455ca474f2d6da1d34b5b6484c2d7091d4495d627512d6d91d5d159207512d7491b44b5a647512d6d9dd44b5
  | 4, 1 => 0x2e91d44b5c647512d6db1a44b5
  | 5, 0 => 0xb647512c36b6489d44b6b647512c66b6475a44b6b647512c06b647512c16c2d91d44b6b6475134b6d2d91d44b6b6485d44b6b647513cb6b647512c46cad91d44b602d91d4445b6c91d44b6b6475944b602d91d2c3502d7512c15b6691d44b60247512c05b647512c56b6891d44b602d91d44b5d6d91d44b6b647512c2602d9112c25b647dd44b6b6475130b6b647512c96b6475b44b6b647512c76
  | 6, 0 => 0x2d91d44b5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xc1ded68f8751b0303583c85109ac5c5d
  | 3, 0 => 0xf42a479cd3004c4bc921cc1bbdf62f529bff23c08acd9ae687177d2d5d6328eb3f16931b2457fbbe22621f900ab9474b
  | 4, 0 => 0xfc965adaf8e89cb0e94c5052e15dc1e5d19fd3aec6500ecdc24e9bfac17f7c0cba35239da1c00a5a907080558de8030187861e4b80283bf071e48ac963ebe1a55ec4bd705a44b2805379cff2518ab0ec4c9dc8724ab574b0483acc683f8c15c53c019079370f932033bb3cae2be7fbdf2b9af14a29947e5a259dae381ec6dfc2134001e701d54f1d00c706ec
  | 5, 0 => 0xfc932020fbba458beed1d317eaade4d7e403a9b6dc494d1dd8e2c93ad5feacd1c7fe7cc6c3975e74c0ae1d98aba10a59a51df3e5a2f65a569fe7a25394c07b808f22127c8d773b74786484f46af3056565979f08623a7b92483acc683df7bb313cf3ae0632b7553f2e9e9e152838d03e1cae48cc16c94ea108b0cb05
  | 6, 0 => 0x483acc68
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
end Restriction2
namespace Restriction3
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0e000e0a0c000e0e0c000e0a0c000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320265757102059730301108577278172856320, 45, 109)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction3
namespace Restriction4
def dom : Nat := 0xa0000000a0000000a0000000a00
def goal : Nat := 0xa00000008000000080000000000
def roots : List Nat := [272225893536750770770699685945414569164, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (11, 43), (11, 75), (41, 43), (41, 105), (73, 75), (73, 105), (9, 43), (9, 75), (9, 105), (11, 107), (41, 107), (73, 107),
  (9, 107)]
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
end Restriction4
namespace Restriction5
def dom : Nat := 0xaa000000aa000000aa000000aa00
def goal : Nat := 0xaa00000088000000880000008000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3245185537339845905266625300439040, 11, 15)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0xa0a00000a0a00000a0a00000a0a
def goal : Nat := 0xa00000008000000080000000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(202824096083740369079164081277440, 35, 43)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0xf0000000f0000000f0000000f00
def goal : Nat := 0xa00000008000000080000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction6.lower
end Restriction7
namespace Restriction8
def dom : Nat := 0xcccccccc0000000000000000
def goal : Nat := 0xc888c8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (67, 75), (67, 83), (70, 78), (71, 79), (71, 87), (74, 75), (74, 78), (82, 83), (86, 87), (86, 94), (90, 91), (90, 94),
  (66, 75), (66, 78), (66, 79), (66, 83), (66, 87), (66, 91), (66, 94), (67, 95), (70, 95), (71, 95), (74, 95), (82, 95),
  (86, 95), (90, 95), (66, 95)]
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
end Restriction8
namespace Restriction9
def dom : Nat := 0xff00000000000000ff0000000000
def goal : Nat := 0xea00000000000000c80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction8.lower
end Restriction9
namespace Restriction10
def dom : Nat := 0xff000000ff000000000000000000
def goal : Nat := 0xea000000c8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction8.lower
end Restriction10
namespace Restriction11
def dom : Nat := 0xff000000ff000000ff000000ff00
def goal : Nat := 0xea000000c8000000c8000000c000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (10, 14), (11, 15), (11, 43), (11, 75), (12, 14), (13, 15), (41, 43), (41, 105), (42, 43), (42, 46), (44, 46), (45, 47),
  (45, 109), (73, 75), (73, 105), (74, 75), (74, 78), (76, 78), (77, 79), (77, 109), (104, 105), (106, 107), (106, 110), (108, 109),
  (108, 110), (8, 14), (8, 15), (8, 43), (8, 46), (8, 47), (8, 75), (8, 78), (8, 79), (8, 105), (8, 107), (8, 109),
  (8, 110), (10, 111), (11, 111), (12, 111), (13, 111), (41, 111), (42, 111), (44, 111), (45, 111), (73, 111), (74, 111), (76, 111),
  (77, 111), (104, 111), (106, 111), (108, 111), (8, 111)]
def dictW : Nat → Nat
  | 0 => 0xff00000000000000000000000000f3000000f3000000f3000000f300f0000000f0000000f0000000f000cc000000cc000000cc000000cc00cc000000cc000000000000000000aa000000aa000000aa000000aa0033000000330000003300000033000000000000000000ff000000ff00
  | 1 => 0xff000000ff000000000000000000ff00000000000000ff0000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x220000030c00004cd000031e3bb7773fff3cf9e101ffffe001fff
  | 1 => 0x7000000f800006eee7ffe79f3c133300031c3860444600061830f
  | 2 => 0x1fc00003ffc000e1e0001f01fc0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffffae0b3d0047fffbdb2f3e7b8000140130a100000003e000f77
  | 1 => 0xfffff00fc28407fffeedf7d7acfffff36f9e3c67ffff5ff67af7f
  | 2 => 0x3fffff83ffe111ffffe39f85fc4
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x986425
  | 5, 0 => 0x9852150854205985421698754269854326
  | 6, 0 => 0x985425
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0x965819dd
  | 5, 0 => 0x5caec62b4376965226cf463c1bcce57c04111c1e
  | 6, 0 => 0xa5c9238d
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xee62f6cca5c9238d9dad59d70fa157dd
  | 5, 0 => 0xe9e2ba12dea08f7bbdfd72a7bd227330ab053a9ca5c9238da46b74f88d96881e80e871907d9b67f664839bc9634f820b525ab4124a2eaf1a3054512b2f55e3532b1767c1207e47da1d8c9ce61590092a
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x8b
  | 5, 0 => 0x1901428015
  | _, _ => 0
def widthAt : Nat → Nat
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 4
  | 5 => 20
  | _ => 0
def facts : List SliceFact := [(Restriction5.dom, Restriction5.roots, Restriction5.goal, 5), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 5), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 4), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 10, 4, 112, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffffffff00000000, 32)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 10 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 10 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 10 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 1 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 5 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 5 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → dat.check 5 i = true := z5_0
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
end Restriction11
namespace Restriction12
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xea00ea00ea00c800ea00c800ea00c000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953139004072225113288479380256849920, 9, 25)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xea000000c8000000c8000000c000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5172014450135379411518684072574720, 6, 14)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeaeac800eaaac000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(14757395258967641292, 12, 14)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeaeaea00eaaac8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(320265757102059730301108577278172856320, 74, 78)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xa000a000a000a000a000a000a000a00
def goal : Nat := 0xa000a000a0008000a0008000a000000
def roots : List Nat := [272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(13292279960944008827972097230598307840, 9, 25)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def goal : Nat := 0xa0a0a000a0a08000a0a08000a0a0000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(13292482785040092568341176394679585280, 35, 43)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaaaaa00aaaa8800aaaa8800aaaa8000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(213510504734706486878980145839540838560, 11, 15)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal : Nat := 0xa0a0a000a0a08000a0a08000a0a0000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(13344406545919155429936259114971302410, 16, 17)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0xcccccccc00000000cccccccc
def goal : Nat := 0xc888c80000000000c888c000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(63382529996654074815867518976, 11, 75)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeaaac80000000000eaaac000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(63382529996654074819303492812, 12, 14)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Restriction21
namespace Restriction22
def dom : Nat := 0xcccccccccccccccc0000000000000000
def goal : Nat := 0xc8c8c800c888c8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(272225893473368240759288215870579408896, 86, 118)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction22
namespace Restriction23
def dom : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def goal : Nat := 0xe0e0e00000000000e0e0c00000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction22.lower
end Restriction23
namespace Restriction24
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeaeaea0000000000eaeac80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320265757027492047969465424854248325120, 42, 46)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction23.lower)
end Restriction24
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaeaea00eaaac800eaeac800eaaac000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 17), (3, 19), (5, 21), (6, 14), (7, 15), (7, 23), (9, 25), (10, 14), (11, 15), (11, 27), (11, 43), (11, 75),
  (12, 14), (13, 15), (13, 29), (16, 17), (18, 19), (20, 21), (22, 23), (22, 30), (22, 54), (24, 25), (26, 27), (26, 30),
  (28, 29), (28, 30), (33, 49), (35, 43), (35, 51), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (41, 43), (41, 57),
  (41, 105), (42, 43), (42, 46), (44, 46), (45, 47), (45, 61), (45, 109), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54),
  (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (65, 81), (67, 75), (67, 83), (69, 85), (70, 78), (71, 79), (71, 87),
  (73, 75), (73, 89), (73, 105), (74, 75), (74, 78), (76, 78), (77, 79), (77, 93), (77, 109), (80, 81), (82, 83), (84, 85),
  (86, 87), (86, 94), (86, 118), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (97, 105), (97, 113), (99, 107), (99, 115),
  (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110), (112, 113),
  (114, 115), (114, 118), (116, 117), (116, 118), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126), (0, 14), (0, 15), (0, 17),
  (0, 19), (0, 21), (0, 23), (0, 25), (0, 27), (0, 29), (0, 30), (0, 43), (0, 46), (0, 47), (0, 49), (0, 51),
  (0, 53), (0, 54), (0, 55), (0, 57), (0, 59), (0, 61), (0, 62), (0, 75), (0, 78), (0, 79), (0, 81), (0, 83),
  (0, 85), (0, 87), (0, 89), (0, 91), (0, 93), (0, 94), (0, 105), (0, 107), (0, 109), (0, 110), (0, 111), (0, 113),
  (0, 115), (0, 117), (0, 118), (0, 119), (0, 121), (0, 123), (0, 125), (0, 126), (1, 127), (3, 127), (5, 127), (6, 127),
  (7, 127), (9, 127), (10, 127), (11, 127), (12, 127), (13, 127), (16, 127), (18, 127), (20, 127), (22, 127), (24, 127), (26, 127),
  (28, 127), (33, 127), (35, 127), (37, 127), (38, 127), (39, 127), (41, 127), (42, 127), (44, 127), (45, 127), (48, 127), (50, 127),
  (52, 127), (56, 127), (58, 127), (60, 127), (65, 127), (67, 127), (69, 127), (70, 127), (71, 127), (73, 127), (74, 127), (76, 127),
  (77, 127), (80, 127), (82, 127), (84, 127), (86, 127), (88, 127), (90, 127), (92, 127), (97, 127), (99, 127), (101, 127), (102, 127),
  (103, 127), (104, 127), (106, 127), (108, 127), (112, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xffffaaaa00000000ffffaaaa00000000ff00ff0000000000ff00ff0000000000f0f0f0f000000000f0f0f0f000000000cccccccc00000000cccccccc00000000aaaaaaaa00000000aaaaaaaa000000003f3f3f3f000000003f3f3f3f000000000000ffff000000000000ffff0000000000000000ffffffffffffffff
  | 1 => 0x3f3f00003f3f00003f3f00003f3f000033ff000033ff000033ff000033ff000033330000ffff000033330000ffff00000fff00000fff00000fff00000fff00000f0f0000ffff00000f0f0000ffff000000ff0000ffff000000ff0000ffff000000ff000000ff0000ffff0000ffff00000000ffffffff00000000ffffffff
  | 2 => 0xffff0000aaaa0000ffff0000aaaa0000cccc0000cccc0000cccc0000cccc0000777700007777000077770000777700005f5f00005f5f00005f5f00005f5f000055ff000055ff000055ff000055ff00005555ffffffff00005555ffffffff000055550000ffff000055550000ffff00005555000055550000ffff0000ffff
  | 3 => 0xff00ffffffffff00ff00ffffffffff00ff00ff55ff55ff00ff00ff55ff55ff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff00ff00cc00cccccccccc00cc00cccccccccc00aa00aaaaaaaaaa00aa00aaaaaaaaaa0000ffff0000ffff0000ffff0000ffff
  | 4 => 0x333333333333ffff333333333333ffff3333333333333333333333333333333333003300ff00ff0033003300ff00ff0022aa22aa22aa22aa22aa22aa22aa22aa22222222aaaaaaaa22222222aaaaaaaa15151515151515153f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00ff55ff00ff55ff00ff55ff00ff55ff
  | 5 => 0x44cc44cc44cc44cc44cc44cc44cc44cc44444444cccccccc44444444cccccccc3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f33ff33ff33ff33ff33ff33ff33ff33ff3333777733337777333377773333777733333333ffffffff33333333ffffffff33333333ffffffff33330000ffff000033333333777777773333333377777777
  | 6 => 0x55ff55ff55ff55ff55ff55ff55ff55ff55555555ffffffff55555555ffffffff55555555aaaaaaaa55555555aaaaaaaa555555555555ffff555555555555ffff55555555555555555555ffff5555ffff5555555555555555555555555555555555005500ff00ff0055005500ff00ff0050505050505050505050f0f05050f0f0
  | 7 => 0x888888888888888888880000888800008888888888880000888888888888000088888888000000008888888800000000880088008800880088008800880088008080808080808080808080808080808077ff77ff77ff77ff77ff77ff77ff77ff7777777777777777777777777777777777007700770077007700770077007700
  | 8 => 0xaa00aa00aa00aa008000800080008000aa00aa00aa00aa000000000000000000aa00aa00aa000000aa00aa00aa000000aa00aa0000000000aa00aa0000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000a0a00000a000a000a000a000a000a000a000a00088888888888888888888888888888888
  | 9 => 0xaaaa8800aaaa8800aaaa8800aaaa8800aaaa8080aaaa8080aaaa8080aaaa8080aaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000aa88aa88aa00aa008888888800000000aa80aa80aa80aa808080808080808080aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000aa000000
  | 10 => 0xaaaaaa88aaaaaa00aaaa8888aaaa0000aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaa0000aaaaaa00aaaa0000aaaaaa00aaaa0000aaaaa0a0aaaa0000aaaaa0a0aaaa0000aaaaa000aaaaa000aaaaa000aaaaa000aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa0000aaaa8888aaaa0000
  | 11 => 0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaa00aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaa000a000aaaaaaaaa000a000aaaaaaaa88008800aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa80808080aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaa000000000000
  | 12 => 0xc000c000c000c000c000c000c000c000aaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8888aaaa0000aaaaaaaaaaaaaaaaaaaa8800aaaa0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaa8888888800000000aaaaaaaaaaaaaaaa8080808080808080
  | 13 => 0xcc000000cc000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c0c0c8c8c0c0c8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0c800c800c800c800c800c800c800c800c0c0c0c0ffffffffc0c0c0c0ffffffffc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000c0c0c000c0c0c000c0c0c000
  | 14 => 0xccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc000000cc000000cc00cc00cc000000cc00cc00cc000000cc00cc0088008800cc00cc0088008800cc00cc0000000000cc00cc0000000000cc008800cc008800cc008800cc008800
  | 15 => 0xccccc000ccccc000ccccc000ccccc000cccc8888cccc8888cccc8888cccc8888cccc8888cccc8888cccc0000cccc0000cccc8888cccc0000cccc8888cccc0000cccc8800cccc8800cccc8800cccc8800cccc8080cccc8080cccc8080cccc8080cccc4444cccc4444cccc4444cccc4444cccc0000cccccccccccc0000cccccccc
  | 16 => 0xcccccccc88008800cccccccc88008800cccccccc80808080cccccccc80808080cccccccc44444444cccccccc44444444cccccccc00000000cccccccc00000000cccccc00cccccc00cccccc00cccccc00cccccc00cccccc00cccc0000cccc0000cccccc00cccc0000cccccc00cccc0000ccccc0c0cccc0000ccccc0c0cccc0000
  | 17 => 0xdd55dd55dd55dd55dd55dd55dd55dd55d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5cccccccccccccccccccccccccccccccccccccccccccc0000cccccccccccc0000cccccccccc00cc00cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc000c000ccccccccc000c000cccccccc88888888cccccccc88888888
  | 18 => 0xeac0eac0c0c0c0c0eac0eac0c0c0c0c0eac0eac000000000eac0eac000000000eaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00c000c000c000c000ea00ea00ea00ea000000000000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0dddddddd55555555dddddddd55555555
  | 19 => 0xeaeaea00eaeaea00c0c0c000c0c0c000eaeac8c8eaeac8c8eaeac8c8eaeac8c8eaeac0c0eaeac0c0eaeac0c0eaeac0c0eaea0000eaea0000eaea0000eaea0000eaea0000eaea0000c0c00000c0c00000eac0eac0eac0eac0eac0eac0eac0eac0eac0eac0eac0eac0eac0c0c0eac0c0c0eac0eac0eac0eac0c0c0c0c0c0c0c0c0
  | 20 => 0xeaeaeaeaeaeaeaeaeaea0000eaea0000eaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0eaeaeaeaeaeac0c0eaeaeaeaeaeac0c0eaeaeaeaea00ea00c0c0c0c0c000c000eaeaeaeac0c0c0c0eaeaeaeac0c0c0c0eaeaeaea00000000eaeaeaea00000000eaeaeaea00000000c0c0c0c000000000eaeaeac0eaeaeac0eaeac0c0eaeac0c0
  | 21 => 0xeeaaeeaaaaaaaaaacc00cc0000000000eeaacc00eeaacc00eeaacc00eeaacc00ee00ee00ee00ee00ee00cc00ee00cc00ee00ee00aa00aa00cc00cc0000000000ececececa0a0a0a0ececececa0a0a0a0eca0eca0eca0eca0eca0eca0eca0eca0eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeac0c0eaeac0c0
  | 22 => 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeccccaaaa0000eeeeeeeeaaaaaaaacccccccc00000000eeeeeeee00000000eeeecccc00000000eeee0000aaaa0000eeee0000aaaa0000eecceeccaa00aa00eecceeccaa00aa00eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaacc00cc00eeaaeeaacc00cc00
  | 23 => 0xf0f0a0a0f0f0a0a0f0f00000f0f00000f000f000f000f000f000f000f000f000f000f000f000f000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeecccceeeeeeeeeeeeaaaacccccccccccc0000eeeeeeeecccccccceeeeeeeecccccccceeeeeeeecccccccceeeecccccccccccc
  | 24 => 0xf555f555f555f555f555f555f555f555f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0c000c000f0f0f0f0c000c000f0f0f0f000000000f0f0f0f000000000f0f0f000f0f0f000f0f00000f0f00000f0f0c000f0f0c000f0f0c000f0f0c000
  | 25 => 0xfafafaf0fafafaf0fafaf0f0fafaf0f0faf0faf0faf0faf0faf0f0f0faf0f0f0faf0faf0aa00aa00faf0faf0aa00aa00faaafaaaf000f000faaafaaaf000f000fa00fa00fa00fa00fa00fa00fa00fa00f8f8f8f888888888f8f8f8f888888888f888f888f888f888f888f888f888f888f5f5f5f555555555f5f5f5f555555555
  | 26 => 0xff000000ff000000ff000000ff000000fcf0fcf0cc00cc00fcf0fcf0cc00cc00fcccfcccf000f000fcccfcccf000f000fafafafafafafafafafafafafafafafafafafafafafafafafafaf0f0fafaf0f0fafafafafafaf0f0fafafafafafaf0f0fafafafaf0f0f0f0fafafafaf0f0f0f0fafafafa00000000fafafafa00000000
  | 27 => 0xff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff000000ff000000ff00aa00ff00aa000000000000000000ff00aa00ff000000ff00aa00ff000000ff00a000ff00a000ff00a000ff00a000ff008800ff008800ff008800ff008800ff005500ff005500ff005500ff005500ff000000ff00ff00ff000000ff00ff00
  | 28 => 0xff00ff0088008800ff00ff0088008800ff00ff0055005500ff00ff0055005500ff00ff0000000000ff00ff0000000000ff00ff0000000000ff00000000000000ff00f000ff000000ff00f000ff000000ff00cc00ff00cc00ff00cc00ff00cc00ff00cc00ff000000ff00cc00ff000000ff00c000ff00c000ff00c000ff00c000
  | 29 => 0xff00ff00ff000000ff00ff00ff000000ff00ff00ea00ea00ff00ff00c000c000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00c000c000ff00ff00c000c000ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00ff000000aa000000ff00ff00aa00aa000000000000000000ff00ff00a000a000ff00ff00a000a000
  | 30 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00c000ff00c000ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00cc00cc0000000000ff00ff00ff00ff00cc000000cc000000ff00ff00ff00ff00c000c000c000c000ff00ff00ff00ff005500550055005500ff00ff00ff00ff000000000000000000
  | 31 => 0xffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00aaaa0000aaaa0000ffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0ff88ff88ff00ff008888888800000000ff88ff8888888888ff88ff8888888888ff55ff55ff55ff55ff555555ff555555ff55ff55ff55ff555555555555555555ff55ff5555555555ff55ff5555555555
  | 32 => 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0c0c0ffc0c0c0ffc0ffc0ffc0ffc0c0c0c0c0c0c0c0c0ffc0ffc0c0c0c0c0ffc0ffc0c0c0c0c0ffc0ffc000000000ffc0ffc000000000ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaaaaaffaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 33 => 0xffff000000000000ffff000000000000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff000000000fff0fff000000000ffeaffeaffeaffeaffc0ffc0ffc0ffc0ffeaffea00000000ffc0ffc000000000ffccffccffccff00cccccccccccc0000ffccffccff00ff00ffccccccff000000ffccffccff00ff00cccccccc00000000
  | 34 => 0xffff5555ffff5555ffff5555ffff5555ffff33ffffff33ffffff33ffffff33ffffff0000ffffffffffff0000ffffffffffff0000ffffff00ffff0000ffffff00ffff0000ffffccccffff0000ffffccccffff0000ffffaaaaffff0000ffffaaaaffff0000ffff0000ffff0000ffff0000ffff0000aaaa0000ffff0000aaaa0000
  | 35 => 0xffffaa00ffff0000ffffaa00ffff0000ffffaa0000000000ffffaa0000000000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffff8888ffff8888ffff8888ffff8888ffff8888ffff0000ffff8888ffff0000ffff8800ffff8800ffff8800ffff8800ffff7777ffff7777ffff7777ffff7777ffff55ffffff55ffffff55ffffff55ff
  | 36 => 0xffffaaaaffffaaaac0c08080c0c08080ffffaaaaffff0000ffffaaaaffff0000ffffaaaaaaaaaaaaffff000000000000ffffaaaa00000000ffffaaaa00000000ffffaaaa00000000ffff000000000000ffffaa00ffffaa00ffffaa00ffffaa00ffffaa00ffffaa00ffff0000ffff0000ffffaa00ffffaa000000000000000000
  | 37 => 0xffffcc00ffff0000ffffcc00ffff0000ffffcc00cc00cc00ffffcc00cc00cc00ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c000000000ffffc0c000000000ffffc000ffffc000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff8080ffff8080ffffaaaaffffaaaaffff0000ffff0000
  | 38 => 0xfffff000fffff000fffff000fffff000ffffeeeeffffaaaaffffccccffff0000ffffeaeaffffeaeaffffc0c0ffffc0c0ffffccccffffccccffffccccffffccccffffccccffff8888ffffccccffff8888ffffccccffff0000ffffccccffff0000ffffccccaaaa8888ffffccccaaaa8888ffffcc00ffffcc00ffffcc00ffffcc00
  | 39 => 0xffffff00ffffaa00ffffff00ffffaa00ffffff00ffff0000ffffff00ffff0000ffffff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00ffff000000000000ffffff00aaaaaa00ffff0000aaaa0000ffffff0000000000ffffff0000000000ffffff0000000000ffff000000000000fffff0f0ffff0000fffff0f0ffff0000
  | 40 => 0xffffffccffffff00ffffccccffff0000ffffffc0ffffffc0ffffc0c0ffffc0c0ffffffaaffffffaaffffaaaaffffaaaaffffffaa00000000ffffaaaa00000000ffffff55ffffff55ffff5555ffff5555ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffc000ffffc000ffffff00ffffff00ffff0000ffff0000
  | 41 => 0xffffffffaa00aa00ffff0000aa000000ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff88888888ffffffff88888888ffffffff88888888ffffffff88880000ffffffff88888888ffff000088880000ffffffff80808080ffffffff80808080ffffffff55555555ffffffff55555555ffffffff00000000ffffffff00000000
  | 42 => 0xffffffffc000c000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaa0000ffffffffaaaaaaaaffff0000aaaa0000ffffffffaaaaaaaac0c0c0c080808080ffffffffaaaa8080ffffffffaaaa8080ffffffffaaaa0000ffffffffaaaa0000ffffffffaa00aa00ffffffffaa00aa00
  | 43 => 0xfffffffff000f000fffffffff000f000ffffffffeaeaeaeaffffffffc0c0c0c0ffffffffccccccccffffffffccccccccffffffffcc00cc00ffffffffcc00cc00ffffffffcc00cc00ffffffffcc000000ffffffffcc00cc00ffff0000cc000000ffffffffcc000000ffffffffcc000000ffffffffc0c0c0c0ffffffffc0c0c0c0
  | 44 => 0xffffffffffffff00ffffffffffff0000ffffffffffffc0c0ffffffffffffc0c0ffffffffffffaaaaffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff000000ffffffffff00c000ffffffffff00c000ffffffffff000000ffffffffff000000
  | 45 => 0xffffffffffffffffcccccccccccc0000ffffffffffffffffcccccccc00000000ffffffffffffffffcc00cc0000000000ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffff8888888800000000ffffffffffffffff55ff55ff55ff55ffffffffffffffffff5555555555555555ffffffffffffffff0000000000000000
  | 46 => 0xffffffffffffffffffffccccffff0000ffffffffffffffffffffcc00ffff0000ffffffffffffffffffffc0c0ffffc0c0ffffffffffffffffffff5555ffff5555ffffffffffffffffffff0000ffff0000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x26e0000056e0000000000000000000038fbc000000000deef0003bf9c00077f9ffffffffffff8000003e3ffc78000000f8fff1e00000ff800001ffffffffffffff000000000ffff0000000003fffc0000000fffffffffffffffffffe0000000000001fffffffffffff
  | 1 => 0x1fe6e0003fd6e000000000000000001fff8fbc0000007ffdeee0003878000070f80000000000000000003e07fc00000000f81ff000004cce0000998e00000000000000000063cf07800000018f381e0000545a0000a8da00000000000000000037418ec0000000dd0fba
  | 2 => 0x80c603fe018c07fffffffffffffc00381e003fffc000f83800ffff007c07fc00f80ffffffffffffff8000ffc007fff80000ff001fffe00f800f81ff01ffffffffffffff0001ff800007f003fffe003fffc000ffff0001fffffffffffffffe000000ffffffe0000003ffffff
  | 3 => 0x81ce03ce079c07cffffffffffffc00f87e003fe3c00ff87800ff8f02fc06fc0df80cfffffffffffff8019ffc0079ff801e7ff001c1fe05280ff81a501ffffffffffffff003219800ffff003ce12003fffc07f007f00fe00fffffffffffffe001fff0001ffe0007ffc000fff
  | 4 => 0x81fe01be037c02bffffffffffffc00fffe00071fc001c7f800217f03a3fffc0647fffffffffffffff801f303ffffff8003830ffffffe07400ff80c801ffffffffffffff003e60000ffff0007060003fffc0e800c803fe03fffffffffffffe007cc00003820007fffc007fff
  | 5 => 0x1fe026e07fc056e00000000000000fffe0038fbc00ffff800deee0168016802d00368000000000000006f3000063b00018f60003eea07680f681ed01b6ffffffffffff003e79800ff99003fe72003866c0eb00eb01d601ebfffffffffffe007ccf0003f2e000fcdc001fcb
  | 6 => 0x8e3e3c3e387c783ffffffffffffc1f07fe0fc01fc1f007f83f007e0869516820d2a3680000000000000c0f30dd063b00c00f63743ee800b809b8017015b80000000000000019f800e3ef000019e0037bbc0ff01ff03fe03fffffffffffffe007fff001fffe007fffc007fff
  | 7 => 0x8e3ffffe387ffffffffffffffffc1f07ffffffffc1f007ffffffff1c7ffb7c70fff57ffffffffffff83e0fffff8e3f83e00ffffe42fe38f8fff8e1f1fffffffffffffff07c1ff83fffff07c01fe0fffffc71f1e1f1ffe3ffffffffffffffe0f83ff07e00fe0fffffc1fffff
  | 8 => 0xa026e0494056e0000000000000000660038fbc00e384800deefff83bb03ff3f7f9ffffffffffffffff003e38e007ffff0ff8fff1edb1b331b6636671ffffffffffff39ce079c30f8739c3e0e70c7e1c7ff1edf1dbe3d5ffffffffffffe0fffff07e38fe0f8e3fc1f90bf
  | 9 => 0xdb4b57ff6e96afffffffffffffff39c867917ffff39f384e45ffffb696ae96dd2d5c97fffffffffffe7390cf22f9c4e73e709c8bc11545070f051a0e1f0000000000000c832007c0ff80c83ce01f03fe000170137026e023700000000000000033f001c7de0071f3c006077
  | 10 => 0xdbdb57db6fb6aedbffffffffffff39f9e7917fe6739ff9ce45e19bb697fffedd2ffffffffffffffffe7390cfffffffe73e709ffffffd6d2ffffda00fe00000000000000ce7219fffffffce40001ffc0006da5ffedb74bff6dffffffffffff9ce433fffff339cf9c27fff0cd
  | 11 => 0x24b4a8b4916950b4000000000000c637986e831d8c60c7b1ba0174492151692242a3680000000000018c6300dd063b18c18303743eebff3f7f3ffe7eff3fffffffffffffffe1ffc7ff8fffffe1ff1ffe3efbfbfbfbf7f7f3fffffffffffff9fe7ffcffe7ff9ff9fff3ff07f
  | 12 => 0xffd1fd91fffffffffffffffffffffff981ffc7043fffffffffffffffa3fb23f647f523fffffffffffffff303ff8e087fe3830ffe4221c7070f070c0e1f0000000000000f83e007c0ff80f807001f03fe0248898889339331c0000000000018c60c0c7820218c783e31e703c
  | 13 => 0xfffffdbffb7ffabfffffffffffffffffffffc71ffff1c7ffff217fffa3fffff647fffffffffffffffffff303ffffffffe3830ffffffdff4009bfec8015b800000000000fffe60000e3efffc70600037bbffe8fffffd91fffffffffffffffffffcc0fffffffff8e0c3ffffff
  | 14 => 0x2000200040002000000000000000060000001800000600000061fffffffffffffdffffffffffffffffffffffffffffffffffffc3ffff6fff6ffedffb6fffffffffffffffe79fffff99ffffe73fff866b8e0e1e0e3c1c360000000000001f07c00f81ff01f07fc03e070c0
  | 15 => 0x24002400000000000000000000000618000019800000000000000048000000900000000000000000000c3000000000000c600000000090000001200000000000000000001860000000000018c000000000000000000008000000000000000000000000000000000000f00
  | 16 => 0x2802280450042800000000000000066000381a000e064000c0680050045000000000000000000000000cc000703400000000000000000008001000100000000000000000000000e0000038000003000001200120024009200000000000000030c00000cc0000318000f32
  | 17 => 0x240000000000000000000000000000038e00000000000000000000480000000000000000000000000000071c00000000000000000000000120000000000000000000000000000000038e00000000000000000240000000000000000000000000000000071c00000000
  | 18 => 0x240240004800000000000000000006180038e000000630000000004004c000800040000000000000000c000071f000000c000000c0000009001200150000000000000000000000e3800038e000037a00000012000000000000000000000000000001c7000000000000000
  | 19 => 0x10000000000000000000000000000000000001e000040004000800040000000000000000c0000003000000c000000c0000009b8000015b800000000000000000000e3ef00000000037bb800000000000000000000000000000000000000000000000000000
  | 20 => 0x28000004500000000000000000000660000000000e06400000000000040008000800000000000000000000007000001c00000180000090009001200490000000000000001860000066000018c000799001200000024000000000000000000030c00000000000318000000
  | 21 => 0x240240004800000000000000000006180038e0000006300000000000048009000a800000000000000000000071c0001c700001bd00000009000000000000000000000000000000e3800000000000000000000000240000000000000000000000000000000071c00000000
  | 22 => 0x2e000004dc010000000000000000067e000000000e3e78001e00005c004009b80040000000000000000cfc000030001c7cf00000c000b80000137000000000000000000019f80000000038f9e000000001700000000000000000000000000033f00000000000000000000
  | 23 => 0x2e026e0000000000000000000000067e0038fbc0000000000000005c048009b80000000000000000000cfc0071c0001c7cf000000000b80000137000000000000000000019f80000000038f9e00000000170100026e020000000000000000033f001c0000071f3c006000
  | 24 => 0x2e026e0000000000000000000000067e0038fbc0000000000000005c04dc00000000000000000000000cfc0071f78000000000000000b809b8012000000000000000000019f800e3ef000018c000000001701370020001000000000000000033f001c7de0000300000030
  | 25 => 0x1005ffffc09bffffffffffffffff8000cffffffff801c7cfffffffc00b809b8137015b80000000000000019f800e3ef0038f9e0037bb801701370024000000000000000000033f001c7de0000318000000
  | 26 => 0x10000000000000000000000000000000000001e010063fffc00c7fffffffffffffff8000f03ffffff80000f0ffffffc00c080c0018100c0000000000000001e0038007000001e00e001c0000100000002000000000000000000000070000000000001c0000
  | 27 => 0x2000800080010000000000000000c000006000000c0000018000000068406800d08268000000000000000f301c003b00000f60703ce800d080d0018100c0000000000000001e6038007600001e00e001c001a1018003420180000000000000003cc07000e000003d81c0038
  | 28 => 0x2080800081010000000000000000c030006000000c00c001800000410000010200020000000000000180600000000018018000003c00820000020400000000000000000300c0000000003003000000000100040004000808000000000000060000030000006000000c00f00
  | 29 => 0x20b4a0b4816141b0000000000000c037986e031d8c00c781b81f704161416102c28360000000000001806f00dc063818018f03703ee0820202020404060000000000000300c001800c0030030006007c0104040404000800000000000000060180030018006000000c00000
  | 30 => 0x2400a80090015100000000000000c600006e80000c600001ba1e00484150412082a0400000000000018c0c00dd003018c00c037400c09242a2424485424000000000000318c601ba0c1031830606e80441200545a4800a8da00000000000063000037418ec6300000dd0fba
  | 31 => 0x2400a80090015000000000000000c600006e80000c600001ba0000484950492092a2480000000000018c0c30dd003318c00c63743cc89092a09240054000000000000003181861ba006631800006e8000121254004824a80000000000000063030c37400006300318dd0000
  | 32 => 0x2480a88091015180000000000000c630006e83000c60c001ba1f00490151012002a0000000000000018c6000dd060018c000037400009202a0024405400000000000000318c001ba000031830006e8000121854004830a8000000000000006303c0374000063003c0dd0000
  | 33 => 0x24b4000091680100000000000000c637980000000c60c7b0001e004968004122d000400000000000018c6f3000003018c18f600000c092d2a24245a5424000000000000318de61ba0c1031831ec6e8044125a000048b40000000000000000631bcc000000063063d8000000
  | 34 => 0x24b4808091690180000000000000c637986003000c60c7b1801f004968406922d080600000000000018c6f301c003b18c18f607000e092d0000245a0000000000000000318de6000000031831ec000000125a001248b40092000000000000631bcc00000cc63063d8000f32
  | 35 => 0xffd1fd91fb23fb91fffffffffffffff981ffc7043ff1c187ff3f11ffe3fb63f6c7f563ffffffffffffffff03ff8e387fe38f0ffe42e092d2a2d245a546d000000000000318de61ba0c7631831ec6e87dd125a540048b4a800000000000000631bcc374000063063d8dd0000
  | 36 => 0x240000000000000000000000000000038e00000000000000000000480000000000000000000000000000071c00000000000000000e088e011c110e0000000000000001f8038e07800381f00e301e7ffafec8fdb5fd48ffffffffffffffffccffe3821ff8e3dbff9088
  | 37 => 0x30203004e040300000000000000007800e001c000e3f803800700060000009c00000000000000000000f00000000001c7f0000000000b809b8137015b80000000000000019f800e3ef0038f9e0037bb80000120024002a0000000000000000000001c7000071c00006f40
  | 38 => 0x2000000040000000000000000000000e000000000000380000006044e009c08ae0000000000000000f001c71f8001c7f0071bde000c089c0018100c0000000000000001e0038e3f000001e00e001c00181138003020180000000000000003c0071c7e000003c01c0038
  | 39 => 0x2240000040000000000000000000000e38e0000000003800000068406800d08268000000000000000f301c003b00000f60703ce800c080c0018100c0000000000000001e0038007000001e00e001c0000100000002000000000000000000000070000000000001c0000
  | 40 => 0x3e203004fc40300000000000000007fe0e001c000e3ff8380070007c000009f80000000000000000000ffc000000001c7ff000000000f8000001800000000000000000001ff800000000001e000000000181138003020180000000000000003c0071c7e000003c01c0038
  | 41 => 0x3e227e000040000000000000000007fe0e38ffc0000000380000007c44fc00c08060000000000000000ffc1c71ff80000f007000e000f880c013f100c0000000000000001ff83800700038ffe0e001c001f0120003000000000000000000003ff001c70000003c0000000
  | 42 => 0x24bc022895780428000000000000c637f800381a0c6ec7f000c068415105510aa20b50000000000001806cc0c07634181d8c8301bed000f889f813f115f8000000000000001ff838e3ff0038ffe0e37bf801f113f003020180000000000000003ff071c7fe00003c01c0038
  | 43 => 0x20ae026e81000000000000000000c0367e0038fbcc00c0000000004101010102020300000000000001806000c0060018018003003e0082020b020404060000000000000300c00180ef8030030006007c01040012040800000000000000000601800001c7006006000000000
  | 44 => 0x2400000090000000000000000000c600000000000c600000000000496804812bd00a800000000000018c6f300071c018ddff6001bd0082ba0bba177417b800000000000300d9f980efef303bf9e6037fb9057404042ee80c0000000000000601b3f30018006077f3cc00f80
  | 45 => 0x24be026e95fc056e000000000000c637fe0038fbcc6efff800deee497c04dd22d000000000000000018c6ffc0071f798c18f6000000092f809ba45a0000000000000000318dff800e3ef31831ec000000125f000048b40000000000000000631bff000000063063d8000000
  | 46 => 0x24beaafe916951b4000000000000c637fe6ebbffcc60c7b1ba1f74497d54dd22d2a0000000000000018c6ffcdd71f798c18f6374000092faa2d257f546d000000000000318dff9ba0c7631bbffe6e87dd125f545a48b4a8da000000000000631bff37418ec63063d8dd0fba
  | 47 => 0x48293229200260000000000000031806618f381a318000063c0000820206020c040c00000000000006018003007800601e000c01c00104040c040008000000000000000c03000600f000c000001800000125f557f4afeaaff000000000000631bff375dffe6377ffcdd6fff
  | 48 => 0x493800012670000000000000000318c7e0000000318f07c0000000927000024ce00000000000000006318fc0000000631e0f800000012404cc048009800000000000000c6300063cf000c6000018f000024009800900130000000000000018c0000c7800018c000031e0000
  | 49 => 0xffd1ff91ff23fe91fffffffffffffff981ffff043fffc187ffe110927266724ce4cc70000000000006318fc31e783c631e0f8c79c0f124e4c00499c9800000000000000c631f863c0000c63c1f18f0000249c8180933903000000000000018c63f0c01e0018c783e3007000
  | 50 => 0x410103410682074000000000000300c001803ce0300f380600fe809278004a4cf00248000000000006318ff0000033631e0fe0003cc904940c9419281c9000000000000c03186600f066c03c18d803f997ffcfec8ffb9fd48fffffffffffffffff0ffe3821fffe3e3ff9088
  | 51 => 0x493933792672663800000000000318c7e18f3cfe318f07c63ce078927266f24ce4cc70000000000006318fc31e79fc631e0f8c79c0f124e009049bc0150000000000000c631f8000e380c63cff00037a020978180836f030000000000000180633fc01e0018079f3f007000
  | 52 => 0x493f337f2672663800000000000318c7ff8f3cfff18f07c63ce078927e66724dfccc70000000000006318fff1e783c631e7ffc79c0f124fccce49bf998e000000000000c631ffe3cf078c63cfff8f381e249f0000937e00000000000000018c63ff00000018c79ffc000000
  | 53 => 0x7001c001c0038000000000000003e00001f000003e000007c00000d37101034ee20300000000000007b1efc0c006007b1f8f83003e0196d40c065da8180000000000000f1bde6600f000f1bf1ed803800249f99bf937f33bf0000000000018c63ffc79e7ff8c79fff1e7f7f
  | 54 => 0x7001c201c4038400000000000003e00001f038003e0e0007c0c000e003800380070200000000000007c00003e000007c00000f803c01c70706070c0e0a0000000000000f83e007c01c00f807001f008403800e1e0e001c3e0000000000001f00000f81ff01f000003e07fc0
  | 55 => 0x7001c241c4838540000000000003e00001f038e03e0e3807c0de80e003848380070000000000000007c00003e071c07c00000f800001c00709000000000000000000000f800007c0e38000000000000003800e000e241c000000000000001f00000f800001f071c03e00000
  | 56 => 0x7101c001c6038000000000000003e0c001f000003e0f0007c00000e103810382070300000000000007c06003e006007c01800f803e01c2070007040e000000000000000f80c007c00000f803001f000003800e000e001c000000000000001f00000f800001f000003e00000
  | 57 => 0x71c00001c7800100000000000003e0f8000000003e0ff800001e00e38383038f070500000000000007c1f003e00e007c1ff00f804201c70000071e00000000000000000f83e000000000f83fe0000000038e00000e0000000000000000001f07c000000001f000000000000
  | 58 => 0x71c00241c7800540000000000003e0f8000038e03e0ff80000de80e380048380000000000000000007c1f0000071c07c000000000001c70009000000000000000000000f83e00000e380000000000000038e00100e3c00200000000000001f07c00001c001f07fc00006000
  | 59 => 0x71c1c001c7838000000000000003e0f801f000003e0ff807c00000e38004838f000000000000000007c1f0000071c07c1ff000000001c70202071e04060000000000000f83e001800c00f83fe006007c038e00000e3c00000000000000001f07c000000001f07fc00000000
  | 60 => 0x71c1c3c080010000000000000003e0f801f03fe00c000001800000e383878000000000000000000007c1f003e07fc000000000000001c7070f070c0e0a0000000000000f83e007c0ff80f807001f0084038e0e1e000000000000000000001f07c00f81ff000000000000000
  | 61 => 0x71c1c3c1c78387c0000000000003e0f801f03fe03e0ff807c0ff80e383878380070000000000000007c1f003e07fc07c00000f800001c7070f07000e000000000000000f83e007c0ff80f800001f0000038e0e1e040800000000000000001f07c00f81ff006006000000000
  | 62 => 0x71e40025c7c80124000000000003e0fe18000019be0ffe30001e65ffa3ffa3f647f523fffffffffffffff303ffffc87fe3830ffe4223ff47ff47ec8fea47ffffffffffffffe607ffff90ffc7061ffc8447fe8fec8ffd1fd48fffffffffffffffcc0ffe3821ffffcc3ff9088
  | 63 => 0x71c1c3c1c78387c0000000000003e0f801f03fe03e0ff807c0ff80e383878000000000000000000007c1f003e07fc000000000000001c7a008a71f4010a000000000000f83f98000e068f83ff9000301a38f2e1e000240000000000000001f07f0cf81ff000000318000000
  | 64 => 0x71f00001c7e00000000000000003e0ff800000003e0fff80000000e3df87df8fbf0fdc000000000007c1fcffe07ff7fc1ffcff81ffddc7bf0fbf137e15b800000000000f83f9ffc0ffeff838f9ff037bbb8f70137e3ee02b7000000000001f07f3f001c7dff07ff3c006f77
  | 65 => 0x71f1e3f1c7e3c7f0000000000003e0ff81fe3ffc3e0fff87f8fff0e3e3c7e380c78060000000000007c1ff03fc7ff87c000f0ff000e1c7c78fc0018100c000000000000f83fe07f8fff000001e00e001c38f81018e3f02018000000000001f07fc007000e1f07ffc01c0038
  | 66 => 0x71fe0001c7e00000000000000003e0fffe0000003e0fff80000000ebebd78122d2a000000000000007cdff33fd7fc018c18f63740001d7d70f0745ae000000000000000f9bfe67c0ff80f9831edf000003afae1e048b40000000000000001f37fccf81ff0063063d8000000
  | 67 => 0x7e000001f8000000000000000003ff00000000003ff00000000000f3f3e7f3cfe7cff0000000000007f1ffc3fe7ffc7f1fff8ff9fff1e7e000079fc0000000000000000fe3ff80000000fe3fff000000038fff1ffe3f1e3f8000000000001f07fffff1fffff07ffc3fc7ff8
  | 68 => 0x7e01fcb5f803f9b4000000000003ff0001ffc31dbff00007ff1f74fc03fcdff007fadc000000000007fe0003fff1f7ffe0000fffbdddf807f007e00fe00000000000000ffc0007ff0000ffc0001ffc0003f000000fc000000000000000001ff80000000001ff80000000000
  | 69 => 0xffd1fd91fb23fa91fffffffffffffff981ffc7043ff1c187ff2111fefffefffdfffcffffffffffffffff9ffffff9fffffe7fffffc1fff807ffffe00ffffffffffffffffffc0007ffffffffc0001ffffffbf00ffe0fc01ffe0000000000001ff8000fffff01ff80003ffffc0
  | 70 => 0x7e25fc01f84bf800000000000003ff0619ffc0003ff00637ff0000fc03f803f007f200000000000007fe0003ff80007fe0000ffe3c03ff6fff6ffedffb6fffffffffffffffe79fffff99ffffe73fff866fffffedffdbffd5fffffffffffffffffffffe38ffff8e3ffff90bf
  | 71 => 0x7e01fc01fc83f800000000000003ff0001ffc0003ffe3807ff0000fc000003f9000000000000000007fe00000000007ffc7000000001f8a7f8a7f14ff0a000000000000ffc1987ffe068fff8191fff01a3f12fe12fc25fc92000000000001ff830cffe00cdff8031bff8f32
  | 72 => 0x7e2e0001f8000000000000000003ff067e0000003ff00000000000fc03fc83f907fa80000000000007fe0003fff1c07ffc700fffbd01f807f907e00fe00000000000000ffc0007ffe380ffc0001ffc0003f00ff2000000000000000000001ff8000fffc7000000000000000
  | 73 => 0x7e2ffe6e00404020000000000003ff067ffff8fbc0000600380060fc5ff803f9bff000000000000007fe0cffff80007ffc7cfffe0001f8b809bfe000000000000000000ffc19f800e3efffc00000000003f170000fe6e0000000000000001ff833f0000001fff1f3c000000
  | 74 => 0x7e01fc01f803f800000000000003ff0001ffc0003ff00007ff0000fc5ffcdff9bffadc000000000007fe0cfffff1f7fffc7cffffbdddf8bff9bfe10fe08000000000000ffc19ffffe3efffc0181ffc0183f17ff37fc01fc00000000000001ff833ffffc7dfff80003ff8000
  | 75 => 0x7e81fc01f903f800000000000003ff3001ffc0003ff0c007ff0000fd010103f2020300000000000007fe6000c006007fe18003003e01f8c7f0c7e18fe0c000000000000ffc1e07ff0070ffc01e1ffc01c3f180000fc300000000000000001ff83c00000001ff803c0000000
  | 76 => 0x7eb5fc25f96bf924000000000003ff3799ffc019bff0c7b7ff1e64fd6bf803f2d7f000000000000007fe6f33ff80007fe18f6ffe0001fad00097e5a0049000000000000ffcde60000066ffc31ec0007993f40fe40fc81fcc0000000000001ff9800ffe1801ff86003ff8f80
  | 77 => 0x7f01ff01fe03fe00000000000003ffc001fffc003fff0007ffe000fd7ffcdff2d7f000000000000007fe6ffffff1f7ffe18f6ffe0001f8fff9ffe18fe0c000000000000ffc1fffffe3ffffc01e1ffc01c3f5afe5afcb5fcda000000000001ff9bccffe18edff863dbff8fba
  | 78 => 0x7fc00241f8000000000000000003fff8000038e03ff00000000000ff800003ff000000000000000007fff0000000007ffff000000001ff000007e000000000000000000fffe000000000ffc00000000003f9cfe00ff39fc00000000000001ffe3f0ffe0001fff83e3ff8000
  | 79 => 0x7fc1fe41ff83fd40000000000003fff801fff8e03ffff807ffde80ff83f803ff07f000000000000007fff003ff80007ffff00ffe0001ff070f07fe0e1f0000000000000fffe007c0ff80ffffe01f03fe03fe0e1e0fc000000000000000001fffc00f81ff01ff80000000000
  | 80 => 0xffd1ffd1fb23fa91fffffffffffffff981ffffe43ff1c187ff2110ff83ff83ff07ff80000000000007fff003ffffc07ffff00fffff01ff07ff07e00fe00000000000000fffe007ffff80ffc0001ffc0003fe0ffe0fc01fc00000000000001fffc00fffff01ff80003ff8000
  | 81 => 0x7ff5ffc1f96bf800000000000003ffff99ffffe03ff0c7b7ff0000ffe3ffe3f0c7f060000000000007ffff03fffff87fe00f0ffe00e1ffbfffbff37ff5b800000000000ffff9ffffffeffff8f9ffff7bbbff70000fe6e0000000000000001ffff3f0000001fff1f3c000000
  | 82 => 0x7ffe0025f8000000000000000003fffffe000019bff00000000000fffc0043fff80040000000000007fffffc0000307ffffff00000c3fffff647ffffea47ffffffffffffffffffff1c10fffffffffc8443fff0000fffe0000000000000001ffffff0000001ffffffc000000
  | 83 => 0x7ffe0241f8000000000000000003fffffe0038e03ff00000000000fffc0453fff80850000000000007fffffc0070347ffffff00180d1fff80097fff0049000000000000ffffff8000066ffffffe0007993fff0012fffe0000000000000001ffffff00000cdffffffc000000
  | 84 => 0x7ffe026e00600020000000000003fffffe0038fbc0000780000060fffc0043fff80040000000000007fffffc0000307ffffff00000c1fff80007fff0000000000000000ffffff8000000ffffffe0000003fff0120fffe02a0000000000001ffffff001c701ffffffc006f40
  | 85 => 0x7ffe0001fffc0000000000000003fffffe0000003ffffff8000000fffc04dffff80adc000000000007fffffc0071f7fffffff001bdddfff809bffff0000000000000000ffffff800e3efffffffe0000003fff0137fc000000000000000001ffffff001c7dfff80000000000
  | 86 => 0x7ffe8081fffd0000000000000003fffffe6003003ffffff9800000fffd0103f0020000000000000007fffffcc006007fe00003000001fffa0007fff4000000000000000ffffff9800000ffffffe6000003fff1018fffe2018000000000001ffffff07000e1ffffffc1c0038
  | 87 => 0x7fff0301fffe0600000000000003ffffff803c003ffffffe00e000fffc44fffff88060000000000007fffffc1c71fffffffff07000e1fffaa2d7fff546d000000000000ffffff9ba0c76ffffffe6e87dd3fff4040fffe80c0000000000001ffffff3001801ffffffcc00f80
  | 88 => 0x7fffc3c1ffff87c0000000000003fffffff03fe03fffffffc0ff80ffff8783ffff0000000000000007ffffffe07fc07fffffff800001ffff0007fffe000000000000000fffffffc00000ffffffff000003fffe000ffffc000000000000001fffffff800001fffffffe00000
  | 89 => 0x7fffffc1fffff800000000000003ffffffffffe03fffffffff0000fffff863fffff060000000000007ffffffff80387ffffffffe00e1fffff9bfffffe00000000000000fffffffffe3effffffffffc0003ffffe00fffffc00000000000001ffffffffe0001fffffffff8000
  | 90 => 0x7ffffffe00480000000000000003ffffffffffffc0000630000001fffffffff6fff57fffffffffffffffffffffffffffe38ffffe42ffffffffffec8fea47ffffffffffffffffffffffffffc7061ffc8443fffffff00000000000000000001ffffffffffffe0000000000000
  | 91 => 0x7ffffffe91695000000000000003ffffffffffffcc60c7b1ba0000fffffffd22d00000000000000007ffffffffffff98c18f60000001fffffffa0400000000000000000fffffffffffff30030000000003fffffff00302018000000000001ffffffffffffe00003c01c0038
  | 92 => 0x7ffffffff903f800000000000003fffffffffffffff0c007ff0000fffffffff0c7f060000000000007ffffffffffffffe00f0ffe00e3ffffffffec8fea47ffffffffffffffffffffffffffc7061ffc8443ffffffffc01fc00000000000001fffffffffffffff80003ff8000
  | 93 => 0x3ffffffffcb5fc00000000000001fffffffffffffff863dbff8000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x3fd0007f8000000b3d97bc0000002cfd6ee0000000000000000000772000ee000000163a2c7800000058f291c000000000000000000001c000030000000003cb20000000001ccc00000000000000000000007ffffe0000000000001ffbeffffff7ff
  | 1 => 0x7fd000ff8000001f7d97bc0000007dfd6ee0000000000000000000f0e001e18000003e83ed90000000fa1ef6000000000000000000019980033300000071c78780000001c738de00000000000000000002ab800556000000b3479ec0000002cd3bba
  | 2 => 0x180700100c00180a000fac80006810007b30000000000000000000000e000018000000001e590000000000e660000000000000000000000001c030000000000000000f2a4001acc00000000000000000003ff8007fe000000fbefbfe0000003effbff
  | 3 => 0x380100100000582a0021a080086810001800000000000000000000500000000000904400410000104000000000000000000000000000a01c00003001208800beb20020800001ccc0000000000000000000c00800800000c050000d040003408000c00
  | 4 => 0x400200200400a080000604000180800021100000000000000000008ffe005ff8014103efbeff8003010fbfeffc000000000000000001001c008030028200003cb20006020001ccc00000000000000000020010038060050400003020001e548003598
  | 5 => 0xf80500700800faaa0029a8800bea90005a20000000000000000001a00e00e018016510001e590007952000f660000000000000000001a00800801003a288009a1000268200008440000000000000000002c01801802005c450003d24000f448001c88
  | 6 => 0x1f00780f80f01f05540bc01341f005682f004e0000000000000000340aae1a15582c0a22dd1e7b02c00a4b74eee800000000000000005c0ff42e1fe02c1152cf65ef02c011ab3f5bb8000000000000000007c03803806007d550017d64005f548003d98
  | 7 => 0x1f07ff0f8ffc1f0555ffdf7fc1f0056ffff7fe00000000000000003e08f41f11e83e0aaa9f8c2e83e00ada7e42bc00000000000000007c01fc3e03f07c15502f3cff07c015a0bdcdf80000000000000000f803c07f87e0f82aa05e009a0f9e7fc17b5bf
  | 8 => 0xa52bfd5287f9294866b3f9fbd29c304acfd6ee0000000000000000000000e72ee00000000000002d68b0f58f191c00000000000000018c6664c64cc18c6078c3078718c1e0e30c72180000000000000000fa03d07d07a0fd2ea05e30ba0f8c2f41790af
  | 9 => 0xa52aaf52855d294866917feed29c304a45f3ba00000000000000014a5550a50aa25290cd22e184a53860948b0114000000000000000280be1d403c3481208fd0ffb24830c01f43dec00000000000000005b957c2dc2f895a63b49f869a95e1a3527c067
  | 10 => 0xa56aaa52a55529e8e69176c6529db0ca45a19a00000000000000014a5ffea51ffa5290cfefffffa538609fbfeffc000000000000000294bffd4a3fc4a5219fdfffff4a70c13f7e53380000000000000005297552946aa94a433eabb63294e1827aad0cd
  | 11 => 0x11a44528d28a696a5914e8615296185a53a21540000000000000002108aaf08555d294302dd1e7b5283030b74eee800000000000000039ceee5ce5dc5ad61fac7c78f5af1e1eb1e72380000000000000005f957c2fc2f89fa6bb4df869a9fe1ab537c067
  | 12 => 0x108440284780e94a1814c06042943cb95306b30000000000000000210880508500d294302980c085283030a6042200000000000000004011e1e00bc3a028207d07db2a006021f43dec00000000000000008422014234074a50c0a6030214a1c1c2983198
  | 13 => 0x11f447a8fa8f69fa5d54fc61769f185ed3f215e0000000000000002108fff085ffd294303ffbeffd283030fffeffc0000000000000004210ff6109fea528602ef65efa506060bbf5bb8000000000000000842203c214074a50c0a6079654a0c0c2983998
  | 14 => 0xfffffffffffffffe1080440840880006000208180002060008426000000000000000037eddf5bf5bef7fdbefbfedaef7fb6bdeff43bc0000000000000006b5baab5ab55ef7a79f75db19ef76c73dd68668000000000000000d03741681683d07451ea1b621d06d843a850c8
  | 15 => 0xfffffffffffffffe5291552902a0421618228939842004208a1445fffffffffffffffca522a052a540842c3045002208449c6114188bfffffffffffffff94a4000a54001085860000000108938c0002007fffffffffffffff20488290290420090410049442012508402f10
  | 16 => 0xfffffffffffffffe94a2644a44c908466083381a108e06420cc269fffffffffffffffd2944c8940982108cc106703421180884190093fffffffffffffffa02881101102401088200e02040380808030887fffffffffffffff2948aa94a954210b0c11449cc2112718452f32
  | 17 => 0xfffffffffffffffee0bb85004009605a2ab039e8800a2200005221fffffffffffffffdc1770a000002c0b4556073d100104000002003fffffffffffffffb82ee01c15c058168aac0c3005839e84b023207fffffffffffffff705c00382800b02d150010400b073d08000400
  | 18 => 0xfffffffffffffffef2bb85295001625e3ab039e8842a6e30001801fffffffffffffffde1778a108112c0bc556473f100144c0010a4c3fffffffffffffffb82ee15c15c258168aac0e7a25839e84b037a87fffffffffffffff705dc2b80380b02d15581cf44b061801604a40
  | 19 => 0xfffffffffffffffef793fd7bd7f96b165cb3d97bd6b65e7acfdeeffffffffffffffffdef07f8f78ff2d60ca967b0b6ad6c2cd59f8ddffffffffffffffffbdc0ff5ee1fe5ac1152cf65ef5ad051ab3f5bbffffffffffffffff7b81fc3dc3f8b5822a59e829ab5a0a3567c267
  | 20 => 0xfffffffffffffffef7a3f87bc7f16b4674b3f05356be166acf84cffffffffffffffffdef47f8f78ff2d68ce967f0b6ad7c2cd59f8ddffffffffffffffffbde4ff5ef5fe5ac5972cf65ef5ad979eb3f7bbffffffffffffffff7bc9fc3debf8b58b2e59e829ab5b2f3d67c667
  | 21 => 0xfffffffffffffffef7bbfd7bd7f16b5e7eb3f9fbd6be7e7acf9ccffffffffffffffffdef77faf7aff2d6bcfd67f3f7ad7cfcf59fbddffffffffffffffffbdeeff5ee1fc5ad79facfe7ef5af0d1ab3e533ffffffffffffffff7bddfc3debf8b5af3f59f869ab5f3f3d67c667
  | 22 => 0xfffffffffffffffef7b9057bd2096b5e7e2029a896be7e78805e21fffffffffffffffdef7088f7a112d6bcfc0451302d7cfcf01094c3fffffffffffffffbdee001ef4005ad79f80082005af9f9e0002007fffffffffffffff7bdc003dc000b5af3f0010400b5e1a34000000
  | 23 => 0xfffffffffffffffef7bbfd0000016b5e7eb3f9fbc0082000001001fffffffffffffffdef77faf7afe2d6bcfd67f3f7ad7cfcf59f399ffffffffffffffffbdeefe1ef5fc5ad79facfc34d5af9f9eb3e333ffffffffffffffff7bdd023dea04b5af3f401c440b5f3f3d006510
  | 24 => 0xfffffffffffffffef7bbfd7bd7f16b5e7eb3f9fbd6be7e7acf9ccffffffffffffffffdef77faf70fe2d6bcfd67f3f7ad7868d59f299ffffffffffffffffbdeeff4a54005ad79facfe7ef10a9b8c0006007fffffffffffffff7bddfe842044b5af3f59fcfde0051300042930
  | 25 => 0xffffffffffffffff00c40680680e80a281440e0c28038285106331fffffffffffffffdef7ffef7bffad6bcffefffffad7cfcffbffffffffffffffffffffbdeeff5ef5fe5ad79facfe7ef5af9f9eb3f7bbffffffffffffffff7bddfebdebf8b5af3f59fcfdeb5f3f3d67ce67
  | 26 => 0xffffffffffffffff40d507a07a0ec0b289640f2cac03ca95907f31fffffffffffffffe318fff18dffd294f03ffbeffd2870f0fffeffffffffffffffffffc63111a31a23a529e05383870a50e1e14e18dc7fffffffffffffff8c62234634474a53c0a7070e14a1c3c29c31b8
  | 27 => 0xffffffffffffffff400500a00a02c000016400002c000005900401fffffffffffffffeb5aaaf5af55dad6f32dd1e7b5ac79f6b74feebfffffffffffffffd6b555eb5aabb5ade65ba3cf6b58e1e96e9ddd7fffffffffffffffad6a2356bc476b5bcca7070e16b1e7da9c35b8
  | 28 => 0xffffffffffffffff40d500a07a02c0b2896400002c03ca95900c01fffffffffffffffe81a20b40e4158165104012515807952100bc43fffffffffffffffd03400281c00b02ca20000000b00f2a40002007fffffffffffffffa04a82d02d05600904b204945601250ac82f10
  | 29 => 0xffffffffffffffff5ad557ac7a8ed6b7996e8f3dad43cf95b87f71fffffffffffffffeb1aa8f58f51da96f12dc1e795a879f2b70fee3fffffffffffffffd03541e81e83b02ca25903cb2b00f2a5641fcc7fffffffffffffffa06a83d00501605944b2079656000002c80a00
  | 30 => 0xffffffffffffffff5a9555ad5aaad617196e8939ad624f35ba5e65fffffffffffffffeb50aa95a9555ac0e22dd10325ac40e4b748ccbfffffffffffffffd69154ab4aa9b5a9645ba1854b5861696e89557fffffffffffffffad02abd685576b0288b7479ed6b00292dd3bba
  | 31 => 0xffffffffffffffff5ac556ad6aaed6a7916e8e1d2d6387a5ba6775fffffffffffffffeb52aab5ab555ac2e32dd12735ac49e6b74bccbfffffffffffffffd6a5556b42a8b585c65ba24e6b5801496e85117fffffffffffffffad4aa856ad516b0b8cb7400896b1279add0622
  | 32 => 0xffffffffffffffff5ad557ad7aaed6b7996e8f3dad63cfb5ba7f75fffffffffffffffeb5aaaf5a1545ad6f32dd1e7b5ac00a4b74288bfffffffffffffffd6b5542b5ea8b5ade65ba0044b58f3ed6e83117fffffffffffffffad62a856b5516b53c8b7400896b1c3d2dd0222
  | 33 => 0xffffffffffffffff5ad105ad720ad6b798280928ad63cfb0a05e21fffffffffffffffeb5a0895ae115ad6f301410305ac79f605094c3fffffffffffffffd6b500ab5e01b5ade65301810b58f3ed4c0a447fffffffffffffffad680056b8016b5bcc04000016b1e7d8100400
  | 34 => 0xffffffffffffffff5ad507ad7a0ed6b7996c0f2cad63cfb5b07f31fffffffffffffffeb5aaaf5af11dad6f32dd1e7b5ac79f6a70f6e3fffffffffffffffd6b501ab5e03b5ade65303830b58f3ed4c1acc7fffffffffffffffad68aad6b9556b5bcc15449cd6b1e7d8552f32
  | 35 => 0xffffffffffffffff48d507a47a0ed4b3896c0f2cad43cb95b07f31fffffffffffffffe31888d18d11d294f029c1c3852870f0a70c6e3fffffffffffffffd6b555eb5eabb5ade65ba3cf6b58f3ed6e9fdd7fffffffffffffffad6aa856bd516b5bccb7400896b1e7dadd0622
  | 36 => 0xffffffffffffffffe0ff8780680fe0faabf43feca80ba285107331ffffffffffffffffc1ff0e000007c1f557e87fd900104000002003fffffffffffffffe73999b39b33e739f873cf878e73e1f1cf38de7fffffffffffffffad6a0156bc036b5bcca6030216b1e7da981488
  | 37 => 0xfffffffffffffffff8fc46fc788ff4ffab4e2e9c3f4fff95386b71fffffffffffffffff1f001f8e007e9ff541041007e9fff20401003ffffffffffffffffdfffffefffffaffbffdffffffafffbff7fffffffffffffffffffff07fc3f83f87f07d55fa1ff65f07fd4be87fd8
  | 38 => 0xffffffffffffffffff07f88c0883ff0555ffd05369400505380041fffffffffffffffff1ff8ff8ff1fe9ff57fc7ff97e9fff2ff1ffe3ffffffffffffffffe3ff1ff1be3fd3feaff8fff2fd3ede1fe3dfc7ffffffffffffffffc7fe3c63447fa7fd5ff1ffe54a5d3c29c39b8
  | 39 => 0xffffffffffffffffffffff8c688fffffffffffffe94ba785387371ffffffffffffffffffafffffffffff6fbbffbeffffefbfffffffffffffffffffffffffff1ffbffbffffe9f57ff797dffde5fbfff9ffffffffffffffffffff83fc7fc7f9ff82aaffe829bffa0ab7ffc267
  | 40 => 0xfffffffffffffffffffc46fff88fffffff4e2e9c3ffffffd386b71fffffffffffffffffff001ffe007fffffc1041007ffffff0401003ffffffffffffffffffe00231800ffffff8208200a52e9e00800007ffffffffffffffffffffffff7ffffffffffffffffffdbf7fffbff
  | 41 => 0xffffffffffffffffffffffff8ff3fffffffffffffffc356fff94cfffffffffffffffffffffff18d11fffffffffffffd2974f0a70e6e3fffffffffffffffffffffbfffffffffffffffb7dffffffffffbffffffffffffffffffffffc3c63407fffffffe1ff654a5d3c2983998
  | 42 => 0xffffffffffffffffdef264ef74cbdef7f88b381a3defcff22cca69ffffffffffffffffa9eecfd4fd9f91edd3ce7e7d791f9daf39fef3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdbf7fffbff
  | 43 => 0xfffffffffffffffff7fbfda07003ebfefeb3f9fbec0bea90001801ffffffffffffffffefaffff7ffffd76dbbefbefffd6fbdffbfffffffffffffffffffff83fe1fc1fc3f83eaafd0ffb2f83fea5f43fec7ffffffffffffffff07dc2d03801f07d55581cf45605f548000c00
  | 44 => 0xffffffffffffffffff03f8ff87f3ff0554bbd0537ff4156aef84cffffffffffffffffff5f70bfaee17edff757073d17edfff65c1bd43ffffffffffffffffdfffffefffffaffbffdffffffafffbff7fffffffffffffffffffffbfe83fdfd07f5ff7fb217d65f5fff7ec83f98
  | 45 => 0xfffffffffffffffffffbfdfff7fbfffffebbf9fbfffffffaefdeeffffffffffffffffffff7fbffefe7fffffd77f3f7fffffff5df399fffffffffffffffffffeff6b5c00ffffffaefe7efb5afbec0806007ffffffffffffffffffc007ff801ffffff0410401ffffffc100400
  | 46 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb5af547fffffffff3f7dad7df6b74388bfffffffffffffffffff55fffeabffffffdbabef6fffffff6e9fdd7ffffffffffffffffffeabfffd57ffffffb757dedffffffedd3fba
  | 47 => 0xffffffffffffffff9ca664ce0cc39c4761cf381a39cc05473c8049ffffffffffffffff01cc0d80d81f01c543887c18701f050e21c663fffffffffffffffe03981b00300e038a8710f830e030001c420007fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 48 => 0xffffffffffffffff9ce406ce680f9ce7e14c2e0c39cf87c5306331ffffffffffffffff39c0019cc00739cfc0104000739f0f80400003fffffffffffffffe73999b38330e739f873cf878e730151cf20127fffffffffffffffce6333673667ce53e0e78f0f1ce3c3e39e71bc
  | 49 => 0xffffffffffffffff88e606c46c0f94e3a1cc3e0c394f838730e331ffffffffffffffff39cccd9cd99f39cfc39e7c3c739f0f8e79c6f3fffffffffffffffe73998339b30e739f873cc048e73e1f1cf20127fffffffffffffffce7303673607ce73f0e61f061ce7c3e3987198
  | 50 => 0xffffffffffffffffe0ff87f07f0fe0faabf43fecbe0ffa97d0ffb1ffffffffffffffffbde2abdee557bdeff05552737bdf9fe154bccbffffffffffffffff4bdd5fa5fabf0bdae79afcf6f0bf3ade6bfdd7fffffffffffffffce7201673403ce73f0a613021ce7c3e2981088
  | 51 => 0xffffffffffffffffffffffffefffffffffffffffffffb7effff7fffffffffffffffffff9ffcffcdf9ff9ffd7fe7ffd7f9f6f8ff9eff3fffffffffffffffff3ee17f9dc2ff3ffaae0e7a2ff3fff4b837a87ffffffffffffffffbff037dfe07f5ff7fe21f461f5fff7f887598
  | 52 => 0xffffffffffffffffffffffffefffffffffffffffffffb7effff7fffffffffffffffffffffffdfffffffffffffffdbeffffffffffdffffffffffffffffffffff99bfff33fffffff3cfa78fffffffcf3ade7ffffffffffffffffffc007ff801ffffff0410401ffffffc100400
  | 53 => 0xffffffffffffffffe00780f00f03e00001f410403e041007d08481ffffffffffffffffb9ea0fdcf41fb9efd2d85e597b9f9fab60fe63ffffffffffffffff6bd81bb5f03f5bdee730f830f5bf3edcc3acc7fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 54 => 0xffffffffffffffffe0a784f04f0be04221f438483e0e1207d0c6a1ffffffffffffffffc12f0be0be17c02413e832d17c0cb42fa1bd43ffffffffffffffff811e0bc0bc1f828207d05910f816421f429647ffffffffffffffff003c3f80787f00000fa0fb65f020803e87bd8
  | 55 => 0xffffffffffffffffe0bf85f05f0be05a2bf439e8be0e7a17d0dea1ffffffffffffffffc17f0be01e07c0b457e873d17c18600fa12903ffffffffffffffff82fe1400000f8168afd0e7a200208000004007ffffffffffffffff05fc0782f81f02d15fa18601f073d0be84640
  | 56 => 0xffffffffffffffffe0e780f06f03e0e2a1f430403e0f9287d08481ffffffffffffffffc1af0fe0fe1fc16513e83ed97c0fb52fa1ff63ffffffffffffffff835e03c1fc0f82ca27d04100f81f6a5f423207ffffffffffffffff063c3783787f05140fa0f261f03c943e873d8
  | 57 => 0xffffffffffffffffe0f905f0720be0faaa2029a8be0ffa90805e21ffffffffffffffffc1f805e0f00fc1f556884d087c1ff52a205223ffffffffffffffff83e003c1c00f83eaa8008200f83fea40002007ffffffffffffffff07c00780001f07d550010401f061800000000
  | 58 => 0xffffffffffffffffe0fb85f0770be0faaab039e8be0ffa92c0dea1ffffffffffffffffc1f70be00e07c1f5556073d17c186005812903ffffffffffffffff83ee1400000f83eaaac0e7a200208000004007ffffffffffffffff07d02783a05f07d55401c441f07fd49006510
  | 59 => 0xffffffffffffffffe0ff80f07f03e0faabf430c03e0ffa97d08c81ffffffffffffffffc1ff0fe0f01fc1f557e87fd97c1ff52a20f663ffffffffffffffff83f41fc1e83f83eaad90beb2f83fea5641fcc7ffffffffffffffff07e03783c07f07d55a217461f07fd4a883598
  | 60 => 0xffffffffffffffffe0ff87a00a03e0faabf43fecac082005901401ffffffffffffffffc1ff0f00d01fc1f557e87fd95017450a20e663ffffffffffffffff83fe1e00a01f83eaafd0ffb2a026821440c447ffffffffffffffff07fc3800001f07d55fa1ff640041000000800
  | 61 => 0xffffffffffffffffe0ff87f07f0fe0faabf43fecbe0ffa97d0ffb1ffffffffffffffffc1ff0fe0de1fc1f557e87fd97c1f650fa1ef63ffffffffffffffff83fe1fc03c0f83eaafd0ffb2f830c01f425207ffffffffffffffff07fc3d03801f07d55fa1ff65605f548000c00
  | 62 => 0xfffffffffffffffff2f955f972abe2feba22a9b9be2ffeb08a5e65ffffffffffffffffd1ff0fe85e0fe9f757f87fd97e9b630fe16b23ffffffffffffffffa3fe1e10a01fd3eeaff0ffb2a5268614c0c447ffffffffffffffff47e017a3c03fa7dd5a613421fa7fdca981488
  | 63 => 0xfffffffffffffffff7fffffbffffebfefff7fffffebffeffdfffffffffffffffffffffeffffef70fe7d7fdffefffffad7868d59f299fffffffffffffffffd3e993e9d32fa3fbaa0ce268fa3ffb483329a7ffffffffffffffff97fc394a801f17f5dfa1ff642153718000c00
  | 64 => 0xfffffffffffffffff8f800fc7003f4ffaa0820803f4fff90200801ffffffffffffffffeffffff7ffffd7fdffeffffffd7ffdffbfffffffffffffffffffffdfffffef7fefaffbffdffffffaf9f9ff7f7bbfffffffffffffffffbfdfefdfbfdf5ff7f59fcfdff5fff7d67ef77
  | 65 => 0xfffffffffffffffff8ffc7fc7f8ff4ffabfe3ffcbf4fff97f8fff1fffffffffffffffff1ff8ff8df1fe9ff57fc7ff97e9f6f0ff1efe3ffffffffffffffffe3ff1e31a23fd3feaff8fff2a52e9e14e1cdc7ffffffffffffffffc7e237e3c47fa7fd5a7174e1fa7ffca9c35b8
  | 66 => 0xfffffffffffffffffff800fc7003fffffe0820803f4fff90200801fffffffffffffffff5ffaf5af547edff77fd7ffb5ad7df6b74388bffffffffffffffffebfe1ff5fc0fdbfeeff0ffb2fdbffedfc27207ffffffffffffffffd7fc3d6b801fb7fddfe1ff656b5f7d8100c00
  | 67 => 0xffffffffffffffffff0000ff8003ff05540800003ff41568200001fffffffffffffffff9ffcffcff9ff9ffd7fe7ffd7f9fffaff9fff3fffffffffffffffff3e003f9c00ff3ffa8208200ff3fff40802007ffffffffffffffffffffffe3fc7ffffffffffffffa7ffcbfc7ff8
  | 68 => 0xffffffffffffffffff07ffff8fffff0555ffdf7ffff4156ffff7fffffffffffffffffffe0ffbff1ff7fe0aabffb2f7ffe82adfffaddffffffffffffffffffc1fe3fe3fcffc1557ff414dffd055bffe133ffffffffffffffffff81fc7fc3f9ff82aa5de829bffa0ab577c267
  | 69 => 0xffffffffffffffffff47faffaff7ffa5d5ffd6577ff595efffa5dffffffffffffffffffe5ff1ff1fe7fe9aefffe1a6fff86adfff099ffffffffffffffffffc1ffffe3ffffc1557ff7dffffd055bfffdffffffffffffffffffff83ffffc7ffff82aaffefbffffa0ab7fffbff
  | 70 => 0xffffffffffffffffff97f8ffdff3ff175dffd0537ff65f7fff8ccfffffffffffffffffff2ffbffbff7fe2ebbffb2f7ffecbeffffbddffffffffffffffffffdbfebfebfdfffb7dfffdb5dfff6d7bffe977ffffffffffffffffffa3fd7fd7fbffd2eaffeb2bbffacaf7ffd2ef
  | 71 => 0xffffffffffffffffffbff8ffdff3ff5f7ffff0d37ffe7f7fff8ccfffffffffffffffffff7001ffa007febefc1041007ffcfef0401003fffffffffffffffffe9ff3ff3feffd1dd7ffe16dfff85dbfff1bbffffffffffffffffffcbfeffeffdff8baeffecbdfffb2fbfffef77
  | 72 => 0xffffffffffffffffffb800ff8003ff5f7e0820803ffc3568200001ffffffffffffffffff7ffbffbff7febefffff3f7fffcfeffffbddffffffffffffffffffefff7fe3fcffd7dffffe7effff0d5bffe533ffffffffffffffffffdffe800001ffafbffffcfde0041000000800
  | 73 => 0xffffffffffffffffffbffd8c488bff5f7ffff9fbe94a2705385261ffffffffffffffffff7ff1ffbfe7febeffffe1a6fffcfeffff199ffffffffffffffffffeeff7fe000ffd7dfaefe7effff0d5a0804007fffffffffffffffffdc007fe801ffafbf0410401fff3fbc100400
  | 74 => 0xffffffffffffffffffc7feffefffffa7d5ffde5f7ff797efffe7ffffffffffffffffffff7ffbffbff7febefffff3f7fffcfeffffbddffffffffffffffffffefff7ff3feffd7dffffe7effff8ddbfff5bbffffffffffffffffffdffeffc7f9ffafbffffcfdfffe1ab7ffca67
  | 75 => 0xffffffffffffffffffd7f8fffff3ffb7ddffd0537ff7dfffff8ccfffffffffffffffffffaa0ffff41fff6fbad81e597fefbffb60fe63ffffffffffffffffff1ffbffbffffe9f57ff797dffde5fbfff9ffffffffffffffffffffe0007ff001ffd3ea0400001ffbcbf4100000
  | 76 => 0xffffffffffffffffffd7fdfffffbffb7ddffd97bfff7dfffffdeefffffffffffffffffffaff1ffffe7ff6fbbffa0a6ffefbfffff199fffffffffffffffffff4ff7ffdfeffedf72ef65efffdf7febbf7bbffffffffffffffffffebffffffffffdbeeffefbffffbefffffffff
  | 77 => 0xffffffffffffffffffe7feffefffffe7f5fffe5f7fff97efffe7fffffffffffffffffffffffbffffe7fffffffff3f7ffffffffff399fffffffffffffffffffffffffbffffffffffffffffffedfbfffdffffffffffffffffffffebffffffffffdbeeffefbffffbefffffffff
  | 78 => 0xfffffffffffffffffffbfdff87f3fffffebbf9fbfffc356aef94cffffffffffffffffffff001ffe007fffffc1041007ffffff0401003ffffffffffffffffffe003fe000ffffff8208200fff0d5a0800007ffffffffffffffffff3fc7ff7f9fff3fafff829bfffcbf7ffc267
  | 79 => 0xfffffffffffffffffffffdfffffbfffffffff9fbffffffffffdeeffffffffffffffffffffff1ffffe7ffffffffe1a6ffffffffff199ffffffffffffffffffffe1ffffc3ffffffff0ffb2ffffffffc3fec7fffffffffffffffffffc3ffc001fffffffe1ff65ffe1ab4100800
  | 80 => 0xffffffffffffffffffffffffaff7fffffffffffffffdb5efffb5dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffedfbfffdffffffffffffffffffffffffffc7f9fffffffffffffffe1ab7ffca67
  | 81 => 0xfffffffffffffffffffffffffff3ffffffffffffffffffffff9ccfffffffffffffffffffffffffdfffffffffffffffffff6fdfffefffffffffffffffffffffffffff7feffffffffffffffff9fdffff7bbfffffffffffffffffffc007fe801ffffff0410401fff3fbc100400
  | 82 => 0xfffffffffffffffffff955ff82a3fffffe2aa9b9bffc3568aa1445fffffffffffffffffff089ffe117fffffc1451307ffffff05094c3fffffffffffffffffff00bffe01ffffffd309a10fffffff4c0a447ffffffffffffffffffc007ff801ffffff0410401ffffffc100400
  | 83 => 0xfffffffffffffffffffb85ff8703fffffeb839e8bffc356ae09481fffffffffffffffffff4c9ffe997fffffd1671347ffffff45994d3ffffffffffffffffffe557ffcaaffffff8aaa6e6ffffffe2a97997ffffffffffffffffffcaafff951ffffff1554dcdffffffc550e22
  | 84 => 0xfffffffffffffffffffbfd8c608bfffffebbf9fbe94ba780285261fffffffffffffffffff7f9ffeff7fffffd77f1b6fffffff5df9ddfffffffffffffffffffefe3ffdfcffffffaefc34dffffffebbe333fffffffffffffffffffdc2fffb85ffffff5c1cf45ffffffd706f50
  | 85 => 0xfffffffffffffffffffc06fff80fffffff4c2e8c3ffffffd306b31fffffffffffffffffff7fbffeff7fffffd77f3f7fffffff5dfbddfffffffffffffffffffeff7ffdfcffffffaefe7efffffffebbe733fffffffffffffffffffdfeffc3f9ffffff5dfcfdfffe1ab577ca67
  | 86 => 0xfffffffffffffffffffd07fffa03ffffff6c2facbffffffdb01c01fffffffffffffffffffa0fff1407fffffed85f597ff86adb602803fffffffffffffffffff403ffe80ffffffdb08200fffffff6c03007ffffffffffffffffffe237ffc47ffffffa7174e1ffffffe9c35b8
  | 87 => 0xfffffffffffffffffffe06fffc0fffffffcc3e8c3fffffff30eb31fffffffffffffffffffffffff11ffffffffffffffffffffa70f6e3fffffffffffffffffff55fffeabffffffdbabef6fffffff6e9fdd7ffffffffffffffffffe83fffd07ffffffb617d65ffffffed83f98
  | 88 => 0xffffffffffffffffffff87ffff0ffffffffc3fecbffffffff0ffb1ffffffffffffffffffff0ffffe07fffffff87fd97fffffffe13903fffffffffffffffffffe1bfffc3ffffffff0fb30ffffffffc3bec7fffffffffffffffffffc07fff81fffffffe18601ffffffff84640
  | 89 => 0xfffffffffffffffffffffffffff3ffffffffffffffffffffff9ccffffffffffffffffffffffdfffffffffffffffdbeffffffffffdffffffffffffffffffffffff7ffffcfffffffffe7effffffffffe733fffffffffffffffffffffc7ffff9fffffffff869bfffffffffc667
  | 90 => 0xffffffffffffffffffffff295003ffffffffffffc42a6e30001801ffffffffffffffffffffff1f51efffffffffffffd3f34bda7e62bffffffffffffffffffffffe10a01fffffffffffffa5268614c0c447fffffffffffffffffffff800001ffffffffffffe0041000000800
  | 91 => 0xffffffffffffffffffffffad7aa3ffffffffffffed6befb5ba1c45ffffffffffffffffffffff5ae007ffffffffffffdad7df60403003fffffffffffffffffffffe81c00fffffffffffffb02faa40006007fffffffffffffffffffffc63447fffffffffffff4a5d3c29c39b8
  | 92 => 0xfffffffffffffffffffffffffff3ffffffffffffffffffffff9ccfffffffffffffffffffffffffdfffffffffffffffffff6fdfffeffffffffffffffffffffffffffebfdffffffffffffffff6d7bffed77ffffffffffffffffffffffffc7f9fffffffffffffffe1ab7ffca67
  | 93 => 0x7ffffffffffffffffffffffffff9ffffffffffffffffffffffce67
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0xa44453e7532ad2282e234995691307a9a0cab488e3dd4c4c5ae4bde06932ad2250f73493d69111549d494b5488bdd468d5a44455a6d32ad2222a03a9956e13e459a4cab3b7bb191a5d5a4445267632ad2260de34995691117baa080b487baa13840588c0d268d32ac3deea646975691114c1accab4888bdd4c4f588bdd686d32ac45eea145195622ee50a34cab59983c0d2655b44fa5c6932ad2260f634995691404e9d4cab4888a4cee65588b95488d32ad5a22f0519d5691117ba78c0b1176b196e615
  | 4, 1 => 0x2c92e781a4cab5c88bd0d2655a44c1eea832ac45dac65b19567cc645994c4b4888a98ea56588c0d4c7532ad468075349956d1117ba9510b1172a991665588c35268d32ad2238f7349556d13188bdd46b4888bdd5051592bdd8c8d2a2d927875349956230b49a34cab4888a64ea655a4469ee69312d2260f33499567d286322ccab4888bdd40405a45015c6932acea22a63a99569111829accab48983d522655
  | 5, 0 => 0x88bc1447534995a91307ab1978656a2445eec646955ad14888ab8d2496aec45eec65b195a91117ba74be406a4445eea83a995a1ef769234be5d6a4445ee9946995a91117baa11a406b24edeec646995ac90f781d4d2656ae4bde0c646995a91287bb191a4f6a4445e0b1348f1a9130781bcd2656b4441ca7534995aad11781d4d2596a4506227534995ad14888bdd4a406a4445ee98328f1a911182bdd524068f3dd8c8d2f931a911183a4d1a6569d445eea646995ad148983d4d2656a4444ea6932929ac90f7ba991a65687bdd1a692f975a9111831d4d265688bdd448d34989a9140969d4d2656
  | 5, 1 => 0xb4445ee8834975ab311781d4d2656a4499eec646955a23037ba991a656a4445fc7534995ad94888bfd528d6a4445e0ae34995ad15688bdd4a8d6a4500ea6932931a99117bb1976656a4445eea646975a911c7b9a4be4c6a4445eea641995a1ef763234be546b44fa1e7534995a91357ba6d1a656a4509aea646995a9111499d4d2656a4445eea831101ad1114b1d4d265690479eec646931ae1489f1d4d26568f3dd8c8d26119a91307b9a4ca626b858e7c8d34995a91307a9d4d265688b958cb53a995abb117bb196e616a4445a6ad46995a91114c1d4ca496a4445eea93a981a911182a511a656
  | 5, 2 => 0xa4445eec654101ac1117ba991a656b455a22f7519d5ab9117bb196a656a4445f27534995ae15c9f3191a656a8c45eea646995a911f7bb191a626b952260f734995a9146889d4d2656ab445eef051a35a91117b9b4c4406a44a9e07534931a91117ba98ca166ae44610c63a995a911c88bdcd2626a43c1387534995a911165b191a556a4469eec646989a91117bb451a5560052222f75410169111491acd2656a4445eea734901a913c889d4d265688bdda0c646955a913088bc8d2656a450238f734995a9110781d4d2656aa445eed146965ad12e88b94d2656a4445eea646959ad74d88bdcd2656
  | 5, 3 => 0xb852234f734995ad1117ba8d16656a4445eec64695dad15688bdd726c6a4444ea693291da91116f1d4d265688bdd8c8b31165a22f762234c4596a4445eed35d901aad407bb191a5d6aa445ee8d34965a91307aa34d2656b443dee692e901a91419a3dcd2656a44ba22f034995ad14888a5cea656a4446189346995aa311781d4d2656a4445eea645995a91307ab011a656b1cfa50c646995a913488bdd52606a4445288d34989a90f7542711a656a4445e469328f1ac948a01d4d2656a4471eec646955ad148983bcd2656a44d222f754195a911c88bdd4c6569dc45eec646965a914288a98ea656
  | 5, 4 => 0xb455a69117ba8da912f7bb191a636b655a22f751a35a91113a9a4ca556a4445ee69310f1ad94888a68ea656b654622f754a35ac73e63234ca626a4445dca646995ae13e63210ea656b6d7222f734995ae15688bdd468d6b244610c63a995a91117ba911a65688bdd8c8b2f975a22f762234be5d6a444614c63a995a913088bdd4c656a4445caa63a995a91115324cea6569cc45eec646979a911178274ea65692445e07534995ac71172a991a656a44460ad43a995a913088bd4d2656a4445eea626101ab911781c4d2656a44460ea63a995a9111792a4ea65688c218c7532965a91117baa0d2406
  | 5, 5 => 0xa44f622a646995ad11e889d4d2656a4445eea946929ad15288bdd528d6a4445eef254901a91117baa0ca406a4444ea6931125a91117bb4d7065688bdd8cb646965a911184b18ea65688bdda6b446995abd117ba851a656a44460cc63a995a91307ab18d2656a4444ea6932921a91117bb18dc556a44461c9346995a91117ba811a656ae445e8c642195a91287bb191a546b952222f754901a91114c2511a656a4445eea6328f1aab117bb1970656a44460aa93a995a91307bbd4d2656aa4f9eec646995a22f7632d51a5d6a4445eea346989ad148911d4d24c688c2deea64699580148983d4d2655
  | 5, 6 => 0x29130943dcd2656a4445fea646995a91117b9a4aa406a44c1bcc646995a91287b9a498406b44f622a346995a9111792691a656a4445e0a33a995ac94063210ea656b852260f534995a91117baecda656a44454c7532925a9140981d4d2656a4445ee9f46995ad15c97bdcd2656a4446049846925a90f7632cd1a616a44bde07534995a91117b9a4be4f6
  | 6, 0 => 0x52222a64699436d68a4445287534995e91117bb391a65243d9223087bb191a657a4445e0c64aa34eaf68ae445ee7134995e91117ba34ca62183d2222f03a9c4d2657005a222f7632346ad4888bdd8c8d2c955e9111853dd8c8d32bd2222f772a991a657a4445eec6531d4caf4888bdd4c9346995e91117bb191a621ebd2222f963234ea65792445eef0469a4caf68ab445eea3469a5ee74897bdd8c8d32bd2222f04a234d2657a4445eec64699496f4888bd58c7534995ed14888a68ea6932bda2c9117ba20d2657b456291117baa480f4888bc0ea6932965e911183bdd4c8d32bdc2ad3e7bb191a657aa445eee563234caf4888bdd8c8d31111e91117bbc9528d32bc4610f763234ca597
  | 6, 1 => 0xa451e22f763234caf5688bdde0c646975ee15c88bdd8c8432bc823d117bb191a657b45222294359a4caf6888bbd8c843a995e3d117bb191a65233d2222f7632dd1a617a4445e0c0469d4caf4888bdda68d31101ed156a4445eea346bd2222f03a9a4ca327a4445ee693298880f4888bdd4c8d3286de91117ba34d2652abd2222f767a34ca557b652222f74d234caf5c88bdd8c843297de913e7bb191a65313d5622f763234ca587a4445eed24697cbaf68ab445ca7534995e91117bb196c8d32bd2222f7632e91a657b452222f75199480f6ca4445eea946931ec94888bc0ea6932bda222f772a20d2657b252280c6469d4caf68a44c1dec646995ee13e7bb191a8432bda249117b9d4d2657
  | 6, 2 => 0xb447a22f7469a4caf64ab501eec646995eb911783191a7132bdb2d14888bdd52407b85223ef763234caf4888bdd1a6931125e914088bdd8c8d2f3d5a22f7783451a597a444612f763234caf4895bc18c8d3a995e91117bb191a65253da2912d88bdd52407b4445cac3469d4caf4888c19eec646995e91117ba98ea6932bd2222f463210ea657a4445ee8d3499490f4888bdd8c8d2f951e913588bdd4c8d32bda2913e889d4d2657b452222f752a34caf70a4469eec646995e914096bdd8c8d32bdc291117baa4d2407a45022ef763234caf68a444608c63a995e912888bdcea6932bd2239117b9a4ca5f7a44460af754a34caf4888b798c8d3a995e91117bb4d1a652c3d228b117bb191a557
  | 6, 3 => 0x445eea64699410c00a444610c63a995ad15688bdd1a692d3d6a91117bb191a657a44458c8d3a994aaf4888bdd8c8d310f1ed15888bdd106932bda2912f7b9d4d2657b458622f7469a4caf4888bdde0a346995ec7117bb191a622cbd9280f7632350865788bdd8c8d42188b2f56a4445e07534995e912a88bc0ea6932bd2281387bb191a657a4445eea64699492f70a4445288d34995ed11172b19107532bd2222f778220d2657b459291307b9a4caf58a4445eea646995e91117bba98c8d32bd8e91117ba991a657b452222f7439a4caf4888bc0ea6f34995ec9409cbdd8c8d32bdb2911c88bdcd2657b852260f760234caf2488bc18c8d3a995eb91178319087532bd2281327bb191a657
  | 6, 4 => 0xa7d2222f763234caf70a44bdeec646995ed15c9f4458c8d32bda2ad117ba8d1a597a4445ee8d3499494f58a4445e07534995ed11172b598c8d32bda2a5117ba34d2657a4445ee7534994c4f4888c19ee8d34995e913088bdcd2652fbd2222e53a9a4ca5f7a4445eef23499480f68a4445288d34931e9111783b18c8d32b8029111781a4ca2c6a4445ee692f93080f6c92445ee8d34995e91117bbc0fc6932bd22812d7ba34d2657a44bdeec646994bef4888bdd8c8d2f941ed14888bdd467532b802a9117bb191a5960052260f563234cad68a44ce22f734995ed16388bdd468d32bd2222f754234ca627a444610c6421d4caf6eae445eec642195ed15688bdda2b946bda29111821d4d2657
  | 6, 5 => 0xb452222f73497480f6888bdd46a246995e91117d3dd8c8d32bdb2913088bdcd2657b652222e53a9a4cae00a4445eea846995a91117baa51a69313d2222c6469d4c4497b452222eb3a9a4caf4888bdd4e8d34995ead117bbc11a692cbd2280f763234ca5d7adc45eef563234caf6388bdd8c8d2f975e22f763235085f2ebd2222f753234ca607b44461ee53a9a4caf4888bc18c8c3a995e914188bdd1a6932bd9e73117bb191a65700445e0753499410d117bb196a8d32965ebd4888bdd4c8d32bd2222f061a34ea657a44458c8d3a99490f48a0445ee6932901e91117bb19268d32bda291117b9ecd2657b852222e53a9a4caf6ca4445ee6e32901c014888bc0ea6516b52222f734994c0407
  | 6, 6 => 0xb852222f73499478f4888c15ee6932901ed15c88b94ea6932bc45eef051234d2657b452222f7349949ef4898445e07534995e9111783b11a6932bd2222f753234ca187a450260c6469d4caf4888bdda8c646955e911178319107532bda2b92f7bb191a657aac45eec646988b2f4897bc18c8d3a995ed14888bdd62691e3d8a22f7723191a657a4445ee8d36994c4e00b852260f734995a91117b9a4ca5f1e3dc2ad117bb451a597a4445eec64697c9ef6488bdd8cb546995e914088b19087532b80291117baa51a606b84f9eec661234caf4896c45eea646995c014888bdd4c8d193522230c7ba991a65788bc18c843a994b2f68ab445ee7534965ed11e88b191a7532bd2222fc7bb191a657
  | 6, 7 => 0xb452222f76d1a4caf4888bdd4c8d32889e91117bb451a622cbdc291307bb18d2657b852222f751a34caf48a3445eec646995e91117ba4d1a6932bd225b11781d4d26570052222f03a9a464d4888bc18c7e3a995e913588bdd8c8d32bda222f74b234d26570052222f73498880d68ab445ee8d36165e9130943dd8c8d32bdc291117ba20d2657b85227cf7469a4caf4888bdda68d31165e91117bb191a55203d7222e563234ca5f7b4445eea23a9a4caf4888c3deea646995ed14888bb0ea6932bda291117b9c0d2657ab50222f763234b2f68a446a22f734995e22f772b196a8d32bd22811163208ea657a4445eea346994bef4888bdd8ca846995e91117ba611a6524bd9222f063210ea657
  | 6, 8 => 0xa4445ee7534994c0f4ba4445eec646995e91117b9a4ca461e3d2277117bb191a657a4445eec63498880f68ab445ee8d34975ed13e88b19087532bd2222f03a9a4ca3c7a44461ef03a9a4caf68a44c1eec646195c0148a0444ea6932b00291117ba98ca406b456222f751234caf6ca4445eea346995e91117bb4d768d32bda29111589d4d2497a4444ea693297c92f4888bdd8c8d328a5ed14888bbcea6932bdb291117ba20d2657a4445e0a93a9a4caf53a4445ee8d34995e9111781d4d2650c3da2230f7ba8d1a657a4445eed753234cae00a43dd4c8d32861ae15c88b958c8d32b802911182b18ea656a250222f763234caf4894c45ee8d34995c014888bc8ea6932b5b291117b9a4ca3c7
  | 6, 9 => 0xa4445eac6421d4caf489ac45ee8d34995ea94888bdd1a6932bd2222f7632b11a657005a2ad117ba8d1ad6ca4445eea93a995ed148889d4d24c24bd228111631d4d2657a4445eec65319480f64a03dd8cc246995e22f7633091a622cbd2222c65f234c4497b452222f754a34b4f6ca4444ea6932925e9140933dd8c8d32bd2223017bb191a487b4445eec658210caf70ab445ee8d34965e91117baa11a6932b80290f03a9a4ca186a4445eea650a34caf4888bc18cb1468f1ed14888bdd528d273d5291117bb191a597b452222753499488f4888bc9ca8d34995ed94888bdcfc6932bd2222f753234ca087a4445eef53499480f70a4444ea6932925ead11783191a752cbda29122889d4d2657
  | 6, 10 => 0xb452222c6591d4caf1172b1908753297decb2388bdd8c8d32bda2ad117bb19468d7a6445eec646994c4f68a44458c9a3a995ed14888bdce46932bd5a22f77ab191a597b252280f7469a4caf4888bdd1a6931165e91117bb196a7532bdc222f751234d2657b4522612d7b9a4caf48889d4d26524919e914288bdd4c8d32bda291117ba3cd2657b85227cc6469d4caf4888bc0ea69328b1e91307bb191a65313d2287117bb191a657b455a22f769234baf48983d58c8d3a995ed95688bdd1a692cbd2222f97ba34d2657a4445e0753499410f70b452260f734995c014888c14ea6932b52265117bb191a647a451a22f7469a4caf4888bdd4c8d32931eb94888bc0ea6932bd2222f0589d4d2657
  | 6, 11 => 0xa4445e48d3499492f64a4445eea646995e91117ba34d25f2eb802d94888bdd52406b852260f73a9a4caf4893c45ee8d34995e3d117bb191a652fbd2222f769a34ca4870052222f7531d4cac00a4445ea7534995a91117ba98d265203d2222f7469a4ca477a4445eede469a4caf488e445eef034995e91408e3dd8c8d32b80291117ba34ca226a44452892469a4caf68ab445eec646951e91117ba99368d32bd2222f753234ca597a44da22f763234caf7088b958c843a995ed1117bb191a882ebd5e22f063234ea657b452222f74ba34caf68a4445be7534995e91117bbc15269203d2251117b9a4ca407b453622f7349947af117bb19848d2f975e9111781d4d265263d227d287bb191a657
  | 6, 12 => 0x291117bb195e8d32bd2222f769a34c4497
  | 7, 0 => 0xb452222f777a34d2658b452222f763234ca198005a690f763234641870052222f7469a4ca607a4445eef054a34d2658b452222f763234ca2b8005a222f73289842087005a222c6468c836087b452222f7469a4ca1f8ac52222f7469a4ca5f8b45225b117b9d4d2658005a2acf763234b2187005a291117b9d4d2327b452222f7631f8ea658b452259117ba34d2658005a2491163234ca1b70055a22f763234b2007003dde0c64699430087b452222f763234ca508a4445eef5723191a658a44a222f763234ca108a4445eec6469d4ca628b452222f763234ca4d80052223057bb191a657b452222f7733191a658005a222f7468c842087a4445eec661234ca6280052222f779234d2657005a222e563210ea657a44c222f763234ca5f8a4445cac6469d4ca5f8b455a7d117bb191a658
  | 7, 1 => 0x52222f763234c4497b452222f763234ca4e800445ee8d34994be087a44a222f7632f91a658b452691117ba34d2658b44fa22f76323508658b452222f763234ca528b856291117ba34d2658a450222f763234ca098b452222f7549d4d2658a4445eef063234ca04800445e0c6469d4ca087b452222f763234ca0f8a44b622f763234ca5f8b452222f7469a4ca3680052222f778318642670052281117ba34d2657a450222f763234ca408005a222c63289836087b655a91117ba34d26580052222f763234ca487b452225117bb191a658b452222f76b3191a658b452222f763234f6658005a222f763234ca127b852222e563234ea658b452222f763234ca0c80052222f746994be2d7b448a3d117bb191a658a4445ee8d34994be498b3d2281117bb191a658b652255117ba34d2658
  | 7, 2 => 0x522511163234ca1b700445eec64697c64087a4445eec646994be378a4445eec646994c4588005c222f7469a4ca087b455a22f763234ea598b452222f7469a4ca038b4445eec646a10ca5d8005b291117baa51a657b452222f763234ba4080052281117bb191a327b452222f763234ca5a8b452222f73a9a4ca3c8b452222fb7bb191a658b45222d117bb191a658b452222f7469a4ca068a44a222f772b191a6580052251117ba34ca217b459a91117ba34d2658005a23d117bb191a657b452222f7469a4ca448b552222f763234ca378b452a22f763234ca408ab52222f77ab191a658b452222eb63234ea658a4445eef063234ca5d8a4445eec646a30ca5f8b454222f763234ca448005c291117ba34ca2d7b852222f7469a4ca498a4445eec64699492488b452245117ba34d2658
  | 7, 3 => 0xa44c222f063234ea658b95225b117ba34d2658005c222f76323464087b852222f763234ca378a4445eef56323508658005a290f73a9a4ca187004458c8d3286c100070052222f7781a4ca407b452222f734994b2408b452222f763234ca3a80052222f73a9a4ca007b456291117baa51a658a450222f763234d265800445eec63297c4c087b452222f7632c51a3c8005a1ee8d3288430087a450222f763234ca558005c291307bb191a657b453622f763234ca598a4445eec646994be3c8b652222f7469a4ca498005a29111469a4641b700445ee8d3288410007b452222f763234ca318a752222f763234ca5f80052281117bb18ca267a4445eef5632f51a658b447a22f763234ca498a44ca22f763234ca5f8b452222f763234ca45888bdd8c8d42194be59800521eef0469a4ca187
  | 7, 4 => 0xa445622f7783191a658b455a91117ba34d2598b452235117bb191a658a4445eec646994c4598b2445eec646a10ca5f8a4445eec65aa3508658a4445eec646994be398b452222f76db191a658005c222f7631944c087b85227cf772b191a658a4445eef0469a4ca088005a291117b8c84c2170052223057ba34d2657b852222f763234ca3c80052222f7632d51a657a44e222f763234ca5f8a4445eec646994be2a8b452222f76323512658a4445eec646a10ca618b452222f763234ca1a800521eef06323464187a4445eef068a34ca598b853a91117bb191a658b452222f7469a8d2658005b222f7469a4ca087b452222f764b191a658b457222e563234ea658a4445eec646994c43f8b8445eec646a10ca598b452222f763234ca4f8a450222f7633051a658005a18c8d3286c30087
  | 7, 5 => 0xb452222f7469a4ca0f8b452222f76d3191a658a44b622f7469a4ca5f8b452222f7632691a6580052222f7469a4be3270052222f063210ea657005a222f7469945a087b852222f763234ca3980052222f778b191a327b452237117bb191a658b855a22f772b191a658a449222f7783191a658b452222f73a9a4ca088b459291117b9a4ca4080052222f063234ea327b852222f763234ca2a8b452231117bb191a6580052222f763234c4407b4445cac661234ea65800445eef563234ca087b452222f763234ca248a4445ee8d3499492468b852222f76323510658005a29111630c84c1b7005a290f763234ca177b452222f763234ca138b457291117b9d4d2658b452222f7589d4d2658b457e22f763234ca598b452222f763234e0658b452222f7743191a65800521eef0631944c187
  | 7, 6 => 0xb452222f7663191a658b452222f7729a4ca408b452222f751234d2658b452222f76fa34d2658b452222f763234fe658b452222c658a34ea498b452222f7469a4ca5a8a4445eec646994be2c8b857291117bb191a658005a2908d3499436187a44458c8d3a994be498005a291117baa4d2407005c291117ba34d2327b452222ef63234ea658b452222f7469a4ca01800522228d3499436007b453622f772b191a658b452261117bb011a658b452222f7632c91a658b452222f76c3191a658003dd8c8d3297c30087b452233117bb191a658b452222f766b191a65888bddcac646a10ca5f8b452222f7469a4ca4e8005a222f76323464087a4445eef0631a4ca408a450222f763234ca438b452222f73a9a4ca2c8b45223f117bb191a658005a2b9117bb1908657ae52222f763234ca5f8
  | 7, 7 => 0x5a290f73289842187b455e22f763234ea658005a290c6468c836187a4445eee563234ca6280052222f746994c4217a4445eef563234ca408b852222f763234ca2c80052222f73289842007b852222f754a34d26580052222c6468c83600788bdde0c661234ca598b852222c6469d4ca498b4522451163234ea658a4445eec646994be048a4445eec6469948c3c8005a2911c88bdcd2657005a2911134994801b7a450222f763234ca0880052222f76317c64267a4445e0c6469d4ca3c80055a22f7783191a597005a290f7468c842187a44a222f7632fd1a658b8445eee56323508658a4445eec65f234ca6280000291117ba991a6560052222f7468c84200700522811163234ea657b452222f76ab191a658a44fa22f763234ca5f8a4445eec6469948c378b452222f763234ca388
  | 7, 8 => 0xb2445eef0633091a658b752265117bb191a65800522228d3297c421b7a444602f77ab191a658b452222eb632f91a658a449a22f7783191a658a44a222f763234ca4980052222f77ab191a327a4445eec646994c433800521ee8d34994be187a4445e0c6469d4ca438b45225b117baa51a65800521e0c6469d4ca1870052222f763234ca107b452222f763234ca1d8b452222f76e3191a658a44a222f76323508658a852222f763234ca5f8b852222f763234ca048b452222f773b191a658005a290c632898361870052222c646994c41b7005c291117bb1864267b45222f117ba34d26580052222c63289836007b452222f751a34ca598b452222c6469d4ca448a450222f7633091a658005b291117ba34d2327a4445eec646994be5d8b452222f763234ca2f80052222f77aa34d2657
  | 7, 9 => 0xb4592ad117ba34d2658a44a222f76f3191a658b452222f763234f8658005a222f7469a464087a4445e0c6469d4ca088005c2911146994421b7b452222f7469a4ca37800445eef0469944208700521eec64697c64187a4445eed146994be598a4445eef563234d2658a447622f7783191a658005a249117ba34d2657b452222f7632350a658005a291114a234d2657004a222f763234ca087b452222f74d234d2658b45225f117bb191a658a4445eef0469a4ca598b452227117bb191a658b455a22f7632f91a5980052222f734994be407ae52222f063234ea658a4445e0c658a34ea658b452239117bb18d2658b449a22f763235086580052222f77ab18ca267000029111781d4d2656b854291117bb191a658005a291117ba34642d70052222f7632991a657b452222f771b191a658
  | 7, 10 => 0xb452222f7632551a758b452239117b9a4ca4080052222f763234ca1c7b452222f73a9c4d2658b852222f7469a4ca088b252222f778234d2658005b290f7469a4ca187b452222f763234e4658005a6911163234641b7b852222f768a34ca598005218c8d3286c30007b455a22f777b191a658b452222f74a234d2658b452222f7469a4ca028005a2ad1163234b21b7b452222f7632411a658b455a4d117bb191a598b759222f76323508658a4445e0c661234ea658a44458c8d3a99492468b452222f76323d1a65800521eec63297c4c187005c291117b9a4ca407a4445e0c6469d4ca2c8a445622f763234ca5f8005a691117ba3464217b452222f73a9a4ca598a4445ee8d34994be08800521ee8d3288430007005c2913e7bb191a657005a2ad117ba34b2217b453691117b9a4ca408
  | 7, 11 => 0xa4445eec6469948c418a450222f763234ca5980052222f7469945a007a4445eec6421d4ca5f80052251117ba34d2657b452222df63234ea658a4445eef563234ca488b252222f763234be5d8a4445eef563234ca438a44a222f763234ca408b453622f763234ca3d8a4445eec6469c4ca5f8b2d2251117bb191a658b44fa22f7633091a658a4445eef0469a4ca328b452222fd7bb191a658b459291117b9d4d2658b449222f763234d2658005a2912f7bb191a657b452222f763234ca0e8005b291117b9a4ca4070052222f763234ca337a6d2222f7783191a658005a222f7630c84c087b152222f77ab191a658a4445eec634994be408ba52265117bb191a6580052222f0631d4d2657b452222f76323502658b455a22f772a34d2658005a249117bb18ca2670052222f769a34ca627
  | 7, 12 => 0xb452223047bb191a65888bdd8cc246994be598a44458cbe46994be498b852222f763210ea658005a1ee8d3499430087b452622f763235086580052222f753234d26570052222f563234ea657005a291117b994802d7b452222f7349949240800445ee8d3499410007b852222f763234e2658b452222f760234ea658a447222f7783191a658b452222f7632ad1a658b4445eec661234ca5d8b456291117b9a4ca408b452222f73a9a4ca328b453a22f763234ca598a4d2222f7783191a658b452222f7469b0ca598b452222f763234ca0b8b852222f7631a4ca408b652222f7469a4ca088b452222f734994803d8005a2ad117bb191a5d7005a290f7469945a187b4445eeef6323508658a852222f763234ca468005a2913088bdcd2657005a29111729d4d2657a4445eef063234ca368
  | 7, 13 => 0x5a222f763234ca077b852222f775b191a658b8445eec661234ca598b852222c65f234ca4980052222f7781944c21700445eec6468c810007a4445eef46323508658a4445eef063234ca3d8b452222f763234ca278b45224511632f91a658a4445eef5633091a658a4445eec646994c4498b452222f763234ca238b852260f763234ea6580049222f763234ca007b45227d117ba34d2658005a222f734994800870052251117bb18ca267b452222f7653191a658005c2ad117bb191a597b752222f7632dd1a658b452222f763234ca5380052222f77823464217a4445eef063234ca038a4445eec646a10ca628b452222f7703191a658b452222f763234ca3e8a4445eef563234ca088005a2228d3288436087b452222f7632350c658b452222f763b191a6580052251117bb191a327
  | 7, 14 => 0xb452222f763234e6658005a291117b9a4ca3c7ab52222f7783191a598a447622f763234ca5f8a4445eeeb74b191a658b454291117ba34d2658b452256f763234ea6580052281117ba34ca217a4445ee8d34994be598005a222f763234cc0370052222f97bb191a657b457222f763234ca598a44de22f763234ca5f8b459222f76323510658b452222f7632a91a658a4445e0c6469d4ca598005a1eec63289830087b452222c6421d4ca49800445eec646994c4087b452222f7469a4ca5d8b2445eec661234ca5f800445eec63289810007a451681117bb191a658a450222f763234ca328a449a22f763234ca5f8005a2ad117bb451a597ac52222f7783191a658b452261117bb18d2658b452222e5631d4d26580055291117bb191a657a44a222f763234d2658005a1eec6468c830087
  | 7, 15 => 0x5a290f7469a46418700521eef04699442187ab52222f778234d2658b252222f7469a4ca5f80052222f7469a464007005a291117b9a4ca397005a291117ba8d1a657a4445eedf6eb191a658a44a222f763234ca438b452222f7632391a658005c222f74699442087a44aa22f778234d2658b252222f063234ea658b4445eee56323510658b452222f734994923c8005a291117ba20d2657b45224d117bb451a658b449222f763234ea65888bddcac661234ca5f8b457222f763210ea658004458c8d3297c36087b852222f7469a4ca5980059291407bb191a657b452222f763234f06580052222f763234c45970052222f73a9a4ca5f7b457222f763234e2658b452222f763234ca158a4445e0c6469d4e2658b8d222f117bb191a658b453a22f772b191a65800445ee8d3297c42087
  | 7, 16 => 0x5a291117b9f8d2657b45225b117b9a4ca408b452222f7631a4ca3c8b452222f770234d2658b455a91117b9d4d2658005a622f76323464087005a291117b9a480327a4445eeef63234ca5f8b652222f7469a4ca598b4562ad117ba34d2658a6d2222f763234ca5f8a444610f76323508658b45222b117ba34d2658b452255117b9d4d2658a4445e0c6469d4ca328003dd8c8d32860100070052222f7469a4ca627b452223047ba34d2658a4445eec646994c4408a4445eec646994be1f8a4445eef063234ca018b452222f763234ca1180052223087bb191a657b8445eee5633091a658a44458cbe4699492468005c222c64699436087005a29111468c8421b7005a2b91172b191a657b452222f7371a4ca408005c291117b9d4d2657a44a247117bb191a658b455a22e563234ea658
  | 7, 17 => 0xa44a222f763234ea658a447222f763234ca5f8b852222f7469a4ca328005a290f7630c84c187a44a222f7633091a658ac52222f778234d2658a4445eef563234ca5980052222f763234c4327a448a22f763234ca5f8b452222f763234f4658b853691117bb191a658aad2222f763234ca6280052222f7630c84c007b452222f76cb191a658b452222f763220d2658005b291117b9d4d2657b852222f763234ca1f8a4445eee5469a4ca5f8a4445eec63a9a4ca5f8b45227f117bb191a658b752222f763210ea6580052222f76f3191a657b452249117ba34d2658a4445eec646994be368a44a222f763234ca0880052222f0469d4ca217b452222f763234ca288b452222f763234f2658b454222f763234ca598b452222f87bb191a658005a2911132898421b7b452222f769234ca5d8
  | 7, 18 => 0x5c29111469a4ca1b700445eef0469a4ca087b449a22f7633091a658ab52281117bb191a658a4445eec6469a4ca628b452222f734994803c8b45227d1163234ea658b456291117b9d4d2658a44b622f7783191a658b452222f770b191a6580052222f74697c64217a4445eec646994be038b852691117bb191a6580052222f763234be5d7b452222f763234ca208b852222f772a34d2658b852222f7631d4d26580052222f763194c4267b659291117ba34d2658b452222f763234ca258b852222f763234ca368a4445eec646994be068a445e22f7783191a658a4445eec646994be4480052222f778234ca2d7b452222df632f91a658afd2222f763234ca5f8b452222f76328d1a658b452222f7763191a658005a291117b9a4ca2c700522228d34994be1b7005a291113a9a4ca497
  | 7, 19 => 0x52222f763234ca0970049222f7783191a657b452222f763234ca1e8005a222f73a9a4ca087b652222f772a34d2658b452222f761a34ea6580052222c63297c4c1b7a450273117bb191a658b452222f763234ca2e8005a2908d32884361870052222f97bb191a327005c291117ba3464217b852222f763234ca038b452222f775a34d2658b452222f763234ca548ac52222f763234ca5f800522228d3288436007005a691117ba34d2327a44a222f763234fa65800521ee8d3499430007b852222f763234ca068b652222f7469a4ca3280052222f73297c4c217005a2ad117ba34d2597a4445eef06323518658a4445eef563234e86580052222c64697c641b7a4445eec646994be3d8b852222f763234ca448b857e91117bb191a658b452222f7631f8d2658005a291117b9d4ca2d7
  | 7, 20 => 0xa4445eec646994c4438b459291307bb191a658b4445eec6421d4ca59800521eec63289830007b45224d117ba34d2658005a2ad117bb18b2267b452222f7632350e6580052222f77aa34ca217005c29111631944c1b700445eef0631944c087b452222f763234ca148a450222f76323508658b856291117bb191a658a4445e0c6469d4ce65800521eec6468c830007005b29111469a4ca1b7a752222f7783191a658a4445eef563234ca328a44ca22f7783191a65888bdde0c646a10ca598b452222f7632c11a658005c291117b9944c217b452222c63a9a4ca498005a290f73499480187005c2911163234641b7b852222f763234ca3d8b255a22f7783191a65800445eef06323464087b452222f763230ea658b452222f734994803980052222f73499480007b452222f747234d2658
  | 7, 21 => 0xb452222f776234d2658b452222f763234ba498a4445eec6469948c448a4445eec646994c4428b452222f763220ea658005a2ad117bb191a367a448a41117bb191a658a450222f76323504658b4445eeef633091a65800521ee8d3297c42187b7d2222f763235186580050222f763234ca087a448a22f763234ca468b2445eef06323508658b45225ef763234ea658005a29111469945a1b7b452222f763234ca0d8a4445eef063234ca3980052222f763234ca557b452222f763234ca0a8ab52222f063234ea658b452222f73499480088b855a91117bb191a598a4445eef563234ca1c8a44e222f7783191a658a4445eef063234ca2a8a44aa22f063234ea658b455a22f763234d2598005a222f751234d2657a4445eef06323510658005a691117bb1864267a4445eec646994c4488
  | 7, 22 => 0x5a249117ba34ca217b452222f76323500658b855a91117ba34d2658b95225b117bb191a6580052222f063234ca2c7a44b622f778234d2658b452622f7633091a6580052222f778234d2327a4445eef063234fc658b452222f763234ca5b8b459222f763210ea658b452222f763234ca348b452229117bb191a658005a2228d3499436087b452222f763234ca5c8a4445eec646994c4088a448622f763234ca498b452222f7643191a658005218c8d3297c36187b452267117bb191a658a44a222f763234ca598a4445eec646994be018b452222f751a34d2658b449222f7632f91a658b452261117b9d4d2658
  | 8, 0 => 0x291117bb18ca5f133da291117bb191a75389966d14888bddcac64699487200b4521eee563234ca18800002d1487ba34ca210c3802d156a4445ee8d349960014888bddcac646994010000052222f74699442007005a2912a88bdd1a6932c000014888bdd8c8d2f8c9c016888bdd8c8d3292411000b4521eec64699464188005a290f7632f91a650c40000170a4445ee8d34995c014888bdd8c8d328c801000b852222f763234ca4080052222f7632f91a650045a291117bb191a75329664014888bdde0c661234cb000b4445eec646a10ca0880052222f763234ca492345a29b4888bdd8c8d3290240000b4445eec64699410e00b455a91117bb191a598b459291117bb191a6521c80291117bbc18c8d3282200000a4445ee8d34994bee00b252222f763234ca008005a2911163234d2650dc00291117bb191a652f9020016888bdd8c8d3282007168a4445eec646a10ca499
  | 8, 1 => 0x5a2911163234ca1b0445a291117bb191a65249026d14895445eec6469a4cb200b456291117ba34d26580000291117bbd58c8d32bda2c94888bdd8c8d3297640168ab52222f7631944d168a4445eec6469d4ca329005c291117bb191a6932c5a291117bb19848d328ca40168a44aa22f7631944d000b452222f74699442088b452222f763234ca401ec802d14898445eec64699600168a4445cac6469d4cb000005c291117bb18ca267005a2934888bdd8c8d194002d1117bb191a65040162d14888bdd8c8d328c811368a4445eec65f234ca089005a291117bb7d8c8d32c5a2c94888bdd8c8d3a99640000b652222f7469a4cae00b452222c646994861b8b459291117bb19848d32c8000168a43191a650d861c014888bdd8c8d34994bf000b752222f7632350865800002e14888bdd8c8d193802d14888bdd8c8d3280600000a44458c8d3286c00f68a447222f763234ca409
  | 8, 2 => 0xb452265117bb191a8432c802d156a43dd8c8d328620014888bdd8c8d3297c11000b453a91117bb191a658b452222f763234d26524c802ad4888bdd8c8d3280200168a44ca22f763234cb000b4445eec646a10ca598005a2c95688bdd8c8d32c000016888bdd8c8d19021c014895445eec64699401000b452222f763234ca378005c291117bb191a6521c002d14888bdd8c652489a00000b449222f763234cae00a4445eef063234ca598005a291117bb191a49194002d14888bdd8c8d4619600000b4445ee8d3499410e00a4445eec646994be4380000290f763234ca5f0c3802d1117bb191a652002200168a4445eec646a1065000b452222c661234ca1b8005a2912d88bdd8c8d32c0000168a4445eec6468c9ed1489f445eee563234cb200b452222f7469d4ca218005a2911788bdd8c8d32c5a2ad4888bdd8c8d3499640000b452222f7469945ae00b452222f7469a4ca498
  | 8, 3 => 0x5a291117bb191a40194002d1487bb191a65248622d156a4445eec661234cb200a4445eec64699492008b452255117bb191a7532c800014894445eec646995ed14895445eec661234cb368a4445eec646a10ca439005a290f76323508650c400291117bbc18c8d328ca00170a4445eec6469d4cb168a4445eec65f234ca5990052222f7632350865004002e14888bdd8cc24699600168b2445eec646a10cb000b452222f763234ca398b452255117bb191a65044802d15688bddcac6469962d14888bdd8c8d3a99ccb200b452271117bb191a658005a291117bb191a65154002e14888bdd8c8d328222d14888bdd8c8d3292479200b452222f763235106580059291117bbc18c8d32c5a2c94888bdd8c8d329664016888bdd8c8d3499411000a4445eec6469d4ca5f80052222f7633091a652fc5a291117bb191a65248de40000b4445eec63289810e00b452222f763234ca3c8
  | 8, 4 => 0x5a2c94888b191a650dc5a291117bb19848d3292640168a4445eec64699409168a4445eec646994803c9b452222f7632f91a651948000168a4445eec619099ed164a4445eee563234cb200b459291117ba34ca218005a2913e88bdd8c8d32c5a291117bb191a652482240168a4445eec64699459000b452222f754a34d2658005a2911163234ea6524c5a2c94888bdd8c8d328ca6d164a4445eec65f234cb200b45222f117bb191a328005a222f763234ca4304400001687bb191a650c021c0168a4445eec64699411000b4445eee563235086580000222f763234ca08003802d14888b191a652c86e2d14893445eec646994b3200b457291117bb191a658005a2912d88bdd1a6932c0000168a4445ee8d348c9c0168a4445eec6469f8cb0000052222f778234ca217b459291117bb198a8d32c802d14888bdd1a652c8862d14888bdd8c8d3292487368ab52222f763234ea659
  | 8, 5 => 0x5a291117ba34d2650445a291117bb191a652002240168a4445eec64690c65000005a290f76323464187005a291117bb451a652cc002ad4888bdde0c64699600164a4445eec646994bf0000052222f763234640070052255117bbc18c8d32c0000168a4445ee6932901c0170a4445eec646994b3168a852222f763234ca499b452222f763234ca4920c8000168a44451a651086dc016888bdd8c8d3282009000005a290f7469a4ca187b452222f763234ca43204802d1487bb191a652006200000a4445ee8d3499400f68a4445eec646994803990052222f763234ca40004002d14888bddca8d3288600168a44458c8d328c837000b454291117bb191a658005a222f763234ea6504400291117bb191a652f9660016888bdd8cc24699411168a4445eec65ba3508659b452222f772b191a65194802d14888bdd1a651908600168a4445eec646994bb000b452222f763234d2328
  | 8, 6 => 0x5c291117bb958c8d32c0000170a4445ee8d32885ed156a4445eec65f234cb200b452222f763234e2658005a291117bb191a751945a2912a88bdd8cbe46996401688ac45eec64699411000b452222f7631944c088005a291117bb19848d1945a291117bb191a652c92640000a44458c8d3297c36e00b452222f7631a4ca408005c291117bb191a65194002e14888bdd8cbe469960014888bdde0c646a10cb000b452222f763234640880052222f772b191a652fc002d1117bb191a663282200000a4445ee8d3297c42e00b452222f763234ca598005a2912488bdd8c8d32c002d1487bb191a69328620014888bdd8c8d3499401168a44c222f763234ea659b452222f7633091a6520480291117bb197c8d3297e00168a4445eec63290c4d000005a290f7631944c187005a2911588bdd8c8d32c5a2c94888bdddec64699640000a4445eec646994c4e000052222f7631944c007
  | 8, 7 => 0x5a2c9117bb19848d32c5a291117bb191a652182240168a449a22f763234cb000b4521eec646994300880052222f763234ca08004002d14888bdd1a843288600168b2445eec64699411168a4445eec6469d4ca3c9b452222f7632350865194da291117bb197c8d421966d164a4445eec64699493200b455a911163234ca1b8005a291117bbad8c8d32c002d1117bb19848d3296600168a44458cbe4699493000b4521eec6469948618800002d34888bdd8c8d193802d148954458c8d3286e0014888bdd8c8d3290c0100000521eec64699430007b459291117bb191a8432c8000168ab445eec646965ed156a4445eee563234cb200b455a91117ba34ca21800002e14888b191a650db80001117bbc18c8d32821c016888bdd8c8d3296411168a44aa22f772b191a659005a2912a88bdd1a6510c002d14888bdd8cc23289a2d14888bdd8c8d3499411200b452222f763210ea658
  | 8, 8 => 0xb452222f763234ea6516480291117bb191a843297e00000a4445eef0631944ce00b452222f763194b2268005a2c94888bdd1a6932c5a291117bb191a75328226d164a4445eec64699481200b855a91117bb191a6580000291117bbc18c8d193802d14888bdd8c8d2c8ca0016888bddcac661234cb000005a222c64699436087b457291117bb191a7532cda291117bb19628d3a99640000b452222f73a9a4cae00b4445eee563234ca08800002d1117ba34ca21043802d1488ec45eec6469962d14888bdd8c8d3a99487200b4521eec6469d4ca1880000291117bbc11a6932b802d14888bdd1a69329660014888bdde0c64699481168a4445eec646994b2409005a290f7633091a650c400291117bb191a753280200168a44de22f763234cb000b4445eec64699464088005a222f7632f91a6504400291117bb19848d3280200168a44458c8d4219437000b452222f74699492218
  | 8, 9 => 0x5a291117bb191a65224002d15fa4445eec64699600000b4522228d3499436f68ab52222f76323508659005a291117bb197c8d194002d1488e445eec64699600168a44458c8d3290037000b852222f763234ca498b452255117bb191a8432cda2c94888bdd8c8d4619640168a448a22f763234cb000b459291117bb18ca2680000222f763234ca5f043802d149a4445eec64699600168a4445eee5469a4cb000b452222f7631d4d2658b452222f772b191a65204802e14888bdd8c8d4219600168a4445ee8d3290043000b452222f763234ca36800002914088bdd8c8d32bda29111803ddcac64699640168b252222f76323465000b452222f7469a4ca3280052222f763234ca5f24c002d14888bdddec6469962d14888bdd8cbe4699481200b453691117bb191a6580052222f7783191a6932c5a291117bb191a693296640168a4445eec6469943f168a4445eec661234ea659
  | 8, 10 => 0x29111783191a7532b802d1117bb191a650401a00000b452222c63289836f68a4445eee563234d2659005a2b14888bdd8c8d32c002d15688bdd8c8d3282200168a4445eee5631944d000005a291117b9944c21700002d14888b191a320db802d14888bdd8c8d328f62d14888bdd8c8d3499465200b44aa22f763234ca0880052222f7783191a6521c5a291117bb191a652c90e6d14888bdd8c8d329248920000521eef063234ca187005a290f763234ca590c400291117bb191a652c80200000b8445eec64699410e00b452222f76319464268005a291117bb958c8d1940000168a4445ee8d19085c0168a4445eec64699407000b452222f7632f8ca268b452222f763234ca401dcda2912288bdd8c8d3292640168a4445eec6469940d168b252222f763234d2659
  | 9, 0 => 0xb452222f763234ca498b452222f76323508658005a291117bb191a657b455a91117bb191a658b452255117bb191a658005c291117bb191a6570052222f763234ca5f7005a2911163234ca1b7b452222f772b191a658005a291117ba34ca217b452222f763234ca328b452222f7632f91a658b459291117bb191a6580052222f7783191a657b452222f763234ca598b452222f763234ea658b452222f7633091a658b452222f763234ca088b452222f763234ca438005a290f763234ca1870052222f763234ca007b452222f763234d2658005a291117bb18ca267005a291117bb191a327005a291117ba34d2657b452222f763234ca408005a222f763234ca087
  | 10, 0 => 0x5a291117bb191a657
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0xfae69baafa497057f844bcfcf7ba42f6f0480f13eee4c3e1ec871b4ce9891378e3751cc9e12d305be0fd8872de5c91ebdafa902bd180b26ecfce792cc9ed3db3c9cbe74bc59fe448c4469d78b9c10b4bb7e28779b0c3c647ac922fbda93188169d56bdd099a6394f910ba3688e4b85db8cbc189c8b03184a862aa10884fac7dd84d9c95e7b42165178ab8082713e47fe6db4fa8e6a1e95bd6a0e31006078aef55c8bede75bfa007d5179c6b74f4bde333daf3b893364733b22a89fec22a1c42b1fd370ff1df5699f1a35b7a10ef8cae40e615a6d0cb34b850be799bf08d59922026a083300f9b41b
  | 5, 0 => 0x4e01c5bf4da904e14d40fffa4c8295da4b346a734b1515d9494d81e047af436a4712c0e446e09d9444247e8542d9fa14420ca6e841fd78f84123933a3f55e2d13ef92cb43dd4d8be3c2f9eee3b6bd5693b2355063959379738a3349436e91c9336e55deb355dcf9f34f037b13387dc5e32b094ed328cf1012fe44af82fde6b462ef6f18d2cf5f5c72ca028de2b5f4c1e2a486b3928d83cdd27f8583e263cdec3259b5ed6246409e62301d99521d4774321a61d872076445c2060a9221cf3924c189ee79f18929f201664acfd1497d44b100aa1890da4b4480d807f7f0a136c44092d02a408ab2e1508636d87082f220b0722bffd0635758d02c1b22c007de194
  | 5, 1 => 0x991dc04893902645936fe2d9920d8b899116cb67902c4a378cb17e6e8c7c733f8c4314d58b15a6578aff1c4f8a67618d8a4bdcef8a4a81008a4816f487997af5876b74358644659b84805e4081532e308112ead6801346cb7d583d0b7c6ffcc27af1bd4b79f1c57279d80e6a79a500a578275411764b9ed775ba27e175304c0e73a72b1f72b8a7a071d5d628708886c96f8a97dc6d19d5496c9f10636bcb8acd6bb5971b6a432b4968d113b06821d3be679caea864d1fd1964a3ac4e63bbb4ae6382c4e560b05a7e5fc219f75f77dd105c8bede75b1de67359fc7aab594eb8fd585ba4c458231de453311c7a52f1d87e50bb98c44ff526154ee03e6f4e5fb870
  | 5, 2 => 0xe96886c8e5026d60e4d543ece382d0cae05e59abe052c4bcdfae450ddde68a69dde19f00ddd99568dcadb457dc85a92ed9d8d60dd9aa82c6d87b62c0d82c7f1ad5bce3b3d139c28cd0cb624bd0958c22d039fab2d036e8ffcfbbdfbecf411e24ce1f35ffcd812e2ecd2af614cc4348d2c9fee6e7c84b40dcc4d4b66ec28f458ec204d1fbc05447f1bfd245ffbd86bce2bd2bf595bcbca02bb9b76e4fb9787270b7aa06c5b51c596bb2f2f419b1777c91b1699630af3ac7a4aef0f1d8aebbe6a9ae723151aced4057acd16d64ac419d19ab2cf6f2ab1cac90aa794712aa5d93b8a9ebb9b8a9ca55fea9b2c18aa82c2457a520c0d9a0d8db62a0adaae1a003ca9f
  | 5, 3 => 0xfe8394f9fdfcb7edfd0c3b2bfbf42b74fb49162cf8784ecdf74bf631f6342648f5b4e746f3434290f2b3fcaff23e2f36f1af5f6bf1071df6ef2ade0eee0e674dee03c203ede57fd5eb3b5505
  | 6, 0 => 0x28b7787d27d0f87a267416f7266bdb93257a50a7251bbdbb23ebbb2123ca3d2322d89af12226e829219e38362041a2781ef724531d95535e1d8237701cf50cf11cb81ab91c03c01a1be7c6aa1b5853641b157f151ae8db3f1a8acbfe198b97af178ecfcc17411bbb16ad179516aa2f2c156d41f115207d241517d3f91379841812a36abe128db9721279a6e3116510be1146e818112c615d1074afa70fe703240f9d39b80f3b3b120e6dabdf0ccce7f20c8108610c3d17a70bfbcd980b06145b0a74c1a00a5744ce09d2b7150988f6fa09788e95095e1e0807419efa06e50997061cb35f05f12c46051c3b6703605c5402ea64880185045900d455f000a9256f
  | 6, 1 => 0x5ae50fe75990010a597be7205976142c5902396158a772145883a00656e5bcdb568da621562fa0d655e1e1cb55b061d4557f0eb9553bcc1e52e535355254705d5239a9c4522f5fdb522a311d50fd200b4ff9b9594ea658cc4df972864db0c19d4d1665354ca72d8e4c65a18a46eda0ec46bd513045f4c39145aa4f874529a95644fde7ee43f8ea2f43a7a0d640f47e1a40a2ad9d3fa9bf9b3ee548563e4a96233dd50ff63c3aa7cc3c0248953b0a391239f3b57c39d4509b38dda7e1388641183876dd4e36d6194a365f7b6035fc338c350dd09034993cc7341cbca22ff5a8dd2fd3b7ba2ec407ce2e37303b2e2280a12e1ab08d2ba7c6b629fdbfa929d16920
  | 6, 2 => 0x7f247d417f20347a7de3e6937d8f426c7d736f797d01ea2c7b9482527b29c18c7abb92037a7276f0788e19ae7874337d7870e8707821553577be822376e4456a76e301ae7692a7ca7660278b764b6fb8748a651f746aa15b745c3ef47446a65b73f6df3f71e0c5ba7173b3cc6fa37b836f18a60b6d9037026bedd0586bc85b9f6a5c8dfe6a2ac3c469bcd13e68bbe20d685ee815684bae0468100069670c74f3669cb7d56630f01b64c4222164a84f2e63e7fdd46389d543620426c961bb6ee16189a3546175f3ef60a631ac60795c225fba6ce75f72e3505f34634e5ea27ccf5e0ac20d5d7ade2c5cc089a25ca59b335c6e927e5c66cf6e5c21152a5b20a74e
  | 6, 3 => 0x9ffdd7909f95184a9f78695a9f14a5c69ed609b79de206579dd0534c9d3933b79c7acba39c26339d9b9617859b674ff79b304d7e9a1d7ce799ff117899a388ec9954b22598da6b919887b7aa9868ece097f72e9397909d55976588c1971ba6b696b1387b95c0bc3d94ebb23f94e5f3159465b2da941d276492886b8f9270396992031865912e58718f943cd48ef26c1b8eda6e3c8e6ab18e8e60c6498d3b47f98d2adbea8ce054388c7d21fc8aa65a8d8a34ff4c8960fc548960e62888aef5788897d00387f9688e8792c18886f0ff0486b6d18485268caa8516629084eddce683a5c0588393de7f82d5766b8274435881b44e1a8192dc26807de9df7f70ef3d
  | 6, 4 => 0xc8c4d2c4c7f2b705c7a8494dc790341bc6df6816c644ffeac5dfdd45c5afadd4c4db74dfc43e4e33c40cfb18c3dadbfbc350d01dc2e0314bc2158a89c1dd2c24c1d09b66c134828fc079c6e4bfa58cc1bf3c3884bbdc25a1bbd02c8fb9614cefb82537a0b802c57fb7a763fbb5a3e007b58f35eeb48567ddb40e1b9fb393c769b36def21b337f0a1b2b5769db26354dfb24b8ab6b23bec60b1bf5560b13950f5b135f28dafdf498eae94709cadc037a7adbfdf7ead30d325acb9111aabe335a0aa151100a9f8d730a9589be7a7fe525aa7c9c1b3a7b444faa6e09d31a6a0655aa669bc3fa6003789a2d943bda18563d3a174b36da09dc180a09ba8b6a05de1d3
  | 6, 5 => 0xfd6f8751fd07c25dfbfb604ffad89593fac7f29ff959ac86f8c9060cf7955bfaf565cb29f242e0d0f138145ff11245f5f027c4c5efec6e9deeac98f9edb07737eda593e9ed16a55bec85760bec4bd70eec0fe2e7eadbc7dfe97d423ee906e3e2e794f583e78b4036e74f3ffce6919cb9e686bd0fe64c6e82e3ce1307e3823f10e33ad32fe06b7102de2633c4ddfaa54edcc470e8dae4ff7ada8bf390da5fa8afd9ed4000d9bbece5d8436596d798d4fcd685d57bd537c615d52bc69cd4d95063d4d4b416d489f8f2d2649912d225a7cbd1560b26d0d94c1ecf8f4bfdcf86126acf49353fce155115cde20353ccc34b31ca3ea5d7ca28bdcfc9e72db3c9d16b62
  | 6, 6 => 0xfef728a0fec83e47
  | 7, 0 => 0x134d201b12fd313812bbf1b11263c72912294ee911bacfee11226cd910ed917310cf8ab710c9feb910783ab21005e19e0f5011c70f0e20c90ee3b8120eca37970e8feb2a0d5c42390d1c33200c3878fb0c1a3dce0bddfd060b632e4e0b1ef8020b120a690a94228a0a64c4540a1f5cea0a1209220a108b8e0a03c11c09e1e212095416750928b18f0910556d0877810f07c53c41079ca36f070f36df06d1bb8e069c6892067d3a96063970bd05d0a906057b08a9052670a3046c660a045a842d0428b3f303ba1a9f0311fc87027e9a60021d802d02183454021334590180de610128653000c4bf4d00b62816009723440043b364003f9ea00023cbad00035849
  | 7, 1 => 0x29e62e0d299745b32935c26228c9a50d28c04d5228a5c9c7285487992761076d274bd5ca270e2a5826fdd4b42692afa425ab2862250fe31724dc62a723ef806b23b2ea5e2374e50d2365b95b230e3e0722dbabd922b8a83e22478b5822273ee82135809d20e3dc9020a61991206b951b201b0d7d1ff7debd1fe5daac1fa1074f1f1830501ec56b851e594e301e2652841d2c488e1d0e58a51c9f868d1b5d9b5a1b4e91d81a9ff9c01a9964fe1a7dd4c61a398dfb1996170f1982ce6b194f3e0e1941ad84190b340f18ac6f4b18a1486e1820b22e176f46e01729ac271708d5ad16370e82152f85a014c4345c1497a0d4148fb3c71480e26b13e48a7b138f41f7
  | 7, 2 => 0x3bacb1473b79540f3b6ac0493ae07a083aac58353a96a4433a6d521c3a6357ef39cbd28639ab6e7a391fcac838d6f240384972453807c11937f648223730fab73705802736abc9fd36a9bbc236576eae362d5bd2353340a3351f056b350c99a4343855d733826f7d32e76ab932d1a86832a15e1b3297233531f66ff931f4f8b5318c78da315b3e34313c38bc3126243a30a1c5fb302b88f82ff301122fa94cc12f8039f42f559d802f44afcd2eff9d632ddd7de12d7e94e42d4cf7842d45d4842cc0a3da2cb101c02c365e4c2c06c3f12baa81232ba923492ba5d77a2b9708e52b8711fc2b12df282b0fb9532af9186e2a5631892a55eabb2a2a885229fc7cac
  | 7, 3 => 0x522a5e81520720e851ece33051a7351e5170bba9510ab26d50cf3ce15082696e506ba5225044ee1d503db5075000e45c4f0f43e84eae4cb64e30f31c4dfac3034da3697a4d67ce9a4d00499b4cb4cd744c317a2e4bdfe6ef4bdb2a6a4ad7426d4ac94ec34a6f5d174a37f1dc4a0fed1b49efe91c49c2cc38497c0345486f84c2485c445147cce6ae47bf90a14786bac4478420f6475eb21f46da7446465ee604462c71a245e3695c45908d7f455d9462451caf1244d4186644718474443b744943e6ca3f43604d2543364dbd4306235741f02ca341d70fd741c212044066eb903f59d0b83e9dade73e7c44a53e694ae63d8a35f83d45a9923bdc027c3bbc1ac5
  | 7, 4 => 0x6b1f30386b094eb26b016d2e6afa4d676ac4b1be6ab5154b6a8e30126a50519369e0932769df354d6959989668a84e876883160667b3b3bd67974b606759d579673d198866cdbfb965eca6d465c2503165bf7314659719716562aa32654ce7e16516003b64fef26664924cc46414b24f63ec5484625db8a0618a9a4f612c7bb760f9a056607e1cd16044be6e5f6b81095ee828f15ed0dcac5eae6f565e47d5325df5a24f5dd719535bc62e0a5b8035575b2109405adf56c059f6695d59db786d59c2b41d597bfda7591ea39358ba3e2f58375ac2577db7ea5770a07856f9fdc3568f65af561a6f3353a0b41f539fc97d53777880536597a45294fadf523e5b5e
  | 7, 5 => 0x84262c2c840fc5a183e084ab83be9ee78340c2298306bcb582560070823726158217bb1a820d19388202398e81bbf0368071ab8a8048bc4d803d1d06800e8aed7fad549b7f9e533e7f92af497eeee9bf7e6239bc7e51f1487e39bb1e7d4e3ecd7d0ca9b87cb256a97b5fdf9b7b2fef877b1e417f7ae455cd7ad7076c7ac4c86f7a47251e7923b9927906afd078e7402a77eb18ae76a8922376a2399e7607700f75b388a2744f8c2a736faf3b735fc0a4728934007281abd37273dc3b721eab8c715d1de37104d54f70fcaca170b342947054cce2702b0ab97007704e700575716fc28ade6fa68c616ef1694c6d7ac1d16d62b2fa6cf812a56c66dffa6bf58994
  | 7, 6 => 0x99eab5e498f2818c98e41de898b1fecb988b2fa9988693469881bba6982c878797ee3ae297c05e57974e39b19713f6f09657159596436f1e960f5be595f7ae1a95e50ea39594b38f956796f094d7e30f9485f5d5924c2c329240b817923492a792283bb7921003c591d6f01191163ece9092b3a08feed76e8fb09c8b8f4a3bfd8ebf825c8e73c70b8e41a7ee8e2ef5c48e250e858dec70bd8de739cf8dbe5d4f8d4879dc8d39a8808c7d19728c2c47138bd8d7f78b67eb1c8a9185f589eb87b989a657888941df7e882b6cd687be5b03877c0a0d873d3ce58722ad868645e21c85e855fd85df4ce0858879be85173849849eb2bc849c6483848091908478c42c
  | 7, 7 => 0xb6157509b56b7935b53746acb4dea427b46d7ff6b44fc6f5b43df53cb3a0276eb31a21e5b2f6f34ab2f6ba74b2e0afc3b2289414b225ababaf355097af0b7471aef84d07aef50097aef4d7efaeaa8c8dae935fd8ae930fb5ad90a080ad6369fdad5f4d65ad3cacf3aca7dddcab747039ab627fa3a8acc35ea8ac7dbaa8866397a78ccd45a76b03eaa6f04a4ea6de608ba63cbc7ca5b0df89a53ae4d2a45a5d10a422b8d8a3a810d6a32972eaa2b206fea2943648a2608616a212ede2a16ca8c5a078ffeba06f45569fbf5d139f9a79869f2fb25a9ed10ad89ea5f3af9e603bd39d06eeb09c58ea899bea89129bb7a1bb9b9bcec89b4ba9cd9a5bff619a2e8859
  | 7, 8 => 0xc9b2acbac99dfd20c8e385e7c869666fc850a07cc8472892c7be35d5c7afc397c75a6015c74813aec6e023ffc6de2c4ac6c1715cc6aa06a8c626b1a9c607cd3ec4d7dd8dc4a3c9bcc457ea2bc44e2c32c421ae3bc3cb2545c341e626c2aed630c218a599c1b74034c11ce4a0c0e8554bc071e9e0c05b323dbecd91b6beb4984cbeb48612be93dd3bbe864122be6ca345be3c0924bdf52dcbbdd57527bd1f3493bcedd923bcbdc6a7bc6fcd22bc6a0d0cbbf76cc0bbe5723bbbbd1ef7bbb15464bba649c3bb1c21dcba72a0d2ba6786b0ba06908eb9cc3a74b98b7b98b9652eccb9645d03b903b6b5b8831a24b8412f42b81535d1b7ad03d0b695a470b66457be
  | 7, 9 => 0xde423849de182220dd8d91a0dd8aa225dd6eea07dd46e361dcce3deedbc71cd4dbb5ff8ddbaddb42db8f8c3edae720f8dadafb88dab70c91da753281da209b16da05e62fd9dc1a7bd8c60efbd7984114d78ab309d73e4f55d6c141add69c6e14d68e2258d685740dd683c65cd662998bd65c2729d61bc8bfd5cfc34ad4ee0d5ed4eaa365d485dfadd38cdec5d35a6579d2c186fbd293fa79d177b00bd14beb0ad0d80ec5d0d12c84d076ca1bd06aa4abd064c3e4cf9ec0cfcf6b1ae5cf142099cec84108cdfa3b29cda9c472cd5037ddcd1f2d0dcd1a5c2ccc8f09ddcbebd04ccbe94ae6cbb7d724cbab71e2cb593274cb0463cfcabbabe7ca7a4c88c9ed5362
  | 7, 10 => 0xf761034ff7414fdef70e8561f5badc16f57d5f02f5288b6cf4fd359cf4e16da3f3a524a8f3a18b39f306c5e6f2a8fe7af27d152af26bb3f7f261395af22bacf3f1db5569f1bcef0ef12597f0f11aa769f0b7489df0a3dec3ef96b32fef427272ef0fc280ee8a91d6ee60b1b4edb7ab4ced00c081ec789c8aec300be1ebbdeed5eb7fa97feb7535d8eab48b20e9ec327ae93bd092e8f05f7ae891e1b4e808cd44e73e94cbe6d9d113e57dfb2ce511dd1ee490f1f3e45eabebe3a1bae8e3456cd3e2ff6e99e20eac07e1e4fb79e1afc8a8e188f611e131988ae108909ae1003645e0f41d39e0d2f068e0b43c52e08f5981df92e4d0df78bd84df584132df5392ca
  | 7, 11 => 0xfe4d87ecfe46d463fdddaf8dfd3aa633fd36eb60fd34ae45fc7a5d1cfc764631fc21ae2bfb9bd34dfb70766ffb68ef24fb270fddfac841bafac0379bfa7e2d33fa75d93df9d9b14ef9ae877af8f65aabf8c09ca0f83ca292f7b5d1f4f7a61b06f76aee94
  | 8, 0 => 0x292a725a28b524ff280a416126557cf825e1bbde25d63f4c25998c7824bd5bfd23d1d2f6235b4fbf2342f58f231d76192163d27c2017e1021ffc0e0f1f0a87241e32c8bd1d7e0a4a1d2354dc1c7609331b2a1b441b28d11a1b115f2c1a2beea619c6c4dc1986c9dc19617c19192b402918c00f921814e4f417ded4c9149f3611149a30471462bca914556bda13b047101379cd9b13459b12120851fd11d1d88810ef04290e4fb8b50e01e1400d7fac5e0cd260b50cb695be0bd7b74b0b82eccd0b2a6ba20a6ce5cb09200b300916260708d6a123077106130637949304fe9eb40490464502e8104d02463ee102432c68016dcc22011295f000b899dd006abfe4
  | 8, 1 => 0x5950f1a6591d08e258557965577513cf5760eeba56e422a955fee27c54d6727354314da953e07d865328804f531e003a5289589651c67411507a085d4fcb43744fc6e7994e87b64d4d5ee8f14d1e16e64c98e63c4b8e792e4ab0cd164a86f0f04a4bf2a34a36c10049af714b48b8297247561d3445fbdd3f44e8257942e6806942d1e1534279d604411e2251410dc2ff41040b2840d1e0f13ff34fdf3fbe1d0e3ec290b83e9dade73e7b4a083e3190923c8ff57a3c3cbf563c2676863990075435f247c4349c76be32943413321f9e9d317a79d331608b2231068c8b2f626d3d2ee6632b2e27fb172bf899752ab77d3a2a9d5e432a60d84a29f79f4c29e8cdf0
  | 8, 2 => 0x8d5304338c1f5b428a5dfa5389b8d58989b777af88daa72c888204a78810e07686841043856f5bd382367035811e8cb680a60626801d00d07efc41e87daf5bb57d20d78e7c7bb2c47c0766a27af43a037ad3bdb17a467e047a22df937954400979061ea477c6195877a4126676d9ba57744c5cc77415e352733dda06719fd7cf708e54b06ef8ac436e868f186e0f76f86d6e766c6cd88bfd6ab7d1e46a81586f699b0e9a68c0b1606637286665d390a76568cfe16487373263d9eb8963037797626d93cf61c86f0560f664b3603f2df2602079f25fd269615ebbab095b945d275b4302ab5a849a975a30029159da9ec359d5f68759c56d2059c22dac59b785a3
  | 8, 3 => 0xbf07f4bcbd2c63efbcdf3112bc873f25badf4a12bac7849db8cff9d9b5b50a7ab4cd6360b42017b7b02493b6af1d0939ae5a6d11ae4c096dae19ea50ad88bb71ad7f7afbacc67250abe0c65eab3ba194ab38d87daa3fce94a946866da9100cf8a88e03e5a829402da8140e8aa6efef84a6b9760fa5def07ca46e416ba396e149a2b78119a28107a4a268a012a1943298a0f68528a0120929a01080109fa6f5999f9478ea9f68a8679e1dad089c8a990b9c86e6679bd99abe9a921ed1995c7e0798472a3c982265519810b0c7979e5bba96e546a694ca98ed9322a3da92e66b1392575625916943e190a871e590034d1b8f9acd408f8fdc3b8f49aa438e5b5808
  | 8, 4 => 0xebc412aeeb83b444ea528eeae9c78d06e9a79f97e9763f82e91ee5f9e82442ebe770f61de734dc04e732a277e70ad7efe65f5231e5ccaf69e47c0c1ee4302c8de348632de33887b2e311e9b8e2871892e2334baae1cb557be0c0605dde4b716cddb3ec0edcf776f5dc6a7cd2dc480f84db2b6a15db163872da3fc912d9fce9a7d905b277d8c830d5d6641e43d64eeca0d4b6e689d3c4eec4d3833d98d181100dd019a6b1d004750ececd1a51ce6ba23ace62e738ce4d24e7cd14ef55c8951f6ec85ea5f9c6b6a2edc4c66b10c4214646c4102cddc3fafb3ac2dc83ecc2c75249c2bf3a08c2795133c26c78aac26484bcc1b73913c11744f5c0d480debfb33fd6
  | 8, 5 => 0xff902ecefd68515efca68050fb974956f9f8dd78f75eae62f6cffd84f699840ff65c08bef63adbedf566aea4f5081779f3e98c99f3d45af6f38e5f5bf34467cff32f362cf1874119f0cfa90ef09f62d2f08585f2f04f0c7df042e70deff21729ef10c195eefcef24ecf29e8eebd223c1
  | 9, 0 => 0xfd8c2e70f8a07337f5c1e1c3e6e8fb92e49264a9e059f63ed5e99f61bdf5ef6ab81f6c9eb7e8f329b1eed1ecb1418643a85a470997b38d5d979e5bba68906bd4672e5f9660f664b351f7e0ff5152bc354faac7223939be7b347272a92e27fb17221e814320ead85206379493
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xcbf762cac66c8f0c9eee25594dc36a8241585b0e3d145ceb2ac2a4541997be6d0a7c6e7c
  | 5, 0 => 0x7717c982770149847650916d75cb6b9973d1f4d96f38a3b86e432af06dae70366ca772a56c5aaffd66092a89651700236414b24f6280817362044f24619697445eacd7cc5c2616615b394cf85a9912df5990010a578a1d1556c5072355a80bde55335f2853d0d39153cc5b4452263b9c4fd01c244df759704d8b67634d7fa2fe4aed297c4a6f5d1748314f3e4640c2b74594c6fc427f833c417da37440515fb03dfb57033c4edde038012ec834658373309eb9e82fcd62562e5678492e41855d2a3042a62a0ebdc627ed048b2474ae31242aa0d1233519cd227a449f1d27ee861b17f98414499d1614295c2d12e516f210a7a2a7104cddb00f0f35e907bc1aa8
  | 5, 1 => 0xefbb9ae5e9f6eefee974a68de83eb776e15531b8e0f8df93dbd62b56d95cad2bd4f9fbddd39cd2d8d057eab3cfed99dacecd13d8ce01a54acde20353cd6d7968cc9483eaca66a703c84edddbc6df6816c693e80dc5bad4d1c4c242bbc4363f78c067feaaba7859f1ba055620b93f15d6b5f7a7cdb5bc8e45b53d1b16b4f9ea5bb37da92cb157bf5eaeb0f769ae94709cadc037a7adbfa582aa42d26ea98ed1b8a849106fa70725b4a2ad30eda0bf2b4d9d17cbb89b561ce99b304d7e97d99ff89721f51e970003b995c4ecd6955da46894d3b0ef8dc536218d8c6eb68abe1ee2898b8a8e84eddce6845bef7c8291dd1580e0ac427da0f0c67d01ea2c79482cf1
  | 5, 2 => 0xfeed49e8fed46cd1fad89593fa46a829f8993411f75f7582f6ee88dff67fb717f65ab721f64bc909f565cb29f1cafa11
  | 6, 0 => 0xf3105050f2d52b00eb047340eac71f70e8feb2a0e16854f0e02c0ab0d7816130d6ce2fb0d1a5c790ccaebe60cb695be0c24a8540c1a3dce0c13e9c70bdb7eae0b9536570b620f7a0b0614b30abb4c550a88be6b0a3f5c720a3e4cfc0a14a5260a0979e909ef92b209ee855b09e7344609df05e609bf685309b5550f09b4af0f0942759108d6735708cbc71808b4b3bb0877810f07fd564007348e9d06e8fef006b73a2a069c4d400697716305ef01970596fdb7057d35ce04e2b2be048312b1044d3dc4039ceaf40399095d035b2f7603395ce9031e676303182b2702814b5c0268af8c02463ee10192493b0165b932010c54760101664e009723440095bdd6
  | 6, 1 => 0x1c847e871c7de6321c5c28c11c4e34241bbf12711ba9714e1b3bba121b17e5871b122ede1b115f2c1abca46e1aadd2e61a6af7671a37d1da1a35ec381a00d0ae19832bf418fb20d518a1486e1895465a185d5518184a915717fad7d317f8842c17f1950f17e5e41117d5e94e17b1346f179a4bcd1796b48d1779b9831739388916b656161699b36b167f84b7167efe3a167ae44c1673fbbd157aa70b14c3858d14bee20d14b72c9b1496ff28146e4e02138961ef137923ba134d201b13430f7412f1f78312f17a311294de57126584c71201126711eb950711b83e3f10c0a7e710a797b710a78eaa103fd3a010038c540ffaa08a0fc5955b0fbbe6870f5cb9d5
  | 6, 2 => 0x2d072dd82cf7a6cf2c613fe52c4124f32c36d8a32c2700862bb5b8322b4a0cac2afe50902a9f743a2a9d2e592a88e13f2a85fe9b2a43e47b2a407c8a2a3106a12957ccd82902e7c628c149422897e06d2846bb6a283f498d275e38ca26d1535326bd282c26aff5d4268f629b268e101d2641094625e1bbde25d2628f25c7596e25b6b5a525aa2ad9258552002431ba062426913023e53d2e23b1abb522f6ddd222a78056227a449f2246402b21f0e90821ea106021845ae321681d0921605da7212a365320ce8056207023dd2056e54e1f64e9a81f25c1d81ec982951eb826f21e995b851e8616291e4f7c651e0b2c4c1d767ef11d1ab4cb1d1229c61cede1ed
  | 6, 3 => 0x3c6ea0fb3c5b84dd3c2676863c1725353bf3fd873bca43bf3ba265933b9676e63b89cd083b3aabe03b0ea05d3b0b5a003aafd5733a9b0ab239ed48a439acf65e39a160a339a12ff7399581d7395827b9393fdffd3934227e38f1d9d53892d77e387dec8d37b9a0f5377784b536d5d72836abc9fd35b902383584f09d35230e8e3519546f34b0d36734ae184a3479ca5e347456b233e8597433d53a8d338859e0335e767d334e239f3348e63f32fe6fca329d719d326c5ac132439e73323a9b92312e717f3119762b309b0323307fe509302453722fe914682f3dda342eddeadc2ec88e662e9128572e81d2f12e3f927b2ddd7de12d68f3f62d4cf7842d1f47a0
  | 6, 4 => 0x4c47c6d44b4934964b27b43d4aa63eeb4aa016ee4a8339894a6f5d174a67cbcc4a2de5e84a0fed1b49c71871495caf84495a00ae48fd3e9e48f06aa648e32f6c48aad3a4489e744048745f00486df577486d094047eeb4cc47bf08fe4770e9394742b9d046bcdf0946a8a1954694715a45d24e234598c0e24594c6fc456c30f4455d94624545d27d44f5971544cba6f8448fc351447c99dd444e348f44428391442289714412b62543c797144395a62a4377ca46432f20c742fc4ad942e5507e429d0d8042674073425f40d542309373419d952b40d8ddb940b75d6040b44cc73fe928333e50724b3e4afcd33db84eb53d889e0b3d5f5c463d5700ed3d0a96bf
  | 6, 5 => 0x5ac005985aafe0595a61037b59d81e6059c106e059a99704597590c059151d7258809f1e57e64dbc57dcc8d757dc48ed576e53a75761060b575af0105752dad85732d65a56fc13ba56e422a95666c2bc5648edaa561334e655fbd4fb5580d29f5563319f55106dcb54ea2be654cfc56f54a9736c5457d10653d156c053c39edb534f0c1c531b2a8152e4b5dd523e5b5e51af35be5173e679516ae474512037eb50f809fc50eb125e50bf840250a5065550994417505dafde50519b115017f54d4fd1848d4fc9969e4f37e2d24eecf0ba4ec937914eb938664e6e70984dfac3034dab5e3f4d8383424d63c5434d55d9b64d4dee8b4d139e1d4cdf703a4c6c6f39
  | 6, 6 => 0x6970f53669609cf9695d7fd269267b846912b5c768fcaaad68e8f5e768d53c9868950f95688316066873c4b56806e54567aca720679df57767974b60678099df6767f980661ce7d266070a7e6596874c65478e8b64f33a306481e9aa647cb987647aac1b63c6bd5b63a87feb6389614263746a7b63685355635d0b116308697d62bcb5456275a568624e090c623475826230801d620f648c620065f361e9029661a92ecc60f3e92d60c75bf5608a2949606afade5f39771d5ec8fa415ebf7ab55e8cf7525e154d8b5d93293a5d5f6dce5cf7a2a35cb004345ca9eb345ca991095c5db6905c2f44015c1f8c9b5bef4aed5bd079405bce19a25ba8097b5b6e7a6b
  | 6, 7 => 0x7aff95cd7ad3c34b7ab1e1fa7ab19bf2794e04aa789a622d77d80603778453bd7751a7d576f08cc376bb819476acf71076967268766c8c9b765ddd2e75d3a29175c2c2ee75a03b94759853a675949c9a757a47a075290dc87521c80f74bc730f74915f7a7477b14073a25b597365e8c97305411572afdc62720e4c5471f0f0bc71930c427115cd0470a31d357077615b701f288f701d9c927009ff677006de296fe7b1cf6f6a86396f63910d6f3478fe6f232f4e6f0ab0776ef9ad006ef87ce06eed10646e510b166e012eab6d13fce06ca4cc5f6ca0d6fa6bc2ea726b6916596b06dc9d6ab2bcda6a7fc3876a78595069f83c5a69f0f03469805358697d21c9
  | 6, 8 => 0x8d5e85c38d5335328c7fb5078c3556d38b3610b88ad65e7f8ad4b4498aaef2938a2f6aab8a28cffc89d967b689d713268992f7f4897e238789519401891fedfd890ca3b488aed4d287ac78128756b75c8688fac08688648f861c4fd785f3cf5285df1d2b856f5bd38508773484be9c5283f0297683b5093e8396456c838388ff834f39e28340c2298330945b82d4eebe82b8bb7082b071068298e3f281cff1d181c676368162c638812c755b80c47e2f80a8e0c2806ba7b08061a4298001e98f7f92af497f6c18af7e9f6c687e662c0e7e61a7977e26d0727d20333f7cc3e8717c80a8277bf190d97bae2fa87b9e69107b84d3577b6d22337b3e60d27b137412
  | 6, 9 => 0xa07a5705a05014bba02de65ea00ae49f9fc1bd839fac76a99edc43b09ec8e1329eb910f69d6da42c9c2f0f529bc93b3e9bb1941a9b822a529b7cf98d9b69325d9b2e3f439a65ed8d99d2c084999ef6ee995cb767992991c4983769ca982d750a97c966df9741c26396d56fc296c492ab96a204bd969b505095c1ebe995c0a68095c057d895ba1f5295a9135895a32a329515451a94f1af1594a744ee94092bc99212451291573aa5912136d2910449ea90f8bb6c90ee3a0290b9ce8690b93c61902efcbb8f9f6e9c8f9762a98f5e467b8f5679d18f49aa438f33320f8f1da7298f089af48ebebf0f8e874f658e5760e68e51f2d78e246c7b8de739cf8de6b861
  | 6, 10 => 0xb3d64f54b36acf04b2ed530cb27fd845b1be6823b1960327b16516b4b12ddac3b11f98b6b0ad4e26b0927a09b05218f4b0347324af932bc9af65ad10af635f21af41ac27af127eaaaf0c0813ad5f4d65ad058042ac77d7caac774c73ac4e4230abef4ec9ab8d9156aaf5a8ceaac1d934aac07efbaabff214aa3fce94a9f8fc76a9e2078fa94f3c99a94c9a8da83f5ae1a82e4e5ea82cc9cca82ca49da7f45d97a76b03eaa7675981a70e3b72a6e4c23ba6a55c53a6844bc6a63cf749a639921ba5e545a9a57d7c50a52f1296a4b2f2c6a4439510a42ae460a3ef6b5ca36ea040a332ac7da32972eaa23aaa24a2221dffa1e5daf2a18a5099a1760127a11f0dc8
  | 6, 11 => 0xc4306727c422a5b5c4102cddc3fca356c37e3f73c308c9f6c2b0b192c206b0b5c20130edc166a65fc14ec3cfc0e6830ac0a42101c04ab18bc00603d5bfb8c58dbfacbf42bf3596c2bf283c89be623d72be179e6dbddfffd5bdd369d6bd4ff3c2bd3de728bd2a1be0bc6d48fdbbf21584bbdbdaeabba68361bba649c3baf2a07cba948d6dba92f408ba793880ba73d307ba346b14ba1facb5ba1afccfb9ef58a9b9e340a9b98b7b98b986593cb90455e4b86f0ecbb7bec0f1b79a721fb6d2594ab6cbb3a8b6c42bb2b68ba469b5ff7aa8b5f159efb5ef9774b5871aefb57b0d89b565ffabb55c11deb50bb34cb4b7e5acb47f8750b4695353b43df53cb41a641e
  | 6, 12 => 0xd5cfea2fd5b7666fd5b00278d5ae393ad5813022d452f8b0d450fd17d44c679fd43a83c4d403ddccd3e7b1ecd3cd6f67d3ab8fa1d31cf7b1d2a022bdd20f1d44d208dc43d1c1d7f9d11071d9d0e88ef4d0c5b2d6d09cebaed00ba0edcfc2d504cfa4cfe0cf9ec0cfcf68cdd3cf341e46cf0f3988ceff9811ce7b6288ce0f2fbecd86e932cd6d7968cd55f1a4cd31761dcd287e1fcd269673cd14ef55cd03eeaacce64946ccdb526ccc89fea2cc8301ebcc27ac47cbe44a80cbd3f096cbacfdd6cb9d7bf2cb56d9e7cb3de25dcb38b148caeba2efcae825f0ca96d44aca08a2fbc9dbf7fac93b38c4c865b99ec7c565b3c7982936c6b36b09c5863144c5799443
  | 6, 13 => 0xe75377fee6b434c7e679134be630d116e5f39e6ae5e81b18e5e7710be5ce7480e59f9016e59c922fe55d9274e4fd408be4cd624ae49dcec2e488b6a0e43845b8e423626ee32a4ba3e28e3d63e26953a4e26416a7e24869f7e2334baae22dd06ce132acd0e0dc26d0e0c1d2cfe065ad1ae0205955e001868adfda9ac1dfaa6f26df563455df3896d7decba89fdeb06909de6a48b2de557693de182220ddcdae16dd9c6b54dd92f332dd837da2dd638ef0dd193999dc9f0fb9dc1ae18fdc11d988dbd8913ddb545caddb3490acdac6207dda5a80b9da1b5d23d9f53895d9b30b91d99fd74ad943a77fd8d3ebf3d8d12420d85f6208d85616bfd7359b3bd6a3a038
  | 6, 14 => 0xfa6c384ffa64205afa3eadc1fa32c31bf9fcfa6ef9ec1a71f9b29124f95bb33bf9320b84f928b280f81952adf7d51a86f72d789ff6291e48f61c4b57f6148f5ef5c1e1c3f4cf7c59f4633040f45dedd9f40d8c6ff3b11f8df38198a7f365683df3253ef3f2eea8fcf2dd6fe4f2ab8c90f299f2aef26018c7f252306bf24083a2f1ce741bf1a94ac3f19c01e5f0d89bcaf0aff6f7f091426defecba55ef37e0e4eeddd63deea888dcee6d54fdedc1515eedc0b0afedab634fed00c081ecd6cf4dec4b5451ec00b598ebf8e64aeb982e30eb58b822ea59b696ea54da21ea52609ee9db34efe9cf8f29e920bfe6e8bfa43ee866e60de855daeee8262a66e7dafdb8
  | 6, 15 => 0xff902eceff4e3f18ff37312dfe981092fe32e9eafdb964a9fda1d14dfd9bef63fd98724efd7fcba3fd6c0babfd6ba8c6fd34c970fd134646fcfb77c8fcf39422fc632897fbbc8d29fb93bbedfb5c3791fb1e3055fb01994afac175e4
  | 7, 0 => 0x6025e5705fb400605f51d7205cf995405c22fbf05b5e2620587a36705501a5f0540c17e0528bc8b0524d055051d319b050e8e2c0506c8be04fe9eb404ec71b504e0548e04d594b904c92b06048e3246045b3910041ede5703eae5ea03cec80903c5626d03b4689703b41e7b038c74e8038261c4034927570343c5d5032b33c20316db83030e941602e8104d02d61b6902c0bdc302acf96f0293f7130271c061026ec042025f335d025cf46d023161f70230d98c0222c14102195ee201fd0fc801ca7aff01c0569e01b4dec7019864510185cb270152009301362da0010c547600fa8a5300b1157500a45c6800a41fd5007a2d7a006519060022caa500130228
  | 7, 1 => 0xce18e0c0ccdb1000c23b5c50c146e0e0be4732c0bc5b1920baa8f740b8cba340b7b83700b56c1950b359c040b14b3450af4c2490af1235c0af0eee40ac51be10aaff57d0a8a8d9f0a873ca00a83d80a0a44f7c70a320d520a2c4c190a1d5b180a05df1b09cc879509bf90ec09a623b5097c87ef0935a0830918aede08d6a12308ceebc608c7a44908bb5e7e08a4af040892536708875bdc087a7b1b086b2aeb086488ae0854d14408487daa083617a9082e1d500828d40008281f2b080a7bfb07f72f9b07dbffa3078e01830785ef190773c8840763cfa207486867072bba60072a310c06dc17bf06d2860806b1cff90675cdd0063a2dbc063794930618dbb3
  | 7, 2 => 0x133f42a3131112d21303f44712ffff6212ab25491271c3a6125e7e2d121da3001208506d11f0daeb11dd088d11d1b4231182074611545c901153d7dd114f1f101133c4c611316d1b112ce1a3111a442710fba77210a68b2b10858c86107e8524106984cf102bc55810285f1f10207711100cf6840ff7fa440feed8650fe3d5a50fe0da370fc265a00fb7a5f30fa161d50f9527320f8420790f6caa4f0f61279e0f4c6ccd0f3e57700f3d26b50f2eeab30f0a67c00f0782a10f030afb0efe715d0ef8964e0ed34b550e8ccc270e6b04f70e588a2f0e2e63070e0a925e0e00e0d10debaf2e0dd10ae20d6a8c160d65140a0d4d43a50d35b0610d172a320d08577a
  | 7, 3 => 0x197e77a6197224aa194e3eb61939f9151936b38e190a4de61900f4e218c00f9218b7ed1618b58a4318a37e39189eb9e4189b6235188d48351879c2191869479e1865ea1617f1950f17e053c417d729ca17cd24c417c5e9f117b52ad317a35d2c179630f717538c74173e07dd173d6158171ca52716c5a8df1643fc681636c911162d5e7915ecd47d15eb120215d2df0215cfec2515baa95615a3e8a315a0000215777e8b157688171574518415691a611568c52415617a39155f3bce15578c6c1547f0f5153572be151b809815080da914b23ec41487d7041486e5fe14554740145468ef140f0ed41404a65f13f42dfe137cd515136649921363f2171361cb3b
  | 7, 4 => 0x214878cf213a9a222126c14d20ead85220a86d6220788fb4206e00382048adbe20462c192041170c201fc15e200a8c051fafd28b1fa311811f94ab5c1f86c7e41f6dcaa01f495a881f485ae11f348b391f11c1eb1f02608b1ef73cdb1ef196f51eea4e561ec7a1a01eb7c6a61ea79a7d1e7f65b11e52c3b21e506b3d1e4e221f1e16fb621e0b2c4c1deff0a01d43eb281d1a2dcb1d115ff81d1072451d0d5cdc1d0524b21c78a74a1c4e34241c3ffaae1c2300fb1bc06e6c1bb8f3dd1bac4c671ba41ba31b45eba31b393b941b2a1b441acd65131aa9bdb01a87a70a1a58e86f1a362f931a16f0231a0613c819f158a119e1a88d19a76059199eaec51995c6cd
  | 7, 5 => 0x274ffa9b274e7a7627413d5c271ad90026c2618526be8b0126b2671a26afb16626a4e7a92690e796268b8e9e268201f7266531b926557cf8265030c8264b3df8260cf9fc26090c95260068fa25e1bbde25db57d325ae70c025a67d9c25a587fb257429b9256f0e862567e281255faa3e251d0931250e37d524ff368c24f7fde724ee248a24ec22c524b6c579248e36cc245f5233245d7d3524340aa7240f05a223b3ad88239384cb2361622e234f98d8233c44a2230eaaf622f3c3cc22ea7d3522c560e022af984622977b6d22692853224d26ce223af704222c8118221e81432213b409220eac6a21c7d1fe219a0c11218c93d9217ae6dd216f4bd1215e2b5e
  | 7, 6 => 0x2d2088012cd2b7242cc929dc2c8b27a72c6fa1a82c6a68c32c4d8fa32c3828db2c354b052bf277722bf249482becce4e2bb231a12baaf0ff2b95b43d2b8dea7b2b87033b2b7c0ac72b65001e2b52da702b34244c2b04668b2af6f96c2ae19a892ae0a1192aba38052ab9255d2ab9049b2aaeae8e2a9d5e432a8b645a2a6469432a51b21c2a0a18f02a06c5c129f2490329db927429c2d55b299e5e1b298184da295aa533294aee9129306c5229281d8329232064291b364b29187d762913644b290f4e7d29031fd028e8df6428893c1a2884aa8528814857287b48c82858b4272835860828191d882816e4aa28166d1d27b1c6ed279a6648278ed9b7276e4fd0
  | 7, 7 => 0x3421a4aa340d02f333c06f2233c019b533a507e73378d31d32b1746032943413323a0c153232d0b932283a813226b551321d813c31fe6baf31e4ba2831d7390331bc635731a2e442314651d0312e717f311218643104990d30fd9efa30b5cfe5309906273096245330887eb33080456e307fd10c3055364d3026714730258b1e3001bbfd2ffe37072fd2e2ec2fc1e0a32fa04a6e2f9f399e2f9dd7bd2f818abb2f6396ee2f60bc212f5b1e962f548be82f27eab52eaf73eb2ea80e0c2e8395232e6ccff22e6cc0122e36469d2e27fb172e06a5692dc9482b2db99df82dac088b2d9fb6e72d8f2c692d8519242d831a542d6f35702d68f3f62d4d90552d21cd41
  | 7, 8 => 0x3a85fcf93a85f4823a57c02f3a351e7a3a308d593a16d7b13a102d6f39fb28333990075439856ee639726dca3964f6fa395f77a4394ab6db39443e61394041143939e7cc3939be7b38c7b5da38a50ce63877b226385be5d3384a1db937fa6f0237df8c4d37b62b6137b1c38037ae2bb03795a0ca378e43f9377b9f8e3776ec823751fbe5374cb9103740730d372bc762371ff92336fda6d136deb6ee36ddea5836c3b1d9369f1ac6368eacd23687d3b03650565c361e2f1135d7d602358b069a357caab0356e7aa235598b99354e3d0334fc381934e19f7b34dd6945349c76be349aca3b347272a934629fe03454039b344be951344937d4344342de3425b6b8
  | 7, 9 => 0x40f6cfc740ef005340c9bea240c42bc640bc1ca240b3acb94066bafa40482cdf4020f020401c3a233ff34fdf3fd0c1133fbe1d0e3fbce55c3fa5e9b43f67db0c3f31e2a93f295b303f18c3423f0fd2ab3f0b21183f07c4c93f0507fa3efcc84b3eea1cbf3edd061a3e87ed513e816d283e4a940c3e40bfb43e3e72d83e2daad23e25899f3e220a023dec960a3dd7b6d63dc4261c3da12a553d8e6dc03d8866ff3d721bb83d64dc7c3d4d6f4e3d45180e3d0e296b3cdd67143cce3ad03cc6244f3cc1bad43cae62c13cacf2c93c98cc443c789d183c2676863c133b1f3ba658743b9802db3b4a6fb63b121cd83b0fa0343acdbf9a3abb6e103aabe0593a9d1657
  | 7, 10 => 0x45db172645d70f9f45d4f4df45b4a58f4597d8a845888ce34587dfa945634efb455e04c3455d840e454ce68c451229c344f8bb1944f64b5f44ea296244e8257944e2ab7344c8170c44c34ea544b2f6884497e8a64484312e44809b4a442bd06c4410fcf444011d1d43f0c33343e1ced543c98d9543b02bf443aa3ea943a8211c4394678e4385de32436bd82a435d496a435cef56435ac5544344a03043080b8642ee4d2542e6806942e3220142ba56fe42af236b425c19b04243f8e0422a361941fe9ad641ea64b941e20f8941ce63aa41cbe2ff41c92b6a41c86f8641c3e31741bbdb4e41b873c8419c4bfc4138a0094122dddc411e225141133f37410c2d6d
  | 7, 11 => 0x4d4b09824cfa0fa34cdf703a4cd604744cce500d4cb16f0c4c7480824c6083804c58ad8f4c42fd354c3dc2ad4c36f2d54c28caa54be8a8ad4bca6a204ba1f8894b8e792e4b7c844a4b769a6c4b6726a44b5432b04b3a157f4ad59c3c4a86f0f04a82eae24a7105ee4a66829c4a459a1e4a449c7a4a2c34084a18beec49cb09b749b6671c49a85d6f499378174981da3e49802988497fa250497418e44969fc5c4965ea20494e91e2494a88b6492f3cdb48e39f8f489260df4862609b4815935d480b3c78479b0e444786477f474ea31746d7323346cb281146b914f546a2ef72465e312f465633a246446628463b6e93463a55bb46250c534616af5145fb4e45
  | 7, 12 => 0x536b451453520a2453477ac1533e1fad5332c37b53226eff52d8ea7252b070b5529562f8528f808e527f7c935275600c52606bad52473027522b433f5226fa89521be0d5520b899e51f7e0ff51e30b9951be23e051bc40eb51ad6dfb517efcf651672313515db8245159570c5152bc35511cda8e50f68a0850f1b88d50ce880c50872fcb507a085d50734585504c18ab504268a24fbd3d694fb8b39a4fb4f2b54faac7224f9909744f8280a04f6fe9344f677f1f4f5a803f4f51cbd34f145b194edb4c434ecc96624eb2c8094ea8c7384e9c27494e87b64d4e2fa15f4e04be6b4e02c3b34df0cf7e4de870a04dc417684dc3693b4db4f70d4d9739a24d65ea86
  | 7, 13 => 0x59ee72f759e9429c59e1b8a459d7d5fc59c1f01259b1ef375903771758f15d9058e468a2589ff2d45895521a586f0e4c58619b075856fee35853dd41583b91dc5836473858276aa55811dc855807907f57f2228157d158da57bb70b257b28a0657abe465576d9203576c4fe05766865b575398ec571756cc56f29a6256e422a956c35a3956adb0c456a749b256686c90560b85c555aa047c55948e73558bd3ca5573525155711f9d555e20ae555d815a55556c765501d5bb54d7e84854c4ed7754c45b4154730c9d544a1e13543b47105435e094543323155426356254244a325422e68153ef2cdd53e1618753e07d8653ac9a1b5395451653909da95385c460
  | 7, 14 => 0x5f941f8d5f7dd92f5f5663135f55e19c5f3dfa075f34f3355ec66e905ec2e61b5eb1aa715e933d5e5e8cd1785e7c3e1d5e49d7685e488e1d5e409e095e3d324f5e3c9a135e13d74e5ded19a75de1d2785ddd4a0e5dd5ee815dc7089f5dae768a5da2f1505d94eb895d9190d85d6ccf8e5d4253b25d1424495cd833da5cc1f7da5cab0f405ca8912b5c9d2ee85c78d19a5c6eff7f5c5685775bfd7eb85bf1f12f5bf0bba25be318415bb7be165ba809a35b9baf7d5b8cf9ec5b652e255b5ac03e5b594b665b4302ab5b106d935b04ad8c5b0283845af822165aeac8f25ad37c965ad1e9b85ac70a6c5aa987c95a849a975a6344e95a3002915a25e7ab5a25872f
  | 7, 15 => 0x65d976a065d6ab2a65d0da8965a04a24659d2d156561c578655c985065545bfb6541a33d64fd563564ea6c25649411ae647e610c645e2444645c9ce16454dc3f640cbeb763faad7263eeece463e9360363d404e063af62fd6373cdf4636c5c046366552a635c533b62e9e15362d859e26297c182628916b8626fa08a626a1cab6246f7d162277386621702b061fe7bf161ecac6261ea8a8061e26e8161c86f0561c61a8a619a0309616a7a5f615b59c46151ff54613473ef6133b1166130a8f56105122060f9163e60f8fa8c60f664b360c3ab1560b1201b60913864608f9fc2607109086048ea00602db5a5602079f25fff0ed95fc392f65fabe3a65fa4f2c1
  | 7, 16 => 0x6cd88bfd6cbd1f736cbac65d6c9d596f6c882f616c7d8fa06c65aa986c4fef5f6c40d7666c1d9f546c1abc8e6c18682d6c12a7fd6bcc73d46b4e35296b3d3dd46b204c5f6b0bdf7f6b018f416ab65bef6a9d43936a84ba6f6a7859506a3dd8f06a28897669f9ae2c69f3ec3e69eb0d4069e843a569e30ab7699b0e9a6990cd946987dcfe6974af4169371e0d68ec94fa68e8f5e768b0f4e668aebc7c68ada6c068a8303268906bd4688bf8e16889a1696856ceeb684ca1626847703068475fdf68329f6a680cf5c567d4701f675fc6ff674f6d1567394b1a672e5f966718af8c66e6ce1e66c4963166b0a071669ade20666259ed66531bc166420f9666268e94
  | 7, 17 => 0x72ed721172c602c072c58df872b0652f728b50107284ba117282adf17278d249724aa2e07244c6fc7227da0b721f1cb771e70f9571dd89277187782071536bb071451fc77144c4f9713f4af3711b909c70f5dbfb70bec5eb70b3033c706f9ba1705d4dd4705cc755701748966fb761156fae96e06fae17066f8fac726f76a0376f739b896f632e6b6f5ad9326f4f4a856f4e85816f431fe96f369e7f6f069aef6f014b376ec0aafe6eabc1c26e90a3d06e8870926e868f186e7b01e06e28e1806dd65c726dcbc3fc6dae32136d84193e6d7ceff46d6f7c046d6a627f6d5dfcb96d3d54786d23b32e6d22686d6d19bd3b6d15d7076cefb52f6ce7195b6cda7388
  | 7, 18 => 0x77e6492f77e15e9f77d074d877ce539677c6195877bb80ea77b7cd5b77b1913377b0843a77965757774a5a06772cd0877729fe04770d0444770bbe5476e3907076dd799b76dd122b769675a2767de0bc7665b5c6764f6fb77645820e761fbe0c75df319275de5ed475a8b81d7594a851757b427b7578844e751dae50751961a77514c8f274d1d3d974cab8cc74c26e4874bf001b74b45b5874a807d17498fe977498e053748c8fda746ba5107469c8907466099474589a827450ea04743fdeb973fb28e373dade8773d981e473d146de73bdaff073b8a33b73b2bcb47384dc7d73811ae57363f5347360188e735e06c2733dda06733181997316620f7302fc1c
  | 7, 19 => 0x7e8519567e6539b47e2313917e1a2d297df999f07dc3c2937dbbe12c7da8b9277d6e8b087d67f4ad7d65c4db7d397aef7d0870d37cd6a7dd7ccfe5057cb5f76c7c84e8077c820a7a7c80a6107c7ff9157c34f9187c3174ac7c27e2f47c19e7cd7c14f5be7c0964697bd9a1fc7bb5b45e7b84d3577b7019777b387f7b7b3734a07b2bec307b1ce39f7b096ce47b014f6d7ae474c57acd1e327ab19bf27a9b61967a8822bb7a6bd4a37a6991aa7a541a4d7a49e0047a3fbfe07a32e1bb7a275a6479886576797ab66679544009790bf87e79080dca78f69b6378f585bc78dbb97978c9fc6c78b7abe678a2755d78890ba97873da067851ccd87846b34f77f7f31b
  | 7, 20 => 0x857a0b5b856ec9ae84cb7c9284c3f6cd848d19c88467d0d88454fbe9843b20bd83f1a90b83f05c1783d9a80483c325db83a7af84839f9e788397057f838c14df83821d3283380ee082f2586082cdfaaa82bd57ca82a2fae4829b3f63828f046882769a26824e25ac82367035822c5c5d822bd7c7820cb7e48208c27f81ff9f9981f48fca81dc1b0681adbf6581939688817d5b218172965081472d5780e6211780d90ef380cbb66f80c9fae480bf391a80b8df3580b28cca8087aa63807e4b488070c41280580533803e68d4802076bd801c48ba7fbc323f7fb0f2bf7f8fd15d7f851fcf7f5c01417f498f867ef261687ee9228f7ebd0b2d7ea42c0b7e9c9340
  | 7, 21 => 0x8bc345098bb896518b45873a8b40623d8b37070b8b2ae8978b0f13bb8ab9f99a8aa99a5a8a90cd9a8a678c328a5952bc8a54c94d8a3bf7188a2a39a98a00cbd88a009dae89db494489cca95289c0860789b8d58989b777af8976addb896a4d968947b6c4893ccddd8938ae03892fc55589244e1188b0c05988aac8fb889c94a0889493d5887e6a6088786e18884703d18810e07687f0fca787d84b8a87ce407487c1cda587acb281877a4021877637d987654edf8758dc41872ed4fa87264e49870db2c186ede72a86be56c486af50418698ea148698729f869759928690b38c868ca211866db7b8863ecae486291d048621d827860e8eb7858f1477857d3b62
  | 7, 22 => 0x91c7b7a691c56f6191a924b691a49ac791a122589181c86e917e96589171d96f9154b553911f0b449108c97c90fdae6d90f979b690d17ead9096a62290967db1909139a390838e11907b5f97906d523d906127279060b24e905d0c8d903509b7901fce008fc949708fa49ca08fa448e18f9acd408f727a308f49aa438f2c9c0c8ee44a288e9943f88e822aaf8e7d5ba08e787aa68e4f43cf8e37eded8e1631b88ddfe93d8db5be488dae7c688da73fa48d755fde8d5304338d3e51878d115e478d02a8668cfea0848cec3f428ce57a348cd383308c9bcd728c9a3c978c91e9898c78fb818c72c39c8c6ff6768c443a848c200d098c1f48968c0d665e8bf0bf0d
  | 7, 23 => 0x984db458982913549829103e9820d5ae9811fbb797c2bb1497b750f897b38d5d979e5bba9781b5249772ff43973a256197362324972945909726e6789705056396f6f91d96e546a696d7e6a3969ad29c96537e87961ee9c1961637d99614e3da95f0c3de95df9cd995d2572895a55e50959e34a1957d76f4956d8d52955a5f6c9548fcfc9519f13794d72fba94cbb0f094ac4df5946c27599460a94a9448cecb9446a7149438594f9422f0c193eb223d93e3d40293aea87993a96455939361799359f10b934460cd930ceb7d930118ee92eec13d92a0108f9293c7e6928b0ec992881ec492682079924d62b5923616209219cb3e92168f8a91e7480391e005a7
  | 7, 24 => 0x9fcbfc709fc094b49f9500b59f814a4e9f7986e99f774fc09f18e6199ed41d539ecb6db69e982bea9e8f0f809e6f9a459e6a67b79e3c3a429e2eee1e9de3cce29db2f02a9d527b7b9d40370f9ce5bc059cc7cbb79c8a06e69c86e6679c40ae4c9c18a2e59bf923369bcafd8d9bbe73419b7c224e9b3dac6a9b3b89b69b3ad8989b06fcff9b06d48e9afc14f79af49c299aefa0599ae32e989acabfe49ab73be99a78d5209a7362fe9a27acad99cf99c699be042f99b78c5099b00d8b995994909953017d994a8923993b917899352b7d9927f51c99249078991cf4c3990ccead99098e9a98f4eaea98e8d18398e7582598b045ef985c75c29854900f984e6e3e
  | 7, 25 => 0xa5f71d18a5d97fada5cdc8b1a5ac3cc3a5a40c6fa59b1c96a5946c5ca59021a5a53858f9a530d18ea5027707a501b807a4f0eef0a4ec5424a4ea9b01a4bdf210a4931fa6a490d685a48543e0a47c058ca45e40c9a43ff0a3a43dfe1fa42fbfd5a429b105a40f88a4a40e30b3a4077c7aa40562e7a3e3e16ca379e577a35aa238a35911ada3138ee1a2e8ce6da2bdc84ea2ba9f04a2a96024a2a16cfda292e90ba27b71dea26fe530a26f773ea2189ecca1f88e06a19c672ea1990fb9a18d69fca181d8fda17b0f91a1760127a1617d56a14d24f2a0e7e68aa0e1a3f5a0652562a05be00ba041ff7fa03ae59ca0328e40a02b76f4a01eac729ffedfc89ff8b91f
  | 7, 26 => 0xabba2b42abb301f8abab2dfcab81e12cab7c7b63ab66030cab587a71ab4d6aa2ab4c5ac4ab376306aae1afd5aab8c8beaa7eb417aa675951aa5d1bc5aa4fbe0caa3fce94aa309ad6aa2bc3b3aa0c7433a9faf8c4a9eae9cea9e312cfa9a35bfca9a044d4a9a00937a98d048da984684ea96d5471a9557b3ca9482536a90f95a8a8edab7ba8dea9faa8ddfeaaa8d35597a8a577baa8a26a5ea8798712a85cfe15a85a4709a82e8153a829402da8145feda80bcd60a7b69417a781b6c3a777458da75af976a73e345ea73d9141a736bed3a6fc92cda6d73421a6c61958a6bfd9d8a6ab782ea6a9e8f7a68a3346a67093fda660a6f1a6573df3a63b546aa636c8d4
  | 7, 27 => 0xb1d4aee5b1bd50a9b1665f02b1528f91b14eb768b1418643b140f2d6b1124a87b0c87b79b0c769f1b09e2563b083b472b05dec0fb032a315b0322271b00f0b5faf98fdc3af94ae60af41a130af3ae470af2bedffaf04de6eaf046afbaefa0314aed54d2eaecb3d60ae7fdf81ae6d7402ae5a6d11ae50bd08ae4ee810ae4c096dae42eccdadc5be76adbefac3ada47763ada2d9acad960124ad92f459ad8508f8ad847278ad81331aad7f7afbad48a02bad42c097ad1e6008ad048d25acf29ccdacd31599acc61a46acbdedd1acb075e2aca5eaeaac50ff9cac48ac15ac3ee1adac3c2466ac38119dac376032ac356f4cac15aa09ac0cbe0babca0e88abc47e1a
  | 7, 28 => 0xb6722cddb660382bb65d6b58b65128bcb62a821fb6294f65b62358d5b61d2587b61770a3b60eeef4b600d9a4b5f0e7a4b5c8d14eb5a76a94b55eac2db55941f1b548296ab5424c8eb5405456b5374793b5228376b511673cb503604bb4dc9385b4d96915b4c9829cb4a304a0b49cd0e3b48bfcddb47f8750b42c30ebb42adff4b4095201b3eaecabb3dc17cab3c9f28db3a4b9bcb3a11f75b37fec85b3768a53b37427c1b36df24db34e5587b34a86aab3484041b343ac74b337d66eb336366fb331de33b313fb2cb30446b4b2fb0f8db2f5121fb2de81d1b2a1b714b29fda94b274fd1bb25a3db4b214861ab20a1b41b1eed1ecb1e617a0b1e36c72b1d9dae2
  | 7, 29 => 0xbd120df1bd103171bd0b1536bd00bea1bcf6d4c0bcf31d31bcdf3112bccaa79cbca50b97bc91a937bc8bf8f6bc754a41bc5fec9bbc51dffdbc0dd1aabbdfd73ebbaef544bba768f7bba17da0bb787576bb759a48bb70ef82bb4bf364bb18d2babaf677b8baef5c82bace42ecbacd552ebab81c7ebab7f788bab760ebba6b217aba2074f1ba0192a8b9ed2f65b9b75459b99c44dcb97b646cb9644c29b933d3ddb8f1fb70b8ee8909b8e1d0fcb8bf8584b8bf67a7b896314ab8913e5fb861733cb8361553b81f6c9eb7fffb06b7e8f329b7e5cfb5b7673021b75ac5fbb753aa88b750e768b71214f3b70f8c91b6e8cd53b6bf1dadb69675a7b68ff2e2b6804035
  | 7, 30 => 0xc33365dcc33317e2c3196f7ec30c62e8c30b7182c3053673c2eaabcbc2e4fa1dc2af9ee9c28db4b2c27fb2f2c27ccc45c2798a81c274403ac2711ff6c24ccfd2c2480c1fc2234f29c21eff8ac21a6cc0c2098c9cc1fbe081c1e47d24c1def2d7c1d182e6c19e359dc180da29c17debc3c14bd80ec12f748ac087c780c084a9ebc064216fc05e363cc02a8012c018627dbff8e5e0bfd87955bfa8576fbf8402cfbf6b6981bf4efb04bf3596c2bf20651fbf07f4bcbefa7b91bed8d792be7c1aa0be732f0abe725a51be65f8f7be525abebe343795be22cd39bdf5ef6abdf5c11ebddb35d8bdc5e361bdb11553bd6568fcbd5f5379bd576163bd39449fbd1bc6de
  | 7, 31 => 0xc9246b37c90e3055c8ec717dc8e513fbc8d64fd4c8c2b19bc8b808d7c882aa57c87a398cc879f931c86ad1b1c85ea5f9c84944e3c8453473c83b46b5c8363a3ec8231b70c81bcf63c8125428c80690c0c802bb56c7fc96b9c7d35c2bc7b25522c7a00fa9c78f8b70c77dfdefc77d20d4c771157ec763740ec7519163c729121ac71956a7c6eebe51c6e2e00bc6c41137c691a62cc67f750ac66c3853c61896e8c61539abc6043ad9c5f81a96c5f46d07c5bdc6f9c597af77c543c4c5c528735bc51b79d9c4da37fbc48b029bc485afbec47e2243c446ad1ec427ab36c4239abcc41624cbc4161806c3fafb3ac3e7cb06c3e349bbc3ddb6f2c3c0429ec369df51
  | 7, 32 => 0xcf55b922cf371c6dcf1cf8d2cf05ffa4ceff9811cef5f65dcef4cfa6cef3f76eced8115ecec462becea73c81cea4c281ce7c2638ce7b6288ce7a99cace753e4cce6ba23ace55e004ce4c85a4ce1eb758cdf0d218cde2fdb2cdda5ae5cdbe1cd6cdac7ca4cd74a52ecd6a5faecd060448ccff476eccf977facce8a506ccbb1158cc94f2aacc7206ddcc5fc188cc55589fcc4e9a7ccc4b7505cc289bf0cbffa6cfcbfc7f54cbda798acbd4be09cbc0326acb9fcff1cb3e456ecb03f565cad2ce8fcacdeb30caa15cabca98d9c2ca89fa55ca8523d8ca7ea801ca7299cec9ec8febc9ea8c69c9dd289fc9d13ed8c99cd68fc989453bc9874e21c98438f7c9402610
  | 7, 33 => 0xd5e09d88d5d8fcd0d5c08527d5bfd3d0d5be3d7cd5b1c54fd5a970d8d58667a8d56c3528d568c523d546f2dbd4df3c02d4c5115cd4b47af3d4b34c42d4a4c6ced4a03487d490280ed485f37ad453d674d40e53fdd406108dd3d23e69d3b2f9e0d39a30c1d3619c91d333d3a1d30f89f4d2fed15ad2f30134d2e9c63fd2bcbad8d2909c11d2799eded2731233d267bc40d266afdbd2159525d201bb64d1cc5335d1cab6f2d1b7a653d14e6cf7d12dd52fd1100322d103ce90d0c05694d0aa3c19d0a39192d0a14ea6d0922019d06c2824d05653dbd04ad4b4d040a866d019a6b1d00ae15bcffdc9aacff85103cfdc506ecfc8f8a9cfb41ba2cf813e68cf59e713
  | 7, 34 => 0xdd230a76dcf776f5dccb8804dca48874dc9459eedc91ee6fdc88c915dc724c46dc6aea81dc519506dc480f84dc3c6363dc2c01e4dc2b446cdc2abc5cdbfc1403dbd0df3adb99e39edb888d7fdb689cc1db5ede0cdb1e53f1db169f66daf3cb96daef34c5dadc7f01daad5c88daa8a8edda7f783fda7689d0da6e2087da50881fd9c67952d9b1b580d9a675f1d98aa5a7d975f183d970db51d92409d4d91c8635d91a8d51d8d27d6cd8c636e1d8b60ed0d87a2124d873c01bd84ab1c2d82f1f87d82b6309d80fc68ad7c2a28cd768c2edd768b96dd743b827d7054987d6ea5755d6de7c3cd6c9e4bed6c75f7dd69d8361d670d8fad650d3fad6168731d5e99f61
  | 7, 35 => 0xe2cb8b13e2a5430fe28c34dde2871892e2741023e25fc309e2334baae2129bbae1f43c9fe1ef0c22e1d0f145e1b31a93e1a55b0fe1a08c2ee169bafbe161605ee13ee8c1e105e2abe0f2fac4e0ec7c10e0ca4e5fe0bec56ce09e1d00e0982b0ce081b4a2e0640388e059f63ee04de497e0233c2cdfde4637dfdc8c05dfdbd97bdfca366bdfa9b2f6dfa17603df1df88edef346c5decb4afddeaa9d46de944f64de80bc5cde69b789de61acbcde60ccfdde5a5d52de4b716cde478617de2a9d20de2682ccde19f029de134a67de0ee510de02f07ddddd2ea3ddd45057ddc47d43ddc19dc5dd8ff845dd854292dd7bb30add783760dd560de8dd3a7868dd3076e3
  | 7, 36 => 0xe9fd9857e9d4e244e9c3e6e3e98e7282e98e4f6be9763f82e937486fe91ef2e5e9137b26e8feffc1e8df41c2e8bbf88fe893abe5e885d010e85aecb9e853f7e2e8461c37e83f46b9e82373b6e822aa0de7e7ebb8e7e25bf5e7dafdb8e7ca9ea8e7c93317e791e9aee78b8d40e77d9966e7752a62e76ba48fe732a277e714bbfee70d12dfe6ed4937e6e8fb92e6e2a323e685df7ae684754ee680c9e6e65f5231e65e7fa0e5feb608e5f8e45ce5ccaf69e5aca22ae577f8cfe574b030e54fb9fde538b216e5265c52e51c0727e4d82c03e49264a9e46d5f39e416cccee3ff960be3e09280e3a6ecd4e391bffae37bfb19e374a8f4e3252c5ae304881ee2d24b33
  | 7, 37 => 0xf04f0c7df042e70df00ac657efdcd75cefc6617befbbeb09efaea7f3efa54a65efa3682aef9c7106ef692dc0ef62bc0def6272f1ef39236cef2d1629ef2c4ba9ef128e44ef0314bceeebbb3deee741c9eed0b7eeeec9182aeebedbccee683475ee57c0e2ee378177ee375573ee15c985eda77262eda4312eed716ec6ed5f2b94ed4542c9ed301518ed195cf5ed0bb976ecf84eb2ecf29e8eece46700ecd019e6ecb08688ec968272ec84fa14ec748963ec5b4d96ec5a46c5ec4fcfcbec04f6efebf7cb4bebe7c00bebd3b03febc80901ebc412aeebba847ceba58070eba383cfeb763988eb713981eb64943ceb44096beb1624bfeada84b5ead05b4fea6a02bf
  | 7, 38 => 0xf6682228f664b837f663edcbf65c08bef63b8217f63adbedf637fa65f62adb59f5f9f688f5cfddf5f5c1e1c3f5b273c8f590d7fff58844daf581b33af544778af514bac2f4ca21cdf4a98604f4873ac0f45771e4f4165a8af3ea0a29f3dbc4e3f3d1054ff3cef03df38f49c2f36d58b0f36cd23ef358957af3467201f3380bdcf313426df302e9e8f2f626edf2e06977f2ce8709f2ae52d9f25c3bb2f2336e45f232379df21e27d1f217c405f215052ff2053edcf1fbe41df1f15d01f1a55ae8f19dc9b3f198a6b0f18512dbf16c4873f152b533f13e303af116c1c7f0ff7964f0ddc7d3f0cfa90ef0c0fb63f0bd8e4bf0ad4c38f0819d32f07961e7f072c44b
  | 7, 39 => 0xfd530c65fd4339c4fd051fd3fcbd7447fc4fe27efc286f90fbea1beafb9e52a6fb8718a4fb5efbc7fb51d8e2fb3f306efb3d9e85fb29b9d1faeea425fad9c7d4fa7fd232fa76edd7fa61681bfa535654fa481972fa32c31bfa0cc7e3fa0208c4f9ecc352f9def08cf9d6d508f9945c23f98b4df3f9852c41f95831f5f9564d90f953bef5f9199c7bf907b225f9034649f8c55a14f8b128c6f8b093bbf8a07337f8691f5df85366aff850b088f836b7e2f7d7c40cf7aafeebf7a06bf5f79ae4eef7873e33f7610ed2f730d1abf72e9558f72385faf717baa9f6f9836ff6f550f1f6ebdf9df6dbd9a6f69d7f4bf696cadef68f40d1f68cd995f67f0c59f67a7ff7
  | 7, 40 => 0xfff75049fff65e39ffebf7feffdfdc49ff95883eff8647afff772842ff3a6965ff2a727cff240a7cff23fc6aff04ddc1fef7919dfef63af0fec45bc0fe88ab6bfe86355efe84e19ffe840161fe11e216fdf121e7fde43f0efdc8ec57fd8c2e70fd8608c1fd6ba8c6fd5bd256
  | 8, 0 => 0xc5d3c760c5049be0bd00dad0ba1486e0b92c6de0b2d3c0f0b2993850b172fa80ad60ace0a82176e0a427b460a2c15640a08a04309fa9e2a0978f91909500125090ad98d08f86c7308f73547089539ba0872c606085e1272083e2abb0836a7ac07ec9854079868f0076a49b50763cfa2075fa7be07332d7c06ecfe600686559d06716fb1066a8eaf05bdf1830577d0a3055fc3d705495f9e0540acdc050a33670454a6310414db550413f7c603eb217b03d23f180343aaee032e794b02d2deaa02cb4b3502b61992024c52850238056b020de1b8014df15e010c547601045c7a00fb329900de250d00cd92f600c1da4c00b084d1008213cc007314780046e71f
  | 8, 1 => 0x19853ff819678fbd195342a3193d86ec18d5444418b58a431866b64a1822065417e28e5a17d98272179cf894176cee151757bc7217004fd616e7228116e6f00316631043164caeb516358f38158ab62a155f3bce154661ab154374e014f566e3145f7d2214332865141ef2651419cbc61412badf13ea649a13e35251138ec9f9137204e1132c00b913104e3e12d11c2712ae819812ab254912a84d06127c0d191211f22111a2a764118ff68a11448ad510e8788e10409b260fbb5b380f74b3680eacb4e20e417f3f0e4076d70e3bbc5e0e24d1280de931140db4c1470d77857f0d3be56b0d2ca1b70d08577a0cee175b0ce3a1940cc041780c9921440c5fb4c2
  | 8, 2 => 0x242c3cd8241d945c2410105423f3ea9723cfd49523c969c623af8a2f237879ae2353ef8e23372a762325e120230adf9f2307ac9e2300b10122eca22922e9eb6b22d0bd6922ae0416226ff6e2225ac53f223bf66b2239d343221e814321cbe98421c9c5022147529c20ead85220d7c70520b115b5207c9eca203da2e6201dca421f8c092d1f6dcaa01f4f14e61ee4195c1eb12ddc1e35f3271e09e31c1e083b981e0782221df4b1791d90ce5d1d7eef7d1d43eb281d0dc18d1d068fc41cf87dfd1cd1a3d41c8006ca1c59441b1c0587e81bc10fb61bbb5a841bba68451bb8f3dd1b3864871adf64641a9fcc221a68275a1a67b98d1a3925431a0191af19ac1cc9
  | 8, 3 => 0x310c072830fae6fb30dc582130c4797b30270e303020a33c2fe0b9ca2fc44b4a2eb09cc82e76dd162e61ab732e402b722e06a5692da7f7322d7b367c2d4211c82d3476db2d0605d62ce5cc8a2ca5f3622c87e8562c7b3ab82c2ea6ad2bf09ce82b9cfffe2b8df1b82b3a2f9d2b00ede02af6f96c2af4fe912aedf6af2ac965be2a950ad32a6808182a2be57a29d4001429b4e674298bea7129860cfb295570fc2954703929120b7428ed15c028aa56f728a72e2828166d1d2813a7c127c86ce027928d5d27738537275e4f8b2759b559274ffa9b271ff69f2675dec52625bb4825ca34cb25b927b0255fe5c9251dd74624fd12b724e197352478b27c2471e88c
  | 8, 4 => 0x3b9177683b6c5e193b66303d3b38d1943a5fe96c3a5455dd3a38b3513a2d2dad3a17dd903a05752039f6b43839e9825539d9d4113987be443976f127396050563939be7b39126c7e388dcca5388c1fed384527ab37d8cd5637b3d72f37a329a037a253e13797dc02377b9f8e3751041d36eb919534d0a83334ce7dfc34b0a7fc34a00cf7347c5318347272a9345f2860345b5df9341c5afa340a3bd033fc92fb33e75136338d7836336c71be334f4752333e00b93316b08e32f9421c32f7e1ba32e1b0b032e1276332ce0f3132cb2fb332a2a9f7322c9c64321183ae3211652731e3fe8931e092cf31b3a4e731a832a4319a6640316c405d31695f9d314651d0
  | 8, 5 => 0x4747e3be472e7e7747283cfd46d85e884690d29146332378462b12df45c1b37545ac1755452200974510a4ff435ac1954341184b431eface42e35aba42e3220142dbd62342c705a142bd074f42a55cae424f224241d2ba7241a420be41a014604179bcf24112dc84410fe8db41015d3940c863e540c5c8ed40b0974a408cc3d14070ae34406c6b6f4058195240233f1b4020f0204003b0793fc26b603f1d96c23f1cb1063ed789053e9009083e75c25d3e4fc0b33e3944cd3daf50223d70ba303d43d3a53cb865853cab3b713c8c6c9d3c7b23013c5455663c369c323c34df3a3c184fef3c1289173c0c633c3bfdefc83bead0b03bdf20f43bb6621b3bae0abf
  | 8, 6 => 0x53f405c653cb4be3537264d15358d4d15351cf4e533f63ac533331dd52ec2ba852df7c0652d27e4552cf270752791923521d7e825200b96a51f7e0ff51f39fd251bc40eb519ed554517b26a4516d1ac9516c82995152bc355147c329514654295122e71350dcdb6f509dfff5502359955022823a4faac7224faa22814f7777b04f66692a4f3bf3b74ef289aa4ee2bc574eac42e24da98e344d4777d24d08f93a4cd27fc54c58b0ad4c45d5dd4bea13cf4b71b4164b351fe64aad6eae4a4f86e149e94c6949ca8b6549b3d4d6495f201049555fd04903f8d449037f754900857748bed9b248b221a548a9effc48938a1b48622768485f14ef4804d5fc475c30d8
  | 8, 7 => 0x60cf122960a608e660a20104607c8671601356f65fe79b045f9b69385f941f8d5f7d64a05f4728b05f3bbf1d5ee8150d5edbf8195eb2743b5dfabd505dfa4c645d918e7d5ce442d45c68973c5c547b085c3ff5205bcd77f65b7e9ad65b7769fd5b010d7c5ab618ce5ab113415aa291025a9be19e5a5e36e45a583a115a53c1d35a11183859ffe03c59fbe69559b1ef3759868d9859122a2e58bb519858808de45827217e58243a84580dde4e57edc10f57db691a5795098b5766865b5704611556f1b81f5695b8e05633740755b0186455a30019556eaaf45539458554b93f23549ad25f549420bb54730c9d546f16ef546ba13c543b020353fd039a53f6f418
  | 8, 8 => 0x6a6fc41c6a27a2076a0cf10a69edbb7d6998abfb692d72af691c4c0168fdbfec68f6bca168a3ec4868906bd467c29c5a677f1198672e5f96670c5de267082afa66e7c14d66b04bfd66a25c4a66a025b86636739165a7f1b465266fab652528ee6502caa064ea6c2564c26bc464b99d7b6462b50a644bc5616437c939643090c86410b2bd640412ce63f1bd7363dc6de263d4f62763c32e8063c2292f63b8310f63b6c33463adfcdd638bafba636ca9f06347fd20633a14946332ef67631ce29262f577cc62cdb43562a76eed6231f3bb6220bc206203ae7862024a236190b62a617824c86151ff546131a82e612d47b360fb2eb960e46fcf60d99f9b60d8ddd8
  | 8, 9 => 0x773e5d8b771d45f7769b9c9b757b427b751961a774ec57d0749859317469e82c743f0c2773fb28e3739f111e736897a97363f5347316620f72985292725e3fe3723fed65721f221d7212fac571c8d40d71c7b22471a5f2a171a5651771925a98718696437179741c715c1a07714f526b70f5dbfb70f3e5f970e0aa5870d44f52705ab8816f4ece2e6f3fc1816f2fff5a6f2c5a3f6f1918b96ed286146e0c18906dcb0d2d6db70c7b6d6f7c046d3f51516d1abf656cfcf5106cef759b6cacef1a6c89e82c6c0f35376bd1d05a6baab2a46b98395b6b8e49d56b6efd486b57cced6b165fc36aeaedb26ae8ba686ad983a46acca6106ac452016a8f7eed6a8d9155
  | 8, 10 => 0x833e0de88339980b82abde0181ff527c81f2489081dd16ed819c95a78193b2e780f3754e807e4b488077f7d080697ac6805f7c7480537a4580494b6a7fabefdb7f99ef7f7f4e8e7c7f2258ab7efbdaf17ef6c8f67e54807f7e2ce4147e2214977e18e06b7dfe730f7dec1d2a7dac4b4b7d7f986b7d51b0c97d5127667d458f287d27c8ce7d10b4f17ceecddf7ce5377a7ccece6f7c1837827c05a95d7bd2882e7b803d507b55b4627b493b557b1cf2827ae6790d7aae3446797bf145797593ea793ff9c278dbb979788a64f77859d3ef784884eb783cda6a783b872477ffad0777ea4f6177dded8477cfa2d277cd118577b7dfe2779f56d97796625a77623a57
  | 8, 11 => 0x8f8f8ee78f63c2f08ed411f98dae9ed48da4a0398da08ca58d89ffd38d7205bb8d363f1b8cb9acb98c91e9898c8dea528c85317c8c7af5e38c02962a8b4f7ecd8b4562e58b31208a8b0ee9708aab6e5f8a83d4e18a225a3f8a05908d8a00cbd889c08607896c31ce88e3b4d688c57589888972e98873cb31884897f5884555a28829c9218811fef187acb281877f784a8753a08e873a0ad886edc97886ed76cd86aff2b3866edea0865afeb9864bd7ce85f0f54b85cbfaf585b5c98c857d3b6285480ab08514c83384abef3184a2e5e68497328f848ab93c84677c8a84639289845d7ec6844c6c59842f0dc18427055183e2842f83a7478f839a5b0b835cdcbc
  | 8, 12 => 0x9b21212f9af4f1e39ae4f72e9adfc0409abcb7279a8aff769a7e89479a7ced2e99fc660d99b818a899a79b59999d6ed39982eaf0998160d8994f1a64994468d6993fb8ef98e7254598a5411d983eef029838f0c6981755e497fa38e197e25c9897b38d5d9793c34c97383e08972ac9ef97188d8f9614807696100360960fd34d95c6afa9956fbdb795341da3950f3b3b94ed0b5494c3cbe1944f7e2994468e6493c2b97093b96263938aff16934af00d92f25b8492e90303929ddc119299023c928bb8239276b2049275bb0c923cdc0f92168f8a9208561491aa61b59161bb3c915b0a6b90f3fe1890d52f44906cd1d19067db2a9035213a903509b78ffb3722
  | 8, 13 => 0xa73d9141a70358c4a6aacc1fa69e6a00a670b501a63c6279a50e5701a4c9dc0ca472c40ca4517c53a4432fc8a42c4252a3c24f95a36c5929a3577c22a315ebbba2f89961a2a63d0ca25e27d1a227ae5ca1f99f92a1f94084a1efe624a1d7e1fba1b2aec7a1649e54a0d2b4e7a0bf54d2a0a4390aa0926301a05d76a8a02d00bfa002903a9ff8b91f9ff6874a9fb5a3069f8186e09f7dda0a9f19213d9f161c089eff3b5c9ed41d539e62666b9e3c3a429e3bcc189e27089f9e0f73929d90fc569d5b89a39d43c23b9d40370f9d204e549cfae44c9cd4a2cb9ccc07609cb190d59c9d53ed9c8e39ce9c76cc119c2d8d1f9be095859b9ff7399b8041769b76bcab
  | 8, 14 => 0xb37fec85b36d96ebb340995cb3270dbab2f89cb5b249daa6b1eed1ecb1de8627b1da5124b17b00d7b1418643b0d076d1b0a205ccb06ee884b06ec013b06e6befb035bc26b0354eefb020f96faffc86dbafbc3e86afaa3173af6b4932af49d023af347d0eaf2bedffaee2f3eeae78da55ae50bd08ae219d89ae17a4f1adf24027ade15bcface9a0a9acdaeac8acbc1bf4aca85e22ac699761ac08488caba741d7aba5264aab9bab8fab887303ab66030cab5c56b6ab4651e4aab81ef7aaa63c4eaa81dcbcaa595a22aa14397aa9fa4a78a9e68176a963e5a7a92eeb01a90f95a8a874d702a85a4709a856acc2a84de9a8a82953faa78fea8da7412e11a740fcba
  | 8, 15 => 0xbf90143abf2edc2ebf100d5abec66fd8bea81983be8a94b9be71a00ebe0d633fbdf5ef6abde201dfbdd4b347bd87fe90bd0f9ed7bd013231bcf0c3dbbce2d9c6bc6a7a0dbc23e9e1bba33fefbb9df91bbb7ddf0abb60d124bb477f8abb3ae4b3bb354a2ebb2a57afbb2052a9bafdfe12bac8c868bac284faba1e7fb7ba0ef1d9b9e80642b9b91e99b9a7dc28b99c44dcb90bd2f0b909d4f7b8f31f33b8e4649cb8e1d0fcb8c595c8b8bf67a7b8777ed1b81f6c9eb7e8f329b7ca3328b7b85af0b7ae280bb73595dfb735207ab71feed7b7080ddfb6032389b5d464eeb5b1ac12b5303672b482eac9b47e50d6b44f9fd4b43b8b8cb42bd361b3ede505b381a6b7
  | 8, 16 => 0xcb30bcd3caee856bcaad4a3acaa1a423ca98b171ca40dfcbca0818b7c9fd13e2c9f2e714c9ca4098c99bcf93c95bff45c9351a77c8e7d80ac8cefa8cc8b6410cc8ab97f9c85258bcc7dbda26c7bd4eb2c710b930c7027fbac5c03c17c4f802ddc4f615b3c4eb4ad0c4e67227c4de855fc4ba2247c4b0145ac4abe8d1c48acafcc47e9c4fc476d9c7c4285bd0c404dde1c3f62800c3e7cb06c3dcf01bc3d7592cc3a2b42bc3645ed2c328bebec31187b3c2bcb9dbc29e5fdac2234f29c1fff3ebc1f11431c1d182e6c174a990c149ce2ac0efa638c089b454c0737a66c053e708c02b4a30c0285a94bffda745bff50283bfe9b94bbfe5cb00bfe0fc02bfa8576f
  | 8, 17 => 0xd84e36bed8327811d7a911f4d7a0ffbbd7852c68d73a36a7d6ce7d0ed6bd07fdd697600fd6011ce1d5efb305d5e99f61d5e4be76d5db65ebd5c621c1d5b97e78d556ae6ad537e7d6d511b8b5d477408fd4208965d405a20ed3a829acd3607d44d32d3fffd2cd5481d2be7d27d279f976d2781cf6d275a6bbd262e286d24735b6d2461d6ed1e2c1d5d1b141b7d1706509d127b6c5d0c31960d0b224b7d07e75c4d0362e71cffd0e34cfdf21a2cf6427dacf2a7924cf043061cf025c47cef68fb3ced11fdccea57d58ce9ded2ece2cc8fdce234b17cdc13dd4cd9e00d8cc9ff8cacc8d94e3cc868244cc53f43bcc0e228bcbda1862cbc6697ecb926da4cb3e456e
  | 8, 18 => 0xe478f815e4435d46e439958fe3e85e36e39b5ac4e396119de30425c2e2df2e6ae2d24b33e2a2ceeee24bfa0be1f58345e1adf2dee0afc56be0ae0758e084ee8ce059f63ee03f03e7e0152f3ae0009cf6dfdc89dbdf79e331de944f64de6312c3de545d02de3e3b59de2c994ede2a9d20ddcf75e4ddab8c32dda5b298dd9e25c3dd778287dd17c87bdcd90103dccb5f93dcb44a84dc957bb0dc887696dc724c46dbf056e6dbcb7fabdbc7e8b2dbb64e08dbaddc7bdbaa70badb975fd1db21a509daaed263da943fc1da905ee0da7f783fda6a469cda6730a7da41b0e6d9cab7a8d9bb1208d98f96bbd95d8adad93e8c61d92b03e7d90e440bd8ce4479d8b9f75f
  | 8, 19 => 0xeea9ec6ceea04ff0ee5c936bee4528b4ee2e2266ee1bda18edb29d47ed84b555ed71a877ed28ea7aecfa7975ecdd5995ec723957ec6d350cec5cb156ebb2ce38eb93ff64eb6f964feb391cdaeb2631ebeb1b118eeae0c1d8ea9e2ce3ea73f7f8ea6ea30aea3d7e83ea2a6018e9e891b9e93c20a5e919e897e8e80eabe8d369a0e8bb30b8e8ac9d5be89cf02be85aecb9e849cc8ce8160beee8081a6ee7dafdb8e7d3c92fe7d16286e7cae9a3e79cd046e74cba72e6e8fb92e6e7c04ee6e2a323e6e16d9be6ca4e6ce69177c2e66e16dbe65118bbe63c48d1e599c291e53efb9de51c0727e4dc7b0ce4d4cd9be4bf9bf8e4bda4a7e49f07f2e49264a9e491aff4
  | 8, 20 => 0xfc37445ffc280b05fc17ec32fbe1d7bdfbb4247afb60cfe1fb0a1c8ffaeb5780facf5030fab4de0bfa9f8650fa660d3ffa379c3afa2d26f0f97eb853f976364bf949de1cf9430052f9196d61f9034649f8e3b4b4f8bd02b2f8a07337f802b2b3f7c0f4dcf7b9b46cf7988980f606c43af5dff14ff5c1e1c3f57b8747f56b327ef5597891f544778af541f297f4babccef4b962fbf49da91ff419416bf410ce99f40d7125f3e69ccbf3adec85f39b6382f398bae2f34cd559f3380bdcf32e0685f2e325eaf2e13571f227466ef1fcaee5f1eac91bf1cbfa47f1578a1bf146191bf12580fbf0764fc6f04a7ac4f0446a86efd60c0ceee6c193eeb4bfaceeb3483f
  | 8, 21 => 0xfffe3a8affeb6acaffdb895bffccff60ff8b4189ff53bb8dff29201cff10122afef63af0fe6c91c6fe62c681fe5d9885fdfe216cfdf1af4ffda2f005fd9a9d90fd8c2e70fd79f870fcf578c6fc4a8ea8fc375eec
  | 9, 0 => 0xfc4a8ea8f9034649f7c0f4dce0009cf6ddcf75e4d5db65ebcf043061c8e7d80ac1fff3ebc1d182e6b8bf67a7af6b4932a1649e549ed41d5395c6afa98c85317c8aab6e5f807e4b48805f7c747c18378277cfa2d2757b427b6151ff5460d99f9b51bc40eb42e3220139d9d411388dcca529120b7428166d1d2675dec51c0587e8154374e006716fb1
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x530c4203621084098550080322a41005350d202c428a402c42108130840902e4540200
  | 5, 0 => 0x29a2054821080400a688360484202c8a90401952108080040882e544020600280205915008030aa010061540201002902000051440710a8900521082070020020e0050041e9a8690131084204c8a904018053480400a0080534c5202c2a90403944048172220103620c4203ca88040d9510081b22421010014d106c2a804000021041188421026014d201c2a804019110081800a6883654402060021a2054d4348080000001644402060010820580514806104210380084102c888040c0000000310a2900e5440206ca88040d4821081f1aa41000014c1030029a201805348058842102001481000028020188514804006208461540201
  | 5, 1 => 0xca88040d4040080f10a690065440206c2a804000021041300a6900c2084207c888040c002044169084103b108420400000000005204030aa4100650802008410840f951008180080083e4440206001082059510081b2a82101000841020029a20185500805884210200140107002802019110081b0aa0100e048420200290200000000269042103e3548200c2a804019510081a9042103e4440201c029a4039110081b00a6900e34842028410840f8550080300a69000000000200290200002104132a62102e45402000000000f85520800008608180084104caa184080050041f2a2010300000005001082040043440b0242102d2080206
  | 5, 2 => 0xca88040c005344180020083e5440206c8a90400c421081000000038014d106002a22000021040b0aa01000014c103
  | 6, 0 => 0xc0a084039430080c00a40800014810700108208000000071aa4100d0100203c2a804000031042000828830014d10000108206003004140000003800000050000000e0053441800a688021040202a6a1a4040051440400a408380000001c6a804050821081f2a42101e15482010020a20c0021041f1aa4100650c020300000000000000071aa4100654402060010820b9430480b286010180000001c429a403951008180042083801401070029a20c0050040b22a010000000005c029a4038051480000a68830010c104c818040600000006986210180148101801804060050040300a6900800000050000000800100418004208280140100
  | 6, 1 => 0x10820400000000000000100000006a0108406c421081000000000014d101001882060000001f2a20103310842050029a2040000000800a688100084104000000058d5208000000004001401070000000e0000002710a690080084104000000074821081c00a0080000841070008020200000010000000300084103001082080052041c0040882e1540201c6a90401451048029a869015208420700298207805348040086082530c42036210840800520400006008280084107621084080043441b0242100000000010000000400400408000000280000001c418a404005004040020083000841040028020400500409884210200000007
  | 6, 2 => 0xa01084040000002400a6880e214d20100000000000000240086081d30c4203000000098d21080800a0083e15402000000000e0000001800a0080000000090000000b85520800004208253100203601084060000001400a6880e35482000029020d4021080c004208131484202c6a80402000000171aa4100400402030000000a0000000c002008300084102c21924014c31080c00a0083b10842050021a2058d52080000a6880001401010029a20d8d41080b22a410000140101caa084040031042000a6883d3100203000000040000000320601018014d106ca9084060000000722201008000000300290200c421080f206090100140101
  | 6, 3 => 0x12000000240000003000c4105c02a2401942008040000004e54402060029a2020000001800a40830014d10200000012c42108100020083001001070000000a0000000b1aa410000108107ca88040d91100818008688121040203c429a4000053441a9a421010010c1030008020a005144068080101e40c0203ca20240a005344032a2010300148101c429a400003104200000003c34842020000000000000021884210200000005002902000000001c00a0080520842070000000a0050040400a008100000000a41084020021041000a008380148101000000014d324800000000280000008001082080021041000a208200000009
  | 6, 4 => 0x80053440000a6880e44402060028020ec42108100042082000841030000000400534408000000021040202002902018d5008040020080800841020008020c0000000000a008380000001000000100040041c002008300148106c818240000000000000000000084102ca908405885348070aa010000000004000822014c31080e1284100000401060008020e005004040042081d20842070008020cc421081000a688363540202420804068410080c00a6883a10402040000000c005144071aa0100b1084204a218840800500400000000364440201c8a804000010041d082010100000000c69084018831080e9042100e4540200
  | 6, 5 => 0xa410840340434808002008300000005c029a40591500800000000100000004c6a904000000000400000040010d102000000078053480400420820014d1070008020d8d2108080000002000000050000000b4d43480b1aa0101000c4104ca1004000053441e8086101801401070010820a00000008000000121040205001082050021080c00a6883800841050000000c0000001000a408052084201c2a804000043440800000028010d106a020040795410808002008300000004a69924000053441800a68830014d10162908404000000072a62102800c11000020a2020000000310a690063548201c2a8040194200804006488031084205
  | 6, 6 => 0xc69084038d41080b0aa410000084103621084094d31480800a008100084103000000120010041b10a2900001481010000000800500408002008300140101a690840400534400008688300040106a6a1a4040000001b2a82101000000060000000cc430080f20609000004010600000009913008040000000e014d200c4082400c42108132220100500842020000000c0000000b1aa01006214d2000000000b8053480b2a20103000801070021a20d8d0088080000003e5504203a02004060000001000a408000000004a01084058550080000000016214d200c2a004019430080c00a6880640c12010008020c00510410000000063484200
  | 6, 7 => 0xca9084059430080c00420810014c1030008020d0c21080c00000048014d101c029a402004004080080081635402010029020d8d5208000000000310842040010820e000000030aa010061109200c01924018053480800000028000000900000002005144032220100d00c0203000000000050040400a68810014d101000000040043040c00a0080405002030029a20d014008080000002d34842020010820f8053480800a6883310842030000000a000000200020083530c42030029a200c4210810000000480140101a69084040053441800a4083800c4104000000034821080710a690000000007a6200407855008071aa010000148100
  | 6, 8 => 0xa0200406005204180000001000841070020a20c001004198842101e3508200002182060053441800000006015120462108408002104100000003e1540200c2a8040195100818000000480000000000000040050040b2a20103310842030028a202000000000000002800000050000000a0053441a904210080000005a69084040021041000a4083b108420400000010005204040062880d3084203ca88040d8053480400a6881640c120000000003805348032a421010000000500000011854008032a2010363540200ca9084040050040c00a6880e15402000020a20d903048080020083c2080206000000014820081800000048014d100
  | 6, 9 => 0x29020380534804004208280000005a020040600000024002008363484202000000120053441b10a690000140100000000078d50080000a4083b10842058410840f8053480000a4080000841020029020000000014000000100108100c8a804000021040b00a890250040203621084080000000300649008014d1020028020f8552080300a690080000005c029a4019121080800a00810000000200000010c421081322a41006214d2010029a2040000001d082010250084202c6a9040000520418002008380104102a0a8040a00000014002008364440201c6a104019131081400a0083801001070021020f95100818004208200140102
  | 6, 10 => 0xa9842101d350d202a02004060040041c0042082e454c205c8180406005344040000004801481070000000c0053441e9042103e1500200000000018053480688621020014010500000002c830080f2a421010010d102c6a104019521080800a0081400842030000000400000004000000300140107c6a10400000000090820101e2151200a02004060021041290421038000000100100200000000029842101c34842020028020e0000000000a00808014d1000029020e0000000000a6081e014d202a8a0240000000016886210200000000a0a8040a00008410000000380148106c029a401482008180042082c3084203
  | 6, 11 => 0x621084080031440400a408060484205a61084078d5208068a2090063540201a02004060050041c0000002800000060000000d4821081e8042101e5504202000000080052040000a688300000004c029a402000000100000002530c4203c2a80400812008000000002b10842030028020f0541080800420828014810600108209903048080020083644842030029a20c0000002310a69000000000000298206005104129a4210100000000a618840600000018000000463540202c029a400001004180042083e1540201a410040cc42108130aa0100310842040029a20501400800000000080000006000000040053441f0a80100430c4203
  | 6, 12 => 0x18d52080400a00800014d107a410840e0020041c0000000e35482010000000a8410081300a6900001441040029a202000000128080101e014d200a69084050140080000a608180000004c2a80402c421080c002008300000001a41084034040080f00a690080148107000000080000001400a40800004010600280204c421081000000008014d1060008020d01400800000000000000004a6a1a40400000000000000031084203c8a90400841008140020083000000050008020e0053440400a00838010d1020020020e001004180084083c0500201c4a004060000001800a008380000005a610840600000014004208280040106
  | 6, 13 => 0xa021a4040010041d0820101e54402060020020f915208000000000e2540203000000039030080d082010152084207c6a80401094208018842102000000050029a20e0052040698621018014d1060021a20c0020041800000025350d202c2a80400002104080000000520842010029a2000021040400a408331084205000000060000001c004208380140101002982074010080c00a4083415042020021a204003104200042082644c4205000000130c31080c0000002d00c0203c029a402000000080040083d01002030028020400310420006288080140107002902000052041b2a4210165484203a01084040021041000a688352084201
  | 6, 14 => 0xc029a40200000002806210180000002000000080010041c0000000b14842020028020e0000001800a00818000000200000004001004180080882800c4104000000018d52080200421018014810600290200c42108130aa010000000009ca202407912108040000001000000040029a20d4d324800000000480140100a020040748210804000000480000005c090840a005004040000001e014d20280a004000000001e9862101a104020500108208002104140020083000000060000000e0000001c0000002654c5200caa0840400000013224210063548200ca88040a0000000800a688080040106a61884060050041f202090000000001
  | 6, 15 => 0x8000000150040203a21884080050040c008608180080107c029a40200000004006208280000009002802014d210808008408380000004a01804060000001710a2900000841030010820a0050041c00a6880e0151204
  | 7, 0 => 0x2982078853480000000008000000600180206000000068042101654842020021a2048410080c00a00800010110500290200000000100000003634842010000000a0000001f2860101800c4104001822020003840c00a2082000000050010020e0030040c00848800000000400290202000000180080081800000010000000e0000000c000908100148101002902000004840c000508000000008002902000041440400000000000000700208204001004180086081800000020021a2000000001b1aa41008014d1000029020c0031040e1862101800000040000000e0000000800a00808014810600000000c421081400a688080000001
  | 7, 1 => 0x108206005004058842102800c110080a004000010040400868810010d102000000060030041000820810014d1010000000400500408004208200000006001882060020041800000008000000200000010000000140000002800000050029a20c0031041000090818010d1060028020600210408000000480140102002802000021040c0000004801011000000000c00000004000708000080107c8182404000584100000004801001030000000e0001840800a40838004010600000002005344000042082800000000028220a0000000000000038010d1020000000f4c21080c000b080001011010000000d0140080c000908000148100
  | 7, 2 => 0x29a200005344180020080800000090000000c0000002618621018010d1020000000c000000000001081000801000002c208000000240009080000c4104002802054c21080c004208380000001001082060000001c000000180000003000000028410080800400800014d102000802034d21080800620820000000862108406000000180040081800000080029a20000000018000000080148107c818240400000008000000000040106000000100051041000a008180012105c021a4020005841400a00808010110000000010000000180042081001481000000000c00000014000b081800000000002c20800104400006208280000007
  | 7, 3 => 0x108206000000180086883000841040000000a0000001c000000300002103c89084060050040c00000048014d106000802020052041c0000000001041010010820e0000000c00000038000a10200000010000000180062881001401000000000a0000001c00a688080084104001802060000002000000038014510000000004005204180042082000c110000000013805448100000000e014d2010000000400210410000000400000004c8182402005344080000003405002000000c2020000840c000000280148101002982078d52080000a00800008010100000004000000180000001001401000000001200000008000000300000005
  | 7, 4 => 0x40050041c0042082800000006210840a000000080000000501002020029020e00008404008288300084102000000020021041000a0080000000040000000c0000001c000000380104103a41084020053040c00a6880000801060021a20c0032041000a00800010d1000029a201952108080062082000000000018020a0000000c00a2880000000000018a2000000840400a288000000008000000080040440c0000003640c120000108205804348080000002800000080029a20400404408000508100000006001002040000002400a008021040204621084060031040c00a0081801481010028020600000004000000300000008
  | 7, 5 => 0x8000000110820101000021050002c20a0040040c00000040000000200000012000000180003080800000080000000c0000001c00620818014c1030029a20c00000000000908080000005601084079532081000420818014c10442080408000284100000000800000070000c2000020040000a60818014d10000000010000000100000003800000030010820a0053041328809020014d106000000060000001c008208100006103000242060000002000a008180000007000000100000001400800800000000500000006005204040000003000000000029a2000002840800a0080801451000010820600414400006208180012103
  | 7, 6 => 0x1200310410000000380000007000000038853480282a01020014d101000802094c40080c000000200148100000000040053441c00000048000610400202200000384100000004000000010019220180534804000000300000006000000000021041400a4080535002020000000c00000018008208180000004000000078d5008080000003d00c4203002802040000001000a408300000009002022060021041c00608800014d1000029a20400000018000508080108106001082040002840000a8880000000000010820a0053041000000030010d102000000100004840c004208180000000002a220a00504410004208000144105
  | 7, 7 => 0x12005104140000000000000040000000e0043040c008208100012100c4a004040000001800070808014c103001882080050041000a4080000000080010820a005004000000003000000050008020d404348080080081800401060019020b0140080400420828001610100000002002104131aa010080000007000242040000841400000010010d10000290202005104100000001000841050000000c0020040000000038014c10300290200004204180000003800021020000000e004204000003080000000060000000c0043441c00090800014d10200000012000000180000003000000030028020000210410000000300000004
  | 7, 8 => 0x10820e000000180000003000401000000001000000020000000350540205002002040000000800010820000000700000012005204000001080000000010000000c00000000000000280084101000000120050040c0040080800061030029a2000042040c0001080000000000010820a0050040000000000014c1050000000c003144040005082800c9102000000118d50080000a40800014d1010000420a00520404004208280140103000000020010041c00a00810000a1040029020e0000002000000030014810080a004040000001e02801008010d10000280200000000000062081800801000029a20400210414000508000000009
  | 7, 9 => 0x2802000010041c00a0081000021000000000e0010040400000020014d102002002048410080800868800001210200000010000184100042082e40c12020029020e000000210820101801401000029a2000000001c000000400140104000000000000000c000b08180084107000000080052040202801010014d102c818240000500404004208280000005002982060000000000000040008010700000006004204180007082800841030000c20a00000010006008280000001001082060053040c000000280000009000000060000001800a6880000000060001c208000284040082081800000020028020400534408008688300084103
  | 7, 10 => 0x1082060000000c000000380140103000000080041040800a88806214d201002902018d42080000a0081d00842030029020e0053440400a0080800121000000000c0010040c00000008000000800298206002104100060881000000060000000200300414000000300000000a61084060000001c00a6881530c42030028020600410408000708080000009000000000000001400a0080001481000000000e00200400000000180151104c81824014c31080c0000002800801000029a2000053040c00a00818000000600024202000000040000003800161010008020c005004040020083000000010029a20c00058410008208180140101
  | 7, 11 => 0x29a20400000010004208165101204621084074c31080c00648800001210300210200000000100086081800000060029a20200210408002008300000007000242060053440400a68830014d100caa0840400534408000908000000006001822040000002000a408080012105a0a804080053441800000000000000200000004000000100040080800000070029a20185400800008088080100107001082020000840c00a688300148107000000020053440400a6081800841050029a20c0000000400420828000000900000012002004140000001310c02030028020e000000140000004800000010028a2000000002400a688300040106
  | 7, 12 => 0x1082030140080c0086883001401010002c20600424408000000100100107002022000043440000a608200000004000000040050040c00000008000000200000000000000240000000800801000000001000000009082010100040101001882060000000b2060901000000030000000a003104100000000800841030000000200434400000000100101102000000040000000c00a8882000c1101000000080001840c004208180016104a01084060053440400000000010010200290200002104080001082800000030029a204004044080000002800000030010020000008404000000080000003c6a904020053440000a008380145100
  | 7, 13 => 0x2420a000584140000003800841030028a2000000001000a008380000008000000020050040508201010014d1020008020c0000001800000008000a104c429a40000500404000b0820014d10700004204002104080000003800841010000000a0031040c0000002000000000008020c0000001400a6881000000040028020e0000001800a6880000c510000210206000084000000000000000020029820600000020000000400100103001822000053440800200830000a10400000002000000000000003800061010000000e0043040c0080882000000080000000c00100418000000080002102001082080010041c00a208200144104
  | 7, 14 => 0xc0053041000a4083000841040000000a0020040c0000003800000090008020200534418000000400140107002902080005840a8042101800401060000c20400000014006208200000006ca9084060040040c00050828014d1010008020c00520404000908063540200001002080010040000000048010d1020029a204000000200009082000401070001c200000484000086081800c1102002082040000001c0000003800000060000000000000000000000100000009002802060000001c00000020000000700188210000000200064081801481000001c208000584000042080800021000008020c000000180086883e3540202
  | 7, 15 => 0x29020e000000040000004001001030008020f8d40080800000008000e1040008020c0042040c000708000040100000242060032440800a0081000000010000000e002104080007080405002030001c20a0000000800a68838010d1070029020c000000240000002800000060029a2020000000f00a6901000000060002c2008410080c0000004310842040029820600434408000000280012103c09084060052041f0242102b10c0203000000020000000400a6883801481050000000000434400002088000000008000000120000000000a00800000000100280202000000200000001000161040029020000304400006208200000001
  | 7, 16 => 0x420000048408000000380000008002002010021080800000048010d1000002c208000000140080080000c4103000242000000001c008488100000005a41084020000000400a6880001081030029020e0043441c000000380040107a02004060053040c00000020010810700280204000000200086881644c4205000242040051041000000000014d107001882080021040c00400808014c1030000c2000000000300a69008014d102000000000000001c004208180000005ca908406000000040000003000401050000000c0000002400000008014010300000006005444140084880000811000000000e00000018000000200144104
  | 7, 17 => 0x108208000084000000000000000030000000c00000018004008280148104002082000053441800a4080000c4104002002040004841400000000000a100000000080004840000200830000e10100290202004204080042082650c0203000242040050040c000000400084104000042060010041800a6081e51012050002c20380534800006008180000005002802040020040000a008280084102001902060000001000a4080000000090000000a00000027206090000000003002802020053040c004208280000002420804080000001c00000038014010080a004000000002000a4080310842040000001000534408000000280100103
  | 7, 18 => 0xc6a904000052041c00090810014d1000000000c0050040800a40830000000462108409895008140000002800161000029a20c0000001b2a421018010110000000002000000080020083405002020029a20d01400804000000200000004000000100000001c00050818000a105000000060000001c000508000000005002802000000001800a40800010c1030029020e00000020000000380000001002002060000001800a60818014c10300000000005344080001081800401060000000c005004080000003000000050002c2094040080c00a0083800841040000001000000010000000400000008002002060042040800000008014c103
  | 7, 19 => 0xcaa084020040040c00a688380140103000000040021041c004208280000004001882060050041e028010143484202002022080043440000420810014010300024200002104080000002000841020000000c000484080001080000000080000000a0010041712801010000e10300000000000000072a40102000000000001420800038408002008200000002002802060000000c00a6081800061030021a204000000140000003800000070021020e0000000c0009081801451000029a20c0000001c0000004800000010000000b8d52080000090800000000700000006c42108140000000801481010000000c0000001400a688080144105
  | 7, 20 => 0x21a204002104080000003001481060000000a004044000000000000000060010820a00000014000b08200000000000000100000000800090808001210180a0040200000008004208280140103000000080043440800000030000000100298206000000200080081801081060029a204002104080000003500842030008020600534408000000080000007002002060053040c000000100084107000802040010041800000040001210100000003443108100000003800000020029a20c0000001800800818014010300290202000000200060081800841020029a2000040440a9862101801001030021a20400210408002008280148100
  | 7, 21 => 0xe0000001800a6081800000070000420800000000000000380000004a02184060000000c0000003405002000000001000500400000000000000008000000080000000000a408080000002000042060000002000000028000000600000010001004171aa01000010d10100182204841008080000000001401010010820400500404000908000000009000042080042440000a68838008410400108204000000180001081800000020028020e000000040000001000000030029020000000009884210180148101000000040050040c00808800014c10300182200002104080062082801451000010820400210410000b08280000005
  | 7, 22 => 0x29020000200400000000400000006000000020021040c0000001e214d2010000000a000000040000001800c41050029a2040040040800a0081001401020028020a0000840c000000000084103000000120021040800a008100000003002902020021040c00420820014810100000010002104080000002800c4104000242040000001800000030014d10000280204000000240000002000021020028a2000040040800a0082000000060021220400048400000000180140100a0108404002104080000000800c4103000000120042040000000040000000600000012005344180042081800841020000001200000018002008080002100
  | 7, 23 => 0x42040000001c00000038010010300108206000184080080081800000020000000c0053440000420818008410400108204002104140000003000000080000000200000018000000100000009002902000010041c0000000000c81040001c2000000000300a690000000009002a22080010041c008008180140100001082040043040c00628810014c1030029a200000000080003081000161000020020400000014000000400084102000000100000001800a008180000009000000000021041000a6880800000080029a2020000000000050806014d202000000020000000a82a0102001481070000000a000000180000000e014d201
  | 7, 24 => 0xa002104100003080800000000000000e000000240000004800000000001420200018408000000000084102002a2208005204031a42100000161050029a204005204040000003800000010000000c002104080001081800000080000000b9030480000a008080000000001082040052041000a6081800841070029a2040053440800a0081800c110200004200000484032a421018010c1030000000000434404004208200140101000000120000840800a00818008410500108204000084040000003000021000010820400210404000000300000003002802000042040400a6881000000090029a20400000018000000180000007
  | 7, 25 => 0x12000000232a421010014d102000000060053040c0009080000000010000000e0053040c00a00838014010200080202000000140060082000000000000000200534408000000280000002000000100053440400a408380000005002902000050041c004208200000001002802060000002000a688000000001002982060005841000a0082210402040020020000000010000000100000006000000120000000c0000003001051000000c2080000001800a20820010d102000042040000001c004208280000004002a220a0052040700a6900000000080000000200000020004208100040106000000100032040c00a208200000003
  | 7, 26 => 0x28020484100810004208280000004000042020000001000a0080000c11000008020c0031041000010828000000800108208005344080000002001481000000000cc421081000a4080320c02030000000e005344080000004000000010000000a0042040c00000040008410400108206005204000000000001401020000000c0021040800a0080001401070029a200005204000000002000c810400000006000000100009081635402020000001390304804000000280100103000000119030480000000038000000100218206000000180005081800841040000000200000024000b082000c0104000000040021040400a688080040102
  | 7, 27 => 0x28a2000000001000a408000000002001002060000000400070810014c10580a004000000001400a688100000004002802000000001c00a60818000a1010002c2040021040800800818014c1040028020200310410000508200148107002902020053441800a6883800c41040000000c00000008004208100000008002982060050040c000000100000005000000080005841000000040004010600210204000000240000003000000080010820e000000200064081801481000001c2060000000000000038010810000000002003204140000004c050020000000002005344080001082800000080002c20a00534418000108200000007
  | 7, 28 => 0x6000000220042101801081020029a204003104150820102800841020028020e0005841000a4082000000060029a200c421080f28401000014d1020000000c000000080042082000000020010820400038410000000480000004000000120032040c0007081001481070000000e000000080000002800841040008020c00008400004208200006105002a22099420080400a68810010d10080a004020000002400a688000084102000000120053441c0000002001481000000000f915308140000004000161020028020e0050040c00a00818014010300280206000000000003082000000060000000c00200408004208100084105
  | 7, 29 => 0x60000000c0001080000000060029820b40210808008008180084105c429a4000021040c00a00810000e1010001c20000000020008408300000006000000040043040c00000000000e102c6a904020002840c006008180000006000000134150081000a6880000161010028020e0005840000000000000000000108202000000040000002801401070029a202000000240000000000801000029020000100418000000021040205000000000031040c0042082800c1100000000060000000800000010000000100210200004004040000002000841020029020c0000001000000038000e1050000000c00000020000000280080101
  | 7, 30 => 0x14208004144080000004800000050000000e0001840000000020000000600000010005204000000002e40c1201ca20240b8d5008040042082635482000000000c000584000000004000000030018a2058d50080310a690000000002000000038053480000000020000e103621084080053440400a68838000a1050000000e0040440c000000180000004000000000000001c0000003001511040010820a0021040c00a4080001001000021a202002104100009082001401030008020c0031041400a008380140101ca2024080000001c000000163548200001082060050041c00200808008410300024200000000200001082000c1102
  | 7, 31 => 0x8020c0021041000000018015110500190206005344040000001801401020000000e0000001c000000100012101000802080000001908201018014d1070021a20200420403206090080100103002802020021041400a6880000000000001c2000043040c0000001000000040029a2054d21080800420810000000600108206005204000080081e40c12010001c20a0030440800a0082800021000000000200210410000b08000000006000000060000002000a00800014d1070010820a000000080001080000000074208040a0004840800a6883801451000000000a0000000c0080080000000070002c20a00210400004208080140102
  | 7, 32 => 0x29a2020000000c0060880800841040000000a0000002400090820014c103c8908404003104100007080800000060000000e0052040000010820010510000024204005004040042082634022020021020000000018000000300084104002082040000002000a6883000000040002c2020000000800a408300000002002802020053440800420828008410300280200001004180042082801411050000001000210408008688300000007a4108402000000100001082000c9101000000040000001000a4080000000030000c2000042040800000008000000900000002000000180000003800000070021a2040010041c00a408300000004
  | 7, 33 => 0x4208040a005204000042082000000020000000e00000010000000200002104a0108404000000180000004800841020000c208005204100000000800000060000001000000018004208200000004000802060000841400a4083000841010000000e0050040c00200830000a1030000001000534408000000300000000420804060000841400a6880e3484202000000100050040f1aa0100000c81050018020600008404000308200000009000000100053040c00200838001210500000006001004180005080001401070010820400000024000000180002102000000040000001800a40830010d100000000000053440000000040010c103
  | 7, 34 => 0x10820e004344080042081001011020000001200210408000000380140100002802060052040000000048010010000100205944048100000000800000030000c2080042041800a0080801481060020a204003204140040083d05402050008020c0053441c0042081001001070001c2040020041c00a688000006105000802040000000a806010180000008002082020000840000800818000e1030000000f4821080400a688080000006002982060002841400a6880e4402203c429a40200000020004208200080107c6a904020004840000a68808000000486108406003004140000004801401030000000000520400006208200000004
  | 7, 35 => 0x210200000000200000003000000080028020e005004000000002001001020000420a0032440000000020000a1020008020e0050040d08201018014d1020000000e00500400008088100000007a6188406000000040000004801401010029020000000008000000180016105000042040021040e9a42101001411050010820a0052040000840800014010100080206005044100020081800000040001c20a000000000000003000401040021a20400008400008008180000001000000100021041000a0082801451000000000c00000020000000300084107a21884080000002400808828010410000000010002104131aa010080000001
  | 7, 36 => 0x29a204000000000000004000841040029a20200304400000000380000006000000020000000000a6081e35482000002c20a00500400000000100000008000000000053440800a0081530c42030018820b805348080000000800000050000000c0021041400a0080001041030000000000000014006088100140107000242020053041400000030014d1000029020a000000080000004000161040000000c0031041000a688080000006001082000002840000a68810000210000200206000000180000000000401020000000600200418006008180000009000000040000001000a408080000003c6a084040030040c00a408380000006
  | 7, 37 => 0x4202000000240000004001011040000000400510410006088000080101c6a804020050040000000038000000700280206005204000000004000000000000000800324400000000200108100000000040000001c00800818014010380a00406005204072a421010014d1020029a20c000000100000000800000020000000a0050041c0000004c05002030021a2000000002400a68838014d1000010820a00210404002008300002103c890840600210414000000480000007002802000000840c000108280084105000000100050041c0000001000c11020029a200003004100086883801401030000000e0050040c000508000000000
  | 7, 38 => 0x29a20000520400000000080002102a41084020000002000000040014d1070000000a0040040c000000000140101000000080000000000000020000a10000024206000000140000004801401070000000c002004100084880800000060021a2020000002000a68830004010600290200c42108100000002000000040000000e0000002000a6880000401070021a204000000180082081801411040000c20600018414000000380000002002022000053440000a608180012104000000080000000400a68838014010000108208001004040020083000401010000000c0004840c00a8880000c5100000000100000001c008088100084105
  | 7, 39 => 0x2c2080053441e802010180108100002902020041040c0060081800000030010820600534404000000300000007000000020042041c00000036014d201000000060000001b00a6900001401030000000a0000000800a6880000841050000000a000000140000001000000000000000e0000002400a408000140101000000080000000400a68810000000200000002000484100042082800000000000000a00000018000908080084103000242060000000800a6883800841040028820a00000020000b081800c110000000000000000200042081d34842020000000e0010041c0042082000000000000000e00008400006008280000008
  | 7, 40 => 0x53441800a0081801481010000000e00000018000000000151104000000100005841710a6900801001030000000c0053441c0000000e34842020000000200000018000508000000008000142060031041000a008231084205000000040041440800a008000000000
  | 8, 0 => 0x108204000000180000000000801030000000e0000002400000030000e1030000000c00000008000000200084104000242060000001800090810014410400000010001004100000003000c41040000000c0000000000a0080000121000000000a000184080001080800000000000000e0052041000000038000000600000002000000180000000800841020000000a0000000400000040000a10300000006002004000000003000000030000000c0052040400800808000000800000004004004000000003800000000001c206000084080000002000000000002c2080000000000000010000e1030000c20400018404000000100000000
  | 8, 1 => 0x100000001c000000000000009000000060050040c0000003001041010020220a0004840000a08828014c1030020020600000000000b082000c11000000000c000000140001082000000010000000c0000000c0000000800401000000000e003104140000000800000020000000e000000240005081800000090021a200003104100000002001481050029a2000000001c000b080000000010000000c00000000000000280000000000000060042040c0000003000000000000000e000084000000001800c01040000000c0000840c00030808000000100000004000000180000003800000040000000200048400000b08280084102
  | 8, 2 => 0x8020400000000000000100012100001802080000000000840808008410200000010000000080000001801401030000000c000184000000003800000000002c20400000004000000100100102002002020031040c0000000000000010000000c002104100000000001081030000000c0000000400000030000000700000004000000180000003001441040000c204002004080000001000000070000000200400404000708100002101000000000000001800010800000000600000002000184100000001000000040000000c0000000c000b080800000050000000c000000180009081800000030000000e0000002400a008180140104
  | 8, 3 => 0x40032040c00600828000000200004200000000200040080000161000021a202005204000000003000c01050000000c0041040800000018000000400024204000484040000001800000010000001000058410000b0828014410500200204000000000000000801011030000000c000000000000001000000020001c2020054441000820800000000700202206000000200005080800000010028820a00000010000b0808000000300000000000000000000001800000070000000c0000000000000018014010500000008004204040000001800000000000001000048404004208100080102000000000000001c000708100000003
  | 8, 4 => 0x1c2040041040c000000100000000000000000042040800090808014c104002a22080020041000050820001610200000002000584140000003000121040000000000000008000000180012100000042020043040c00030810014010400014206000000040000000000000000002c20a0000001400000010000210000108202000000080000000000000000000000e00048408008088180002104000000000000000c0084081000c8104000000020000000c00000020010d101000000120000001c000000380144104000000080000001c00000040000000100280206000000180000001800000060008020800038400000108100000006
  | 8, 5 => 0x200100410000000200002104000000080000001400640820000000800188208000184100000003000000040000000c00000018008088180000003000000040042040000840808000a1020000000800210404006008180000001002802020000001c0009080001401000000000c0053040c0080081800000030000000200000018006008180000003002002040003841000000000010d10000000010000084100000000000000020000000a00100410000708180000007002a22080041040c000108100002101001082040000000c000000300000002000000000000001c0000000000000020000000600000004000000100000006
  | 8, 6 => 0xc202000000180000002000121030001c200000000000000001000161020001c2080021041400000010000000900000012004044000000000800021040000000400100414000000000108102000000060000000c0080081800c81040018820600434408000000100000002001822020000001000608800000000800004200005204100060082001081000000c20000000018000000000000008000142080000000400000008014d1010029a20000048408006008180012103000000020031040c0000001000000080000000a000584100009081800000060000000c0000001800000000000a1010010820800544410004208000000007
  | 8, 7 => 0x500408000000100002100000000060000000800000000000000600108208005104140042080800000000000420a000000180007082000000010000000c003204140000002800000010028020200000018000000300000009000042060001841000a40800000000700200200000000040000001800c810300000004000000000000004000000040000000400000008000000080040100000000120053041000000038000a1040001c200000000140000000000000030000000800000014000b08000000002002802060021041400400810000a1000020820600038408000000000000006000042080010041400a888280040100
  | 8, 8 => 0x210204000584100000004000841050001c20a004104000040080800000040028220800000008000000000006105000242000000000400000018000e10300000008005344040000003001011040000000e00000008000308280000003000802060021040c000000080000000000000000000000c0000004801041010000000600000008000000400100102000000100052040400a6082800000000008020600400404000508280000003000000080000001800000020000000000024200000000240000000800121030000000a0000000c0009082000000010000420a000000040086081800841050001420600000004000000000104101
  | 8, 9 => 0xc206005344000000003800000030000000a0000840000868810000000300108200000000180000001000000010000000800000004000000400000007000042060000000400000010010c103000242020005841000808810000a1030020220200000004002008280012100002902020000840c00800808000e101000000040000000c0042081800c11010002c20200000000000000200040103000000080041040000000038010110100000010000000140060081800000060010820a000000000000001000000070000420600000000000000000000003000000060032040c0060880800000020000000a00400408000000000000001
  | 8, 10 => 0x208202000000000040082800161000000000400000018008688080006103000142000000000800090808000000000000002000000080000000801401040018020800000014000000380140103002082020000001c000108100000004001082060000840400000038000000600000004000000040000000800c0103000000080000000c00000038004010300000006000000040042081801411040021a204000000180001081801081000000c20000000000008088200000002001882080000001c0003081801041030000000e000000240040082000000010000000000000004000000000148100002002000003840c000908200000006
  | 8, 11 => 0xe000000000062082000000010000000600000020000000400148104000000000010040400000030001210100000000001004040000000000000040000000400008404000508100000004000000020000840c000508080100103000000040000000c00000020000000600004204004344000000001000161040010020200210404000000300000004000000100005841000a0882000000080000000200000018004208180000002000242060000001c0000003000000050010020a00008408000108080012105002022080000001c000000100000008000000040010040000840808000a1020000000400038400000000100104102
  | 8, 12 => 0x2c20800000008000000000100102000000060000001800a408280000008000042080000840400000020010010000208200000000240000001000c4105000042000050040000a208200000002002102000000002000000030014810500000004000000080005080800000030000000c000000100000003800000010000000800000004004208180000007000000000020040c0000003000000090002c20600000000000000380000009000000060000001000000020010d1020000000c0005840c0060082000000060000000c00008400000b082801081010000000200048408000908080006103002a220800000018000000180101103
  | 8, 13 => 0xe0000001c0000003800c01030000000600058410000908180000001000000100000000000a2082800000000002420600000000000000180000006000000000000000c00000010000a1020000000c005004040000002000841030000000000000010008008080000006000802060040440c0000002000000020000c2020000000c0005082000000000000000c000000080040081800000000000000c0000000000000020014810000000006004004000005080000c0104000000020000001c0000003800000040002420000000004000b08180000004000000100000000c0000003000000060018820a00000014000000100000005
  | 8, 14 => 0x29a20400000014004208000101102002022020041040c0000003000801000002c20a000000180000000800c1102000000060000000800000010001210300004208000000080040080800000070000000e000000040000001800121030000000c0050040400868800000000600000004000000200000004000801030000420600000000004208100000001001882060000000c0000000000401020002c20600000024002008080000004001882060000000400000000000000100218206004344000000000001081030020220000000010000000300140102000000020000000c000000080140104000000080000000c002008080000000
  | 8, 15 => 0x200018408000308080012102002102000000001c0003080000000000000000400500410006088080000001000802000000001800090818000e1010001c200003104140000000800000000000000e000000080000000000161010000000a000284080000003800000080000c202000584000084080001011020000c2000000001800000008014d1010000000400544410004208180002102000000000000840400000000000210000000004000000040042080000c1102000000000030040c00a40808000000600108208005004000020082000c41030000420400000008000108080000008000000080001840c000108000000003
  | 8, 16 => 0x5004140000004800000010029a2040000001000a4080000000000020020000000008004008080006104000242000000000800a6082000000000000000e0050041400868808014c1050000000c0040440000000010000000600000008000000180000004801041020000000c00410404006088000000002000142000000001c000000480000000001082040000001c0000004800000010000000a0000000400840818000210400080204000084100042082000000020000000200000004000000300000006000802080020040000a688000000005002022020000001800000028000a100000000040000000c000908180000007
  | 8, 17 => 0x200000018000708080108101001902080000840c00400808000000800000002000584040000003800000040000000c00000000000000300000006000000100000000400000038000610400108202002004100000000000121040000000c0000001c000000080000003000000060004840800000040001210100208200004104040040081800000060000000c00000004000000100000006000000000000000000000038001610300000006000000040000002801411040000000c0003841000a88820000210400108208002104140000001801011040000000c000000240000002800121000000000600410408000000100000004
  | 8, 18 => 0x12000084000007082000000000029a20400210400000b082001041020000000c000084140000000000c8105000000040004840c00a208200000003000000060000001c0003082800000020000000a0004840400000020014c104000000060000001c0005082000000010000000400000008004008000000007000142020000001800000010008410200100204000000040000001001401000001c2020053040c0042081801001030000000c00000024000000200000003000000120010040c00000038014c1030020020600058408000000000000006000000120000001c000908100084104002802040000000c000000400000000
  | 8, 19 => 0x1c20a00048404004208100016104000000020001840c00000008000000100202200001004080020080800000040000000600000004000000300012102000242020053041400050828000000300182200000000100000000001081000000000200018400000000480000007002902080000001000808800014c1050000000c000000080005082800000020018820600038400000000380000001001822040000840c000000100000000000242020000001800840818014d10000100208000000180060880000161000002420000048410000000100002105000000000021041400a608180000008000000020000000c0000001800c8105
  | 8, 20 => 0x140000004001041020000000c0000000400400818010c103000000100002840c00000000000210200004202001004040060081800000070000000600400400000000400000002000000080005840c000000000000005000000000004840000a08820000210300000010000000000000001800000060000000200210408008088200002103000000020000000c000000200040102001902060000001c00000010000210500200206000000080000002000841010010820600000020000000200080104002102040000000400090820000e10500004200000484080005080000000070000000000000008000000280000006
  | 8, 21 => 0x400000008005344040060082800801000000000000000000000108180000001000000080032040c000000280000004002082000010040c000000300000002001882080004841400000000010c103
  | 9, 0 => 0x200000000000000080000002000000000000000200000008000000100000001000000000000000c000000280000003000000080000000000000020000000200000002000000040000002000000030000000200000000000000180000003000000060000000c0000002800000000000000a00000010000000080000004
  | _, _ => 0
def widthAt : Nat → Nat
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def NN : Nat → Nat
  | 4 => 58
  | 5 => 211
  | 6 => 386
  | 7 => 729
  | 8 => 348
  | 9 => 27
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 9
  | 5 => 140
  | 6 => 983
  | 7 => 2587
  | 8 => 1365
  | 9 => 34
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 8), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 8), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 8), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 8), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 8), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 8), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 7), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 7), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 6), (Restriction24.dom, Restriction24.roots, Restriction24.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 373, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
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
private theorem tagChecked_240 : ∀ i, 240 ≤ i → i < 252 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_252 : ∀ i, 252 ≤ i → i < 264 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_264 : ∀ i, 264 ≤ i → i < 276 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_276 : ∀ i, 276 ≤ i → i < 288 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_288 : ∀ i, 288 ≤ i → i < 300 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_300 : ∀ i, 300 ≤ i → i < 312 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_312 : ∀ i, 312 ≤ i → i < 324 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_324 : ∀ i, 324 ≤ i → i < 336 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_336 : ∀ i, 336 ≤ i → i < 348 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_348 : ∀ i, 348 ≤ i → i < 360 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_360 : ∀ i, 360 ≤ i → i < 372 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_372 : ∀ i, 372 ≤ i → i < 373 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 1 372 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 373 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36)) (range_split (range_split tagChecked_48 tagChecked_60) (range_split tagChecked_72 tagChecked_84))) (range_split (range_split (range_split tagChecked_96 tagChecked_108) (range_split tagChecked_120 tagChecked_132)) (range_split (range_split tagChecked_144 tagChecked_156) (range_split tagChecked_168 tagChecked_180)))) (range_split (range_split (range_split (range_split tagChecked_192 tagChecked_204) (range_split tagChecked_216 tagChecked_228)) (range_split (range_split tagChecked_240 tagChecked_252) (range_split tagChecked_264 tagChecked_276))) (range_split (range_split (range_split tagChecked_288 tagChecked_300) (range_split tagChecked_312 tagChecked_324)) (range_split (range_split tagChecked_336 tagChecked_348) (range_split tagChecked_360 tagChecked_372)))))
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 58 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 10 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 58 → dat.check 4 i = true := (range_split (range_split z4_0 z4_12) (range_split z4_24 (range_split z4_36 z4_48)))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_204 : ∀ i, 204 ≤ i → i < 211 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 7 204 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 211 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 (range_split z5_84 z5_96)))) (range_split (range_split (range_split z5_108 z5_120) (range_split z5_132 z5_144)) (range_split (range_split z5_156 z5_168) (range_split z5_180 (range_split z5_192 z5_204)))))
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
private theorem z6_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_372 : ∀ i, 372 ≤ i → i < 384 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 386 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 2 384 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 386 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 z6_36)) (range_split (range_split z6_48 z6_60) (range_split z6_72 z6_84))) (range_split (range_split (range_split z6_96 z6_108) (range_split z6_120 z6_132)) (range_split (range_split z6_144 z6_156) (range_split z6_168 z6_180)))) (range_split (range_split (range_split (range_split z6_192 z6_204) (range_split z6_216 z6_228)) (range_split (range_split z6_240 z6_252) (range_split z6_264 z6_276))) (range_split (range_split (range_split z6_288 z6_300) (range_split z6_312 z6_324)) (range_split (range_split z6_336 z6_348) (range_split z6_360 (range_split z6_372 z6_384))))))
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
private theorem z7_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_372 : ∀ i, 372 ≤ i → i < 384 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 396 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_396 : ∀ i, 396 ≤ i → i < 408 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_408 : ∀ i, 408 ≤ i → i < 420 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_420 : ∀ i, 420 ≤ i → i < 432 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 444 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_444 : ∀ i, 444 ≤ i → i < 456 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_456 : ∀ i, 456 ≤ i → i < 468 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_468 : ∀ i, 468 ≤ i → i < 480 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 492 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_492 : ∀ i, 492 ≤ i → i < 504 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_504 : ∀ i, 504 ≤ i → i < 516 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_516 : ∀ i, 516 ≤ i → i < 528 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 540 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_540 : ∀ i, 540 ≤ i → i < 552 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 540 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_552 : ∀ i, 552 ≤ i → i < 564 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_564 : ∀ i, 564 ≤ i → i < 576 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 564 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 588 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_588 : ∀ i, 588 ≤ i → i < 600 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 588 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_600 : ∀ i, 600 ≤ i → i < 612 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_612 : ∀ i, 612 ≤ i → i < 624 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 612 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 636 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_636 : ∀ i, 636 ≤ i → i < 648 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 636 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_648 : ∀ i, 648 ≤ i → i < 660 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_660 : ∀ i, 660 ≤ i → i < 672 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 660 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 684 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_684 : ∀ i, 684 ≤ i → i < 696 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 684 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_696 : ∀ i, 696 ≤ i → i < 708 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_708 : ∀ i, 708 ≤ i → i < 720 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 708 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 729 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 9 720 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 729 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split (range_split z7_36 z7_48) (range_split z7_60 z7_72))) (range_split (range_split (range_split z7_84 z7_96) (range_split z7_108 z7_120)) (range_split (range_split z7_132 z7_144) (range_split z7_156 z7_168)))) (range_split (range_split (range_split z7_180 (range_split z7_192 z7_204)) (range_split (range_split z7_216 z7_228) (range_split z7_240 z7_252))) (range_split (range_split (range_split z7_264 z7_276) (range_split z7_288 z7_300)) (range_split (range_split z7_312 z7_324) (range_split z7_336 z7_348))))) (range_split (range_split (range_split (range_split z7_360 (range_split z7_372 z7_384)) (range_split (range_split z7_396 z7_408) (range_split z7_420 z7_432))) (range_split (range_split (range_split z7_444 z7_456) (range_split z7_468 z7_480)) (range_split (range_split z7_492 z7_504) (range_split z7_516 z7_528)))) (range_split (range_split (range_split (range_split z7_540 z7_552) (range_split z7_564 z7_576)) (range_split (range_split z7_588 z7_600) (range_split z7_612 z7_624))) (range_split (range_split (range_split z7_636 z7_648) (range_split z7_660 z7_672)) (range_split (range_split z7_684 z7_696) (range_split z7_708 z7_720))))))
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
private theorem z8_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 336 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 348 → dat.check 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_12 z8_24)) (range_split (range_split z8_36 z8_48) (range_split z8_60 z8_72))) (range_split (range_split z8_84 (range_split z8_96 z8_108)) (range_split (range_split z8_120 z8_132) (range_split z8_144 z8_156)))) (range_split (range_split (range_split z8_168 (range_split z8_180 z8_192)) (range_split (range_split z8_204 z8_216) (range_split z8_228 z8_240))) (range_split (range_split (range_split z8_252 z8_264) (range_split z8_276 z8_288)) (range_split (range_split z8_300 z8_312) (range_split z8_324 z8_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_24 : ∀ i, 24 ≤ i → i < 27 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 3 24 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 27 → dat.check 9 i = true := (range_split z9_0 (range_split z9_12 z9_24))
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
  · intro i hi; change i < 0 at hi; omega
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
def target (x : Fin 7 → Bool) : Bool := (312259094635040672593199560929468661760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115024

theorem PEqualNP.Outside.L_meta_115024 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312259094635040672593199560929468661760 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312259094635040672593199560929468661760 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312259094635040672593199560929468661760 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312259094635040672593199560929468661760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115024.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [16, 15]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
