import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115035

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
def dom : Nat := 0xf0f000000000
def goal : Nat := 0xe08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (37, 39), (37, 45), (38, 39), (38, 46), (44, 45), (44, 46), (36, 39), (36, 45), (36, 46), (37, 47), (38, 47), (44, 47),
  (36, 47)]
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
end Restriction0
namespace Restriction1
def dom : Nat := 0xf0f00000f0f0
def goal : Nat := 0xe0800000c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(264913582817280, 13, 45)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xf0f00000
def goal : Nat := 0xe0800000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction2
namespace Restriction3
def dom : Nat := 0xf0f0000000000000f0f00000
def goal : Nat := 0xe0a0000000000000e0800000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74566544553830327495876935680, 21, 85)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction3
namespace Restriction4
def dom : Nat := 0xf0f00000f0f00000
def goal : Nat := 0xe0c00000e0800000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction4
namespace Restriction5
def dom : Nat := 0xf0f0f0f0
def goal : Nat := 0xe080c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction5
namespace Restriction6
def dom : Nat := 0xf0f0f0f000000000
def goal : Nat := 0xe0c0e08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xf0f0f0f0f0f0f0f0
def goal : Nat := 0xe0c0e080e080c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (5, 7), (6, 7), (6, 14), (12, 14), (13, 15), (13, 29), (13, 45), (21, 23), (21, 29), (22, 23), (22, 30), (22, 54),
  (28, 29), (28, 30), (37, 39), (37, 45), (38, 39), (38, 46), (38, 54), (44, 45), (44, 46), (52, 54), (53, 55), (53, 61),
  (60, 61), (60, 62), (4, 7), (4, 14), (4, 15), (4, 23), (4, 29), (4, 30), (4, 39), (4, 45), (4, 46), (4, 54),
  (4, 55), (4, 61), (4, 62), (5, 63), (6, 63), (12, 63), (13, 63), (21, 63), (22, 63), (28, 63), (37, 63), (38, 63),
  (44, 63), (52, 63), (53, 63), (60, 63), (4, 63)]
def dictW : Nat → Nat
  | 0 => 0x20a020a020a020a02020202020202020101010101010101000f000f000f000f000c000c000c000c000500050005000500000f0f00000f0f000000000f0f0f0f0
  | 1 => 0xa000a000a000a0008080808080808080800080008000800050f050f050f050f05050505050505050500050005000500030f030f030f030f03030303030303030
  | 2 => 0xe080e080e080e080e000e000e000e000c0f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c080c080c080c080c000c000c000c000a0a0a0a0a0a0a0a0a080a080a080a080
  | 3 => 0xf030f030f030f030f010f010f010f010f000f000f000f000e0e0e0e0e0e0e0e0e0e0e0e000000000e0e00000e0e00000e0c0e0c0e0c0e0c0e0a0e0a0e0a0e0a0
  | 4 => 0xf0f00000f0f00000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f0c000000000f0c00000f0c00000f0a0f0a0f0a0f0a0f080f080f080f080f050f050f050f050
  | 5 => 0xf0f0f0f0c000c000f0f0f0f080808080f0f0f0f000000000f0f0c000f0f0c000f0f08080f0f08080
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x4880000387034a45fff09c381a38ffff83f80ff03ffffc003fff
  | 1 => 0x22640006060f8913200030307c7644fffe7060116d9fffce7cf87
  | 2 => 0xdd9bfff9f9f072488000c60c023ffffffffffffff6efffff8f1f9
  | 3 => 0x20000000038000000000000000000000000001ffbffffffff8f
  | 4 => 0x89900018183e20040000000070
  | 5 => 0x20000000038001000000001c2db3fff9cf9f0e0910000070e06
  | 6 => 0x260000063e00010600003003e0012a00000e1cec44c8000c0c1f1
  | 7 => 0xfb77ffffc78fcec99fffce0c1e124c00063060f04dd8000c7cff7
  | 8 => 0x4180001801f0035ba000f63c7e524c00063060f1bb77fff3f3e7e
  | 9 => 0x71c0001f01fc037fe000f7ffffd36e00063e7cfc98000031f0000
  | 10 => 0x7e00001ffe0003f00000fff0001c700007c07f00e380003e03f80
  | 11 => 0xfc00003ffc000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xc9232a541800020009020000000e383780be00000fc0037bf
  | 1 => 0x19b2e4e9f18000890622458000000000000000001924654a83
  | 2 => 0x26451b16060001122848903000076cbdbb7c60002241889160
  | 3 => 0xfffd128c448b87ffe44d1050a4ffff00200000200005dae776e8f
  | 4 => 0xfffeadf29b34fffff1268489073fff66eb93a7e7fffb375c9d3f3
  | 5 => 0xffffbffedfbffffff9b6e6ad5f3fffbb7ceedd3ffffddbe776e9f
  | 6 => 0xfffff81ffe4207fffe38f90fe83fffffffffffffffff7ffdbf7ff
  | 7 => 0xffff36dcd5abe7fff9b6e6ad5f3fffcdb7356af9fffffffffffff
  | 8 => 0xffffc71f21fd07fffdfff6fdffffffefffb7effffffeedbbebd7c
  | 9 => 0xffffc71f21fd07fffffffffffffffffffffffffffffff03ffc840
  | 10 => 0xfffff9bffe569fffffc0fff2103ffff9f7ec7f79ffff9f7e57fb3
  | 11 => 0x1fffff9bffec5c
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xaa99584aa75d44ae785c49e44904aa76534aa34904
  | 4, 0 => 0x276d65115aa78943d6a9e26545aa7794456a9e25105aa7716396a9dd70e5aa75133d6ba1d5115a9d71a396a9d859459dd71b396a9dd6145aa8854456a9dd5075b27952456a9d65115923754456a9d650e5aa7652456a9e56125aa775c4d6aa654915aa7958516b9e15115a9a594456a9e150f5
  | 5, 0 => 0xaa77dd5116aa77544d16aa7962511602a9dd4485aa775c44e6aa7754444602a9d44445aa875444e6aa7754446602a9dd2c8502a9dd614502a9d42c45aa77544456aa775651160277542c0502a9d65115aa781d5116aa77165116aa775444f602a7512015aa775c5116aa77543ce6aa775444d6aa7759511602a5111015aa775444e6aa77544496aa775c50e6aa77555116b277544916aa77544436aa785d5116
  | 5, 1 => 0xaa7754448601d5110405aa785444e602a9e250f5aa789d5116aa775444c6aa58dd51169dd71b5116aa77544426aa789444f60277512005aa799d5116aa775444a602a9dd70e5
  | 6, 0 => 0xaa77544486aa789d511602a754441502a9dd4485aa7754444602a9d44445027754440502a9dd5115aa775444f6aa775c5116aa775444e6
  | 7, 0 => 0x2a9dd5115
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xa7e5cbe494369b7c8bd999b80f52982c084cb54b01511045
  | 4, 0 => 0xf1186797da279cd3cb14bc85a64f9403a170c92ca0ea773a964d89bd8b34e691847ead78669d0956609bc828560165fe55fedaab507212e94bc5851e3fd0544031648b5628ab0962265f5ae622bb0e6d1d628f0f136f918b0539bf9204acaf8703057a0401b40aef01526ede
  | 5, 0 => 0xfc0dc422f39781dce1920ad7da279cd3d98e2819d868f794d53f2003d4dbe766d0810132cbde9973c7a66fa2c3885344b362be3d964d89bd930400dc8a9b71d7883bfcf58838732a8804865d8739ba528160fed5630b3e4b629a7bcf5926d46a55fedaab524f60153950f4c2373d46d33723fb9131648b56304ede761fc4f8a21ef0cab0159a5ab515280b2513eb9a401129b5230fddea620ec2e6600d796a090b19b5080a22dab507a315b604f7d05c03c5306600b8fa24
  | 6, 0 => 0xfc0dc422d98e2819b42985648838732a8739ba528160fed566359a5126c79dd91ef0cab015280b250d796a09
  | 7, 0 => 0x26c79dd9
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xfa97653cf7215168da18250db833017b95d8e5fb66b9157064f9002a5bd7281a42e23c543dd60b2e349367452eecd9362eba1791270f9b6c26c79dd920b88faa1d67494c1794ffca0f7c63b60d4de1fb0cbc6628
  | 5, 0 => 0xfd23a97ffba68371fb57f8a9faa15712f5bae4d6e006cfa3d1852060b4298564ae31abfaacd77d4faca1bacaa04a238e9406432286b456c17600c49f73ae9a6f706e8afd69b3556d66359a516273e3df614b6b2d6002a38d451953c93f511b903dd60b2e3845fdcc37f1ee7d35d29079358e1d55332788c930fff6542eecd9362eba17912d7dc85626c79dd9265e4e5e22f467b120b88faa0b37f42b07f1ea610696dea20606d4b404bad3f3
  | 6, 0 => 0xfd23a97ffba68371f5bae4d6e006cfa3ae31abfaacd77d4f73ae9a6f614b6b2d6002a38d3f511b9037f1ee7d04bad3f3
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xb71a5e00bd
  | 5, 0 => 0x28a00b3e36821479e402c6
  | 6, 0 => 0xb87112
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def NN : Nat → Nat
  | 3 => 6
  | 4 => 27
  | 5 => 46
  | 6 => 11
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 21
  | 5 => 43
  | 6 => 12
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 5), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 45, 6, 64, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xaa00aa00aa00aa00aa00aa00aa00aa, 7)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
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
private theorem z3_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 6 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → dat.check 3 i = true := z3_0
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 27 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 3 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 27 → dat.check 4 i = true := (range_split z4_0 (range_split z4_12 z4_24))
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
private theorem z5_36 : ∀ i, 36 ≤ i → i < 46 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 10 36 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 46 → dat.check 5 i = true := (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 11 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 11 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → dat.check 6 i = true := z6_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → dat.check 7 i = true := z7_0
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 8 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 4 4 = true)
private theorem rootChecked : ∀ i, 4 ≤ i → i < 8 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 8 :=
  dat.lower 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction7
namespace Restriction8
def dom : Nat := 0xf000f0000000000000000000000000
def goal : Nat := 0xe00080000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (101, 103), (101, 117), (102, 103), (102, 118), (116, 117), (116, 118), (100, 103), (100, 117), (100, 118), (101, 119), (102, 119), (116, 119),
  (100, 119)]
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
end Restriction8
namespace Restriction9
def dom : Nat := 0xf000f00000000000f000f000000000
def goal : Nat := 0xe000800000000000c0008000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1246170260807362054288341569560903680, 53, 117)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xf000f000f000f00000000000000000
def goal : Nat := 0xe0008000a000800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction9.lower
end Restriction10
namespace Restriction11
def dom : Nat := 0xf0f00000f0f00000000000000000
def goal : Nat := 0xe0800000c0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction9.lower
end Restriction11
namespace Restriction12
def dom : Nat := 0xf0f0f0f0000000000000000000000000
def goal : Nat := 0xe0e0e080000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(319019586766684685897815441807591342080, 101, 109)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0x20202020202020202020202020202020
def goal : Nat := 0x20202000202000002000200020000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (13, 29), (13, 45), (21, 29), (21, 85), (37, 45), (53, 61), (53, 117), (69, 85), (77, 93), (77, 109), (101, 109), (101, 117),
  (5, 29), (5, 45), (5, 61), (5, 85), (5, 93), (5, 109), (5, 117), (13, 125), (21, 125), (37, 125), (53, 125), (69, 125),
  (77, 125), (101, 125), (5, 125)]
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
end Restriction13
namespace Restriction14
def dom : Nat := 0xf0f0f0f00000000000000000
def goal : Nat := 0xe0a0c0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcccccccc00000000cccccccc, 30), (0xf0f0f0f0f0f0f0f0, 60), (0xff00ff0000000000ff00ff00, 24), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction13.lower
end Restriction14
namespace Restriction15
def dom : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def goal : Nat := 0xe0e0e080e0a0c0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (69, 71), (69, 85), (70, 71), (70, 78), (76, 78), (77, 79), (77, 93), (77, 109), (84, 85), (86, 87), (86, 94), (86, 118),
  (92, 93), (92, 94), (101, 103), (101, 109), (101, 117), (102, 103), (102, 110), (102, 118), (108, 109), (108, 110), (116, 117), (116, 118),
  (124, 125), (124, 126), (68, 71), (68, 78), (68, 79), (68, 85), (68, 87), (68, 93), (68, 94), (68, 103), (68, 109), (68, 110),
  (68, 117), (68, 118), (68, 125), (68, 126), (69, 127), (70, 127), (76, 127), (77, 127), (84, 127), (86, 127), (92, 127), (101, 127),
  (102, 127), (108, 127), (116, 127), (124, 127), (68, 127)]
def dictW : Nat → Nat
  | 0 => 0xf000f000f000f0000000000000000000500050005000500000000000000000003000300030003000000000000000000000f0f00000f0f000000000000000000000505000005050000000000000000000003030000030300000000000000000000000f0000000f0000000000000000000000000f0f0f0f00000000000000000
  | 1 => 0xa080a080a080a080000000000000000080808080808080800000000000000000707070707070707000000000000000005050505050505050000000000000000040404040404040400000000000000000303030303030303000000000000000002020202020202020000000000000000010101010101010100000000000000000
  | 2 => 0xc0c08080c0c080800000000000000000c080c080c080c0800000000000000000b0b0b0b0b0b0b0b00000000000000000a0a0a0a0a0a0a0a00000000000000000a0a0a0a0000000000000000000000000a0a0a080a0a0a0800000000000000000a0a0a000a0a0a0000000000000000000a0a08080a0a080800000000000000000
  | 3 => 0xe0e0e0e0000000000000000000000000e0e00000e0e000000000000000000000e000e000e000e0000000000000000000d0d0d0d0d0d0d0d00000000000000000c0c0c0c0c0c0c0c00000000000000000c0c0c0c0000000000000000000000000c0c0c080c0c0c0800000000000000000c0c0c000c0c0c0000000000000000000
  | 4 => 0xf080f080f080f0800000000000000000f050f050f050f0500000000000000000f030f030f030f0300000000000000000f010f010f010f0100000000000000000f000f000f000f0000000000000000000e0e0e0e0e0e0e0e00000000000000000e0e0e0e0c0c0c0c00000000000000000e0e0e0e0a0a0a0a00000000000000000
  | 5 => 0xf0f00000f0f000000000000000000000f0e0f0e0f0e0f0e00000000000000000f0c0f0c0f0c0f0c00000000000000000f0c0f0c0f000f0000000000000000000f0c0f0c0000000000000000000000000f0a0f0a0f0a0f0a00000000000000000f0a0f0a0f000f0000000000000000000f0a0f080f0a0f0800000000000000000
  | 6 => 0xf0f0c080f0f0c0800000000000000000f0f0a0a0f0f0a0a00000000000000000f0f0a0a0f0f000000000000000000000f0f0a0a0000000000000000000000000f0f08080f0f080800000000000000000f0f05050f0f050500000000000000000f0f03030f0f030300000000000000000f0f01010f0f010100000000000000000
  | 7 => 0xf0f0f0f0000000000000000000000000f0f0f0c0f0f0f0c00000000000000000f0f0f0a0f0f0f0a00000000000000000f0f0f000f0f0f0000000000000000000f0f0f000000000000000000000000000f0f0e0e0f0f0e0e00000000000000000f0f0c0c0f0f0c0c00000000000000000f0f0c0c0f0f000000000000000000000
  | 8 => 0xf0f0f0f0808080800000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x9837ffe1f000e4a37fff0c703ce307fff81f801f07ffffc003fff
  | 1 => 0xad9fffe67e787d4cbfff3383c32923fff983820738ffffc3fc0ff
  | 2 => 0x9100000707067b77ffffc7c7cc11200000381c7e54fffff03110
  | 3 => 0x4000000007000000000000003ffffffffffffff76fffffe3f1c
  | 4 => 0x40000000e0000020000000038001000000001c00000000000000
  | 5 => 0x10000000070000000000000003dbbffffe3e3e6089000001c0e3
  | 6 => 0x910000070706040000003800000400000001c000200000000e00
  | 7 => 0xc0000007e0000080000000380001000000001c1f76fffffe3f1c
  | 8 => 0x526000198187806ac00003f3bbc34400001f9c1818900000fc0e3
  | 9 => 0x52600019818787dfbfffff8fff3dbbffffe3e3e7e5cfffff031f0
  | 10 => 0x58000019f00002b34000cc7c3cd598000663e1e0a4c00033030f0
  | 11 => 0x6380001e01f802fbc000cfffbfd6dc00067c7df8b4c00033e30f0
  | 12 => 0x6380001e01f807ddbfffff8fc73dfbffffe3ffe7e74fffff03f10
  | 13 => 0x6380001e01f8033e4000f07ff8d9e0000783fe00c800003c1c000
  | 14 => 0x7000001f8000037ec000f3fffbdae400079c7e18d700003ce3f00
  | 15 => 0x7c00001ffe0003df8000ff8fff1dfa0007e3ffe6e7c0003f03ff0
  | 16 => 0xf800003ffc000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x40412000c00001000420200000040804800a00001fc00377f
  | 1 => 0x193265a5838000800220200000020408202040000e1c36c0bd
  | 2 => 0x548556160c00015285464708000a942a323840000000000000
  | 3 => 0xfffa36a896972fffc0950090894001fb57fb7bb4000a90aac2c18
  | 4 => 0xfffab00a9e0407ffd5bd54f4f9fffea9e2a327c5fff52f5435367
  | 5 => 0xfffd1ab453712fffe2d789998f7ffeadeaa7a7cffff56f553d3e7
  | 6 => 0xfffd5af57371efffea80ab92003fff56bd5cdc7bfffa95aac2e38
  | 7 => 0xfffff01ffe4407fffc78f24fd0bfff9b366969f1fffab5eae6e3d
  | 8 => 0xfffe6cd9a5a7c7fffffffffffffffffebfffdd7bffffef7ffdbe7
  | 9 => 0xfffe7ef9b7b7effffb66ef2f3e3fffbb76eb6bf5fffcd9b34b4f8
  | 10 => 0xffff701df64407fff7ffddfdffffffbf36efe9f1fffdfff77f7ff
  | 11 => 0xffff8f1e49fa17ffffffffffffffffdfbf7dfdfbfffef9bbefcf8
  | 12 => 0xffff9fbe5bfb3ffffe7afb4fd6bfffebc7b37f85ffff1e3c93f42
  | 13 => 0xffffdfff7bfbfffffdfdf6fff9ffffefc7b7ff85ffff603dbc880
  | 14 => 0xffffe01fec4407fffffffffffffffff7ffdefeffffffbe3ef7f42
  | 15 => 0xfffff01ffe4407ffffffffffffffffffffffffffffffdfbfdbffa
  | 16 => 0x1ffffe57ffcaa5
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x80cd1a2480bd3a24688cd9047ecd3a245eacb1447e78e8e4
  | 4, 0 => 0x80bd1a21cafd7a332515daf546ca2bf5e8d116576e519b28afd8233651519f3c6ca2bf5e9d11b57ecd39b28afdba33651579f3a6ca2bf3c74d9455e8d11f1cafdca32e515fa3447872bf668cd9457ebd39b28ae5a2336515fb3468872bf5e9d10e57ed919b20afd7a344415fb34688a2bf5e88e8e57ebd1a21cafd7aa36455faf506ca2bf5e90d94580cd19b28b017a736515fb94660a2bf5ea8d8f5
  | 4, 1 => 0xbd5aa36515faf5a58a2bf5e8cd925
  | 5, 0 => 0xbd19f36515faf466ca0667ef17aa3651803f5e50507500fcd940e115faf4e8cd9467ebd523446d803f668cd94500fd7a736515fbc728cd9467ebd19b28399faf466ca11678ed7a336519faf466ca0b67ebd19b2825802f365038057ebd4a336519faf466ca0267ebd1a228399fb96c8cd9467ee57a34451803f5e8d10e57ebd19b28159fb55e8cd9467ebd19b283d9faf4680d9467ebd1a136519faf466ca94600bd5a336515faf466cb94680bd19b2839803b5e8cd945
  | 5, 1 => 0x7e8d11e36519faf4c8cd9467ef97a33651802f466c60057ecd7a336519faf466ca0d67ebd19b30519faf4a8cd9467ef57a33651802f46505005008cd9408015faf588cd9467ebd19b28059faf466ca0c67ec97a336519faf4688d8e600fd7a3363140345e8cd9457ebd6aa36519faf4670d9465eb55a336519faf4474d9467ebd1a236519fba5e8cd9467ecd19b2839803f5e8ca0a500fd79b181d5faf4e6ca0e67ebd72336519fb85e8cd9467ec57a336519faf466ca106
  | 5, 2 => 0x1faf466ca0a67ebd19b2c51803f5e8c60a500fd19b18115faf466ca08600fd194141157a3447cd9466cd17a336519faf466ca036
  | 6, 0 => 0x1faf466ca0a67ebd6a336519faf466cd1467ebd19b2831803f5e8cd8c57ef17a336519faf4688d94600fd7a32829403f466ca0457ed97a33651802f466ca0057ebd19b28399fb95e8cd94600fd7a33651403f5e6ca0757ebd52336519faf466ca136
  | 7, 0 => 0x3f5e8cd945
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xfd089e31f852aa8d8a033b436dff6e0155eb659c29e3f931
  | 4, 0 => 0xfaee58a8fabbe44ef83e6051f05d1eebe47ec592ddfcc803cd76aa1ecd02ec9ec8449e7fbf738dd3b16829bf97957c90913692948a00c69382a2e4387b4ce25c77dfc33073ef000172431e4e6d8d2aaa6ceda7db6609e25f6153eebb60a7b5dd5e64b06e5157bfc23e7c38c13c019079366c2b663580da3729321f54269eacc021e8b91c17cb65f3027adc08
  | 5, 0 => 0xccadeb08ca1544eac714f54cc5ae9353c1152ff7bbcfecf9ba0ed616b7bcc2c2b7919869b1da4b79b02f7471ad62fda2abf5c829aba10a59a9d9c0a3a9729e1da2f65a56a1c00a5a9fbed75a9ea17dc29a2371ce973b23c894c07b80903b853b8f9ff0ee8f22127c8d72e32d8ae9fd4a89f46ced892cf61b885ef1ba87fabefd87861e4b7c1f3dce7c0f1b39799e9b5377f3c44b77c9837172799d2a72431e4e6d8d2aaa6b153fd465979f0862ef62835982250856e935b8557c9a2d556f8e3c523c6a1c474a03b244ac407c43922275414f1d063c01907935c0fde2331f27292efe13252e485e3b27a6314126cb53c81ec6dfc21a23335319f32d7a01d54f1d
  | 5, 1 => 0xfc932020f70cb8ade9dda06ae832c962e22e11dad45e8188d40bcd63d1e9c2e6ce5f7639
  | 6, 0 => 0xfc932020c3975e74c0ae1d98aba10a59a2f65a569fe7a25394c07b808f22127c8d773b74786484f46af3056565979f08623a7b92483acc6832b7553f2e9e9e151cae48cc
  | 7, 0 => 0x483acc68
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xfc965adafb015273f8a482c3f4888ad1f3855252e6adff05dc1fad89d796fa2cd599268bd360c0c4cb717e81b9af04b8b997d07ca2e6d307a1c00a5a9c18be9f9ab125cb99a44f338efe27e08de8030187861e4b85a669dc8100864b802d7a3f80283bf07fea91827b19fec173793c1171e48ac96f46e1f76afc155063ebe1a54ab574b049bb2de2483acc68439c099b3ae2ffd739727e8d2cb6dd76286e965a1ec6dfc21ebbea521967c77918c8f68d1363f74e02740f3900c706ec
  | 5, 0 => 0xb0203771a51df3e5a4ab959ba480a0c4a12c4a529fe7a2539ce751d79c3bd1089a36e4d39959098397d784138d773b74828d4e5780283bf07b78d6147ae5f36e786484f475a94d6275a6ff2b750cd7316d18ddd96af3056562c8ff01623a7b92571d1d9e54f1cd7750cd6cf74fee74eb4e2f36754ab574b0483acc6846d27f733df7bb313d5a68103cf3ae06381e61fb370f9320362454a63445a14d33bb3cae32b7553f302fd38e2f25a8c72e9e9e152be7fbdf2b9af14a2875cbb62838d03e2393ed29236154d91e6ba7e61cae48cc1c10f5ab1ad0aeab16c94ea1162bfb80156ef9ea11a24fe9118b8f470e44ed8f08b0cb0500cbb05c00aaad3f0096c29c
  | 5, 1 => 0xfc965adafbba458bf6b4b481f4e6e6d7f388a919f3270695f2f0c787eed1d317eaade4d7ea0871e8e94c5052e403a9b6e15dc1e5dc4b836edc494d1dd90b80f7d8e2c93ad5feacd1d33fbd08cefa4d99cc8af4c1caf94bfdc7fe7cc6c7d50c26c6e7e30cc3975e74c24e9bfac0ae1d98bb10993dbad802cab4bb0858b0547860
  | 6, 0 => 0xfbba458beed1d317eaade4d7e403a9b6dc494d1dd8e2c93ad5feacd1c7fe7cc6a51df3e53df7bb313cf3ae062838d03e16c94ea108b0cb05
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x20000300003c4100000000000200003c81000000200000000000000100003c810000003000000000100001000030000100003000030000300003000010000300003c81010000100002000030000000000000010000000002c010100003000010000000003000030000200002c0101c410000000
  | 5, 0 => 0x2000020000200002000010000000002000010000300000000030000100001000010000000003000010000000002000010000100002000000000100003000000000300003000020000000000c9102000010000200000000000000200000000020000100000000010000000000000000000200001000000000000002000020000200003000030000000003c910200002000010000000001000030000200003
  | 5, 1 => 0x200001000030000000000000010000000000000000000100000000020000100001000010000200002000010000200001000000000000000000020000100000000000000200001000030000000003
  | 6, 0 => 0x100000000000000200001000020000100002000020000200000000000000000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 46
  | 7 => 39
  | _ => 0
def NN : Nat → Nat
  | 3 => 6
  | 4 => 35
  | 5 => 73
  | 6 => 17
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 47
  | 5 => 96
  | 6 => 14
  | _ => 0
def facts : List SliceFact := [(Restriction10.dom, Restriction10.roots, Restriction10.goal, 5), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 5), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 5), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 65, 7, 128, widthAt, 20, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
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
private theorem tagChecked_60 : ∀ i, 60 ≤ i → i < 65 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 5 60 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 65 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split tagChecked_36 (range_split tagChecked_48 tagChecked_60)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 6 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → dat.check 3 i = true := z3_0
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
private theorem z5_72 : ∀ i, 72 ≤ i → i < 73 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 1 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 73 → dat.check 5 i = true := (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split (range_split z5_36 z5_48) (range_split z5_60 z5_72)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_12 : ∀ i, 12 ≤ i → i < 17 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 5 12 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 17 → dat.check 6 i = true := (range_split z6_0 z6_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → dat.check 7 i = true := z7_0
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 8 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 4 4 = true)
private theorem rootChecked : ∀ i, 4 ≤ i → i < 8 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 8 :=
  dat.lower 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction15
namespace Restriction16
def dom : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def goal : Nat := 0xe0e0e08000000000e0c0e08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (37, 39), (37, 45), (38, 39), (38, 46), (38, 54), (44, 45), (44, 46), (52, 54), (53, 55), (53, 61), (53, 117), (60, 61),
  (60, 62), (101, 103), (101, 109), (101, 117), (102, 103), (102, 110), (102, 118), (108, 109), (108, 110), (116, 117), (116, 118), (124, 125),
  (124, 126), (36, 39), (36, 45), (36, 46), (36, 54), (36, 55), (36, 61), (36, 62), (36, 103), (36, 109), (36, 110), (36, 117),
  (36, 118), (36, 125), (36, 126), (37, 127), (38, 127), (44, 127), (52, 127), (53, 127), (60, 127), (101, 127), (102, 127), (108, 127),
  (116, 127), (124, 127), (36, 127)]
def dictW : Nat → Nat
  | 0 => 0xf080f08000000000f080f08000000000f000f00000000000f000f00000000000e0e0e0e000000000e0e0e0e000000000c0c0c0c000000000c0c0c0c000000000a0a0a0a000000000a0a0a0a000000000808080800000000080808080000000005050505000000000505050500000000030303030000000003030303000000000
  | 1 => 0xf0f0f0f0000000000000000000000000f0f0808000000000f0f0808000000000f0f0000000000000f0f0000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x51000001ce060000000000003ebbfffff8c7e7befffff8ffe3
  | 1 => 0x52400033030c0a48000660618034c00003f38f841000007001c
  | 2 => 0xf800007ff80018e0000f00fc031c0001e01f80
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfff56cd53de4fffe0488048414002a4cab086c0002a44a8ce22
  | 1 => 0xfffcfdf36f6dffff9b366969abfffffffffffffffd5bb5731dd
  | 2 => 0x1ffffc07ff9003fffcf9f2dfcaffff8f1e49f90
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xa8754
  | 4, 0 => 0xa96435a87435a86525
  | 5, 0 => 0xa863050a86415a864306a864316a865436a864326
  | 6, 0 => 0xa86435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x1ba40639
  | 4, 0 => 0xb30e481813a55f3b0d2394ce
  | 5, 0 => 0xf04fd54fe4ef721cd07da6918c6dc7685be98f130524edd0
  | 6, 0 => 0xcc3ec187
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xcf56da23cc3ec187c5cb5398be6942b6b8270531b61cd3400b8a136a
  | 5, 0 => 0xfcca7eb4f215d230ecc0dc2ce2b367bbe0a84dafdeed2572cc3ec187c8f48dcabbca6da0b305a8d9a0b23deb9acd43c087396d00833acd957fbe3aaa6effb40f65dc81215bc40c0c59e8bf004d15743e44b212b742b9c94f2a04e86d27a1999a1be40f581bbbe0a11962ffaf0b674d0e06cd1a4906ad9659
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x21b1
  | 5, 0 => 0xcdc344071161c41
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 7
  | 5 => 30
  | _ => 0
def facts : List SliceFact := [(Restriction9.dom, Restriction9.roots, Restriction9.goal, 5), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 5), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 5), (Restriction0.dom, Restriction0.roots, Restriction0.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 128, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction0.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 11 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 11 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 3 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 6 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → dat.check 5 i = true := z5_0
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
end Restriction16
namespace Restriction17
def dom : Nat := 0xf000f000f000f000f000f000f000f0
def goal : Nat := 0xe0008000a0008000c0008000800080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1246170260807362054355896594763612160, 22, 54)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def goal : Nat := 0xe0e00000e0a00000e0c00000e0800000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320260870234428168145122390149808783360, 22, 54)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xf0f0f0f000000000f0f0f0f0
def goal : Nat := 0xe0a0c08000000000e080c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74566544553830327499919196160, 13, 29)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def goal : Nat := 0xa0a0a080a0a08080a080a080a0808080
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(170808403787765189503184116671632670848, 5, 7)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction13.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0x30303030303030303030303030303030
def goal : Nat := 0x20202000202000002000200020000000
def roots : List Nat := [226854911280625642308916404954512140970, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(42702100946941297375796029167908167712, 28, 29)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction13.lower)
end Restriction21
namespace Restriction22
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0e080e0a0c080e0c0e080e080c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (5, 7), (6, 7), (6, 14), (12, 14), (13, 15), (13, 29), (13, 45), (21, 23), (21, 29), (21, 85), (22, 23), (22, 30),
  (22, 54), (28, 29), (28, 30), (37, 39), (37, 45), (38, 39), (38, 46), (38, 54), (44, 45), (44, 46), (52, 54), (53, 55),
  (53, 61), (53, 117), (60, 61), (60, 62), (69, 71), (69, 85), (70, 71), (70, 78), (76, 78), (77, 79), (77, 93), (77, 109),
  (84, 85), (86, 87), (86, 94), (86, 118), (92, 93), (92, 94), (101, 103), (101, 109), (101, 117), (102, 103), (102, 110), (102, 118),
  (108, 109), (108, 110), (116, 117), (116, 118), (124, 125), (124, 126), (4, 7), (4, 14), (4, 15), (4, 23), (4, 29), (4, 30),
  (4, 39), (4, 45), (4, 46), (4, 54), (4, 55), (4, 61), (4, 62), (4, 71), (4, 78), (4, 79), (4, 85), (4, 87),
  (4, 93), (4, 94), (4, 103), (4, 109), (4, 110), (4, 117), (4, 118), (4, 125), (4, 126), (5, 127), (6, 127), (12, 127),
  (13, 127), (21, 127), (22, 127), (28, 127), (37, 127), (38, 127), (44, 127), (52, 127), (53, 127), (60, 127), (69, 127), (70, 127),
  (76, 127), (77, 127), (84, 127), (86, 127), (92, 127), (101, 127), (102, 127), (108, 127), (116, 127), (124, 127), (4, 127)]
def dictW : Nat → Nat
  | 0 => 0x30003000f000f00030003000f000f00030003000300030003000300030003000300030003000300000000000000000002000200020002000200020002000200000f0f00000f0f00000f0f00000f0f000003030303030300000303030303030000000f000f000f0000000f000f000f000000000f0f0f0f000000000f0f0f0f0
  | 1 => 0xa000a000a000a0000000000000000000700070007000700070007000700070005000f0005000f0005000f0005000f00050005000f000f00050005000f000f00050005000500050005000500050005000303030003030300030303000303030003000f0003000f0003000f0003000f000300030303030300030003030303030
  | 2 => 0xf000f000f000f000f000f000f000f000f000f00000000000f000f00000000000f000c000f000c000f000c000f000c000f000a000f000a000f000a000f000a000f0000000f0000000f0000000f0000000e000e000e000e000e000e000e000e000c000c000c000c000c000c000c000c000a000a000a000a000a000a000a000a0
  | 3 => 0x3020302030203020302030203020302030003000300030003000300030003000202020202020202020202020202020201050105010501050105010501050105010301030103010301030103010301030101030301010303010103030101030301010101030303030101010103030303010101010101010101010101010101010
  | 4 => 0x5050000050500000505000005050000050005000500050005000500050005000404040404040404040404040404040403030303030303030303030303030303030303030000000003030303000000000303030003030300030303000303030003030202030302020303020203030202030300000303000003030000030300000
  | 5 => 0xa000a000a000a000a000a000a000a00080808080808080808080808080808080707070707070707070707070707070705070507050705070507050705070507050507070505070705050707050507070505050f0505050f0505050f0505050f05050505050505050505050505050505050505050000000005050505000000000
  | 6 => 0xa0a00000a0a00000a0a00000a0a00000a080a080a080a080a080a080a080a080a080a080a000a000a080a080a000a000a080a08080808080a080a08080808080a080a000a080a000a080a000a080a000a0808080a0808080a0808080a0808080a050a050a050a050a050a050a050a050a020a020a020a020a020a020a020a020
  | 7 => 0xa0a0a080a0a0a080a0a0a080a0a0a080a0a0a080a0a0a080a080a080a080a080a0a0a000a0a0a000a0a0a000a0a0a000a0a0a000a000a000a0a0a000a000a000a0a08080a0a08080a0a08080a0a08080a0a08080a0a080808080808080808080a0a08080a0a080800000000000000000a0a0808080808080a0a0808080808080
  | 8 => 0xc000c000c000c000c000c000c000c000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a080a080a080a080a0a0a0a0a0a0a0a0a000a000a000a000a0a0a0a0a0a0a0a08080808080808080a0a0a0a0a0a0a0a00000000000000000a0a0a0a000000000a0a0a0a000000000
  | 9 => 0xc0d0c0d0c0d0c0d0c0d0c0d0c0d0c0d0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000c0c0c0c000000000c0c0c000c0c0c000c0c0c000c0c0c000c0c08080c0c08080c0c08080c0c08080c0c00000c0c00000c0c00000c0c00000c080c080c080c080c080c080c080c080c030c030c030c030c030c030c030c030
  | 10 => 0xe0a00000e0a00000e0a00000e0a00000e080e080e080e080e080e080e080e080e000e000e000e000e000e000e000e000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d050505050d0d0d0d050505050d0d05050d0d05050d0d05050d0d05050d050d050d050d050d050d050d050d050c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0
  | 11 => 0xe0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e080e080e080e080e0a0e0a0e0a0e0a0c000c000c000c000e0a0e0a0e0a0e0a00000000000000000e0a0e0a0c000c000e0a0e0a0c000c000e0a0e0a000000000e0a0e0a000000000e0a0e080e0a0e080e080e080e080e080e0a0c000e0a0c000e0a0c000e0a0c000
  | 12 => 0xe0e0a0a0c0c00000e0e0a0a0c0c00000e0e08080e0e08080e0e08080e0e08080e0e00000e0e00000e0e00000e0e00000e0e00000e0e000000000000000000000e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0a000a000e0c0e0c0a000a000e0c0e0c000000000e0c0e0c000000000e0c0a000e0c0a000e0c0a000e0c0a000
  | 13 => 0xe0e0e0c0e0e0e0c0e0e0e0c0e0e0e0c0e0e0e000e0e0e000e0e0e000e0e0e000e0e0e000e0e00000e0e0e000e0e00000e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0c0c0c0c0c0c0c0c0e0e0c0c0a0a00000e0e0c0c0a0a00000e0e0c000e0e0c000e0e0c000e0e0c000e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0
  | 14 => 0xe0e0e0e0e0e0e0e0e080e080e080e080e0e0e0e0e0e0e0e0e000e000e000e000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0e0e0e0e0e0e0e0e00000000000000000e0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0e0e0e0e080808080e0e0e0e080808080e0e0e0e000000000e0e0e0e000000000
  | 15 => 0xf030f030f030f030f030f030f030f030f020f020f020f020f020f020f020f020f010f010f010f010f010f010f010f010f000f000f000f000f000f000f000f000f000f00000000000f000f00000000000f0000000f0000000f0000000f0000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0e0c0e0c0e0c0
  | 16 => 0xf080f08000000000f080f08000000000f0808080f0808080f0808080f0808080f0800000f0800000f0800000f0800000f050f050f050f050f050f050f050f050f050f05050505050f050f05050505050f050f05000000000f050f05000000000f0505050f0505050f0505050f0505050f040f040f040f040f040f040f040f040
  | 17 => 0xf0a0f000a0a00000f0a0f000a0a00000f0a0c080f0a0c080f0a0c080f0a0c080f0a0c080f0a0c080c080c080c080c080f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0f0000000f0a0a0a0f0000000f0a00000f0a00000f0a00000f0a00000f080f080f080f080f080f080f080f080f080f08080808080f080f08080808080
  | 18 => 0xf0a0f0a0f0a0f0a0c080c080c080c080f0a0f0a0f0a0f0a00000000000000000f0a0f0a0f000f000f0a0f0a0f000f000f0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0f0a0f0a000000000f0a0f0a000000000f0a0f080f0a0f080f0a0f080f0a0f080f0a0f080f0a0f080f000f000f000f000f0a0f000f0a0f000f0a0f000f0a0f000
  | 19 => 0xf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0000000f0c0c0c0f0000000f0c0a080f0c0a080f0c0a080f0c0a080f0c00000f0c00000f0c00000f0c00000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f080f080f080f080f0a0f0a0f0a0f0a0f000f000f000f000f0a0f0a0f0a0f0a0e080e080e080e080
  | 20 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f000f000f0c0f0c0f000f000f0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c0f0c0f0c000000000f0c0f0c000000000f0c0f080f0c0f080f0c0f080f0c0f080f0c0f000f0c0f000f0c0f000f0c0f000f0c0f000c0c00000f0c0f000c0c00000f0c0f00000000000f0c0f00000000000
  | 21 => 0xf0e0f0e000000000f0e0f0e000000000f0e0f0c0f0e0f0c0f0e0f0c0f0e0f0c0f0e0f0c0a0a00000f0e0f0c0a0a00000f0e0f000e0e00000f0e0f000e0e00000f0e0e0e0f0000000f0e0e0e0f0000000f0e00000f0e00000f0e00000f0e00000f0e00000f0e00000f0c00000f0c00000f0d0f0d0f0d0f0d0f0d0f0d0f0d0f0d0
  | 22 => 0xf0f00000f0f00000c0c00000c0c00000f0f00000f0f000000000000000000000f0f00000a0a00000f0f00000a0a00000f0f0000000000000f0f0000000000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0e0f0e0f0e0f0e0c0c0c0c0c0c0c0c0f0e0f0e0f0c0f0c0f0e0f0e0f0c0f0c0
  | 23 => 0xf0f05000f0f05000f0f05000f0f05000f0f03030f0f03030f0f03030f0f03030f0f0303000000000f0f0303000000000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0c00000f0c00000f0f00000f0f00000f0500000f0500000f0f00000f0f00000f0000000f0000000f0f00000f0f00000e0c00000e0c00000
  | 24 => 0xf0f0a0a000000000f0f0a0a000000000f0f0a000a000a000f0f0a000a000a000f0f08080f0f08080f0f08080f0f08080f0f08080f0f080808080808080808080f0f08080f0f080800000000000000000f0f0808080808080f0f0808080808080f0f05050f0f05050f0f05050f0f05050f0f0505050505050f0f0505050505050
  | 25 => 0xf0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0f0f0c080f0f0c080f0f0c080f0f0c080f0f0c000f0f0c000f0f0c000f0f0c000f0f0c000c000c000f0f0c000c000c000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0c0c08080c0c08080f0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0
  | 26 => 0xf0f0f000f0f0f000f000f000f000f000f0f0f000f0f0f000c0c0c000c0c0c000f0f0f000f0f00000f0f0f000f0f00000f0f0f000f000f000f0f0f000f000f000f0f0f00000000000f0f0f00000000000f0f0e0a0c000c000f0f0e0a0c000c000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f000c000f000c000
  | 27 => 0xf0f0f0c0f0f0f0c0f0c0f0c0f0c0f0c0f0f0f0c0f0c0f0c0f0f0f0c0f0c0f0c0f0f0f0c000000000f0f0f0c000000000f0f0f080f0f0f080f0f0f080f0f0f080f0f0f080f0f00000f0f0f080f0f00000f0f0f08080808080f0f0f08080808080f0f0f08000000000f0f0f08000000000f0f0f000f0f0f000f0f0f000f0f0f000
  | 28 => 0xf0f0f0f0c080c080f0f0f0f0c080c080f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0a0a08080f0f0f0f0a0a08080f0f0f0f080808080f0f0f0f080808080f0f0f0f000a000a0f0f0f0f000a000a0f0f0f0f000300030f0f0f0f000300030f0f0f0f000000000f0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0
  | 29 => 0xf0f0f0f0f0f0f0f0e000e000e000e000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0a080a080a080a080f0f0f0f0f0f0f0f08080808080808080f0f0f0f0f0f0f0f05050505050505050f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 30 => 0xf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0f0f0f0f0f0f0f0f0c0f0c000000000f0f0f0f0f0f0f0f0f0c0f000f0c0f000f0f0f0f0f0f0f0f0f080f080f080f080f0f0f0f0f0f0f0f0f050f050f050f050f0f0f0f0f0f0f0f0f010f010f010f010f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0e0c0e0c0e0c0e0c0
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x9c78e3fffffff87f81fe07f00ff2dd16efffffff0c7c7cc0c78fe63661b3ffffffe07e787807cfc3c1fc0ffffffffc003fff0007fff
  | 1 => 0xa59b2cfffffff9839e1e7833f0f491648fffffff307040cf060e04922000000000060e08180000000205122000000001c0033818381
  | 2 => 0xa99148bffffff99c1e1809c380d69d74efffffff3c707ccfc60fe6b26d93ffffffe67e0879e7c1c3d3759bbffffffcc1f1f33c1e3f9
  | 3 => 0x408000000000003800600000015b36d9fffffff33f3c3cf3e7e1eb665a3ffffffe67e787827ce03d4cca67ffffffcce0f0f04e1f87
  | 4 => 0x21830c00000001801e007803f001a34d9800000003f383ce3e7e1c24412200000000707060070e030205122000000001c0033818381
  | 5 => 0xad9b6cfffffff99f9e1e79f3f0e5806c0000000033f0000f3e0000a64d3200000006707861e70fc312c59620000000c1cf033c19f81
  | 6 => 0xf6afb57fffffffe3e227fe3c713eddb66ffffffffc7c7cf1c781e7cbb65dffffffff818f9e3831fcf952c89ffffffff03110c706008
  | 7 => 0x566eb74000000663e1e7f63c7f2a4c9260000000cc0c3c30c181e0112899000000000e0719c0c1f8fddaecdffffffffe3f1cc7e7c0e
  | 8 => 0x7407a000000007e38001fe30000e5cf2e0000000fc0c7c3fc18fe19b3cd90000001e0f8f1fe0f1f8b1438a00000003c03100fc06380
  | 9 => 0x63851800000007807e01880f800a449220000000cc0c0430c1802024412200000000707060070e037b77dbbffffffff1f1f3ff1e3f9
  | 10 => 0xfffdfbffffffffffffff8fff8ffff7bf3fffffffffffc7f1fff03feed766fffffffff1f8e63f3e073c02e000000003fe0000c7e0000
  | 11 => 0x4002000000000001c000000e0000000000000000000000000003ffffffffffffffffffffffffffffdffeffffffffffff1ffffff8f
  | 12 => 0x4002000000000001c000000e0000000000000000000000000002a7452affffffe6707f60270e3b0225132000000001c0e338183f1
  | 13 => 0x2040000000000000070007000080040000000000038000001c001000800000000000700000038000000000000000000000000000
  | 14 => 0x20400000000000000700070000000000000000000000000000000000000000000000000000000000100000000000000003800000
  | 15 => 0x4206000000000001c070007e00080040000000000038000001c001081800000000000701c001f8002101000000000000e03800070
  | 16 => 0x44802000000000381c600000e00890000000000007038c0000000112000000000000e07180000000201100000000001c0003818000
  | 17 => 0x1eddf6effffffffc7c7cffc78fe4112899000000000e0719c0c1f88224010000000001c0e30000070
  | 18 => 0x1000800000000001c000003800020010000000000038000007000000000000000000000000000005245923ffffffcc1c1033c18381
  | 19 => 0xa99148bffffff99c1e1809c380c1220910000000038383003870182001000000000070000007000000800400000000000e000001c00
  | 20 => 0xfbb5d9bffffffffc7e398fcf81df76bb37ffffffff8fc731f9f03beed766fffffffff1f8e63f3e07068d36600000000fce0f38f9f87
  | 21 => 0x2040000000000000070007000080040000000000038000001c0010008000000000007000000387ddaecdffffffffe3f1cc7e7c0e
  | 22 => 0x4022000000000038000703000008044000000000070000e06000001000800000000000700000038000102000000000000003800380
  | 23 => 0x44a26400000000381c670307e20890040000000007038c00001c0112000000000000e07180000000224000000000001c0e30000000
  | 24 => 0x9504a800000001c1dd801c38ec1080840000000038038003801c02001000000000070000007000000a00500000000000ee00001c70
  | 25 => 0x5022800000000039c00703380002041800000000003800e007e0004083000000000007001c00fc000800000000000000e000000000
  | 26 => 0x91048800000001c1c1801c380c10048800000000380000e380e0004083000000000007001c00fc002a5172000000001cee33819ff1
  | 27 => 0x9524e800000001c1dd871c3fec02841c00000000003b80e007fc004083000000000007001c00fc0048926400000000e0e0c38e1f86
  | 28 => 0xd1268800000001f9c1871f380c1894cc800000003f038ce3e0fc4300980000000007e0001c7c000060130000000000fc00038f8000
  | 29 => 0xd5802000000001f9dde00000e01ab004000000003f3bbc00001c0356122000000007e7778070e0306ac00000000000fceef0000000
  | 30 => 0x5004800000000660000186000008408200000000c00c00300180003569bb000000007e7779c7cffb86ac25400000000fceef00e1c76
  | 31 => 0xf6efb77fffffffe3e3e7fe3c7f2acdd6e8000000cc7c3cfec78fe7cb964cffffffff818f8638303c293249800000033030f0c306078
  | 32 => 0xfbb5d9bffffffffc7e398fcf81cf00b800000000ff800031f80003eed766fffffffff1f8e63f3e072dba6dc00000033e3efcc3e7c7e
  | 33 => 0x5004800000000660000186000008408200000000c00c0030018001081040000000180180060030007dfaeddffffffffe3ffcc7e7c7e
  | 34 => 0x4606300000000603e001f03c000840c280000000c00c003e018e0149924c0000001981878618303c28024000000003300000c300000
  | 35 => 0x50068400000006600001f600700840c280000000c00c003e018e010800000000001801800000000023271b2000000301f0e3f81e3f1
  | 36 => 0x5406a000000006638001f630000a4cd2e0000000cc0c3c3ec18fe149924c0000001981878618303c29334b800000033030f0fb063f8
  | 37 => 0x5668000000000663e1e60000000acd0000000000cc7c3cc0000001599acc000000198f8787d8f03c2a27532000000331c0e3fb183f1
  | 38 => 0x566eb74000000663e1e7f63c7f2acd9260000000cc7c3cf0c181e159b24c000000198f879e18303c2b34010000000331f0f30000070
  | 39 => 0x4b1458800000061c7c1981cf80c9408a00000000c38c00303980010d10680000001801f706003e3821820c00000003003e00c007c00
  | 40 => 0x53649b00000006607de1860f8f0a6c9360000000cc0fbc30c1f1e144122000000019807006180e0028024000000003300000c300000
  | 41 => 0x5b74db800000067c7df987cf8fcb4c9a60000000cf8c3c30f981e164532200000019f070661f0e032c0260000000033e0000c3e0000
  | 42 => 0x4e0670000000061fe001f1fc000860c380000000c00f803e01fe010c10600000001801f006003e007dfaeddffffffffe3ffcc7e7c7e
  | 43 => 0x5c06e0000000067f8001f7f0000b6edbf0000000cf8fbf3ef9fff9601b1000000019f00007df01c028834600000003300e00fb01f80
  | 44 => 0x5f7effc00000067ffdfff7ffffebef9b70000000cfffbff0f9f1f97de12200000019fff7f8070e032fbb7dc00000033ffefcfbffc7e
  | 45 => 0x63800800000007807e000003800c700000000000f00fc000000001801c100000001e000007e001c030038000000003c00000fc00000
  | 46 => 0x63841800000007807e01800f800c70a300000000f00fc03101f0018e10400000001e01f80600300031c00400000003c03f000001c00
  | 47 => 0x73a79d00000007e07e21fe0ff11efdf7effffffffc7ffcffc7ffe5d01e800000001f8e0007f8c00031c38e00000003c03f00fc07f80
  | 48 => 0x63800000000007807e000000000c00e000000000f000003f000003eedf76fffffffff1f8e7ff3fc77ddbecdffffffffe3f1cffe7c0e
  | 49 => 0x64072000000007838001f830000c08e040000000f000383f0001c18e1c700000001e01f807e03fc031c00000000003c03f000000000
  | 50 => 0x60070000000007800001f800000cf9e7c8000000f07ff8ff07ffc59f20200000001e0fff18000e0032279320000003c1c0e3fc183f1
  | 51 => 0x6b9048800000079c7e1801c380cd22e910000000f383833f3870198e1c700000001e01f807e03fc031c38e00000003c03f00fc07f80
  | 52 => 0x70078000000007e00001fe00000c80e400000000f070003f060001ae5d720000001e71f867e73fc335ca0800000003ce3f0cc006000
  | 53 => 0x73e49300000007e07fe1860c0f0e7c0100000000fc0ffc00007001ce1e700000001f81f807f83fc03933c980000003f030f0ff06078
  | 54 => 0x73879c00000007e07e01fe0ff00e00f000000000fc00003fc00001c01e000000001f800007f8000039f3cf80000003f03ff0ff07ff8
  | 55 => 0x7bf4db80000007fc7ff987cf8fcf6efb70000000ff8fbf3ff9f1f9e01f000000001ff00007ff000039f3cf80000003f03ff0ff07ff8
  | 56 => 0x7c0fe440000007ff8007fff0703f91fc8ffffffffff040fffe0e05f01f800000001ffe0007ffc0003dfbefc0000003fe3ffcffe7ffe
  | 57 => 0x7c07e000000007ff8001fff0000f89fcc8000000fff038fffe0fc5f01f900000001ffe0007ffc1c03e03f000000003ffc000fff8000
  | 58 => 0xfffdd9bfffffffffffff8fcf81cfff0000000000ffffffc0000001f99fcc0000001fff8787fff03c3e8bf440000003ffce0cfff9c06
  | 59 => 0x7ff80200000007fffffe00000e0fff0910000000ffffffc0387019ffe0080000001ffffff80000383ffc0000000003ffffff0000000
  | 60 => 0xfffddbbfffffffffffff8fcf8fdfffb267fffffffffffff1c181e1fff24c0000001ffffffe18303c3ffc2540000003ffffff00e1c76
  | 61 => 0x7ffcdb80000007ffffff87cf8fcfff9800000000fffffff0f80001fff26c0000001ffffffe183e3c3ffe4980000003ffffffc306078
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x3870e386d817a06f00be000000025009004247080448d8000000002640920121838014341800000003f80fc00377f0006fbf
  | 1 => 0x419004882060e4000d0600000008100001040408800080000000010200002080811000100000000020400004101022000200
  | 2 => 0x800100110100009020000000000a1008014606088440900000000122408221a0839014101800000021400404111422002320
  | 3 => 0x499000086860e400040000000018102003242408920480000000022044824524028254801800000040c8824880b070481683
  | 4 => 0xc1830419216045902d00000000193264932d2c1cb2a5a0c0000002244c924525028654a41800000024c91244343072828683
  | 5 => 0xc99324996960e5952d06000000190064032d2000b2a40000000003264c9265a5839654b41800000064c9924cb4b072ca9683
  | 6 => 0x4080000820204400040000000002000800420200044010000000000a00200008a10001190000000000000000000000000000
  | 7 => 0x15284482a32384e2246c000000022408904424301444858000000054a1120a8c8e138891b0000000040008008808000481000
  | 8 => 0x15004402a30100e2200800000002a508905464709c448d8000000054a1120a8c8e138891b00000000a1420414111427002320
  | 9 => 0x28409105105801090b000000000448512289090620912030000000a90a64556160c4362c060000000a9422415191c27112360
  | 10 => 0x2b429d157959310fab0980000005587363ab9b0761bb603c000000a90a64556160c4362c0600000015004c02ac080086c1000
  | 11 => 0xffffffd12444a22121c0a2242e1ffffff812a44d009089420a124c000000fdab765fedeed7bebdb600000017254c8aed2d1aa6c5a0c
  | 12 => 0xffffffd13464e22125c0b224be1ffffffa16ac5d409499560a96cfffffff6491528cc4c702ac98b87fffffea9622515191e27112370
  | 13 => 0xffffffd43860c2822684f004f41ffffffa36acdd44b4b9564e97cfffffff46919a88968702c9d0b87fffffe8cab33512c2a559384d3
  | 14 => 0xffffffd4bd62ea86a6cef054f67ffffffa97a44d50d4d9ca0a1a4fffffff52f4000a1a9b390001007fffffea4ab1354342257828493
  | 15 => 0xffffffd5bd66eaa7a7cef274fe7ffffffab7acdd54f4f9de4e9fcfffffff54f1938a8c9f13c893f87fffffea9232515190e07912170
  | 16 => 0xffffffd5bd44a2a7a7cee2246e1ffffffab7a44d54f4f9ca0a1a4fffffff56f4000a9e9f390001007fffffeac0330153c0807938040
  | 17 => 0xffffffe24689344848710489039ffffffab7acdd54f4f9de4e9fcfffffff56f59baa9e9f3bc9d3f9ffffffeadeb37553d3e7793a7f3
  | 18 => 0xffffffe8d5b36d14dc4b195b927ffffffd0a1628a20b8023217203ffffff8b5eadf13331ec53664ffffffff327449a65253aa244a1c
  | 19 => 0xffffffead7bb7d5cdc7b1ddb93fffffffd5af76fab9b8f63bb727fffffffaa02e8157240047748007ffffff52b5cbaac2e388ec5c9c
  | 20 => 0xffffffeac2bb155cd8311ddb019ffffffd4a572aab0b8623b17233ffffffa91a64d56161c4362c0e7ffffff76fddbeef6f3faeede9f
  | 21 => 0xfffffff478e1c6826e85f00df41ffffffe7efdffcdbdbf76dfb7ffffffffcd9b36d9a5a7c69ab4be7ffffff56bddbeae6e3d8eedc9f
  | 22 => 0xfffffff7c6ef36efc971f6f90b9ffffffef01dc0ddf0203ede0103ffffffdfffbffbbfbfffdbf7fffffffffb3f74fb65377afa46fbc
  | 23 => 0xfffffff7ffeffeefeffff6fdfffffffffefffdffddfdfffedfbfffffffffdffe24dbbfbffd12250e7ffffffbff800377f7ff2000200
  | 24 => 0xfffffffbf7ffff7dfdfbbfffbfffffffff749fd4efb63837fec5c3ffffffee03f81df64406ffc8207ffffffcba7af398bee0dd97df0
  | 25 => 0xfffffffdd0f747b7dd01fb7b981fffffff9fbe7df2dfd9ff2bfecffffffff1e3c71e49fa17e43fd07ffffffe3c0003c93f422000200
  | 26 => 0xfffffffeffbb7fdefeff5ddbd3ffffffffd71f58fbd6d0bfbade83fffffff9fbe7df69fbd7f63fde7ffffffefefbf7dbffe7fdbfff3
  | 27 => 0xffffffffffffffffffffffffffffffffffefdfbeff6ffebff5fff3fffffffde3f71fedfe17febff07fffffff7ffdffef7f7ffeeffbf
  | 28 => 0xffffffffd7ff7fffdd7bfffb9bfffffffff7bfddfff6f9fffedfcffffffffe57f9bffe552fffca69ffffffffc07f03ffc880fff9040
  | 29 => 0xffffffffffeffffffffff6fdfffffffffffff9b6fffffffcd5adf3fffffffffeedfffffffd776f4fffffffffff8003ffffff2000200
  | 30 => 0xfffffff300cc06690101a6a0081ffffffe0c1830c00d103401a483fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 31 => 0xfffffff76ecdb6eb6bf5e6ad6f9ffffffeedd9b6dd6d7ebcd5adf3ffffffcd9b36d9a5a7c69ab4be7ffffff9b366db34b4f8d35697c
  | 32 => 0xfffffffb42dd17795931afab099fffffff601b80ef222035f44103ffffffe98b665d61e2c6b63c967ffffffdb36edbbcbcf8d7d797c
  | 33 => 0xfffffff380ee066d8101b6f0081ffffffe1ebc7dc09d99760bb6cfffffffc1c3871801b206c036d07ffffffdb36edbbcbcf8d7d797c
  | 34 => 0xfffffff5e0e786a7e981f27d2c1ffffffe8f1c38d04dd0be01be83ffffffcfdfbff9b7b7eedbf6fffffffff9caf73736c2a5db784d3
  | 35 => 0xfffffff738ecc6eb2785f6a4fc1ffffffedffd7fd9dddffe9bbeffffffffdbfeadfb3bbbfd53674ffffffffafef3f753f7e7f93eff3
  | 36 => 0xfffffff780ee06ef8101f6f0081ffffffefffdffddfdfffedfbfffffffffdfff36dbbfbfff9ab5be7ffffffbbf76fb75b7fafb56ffc
  | 37 => 0xfffffff7ffab7eefefff54d9d3fffffffeffe000ddfdffc8000803ffffffdf9bbedbbfa7c7dbf4be7ffffffbdef77777d3e7fb7a7f3
  | 38 => 0xfffffff7ffeffeefeffff6fdfffffffffefffdffddfdfffedfbfffffffffdfff36dbbfbfff9ab5be7ffffffbfff7ff77f7fffb7efff
  | 39 => 0xfffffffaf7fbff5cfcfbbddfb7ffffffff5c1f70eb9f1037bbe483ffffffe7d7dfbcd7f72eedfef9fffffffc3878e3883e40dc87da0
  | 40 => 0xfffffffbf7ffff7dfdfbbfffbfffffffff6edfbeef2fbe37f5f7f3ffffffed43f51de57406feae607ffffffd807e03bc8880dfd1040
  | 41 => 0xfffffffbf7ffff7dfdfbbfffbfffffffff7cdff6efbf3e37ffe5f3ffffffef5ffdfdf775eeffee6ffffffffdc07f03bec880dff9040
  | 42 => 0xffffffffe0ff87fff981ffff2c1fffffff8f1e38f24fd0bf21fe83fffffff1e3c71e49fa17e43fd07ffffffdfbffffbefefddfffdff
  | 43 => 0xffffffff80fe07ff9101fff2081ffffffffffffffffffffffffffffffffffee3fb1ffede17ffdbf07fffffffbc7ee3fdbfc2ffd7fe0
  | 44 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeedfffffffd776f4ffffffffffbfffffffefdffffdff
  | 45 => 0xfffffffc78b147927e85590bd01fffffff8f0000f24fd088000803fffffff0e3c31e48da17e41bd07ffffffe007803c90800fc81000
  | 46 => 0xfffffffc78f1c7927e85f90ff41fffffff8f1a30f24fd0bd21ec83fffffff1e3061e49fa178035907ffffffe3c78e3c93f42fc87fa0
  | 47 => 0xfffffffe7af9d7da7eb5fd8ff59fffffffaf1eb8f66ff0bf65ff83fffffff403d01ecc4407ec88207ffffffe3c78e3c93f42fc87fa0
  | 48 => 0xfffffffcfd000796fece4000401fffffff92be4df2d2897f2a524ffffffff9ebe75f69fad7f63fd67fffffff217c8bed2c18fec580c
  | 49 => 0xfffffffd80f607b79101fb72081fffffffa49e94f666383f64c5c3fffffff3f7cfbe5bfb3fe57fd9fffffffe7e9137cb7f672828693
  | 50 => 0xfffffffe46f937da5871fd8b039fffffffbfbefdf6fff9ff6fffcffffffff7f6cdbedfff3d656f49fffffffedefb77dbdbe7fdbb7f3
  | 51 => 0xfffffffeffbb7fdefeff5ddbd3ffffffffdaff6ffbdb8f7fbb727ffffffffbffefff7bfbfff77fdfffffffff3f7cfbed3f7afec7fbc
  | 52 => 0xffffffff00fc07fb1101ffa2081ffffffff8dfe6fffb2e3fff6173fffffffbffefff7bfbfff77fdfffffffff7fe4dbef7f7ff246b3c
  | 53 => 0xffffffff7ecdb7fb7ff5e6ad6f9fffffffefd72eff6ffeabb17a73fffffffde3f71fedfe17febff07fffffffb37edbfdbcf8ffd797c
  | 54 => 0xfffffffff8ffc7ffff85fffffc1ffffffff2bfcdfff2a97ffe534ffffffffe03f81ffe4407ffc8207fffffffbf7efbfdbffaffd7ffc
  | 55 => 0xfffffffffffffffffffffffffffffffffffeffffffffbf7ffff7fffffffffe03f81ffe4407ffc8207ffffffffffffffffffffffffff
  | 56 => 0xffffffff99fe4fff970ffff2d87ffffffff11fc0fff260bffe4903fffffffe03f81ffe4407ffc8207ffffffffffffffffffffffffff
  | 57 => 0xffffffffd7ff7fffdd7bfffb9bfffffffff7bfddfff6f9fffedfcffffffffef7fbbffedf3fffdbf9ffffffffcaff37ffcaa5fff94d3
  | 58 => 0xffffffffff9917ffffff4d8b419fffffffffe000ffffffc8000803ffffffff9bfedfffe7c7fffcbe7fffffffebffbfffeebdfffdcdf
  | 59 => 0xffffffffffcdb7ffffffe6ad6f9ffffffffff76fffffffebbb7a7ffffffffffd9bbffffffbc9d3f9ffffffffff9137ffffff2828693
  | 60 => 0xffffffffffddb7ffffffefaf6f9ffffffffff9b6fffffffcd5adf3ffffffffff36dfffffff9ab5be7ffffffffffffffffffffffffff
  | 61 => 0xffffffffffffffffffffffffffffffffffffffc0fffffffffe4903fffffffffff7dffffffffebffe7ffffffffff7fffffffffb7efff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xe4bc89784bca45e4e4e1bc8d634eae1866e4eab589734bc70553a4bba45f4e4e1c589784bba449454eae19d584e19c473e4c77c6c424bca4473e4bca449444e1bc594e4e165553a4e4c57c784eac7896c4eae18e604eae465564e1a947364eae166564bca449434
  | 4, 0 => 0xea8970654e5eae1aa47365eabc8979715e1bcb247365eae19d47375e1b77c793b5eae1554a3b5bc70554e425eae165564e5eae1bc8e635e1bca749445bca49b4e445e1cf6555455bcaf7c4e445eae1d19b605efe165552e5f1e4bc89795e1d17c68425e1bb9b4e365e4c57c4e435e1cfbca75f5f4e4bc89795eae19c473f5e1bcb1492f5f7bca45f4e5e1bc974e365f1e165552e5ddbc7c4e445bca44e47445e1bc6349415f1bca449455f7bca449455
  | 4, 1 => 0xeac58979705bca7a447445e1bba75f4e5e1c5894e435e1c57c79425e1bc7547365ba827c4e455e1d7bc79495eae16547365e1bba749455eae6bca75b5bba49b4e4557c70654e425e1bb7c4e3f5eae1c579565bbaf7c4e455eec77c6c455eae18e4a2f5eae48979655e1cfbc89795e1bc96564e5e1c58975455e1bc9a4e365bc7c76702e5eae17a6e2e5e1bc99632e5e16b6555455e1c58979415e1bc89764e5ddbb7c4e455bba44e47455eae18979665
  | 4, 2 => 0xe1c5894e445eac7894e375eae4bc79565e1d4d04e455e5bc914e455bba7a447455e4bc8975455e1cfbc9b635e1dfbc5f4e5e1aa7c4e445eae1c59b635bc7c614e445e1bc75552e5e4bc8979415cfbc7055455e1bc5c564e5e1ca7c6c425e1bc75492f5e1c5b689795ece165552e5e1c58979745bca49a4e455bca44741365eac77c6c2e5e1bc89774e5eae1cd9b635eae1d886795e1bc564e415eae8bc9b625eae1ca896c5eed37c6c455e4c4bc7c795
  | 4, 3 => 0xe1bc924e435e1df9c47455e1bca749435bca49b4e4357c706b65455e17c76652e5e4bcb689795e1bc97634e5e1c97c6c455e4bc8979745b87c614e455e1d67c6c455eae166552e5eee165552e5bca4994e365f1e1c589795dfbca447455c77c4e42375e1b665552e5f4e1c589795d3bc9b4e435e1bc98634e5eae6bc89735e165554e425d3b99b4e455cf7c7065455e4bc894e435e1c4bc89795eae165562e5e1bc74564e5e1c5c389795e1bca75e4e5
  | 4, 4 => 0xe4bc894e445e16564552e5e1bc5d4e365e5bc7c6b455e4c57c75455eae1caa7585eae9bc88795e1b89b634e5eae7bc9b635eae4bc9b635e1bc9663495eae465552e5
  | 5, 0 => 0xece17c79652e6f0e1bc9b634e6e1bca79649456eee1bc9b634e6e4bc894e45416eae17a6e4e456eae1e09c47456e1bc554e412e6e1bc7c63412e6eae1bc9b63496eebc70554e456e1bcb69b634e6e1c5b6894e456eae4e1bc89796f1bc7c79702e6eae1bca75b456eac5a47c4e456f1e1bc89794e6e1bc4e49412f6e1bc8979412e6eae1bc9b4e366f1e4c57c4e456f7bca7a447456eae1c5897c796eae1bc554e3b6bcb670554e456f4e1bc89794e6e4bcb67c792e6eae1bc7c633b6f1d37c4e45376eacaa47c4e376eee1d17c68456
  | 5, 1 => 0xeae1bc7c6c366eabca47c49456e1bca74945416ee7c70654e456eae1aaa747456f3bc827c4e456eee1bc79552e6eae18979654e6eae1d17c60456e1c5c3894e456eacc7c704e456f7e1aa7c4e456ead3bc7c792e6eae1bc9b604e6eae19c7c4e3f6b67c70654e456f1e1bc7d4e456e1bcb679552e6eabca7a45f4e6b6a49c7c4e456eabc8979702e6eae1bcb347366eae1d19b4a2f6eae1bc8e4e2f6f2e1bc7d4e456f6bca7a447456eabca7a449456eabca47c4e3f6eae8e1bc89796eae1bc5f564e6eae17c664e456eae1bc79562e6
  | 5, 2 => 0xeae1ca7c584e6eac7bca747456eae17c6d4e456eae4bc897c796e1bc74554e2e6eae1aa7c4e366f1e1c5894e456eae1bc904e366eee1bc9b4e366eae19d7c4e376eac77c6c4e456e1bcb689792e6f4e1c5894e456e1bc8979742e6eae4bc79552e6eee1c57c7945600eae1c589795eabca47c792e6f1bc70554e456e1bca75f4e416eac57c704e456f1e4bc7c792e6eae1bc9b624e6e5bc7c4e45396eae17c65552e6f5bca07c4e456eae1d1554a456e1bcb69b4e366eae1bc896c456eae1d5894e456e2bc7c4e45056e1bca74741366
  | 5, 3 => 0xeac7bc894e456eae17c654e366eabcab7c4e456f1e1bc79552e6eae1ca7c6a4e6ede1bc9b4e366eee1d87c6c456eae1bc924e2f6eae1bc8973456eadabc7c4e456eee1ca7c6c456eae17c6c4b456eae1bc6349456e1c57c79412e6eae8e1bc9b6367c7065644e456eae17c6c4c456ead37c6c4e456eae17c79662e6eee17c79652e6ea7c70654e2e6ead9bc894e456e1bca75f5c4e6eabc7c79712e6eabc9b63614e6e1bc894e41366e4bcb6894e456e1bcb67c79496e1b67c79652e6efbc70554e456eae1bc9b632e6eae1a76547456
  | 5, 4 => 0xbca47c4e41366eae1ca7c6c2e6eae1c59b4e2f6e17c7965642e6eaaaa47c4e456f1e1bc89792e6eae1bc79564e6eac57c79702e6ead3bc894e456e1bcb6a75f4e6eae1bc7c79326eae1c5bc89796f4e1bc89792e6eae1bca74845600eae165552e5f1e1bc9b4e366ecbc7c79702e6efe1bc79552e6f7e1bc9b4e366eae17c694e456e1bcb6a749456eae1d1bca75f6ebbc827c4e456bca7a44745416e1bc89794e416e4c57c4e45416eae1bc894e3d6eae189654e456eae1cd9b4e2f6eae47c79652e6eae1bc9b564e6f17c70654e456
  | 5, 5 => 0xeae1c5554e456eae1db894e456e1c57c79742e6eec77c4e45376eae1c57c63456eae1bc5f4e366f7ddbc7c4e456eae1caa747376f7bca44e47456eae1bc867c796e1bc9b96634e6eae1c58979456eabca4894e456eee165554e456eabc8979704e6f1e4bc894e456f1e1bc7c79496eae1d89e4e456f1e17c79652e600eae1bc4e315eee1bc7c793b6e3bc7c4e450f6eae1bc9b4e356f4e4bc894e456eabc7c704e3b6eae1bc7c6e2e6ead1a47c4a456eae1bc9b4e336eae1dc854e456f1e1bc9b4e3d600eae4bc89795e1b665554e456
  | 5, 6 => 0xeae1bc65552e6eae165554e2e6f1e1bca749456e1bc9b634e416eae1bca7473f6eae1ca894e376eed37c4e45376bcb67c79702e6f1bca49b4e456e1c5894e45416eabca77047456eabcafa747456eabcad7c4e456f7e1bca749456bcb6a7a447456f7bca49b4e456e1bcb689794e6eae1bc7947366eae17c794a3b6eae18979652e6f7e1bc7c4e3f6e4c5b67c4e456e1bc8979744e6f7bcaf7c4e456eae1bc7c6f2e6e4bc7c79412e6ead87a704e456eae1d1bc89796eaa47c654e456eaddbca747456f1d3bc9b4e456e1c5b67c792e6
  | 5, 7 => 0xeae8e1bca75f6f1c77c4e45376eae18e7c4a456eae1bc894e3f6eae1ac7c4e456eae1d57c792e6eae17c684e3b6e1bc894e412f6e1bc964e492f6eabc89704e456eabca49b4e366e1cd967c4e456e1bc4e4741366ead2bc7c4e456eabca44745366eae1d87a792e6f1e165554e456ead17c704a456e1bc9b964e366e1c5c37c792e6f1e1d4d14e456eac77c4e372e6e1b6a79c47456eae1bc564e456eebc7c79702e6e16564554e456f7e1bca75f4e6eae1bc887c796eae1bca758456eebca7a447456eae1bc7c79346f1e1bc924e456
  | 5, 8 => 0xeae1d1bc9b636e4bc7c79742e6f0bc7c614e456ece1c57c79456e1bc9b4e41366eae1d8864e456eae1bc9d47456eae1c579552e6eae4bc8979456f1e1c57c792e6eee1bc7d4e456efe165554e456ece1bc79552e6eae1c87c4e3b6e4c5c37c4e456e1bcb67d4e456
  | 6, 0 => 0xeae1bc7c7a792e7eae1bca7474529700eabc7c792e006eae1d4d17c4e457eae1bc7c524e45700eae1bc89792e6ead8bc7c704e457eae1bc9b4e492f7eabc7c704e452e7eae1bc894e450e7eae1cd9b7c4e45700eabca47c4e29600eae1894e45036eae1bca77c792e7eae1ca7c4e47377eae1bc7c4e45217eae1d57c4e45247eae1bc927c4e45700eae1bc9b4e366eae1bc8f7c4e457ead3bc7c794e457eae1d57c4e45297eae1d1c87c4e457eae1ca7c4e4d37700eabc704e45176eae1d87a4e45247eae1bc7c4e3b2f7eae1bc7c794e107eae1bc954e452f7eae1d87a4e45297eae1bca77c49457eae1bc844e47457
  | 6, 1 => 0xeabca47c45246eae1bc7c4e403b7eabc7c704e4745700eae1cc7c4e296eae1bc7c4e45047eae4bc7c79452e700eae4bc894e45600eae1bc7c79496eae1bc7c4e45097eae1bca7954e45700eae17c79652e600eae1bc7c792d6eae1d1bca747457eae0bca47c4e457eae1d1bc554e457eabca47c794e45700ea7c4e2903006eae1bcb47c5f4e7eae1d1bc7c6345700eae1bc2924176eabc7c704e45377eae1bcb47c792e7eae1bc9d7c4e457eae1bc9b4e2f037eae17c65554e457eae1bc7c5f4e407eae1bc7c4e45327eae1c5bc894e457eae1bc554e45247eae1bc7c79402e700ead3bc7c4524600eabc7c5f4e006
  | 6, 2 => 0xeae1d1bc894e457eae1bcb49b4e2f700eae1be7c45206eae1bc70554e45700eae14e2917036eabc7c70654e457eae1bc7c5f5a4e7eae1bc807c4e45700eae1c57c4e29600eae1bc4745066eabca2a07c4e45700ea7c452403006eabca49c7c4e457eae1bc79554e2e7eae1bc9b4e402f7eae1bc904e452f7eae1cc7c794e45700eabc9b4e2f006eae1bca74745037eae1debc7c4e457eae1bc554e45037eae1bc894e45297eae1bc7c584e457eabca47c4e45067eae1bc867c4e457eae1e09c7c4e45700eae1bc792e176eae1bc89874e457eae1bc9b634e457eae1bcb3a747457eae1c59b7c4e457eae1d17c4a45297
  | 6, 3 => 0xeabc554e4500600eabc7c704e296eae1bc7c604e45700eae1ca7c37246eae1bc7c6a4e457eae1bc894e452f7eabc84827c4e457eae1c57c7b4e457eae1bc4e4745367eae17c4e4a453b700eaa47c4e45036eae1bcb37c4e36700eae1bca749456eae1bca79b49457eae1bc894e45177eae1c57c794e457eae1bc7c5f4e377eae1b47c4e453b7eae1bc7c79372e7eae1ca7c7b4e377eae1d17c4a452f7eae1bc897c794e7eae1d87a4e45407eae1bca77c6c457eae17c654e4524700eae1cc7c4524600ead87a4e45006eae1bc9b4e4a2f7eae1bc7c4e45087eae1d17c4a45177eac7bc7c4e45247eae1d8bc7c792e7
  | 6, 4 => 0xeae1bc7c624e457eae1d1a77c4a457eae1bc7c4e452a7eae1bc9b4e2f2e700eae165554e456eae1bc554e4a457eae17c654e452f7eae1d1a27c4e457eae1c0bc7c4e457eae1bc7e7c4e457ead3bc7c4e45247eae1aaa77c4e457eae1bc887c4e457eae1bcb4a747457eae1bcb4554e457eac7bc7c4e452f7ead3bc7c4e45297eae1bc7c4e450c7eae1bc7c4e45347eae17c654e45177eae1bc7c5f574e7eae1bc7c4e4538700eae1452417036eae1bca7904e45700eae1c57c4524600eae1bca75f4e6eae1bc894e45037eae1bca74745407eae1bc7c514e457eae1bc554e45407eac7bc7c4e4517700eabca74745006
  | 6, 5 => 0xeae1bc897a4e457eae1bc9b4e4d2f7eae1bca77c7345700eabc894e45006eae1bc7c4e45307eae1bca29b4e457eae1bc4e49452f7eae1bc8979452e7eae1bc7c4e450d7eae1bc7c4e453c7eae1d57c4e452e7eabca47c4e45247eae1bc7c4e450e7eabca47c4e45297eae1bc7c5b4e457eae1ca7c6c4e457eae1bc7d7c4e45700eae1c17c4e27600eabc7c7045246eae1bca7894e457eae1bcb07c4e457eae1d87a4e452e7eae1d17c4a45407eae1bc89854e45700eac77c4e45376eae1bcae7c4e457eae1bc9b4e372f7eae17c70654e45700ead17c4a45006eae1bc9b4e45367eae1bc7c79652e7eae17c79654e2e7
  | 6, 6 => 0xeae1bc7c4e4507700eabca7a44745600ea7c704e4503600eae1bf7c4e29600eae1bc89794e6eabcb3a47c4e45700eae4c57c4e456eabc7c70554e45700eae1d14a45176eae1cc7c4e45297eae1bca74745377eae1bc554e4537700ead37c4e45376eae1bc7c4e45017eae17c654e4540700ea7c654e45006eabc7c63614e457eae1d87a4e4d457eae1bc554e452e7eae1a77c654e457eae1bc7c4e45197eae1bcb4894e457ead1bca47c4e457eae1bc7c63452e700eae1c57c792e6eae1cabca747457eac7bca77c4e457eae1bca87c4e457eae1bc7c6e4e457eae1bc894e45407eae1d87c6c4e457eae1bc7c6c452e7
  | 6, 7 => 0xeae1bc65554e457eae1bc9f7c79457eae1bc894e45377eae1bc9b7c4e1d7eae1bca17c4e457eae1bc7f4e452f700eae17c2924036eae1bc7c73452e7eae1bc7c4e37367eae1bc7c794e3b700eae1654e4517600eabc4e2917006eae1d8bc894e45700eac7bc4e4517600eae1bc7c5f246eae1c57c4e45297eae2bc7c4e45067eae1bc817c4e457eae1cabc894e45700eae1bc4e2f0b6eae1bc7c6f4e457eae1ca7c4e37247eae1bca77c4c457eae1bc7c534e457ead3bca77c4e457eae1bc7c4e45147eae1c5897c4e457eae1cbbc7c4e457eabca47c4e45037eae1bc7c7b792e700eabc7c79702e6eae1bc554e4d457
  | 6, 8 => 0xeabca47c4e4a45700eae17c792e036eae1bc9b8a4e2f7eae1c6bc7c4e45700eae1bc4e450e600ead3bc4e45176eae1bca75f4e457eae1bc7c674e457eae1c57c4e452f700eae1bc844e266eae1bc7c79552e700eae1bc7d4e456eae1bc7c4e451b7eabc7c704e45247eae1d8bca64e457eae1bc7c4e451a700eae1d57c4e296eae1d4bc4e452f7eae1c57c4e4517700eabdbc7c45246eae1ca7c4e372f7eae1bca79b4e36700eae1d87a4e296eae1bca74745367eae1bc7c4e3d2e7eae17c654e452e7eae1bca57c79457eae1ca7c4e37177eae1dcbc894e45700eabc827c4e296eae1bc7c4e451f7eac7bc7c4e452e7
  | 6, 9 => 0xeae1bc894e4536700eabca44e45176eae1bca77947457eae1bca37c4e457eae1bc9b7c4e367eae1bc837c4e457eae1cc7c4e4540700eae1d87a45246eae1c2bc7c4e457eabc7c704e4517700eacc7c4e45006eae1d19b7c4a457eae1bc8e7c4e457eae1bc7c4e45127eae17c654e47457ead3bc7c4e452e7eae1d57c794e457eae1c5bc7c792e7eae1bc7c4e45357eac7bc7c4e4745700eae1bc7c2e186eae17c654e4d45700eae1bca747296eae1bc7c4e4533700eae1bc554e29600eae1bc9b2f246ead1bc7c704e457eae1d87a794e457eae1bc9b934e2f7eae1bc7c4f4e45700eae17c5f4e03600eabc452417006
  | 6, 10 => 0xea4e45170300600eac57c4e45006eae1c57c79452e7ead8bca47c4e45700eae1bc554524600eae1c5894e456eabca47c4e452e7eae1bc7c4e45227eabc7c79704e2e7eaddbca77c4e45700eae1d17c4a296eae1bc897c792e7eae1ca7c4e40377eae1bc7c504e457eae1c5a77c4e457eabc7c704e45037eacabca47c4e457eabca7a44e4745700eaca7c4e37006eae1bc7c4e450a7eae17c4e4b45377eae4c5bc7c4e457eae1d4bca74e45700eabc70554e456eae1bc9b894e457eae1bca79b794e700eae4bc7c792e600eae1d57c45246eae1caa77c4e377eae1e0bca747457eae17c4e4c45377eabc7c704e452f7
  | 6, 11 => 0xeabc7c7a704e45700eae1ca4e37176eae1bc897b4e457eabca7a49b4e457eae1bca77c4e3f700eae17c654e296eae1bc89794e457eabca77c704e457eabcafa77c4e457eae1d1bc7c5f4e7eae1d1bc7c792e7eae1bc7c4e452c700eae1bc7c4e1c600eac7bc7c4e296eae1d17c7b4a457eae1bc7c794e367eae1bca79c47457eae1bc7c4e45157eae4bc897c4e457eae1bca69b4e457eae1bc7c4e452b7eae1d17c794a457eae1bc7c4e45027eabca47c4e45377eae1bca74745067eae1bc9b7c4e3d700eae1bc894e29600eae19b4e2f036eae1c57c4e45407eae1bc9e7c4e457eae5bc7c4e453b700eae1bc9b634e6
  | 6, 12 => 0xeae1d1bc9b4e2f7eabca49b7c4e45700eae1bc4e45126eabc827c4e45297eabca47c4e45367eae3bc7c4e45107eae1d17c684e45700eae17c654524600eabc7c2924006eae1bc7c79702e700eac7bc7c4524600ead3bc7c4e296eae1bca7a447457eae1bc9b4e2f247eae1bc7c5f4e037eae1bc8b7c4e457eae1bc7c792e037eae17c7b654e45700eae1bc7c514e600ea7c70654e456eae1ca7c4e372e700eae1bc79552e6eabc7c704e4a457eae1bc7c792f2e700eae1a7474503600eae1bc894524600eae1554e4503600eae1c54e45176ead3bc9b7c4e457eae1bc7c792e177
  | 7, 0 => 0xeae1bc7c7b4e453780000eae1cc7c4e45600eae1d8bc7c4524700eae1bc7c452e247eae1bc7c4e4524038eae1bc7c4e4529038eae1bc7c794e45378eae1d1bc7c4e4517800eae1bc7c4e4729700eae1cabc7c45247eae1bca7a47c4e45800eae1bc7c734e457eae1bc7c4e452f24800eae17c4e454003700eae1bc7c4e4d297eae1bc7c7b4e452e8eae1bc7c4e452f2980000ea7c4e45030060000eae1bc4524176eae1d8bc7c794e458eae1bc7c4e4524178eae1bc7c794e452e8eae1c1bc7c4e45298eae1cabc7c7b4e458eae1bc7c4e452917800eae1a77c4e4503700eae1bc7c4e3729700eae1bca79b4e45700eae1bc4e4517107eae1bc7c4e452420800eae1d17c4e4a457eae1bc9b7c4e4d458
  | 7, 1 => 0xeae17c4e452e037eae1d1bca77c4e458eae1bc7c4e454024800eae1bc7c4e4b457eae1bc7c79654e458eae1bc7c7a4e4524800eabc7c4e4524007eae1bc7c4e4540298eae1bc7c7a4e4529800eae1bc7c4e453d700eabc7c4e452900700eae1bc7c4e4c457eae1bc7c4e452f03800eae1bc9b7c4e29700eae1bc7c4745247eae1bca77c4e45248eae1bca77c4e452980000eae14e4517036eae1bc7c4e45170380000eae1c57c4e45600eae1bc7c4d4524700eae1bca27c4e45700eae1bc7c4e450b70000eae1ca7c4e37600eae1bc7c45241d7eae1bc7c794e4745800eae1bc7c453724700eae1bc7c4e4511700eae1bc7c4e45367eae1bc7c794e4d45800eae1bc7c4e29267eae1d1bc7c4e452f8
  | 7, 2 => 0xeae1bc7c4e4a4517800eae1bc7c4e45067eae1bc897c4e452e800eae1bc4e452417700eae1bc4e452917700eae1bc7c452423700eae1bc7c7b4e297eae1bcb47c4e45178eae1bc7c4e45402f800eae17c4e4745037eae1bca77c4e4503800eabc7c4e452f00700eae4bc7c4e452e700eae1bc7c794e29700eae1bc9b7c4524700eae17c4e4d45037eae1bc7c4e4540178eae1bc9b937c4e45800eabc7c4e4517007eae1bcb3a77c4e458eae1bc9b8a7c4e45800eae1bc7c4e4510700eae1bc4e4517167eae1bc847c4e452980000eabc7c704e456eae1d1bc7c4e45408eae1c5bc7c4e452e8eae1bc7c4e4a4529800ead1bc7c4e4500700eae1bc957c4e457eae1bcb47c4e45248eae1bcb47c4e45298
  | 7, 3 => 0xeabc7c7a4e4500700eae1bc4e4517037eae1bc7c4e452e17800eae1bc907c4e4570000eae1bc7c5f4e6eae1bc7c4e4d452980000eae1bc7c792e6eae1cabc7c4e45178eae1bca77c4e4540800eabca77c4e4500700eae1bc7c7b4524700eae19b7c4e4503700eae1bc7c4e29257eae1bc7c4e45241d8eae1bc7c4e453724800eae1bc7c7945247eae1d1bc7c4e452e8eae1bc7c4e4537298eae1d8bc7c4e45248eae1bc7c7b794e45800eabc7c79704e457eae1d8bc7c4e4529800eae1bc7c4e45257eae1bc7c4e452e29800eae1d1bc4e45177eae1cabc7c4e452480000eae1bc7c29246eae1bc7c4e4a452f8eae1bc7c544e45298eae1bc7c4e4540038eae1bcb47c4e452f800eabc7c4e4503007
  | 7, 4 => 0xeae1bc9b4e2f6eae1cabca77c4e45800eae1bc4e4540177eae1bc7c4e4d45038eae1bc9b7c4e452480000eabc4e451700600eae1bc7c4e4518700eae17c7b4e45037eae1bc7c4e4d452f800eae1bca74e4517700eae1d87c4e4537700eae17c794e4503700eae1bc897c4e457eae1bc7c4e4d4517800eae1ca7c4e45377eae1bc7c79554e458eae1bc7c4e45372f8eae1d1bc7c4e47458eae1bc7c4e4a45408eae1bc7c4e452e03800eabc7c4e4a45007eae1bc7c4e4537178eae1d1bc7c4e4d4580000eae17c4e29036eae1bc7c4e452f2e8eae1bca77c4e4a45800eae1bebc7c4524700eae1bc7c4e46457eae1bc7c7a4e45408eae1bc7c4e4745298eae1bcb4a77c4e458eae1cabc7c4e452f8
  | 7, 5 => 0xeae1bc9b7c4e49458eae1bca77c4e4d45800eae1d1bc7c4e29700eae1bc7c4e452d7eae1bc7c4e454037800eabca7a47c4e45700eabc7c4e4537007eae1bcb47c4e452e80000eae1d57c4e456eae1bca77c4e4537800eae1bc7c4e29247eae1d8bc7c4e454080000eae1d87a4e45600eae1bc7c4645247eae1bc7c4e45402e800eae1bca67c4e45700ead8bc7c4e45007eae1bc7c7a4e452e800eabc7c4e452e00700eae1bc4e4a4517700eae1bc7c4e2927700eae1bc894e452e7eae1d1bc9b7c4e458eae1cabc7c4e4540800eacabc7c4e4500700eae1bc8c7c4e45700eae1bcb44e45177eae1d8bca77c4e458eae1bc7c4e4524238eae1bc7c4e4745038eae1bca77c4e452e80000eae17c4524036
  | 7, 6 => 0xeae1d8bc7c4e452e8eae1bca77c4e453680000eae1d17c4a45600eae1d1bc7c4524700eae1bc4e4537177eae1bc7c794e45178eae1cabc7c4e452e800eae1bc7c4e29037eae1d1bc7c7b4e45800eae1d8bc4e45177eae1bcb47c4e4745800eae1bc4e452e17700eae1bc7c452924700eae1bc7c4e2f297eae1d1bc7c794e45800eae1cabc4e4517700eae1bc7c794e2e700eae1c1bc7c4e297eae1bc7c4e474540800eae1bc7c4e2917700eabc7c4e4745007eae1bc7c7b4e45248eae1bc9b7c4e45038eae1bc7c7b4e45298eae1bc7c7a4e4d45800eae1cebc7c4e4570000eae1bca7474560000eae1bc554e456eae1bc7c794e4524800eae1bc7c45241e700eae1bcb37c4e45700eae1bc7c4e49457
  | 7, 7 => 0xeae1c8bc7c4e4570000eabc7c4e2900600eae1bc7f7c4e45700eae1bc7c452403700eae17c4e4524037eae1bc9b7c4e4a458eae1d8bc7c4e4d4580000eac7bc7c4e456eae1cabc7c4e4745800eae17c4e452903700eae1bca77c4e297eae1bcb49b7c4e45800eae1bc7c684e45700eae1bc7c452f247eae1bc7c79704e458eae1cabc7c4e4d45800eae1bca57c4e457eae1bc7c7b4e45038eae1bc9b7c4e4540800eae1bc7c5f4e457eae1bc7c4e45372e800eae1bc9f7c4e45700eae1bc7c452417700eae1bc7c79452e700eabc9b7c4e450070000eae1bc894e456eae1bc7c794e4503800eae1bc4e4d4517700eae1bc79554e457eae1bca79b7c4e45800eae1bc7c4524207eae1bc7c794e452f8
  | 7, 8 => 0xeae1bc7c794e4a45800eae1bca74e474570000ead3bc7c4e45600eae17c4e452f03700eae1bc7c544e457eae1bc7c4e45241e800eae1bca77c45247eae1bcb47c794e45800eae1bc9b4e452f700eae1bc7c634e45700eae17c4e451703700eae1bc847c4e297eae1bc7c794e4540800eae1bc9b4e4517700eae1bc4e4517117eae1bc7c7a794e45800eae1bc7c6c4e45700eabc7c794e4500700eae1d4bc7c4e45700eae1bc4e451713700eae1bc9b7c794e700eae1bc7c4e4a297eae1bc7c4e4745378eae1e0bca77c4e458eae1bca77c794e45800eae1bcb47c4e29700eae1bc7c4e453b7eae1bc7c4e4d4537800eae1bc847c4e45700eae1bc7c4e4029700eae1bc7c7a4e2970000eae17c654e456
  | 7, 9 => 0xeae1d1bc7c4e452480000eabca47c4e45600eae1bc947c4e45700eae1bc7c724e45700eae1bc794e45177eae1d1bc7c4e4529800eae1d1b47c4e45700eae1d8bc7c4e29700eae1bc7c4e2e29700eae1bc7f7c4524700eae1bc7c4e451d700eae1bc7c4a45247eae1bc9b7c4e4537800eae1cabc7c4e29700eae1c57c4e452e700eae1bc7c544e297eae1bca79c7c4e45800eae1bcb47c45247eae1bc7c4e45292480000eae1bc4e29176eae1bc7c7b4e4a458eae1bca77c4e4506800eae1bc7c4540247eae1d8bc9b7c4e45800eae1bc7c7a45247eae1bc9b7c4e452e800eae17c79654e4570000eabc7c452400600eae1bc7c4e29287
  | 8, 0 => 0xeae1bc7c4e45377eae1d8bc7c4e457eae1bc7c4e452e7eae1cabc7c4e45700eae1bc4e45176eae1bc7c4e4a457eae1bcb47c4e457eae1bc7c4e45407eae1bc7c7a4e45700eabc7c4e45006eae1bca77c4e457eae1bc7c4e45037eae1bc7c4e452f7eae1bc7c4e45177eae1d1bc7c4e457eae1bc7c4e45247eae1bc7c4e4529700eae17c4e4503600eae1bc7c45246eae1bc7c7b4e457eae1bc7c794e45700eae1bc7c4e296eae1bc9b7c4e457eae1bc7c4e47457eae1bc7c4e4d457
  | 9, 0 => 0xeae1bc7c4e456
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xefb2e98cee0bfdaddb7a8e07da602e27c5dd1d09bf7a9962a2db57059e6bc32897966b2f8381e607801d76e06dfcaa336de56a1362ab8946622cbbd35412a3e652fd193252396841469340293f5101d936f34a6c2ecf9c31197a9cc2
  | 4, 0 => 0x6713ca05658204056522041c64a5333b6498bc3e6453ba45621cb09e5cd6e3905a507b5b59dd184658f673025805325c56a7d6fe562542c155c251b1543ac5e5527eca92516b8d644cf2faed4ca32d184c71063a4756423645443b2744c8895143742e44430a45bb415cded140d09c61408098dc405da18e3d8d74483c7195453ae4950c3aa3f02039160fe6376caca8339676de3375ee852d4c8be629be949e29931cb82891ac8324f2365d231a5073226962261f4fe3fc1dc7e0f51db549921cf7c45a1c3ba9bd1a3637cb193689451899f9c417eb4451177870d9150ebf6b0d950c550d88231d0b7821960b72bfa508a2925f075548a505a512f80250207f
  | 4, 1 => 0xe123116adcad62d2dbc149d9d9e963efd9ae16add96093d5d83f246bd7e754f0d7130a24d5f2c1dad420c42bd172c995d1515a1dd150ccd0cc0da8a4cbb09df6ca755605c86cf6a1c6bf81a7c6a41dedc4fa9d97c083cb0abfb82e28be569f22bda908aababa9a02b5ec599fb55291fdb4412943b292e3a5b1004fedb052aac4add61fbfaca9b4afa7097815a0283a6a9f3194269a6ce5ee989d689a980d5f46952a7433946ce77d943fac7a9303b12692a03cd69217c2c58dd157a28a68f9cd88cd830d8876bfa886f7fe0786c6521984ab9b76831335b87d85e47a7bbae5b57b26d3ea788440c277a173a36eb7e4906e3a204a6d0a411b6c8b08af69e3e807
  | 4, 2 => 0xff1d4623feacf12ffe790677fe31edd9fbe79840f8efdb26f363d4b4f0c79abaefb455abe586d2dee50e6a4fe1d2bfc5
  | 5, 0 => 0x3f0ef7e03e4993ce3d0bbe7a3b29f75d3ab997c83922f1433909430c373515cc36374980361f5b6835eb854934117eb6338a373a31e273b131a174f43098ac342e971b042e77f7e32e6629822ddd51992d4b17d32aec1d5728a02e30284c892c2822d4c6281fc03c23213dac1f6968271de1b7ec1d0f21911cec34f11bf99f7f1b680ab51b5bfceb1ac4e024187cbca11736ce4014fc20f513047da31139a27c0eab85ac0ea061c10e40b4fd0deb71780c1709820b891e830b81cfae09afac8b0760bb3f0739df390710254e0707ea2f0569bbea0560ff7b05269b3e04551ecc042d87ae03af69d4022d5f3001c0a1df019f6ade0122a9e300e6c30100bdca1c
  | 5, 1 => 0x751b872474797f767401ed04733097d272df086b729a4e55728183f871563c70707167b17059e31d6d4fa36c6c3be5806b9025cc6a5219d5694bea1a68861bbc685a0ea2674f168365f312b965f2856c646612806408a8106401bf8d62978d5a618986685e42b31d5d5e2fe65cb4477f5b613a435aa531bf5a76fa485a66230357900e0056a5659856114ccf559c45305514a19154ccf43b50cfa97150ae24c34e1d8ace4dbf7af94d42d8664d2f4bd54bc329684ae2e944498b3601491adc9d48d57a4c4878fd92486809c34850aa50478e69b1467941ce4623a1c0460a644c441ca26c43f2323843e2d6e2438c3fa54371bcf940b8131e4072f9d73fcc9191
  | 5, 2 => 0xaf3d31d5ae703ee7ae2d18eaacef1700acaf1505ac75dfcfab1756dea9046bfda8472998a820b439a57d317ca50b7988a4168b99a2d8bf81a29d0b48a216cfd5a16ce76ea01c68cda019da329e8b685f9e0b32769d99bbff9d6d11029d0a4fcc9c7ebf8a9c3f6d079c06604c9bd2f2f49af380829ae4ffae9a1ca0b09847745897aee895968bbe8f93fa8923934ea9cb929beecc91e7ebc4914b92f4909547798f27c5418e780bf68d1453b98ced6c9a8cdb6bbb8aa373d8889cfdec8844df9486d00031856dbfce84efed1b83ad1967833320208052e7cd7f2f2aff7d9b8c227c59dda47a80fde678e7b12278dc448f783f1d6b767478617602fdac75514c23
  | 5, 3 => 0xe9d88498e7166bc6e607596ae5fd32afe5936b1be51a8517e4eb8cf4e4e4e4e1e4c946f8e4443a0be37a5d31e348f1ffe2ed1febe26eb9c9e1c0c1a1e0b573c0dd001447dc340ebedb1dffa9da81cd61d791229cd62b3223d5fafa95d2f2c1b7d15a7ae8d034e3e0cfdbb96ccf58c3d5cf575704ce5438f1cd743d86cd4d87a0ccb4f03acc14daa4c7ebc00fc7c40fd2c7871123c77a8d89c6fb551dc6c92fbfc613da25c5efa7dcc5ce187fc59c9447c4a99b0ec496cd96c3c2edc8c2bee7acc2813f4ac208f197c1ee4482c1e32257c0def811c0a85f8cc034dcb9bef47b35bc3ca880bb994039b5ece5b1b45c1b21b2487a07b1bf6ff0b12513cdb0797b7b
  | 5, 4 => 0xffc64d4fff743f4efeb5265cfe9061e6fd64ddfffcc07f1efc084953f8440f9df6529fecf5321b6af46fc63eef3d3c43ee7ec855ecd822a0eab0b172e9de7b15
  | 6, 0 => 0x269dec7125bec51d246e4b592467c8cc21ad4e2d1fd41d601f3bac2b1e91c3c41e5929581de1452f1d3eb6881c5ef0191b0505101af574f11ac3d2aa1a00f04319ad0029186239a61835b5da180729b6177bed51174cb79416314d6e15dad68215a4951d12fc33a912335f34120c781511f23fbf11e6b19711af26191157d6411134b45610805b3e1042542f1035a3720f8fce6a0f0cc81a0eb824740e5b3e6a0dc5b77f0d8b690d0cdae9710c2cb3060bbce0d80abfaaa907a49ed70767933c06b750ae05f208760569bbea0540773c051229eb050439c7036e6d9c0303f2fc025f198c02523f57015a478700aa68b000a3ce87009f2870009040e50012de5e
  | 6, 1 => 0x4d288e444c5a61784a51dc3c4a01ee6149468449491fc20848e60fa447edb5574727fd12470d4ffd452916504515217245109c654456d7964444da2243deea714359fd724342d80842447b604173bd19410f96bb3fde600f3f2ceb443f249f883edb821f3ed902373d888ddc3cbac0ec3c6fb2e83c34aed53b1ac4b43980b283397b269c38f048f738529a4e36f963ec36925395368e1ac73644091a362867d7360aad3435936e8f354f3f1c341e399433d2c02c33cd50e0338a42fa338655c3323c060931e5e592315eb19a3122aa24311d7f342ef67cca2df789de2dcd13f12d3fbfb42d2d81be2d27a79b2c0a23652bfeecf92b01c4ff2896552926e6517d
  | 6, 2 => 0x6cd2425d6c39bef06c244a406bdfe2366bca59026b5f0bfb6b4b02756b42c7566b2958e26ae63c596a3990926a15c92968e6fd3e6862b242684fdf656813b140673b9bda66ed85cb66cb9ae3665d38b06657fd0565d47f3b6574145164b9fb56643b481c640dba7f63e80cc363e2a64c63cfb6e9619fbb266156a8d660b693405e930a4b5e4d0d635d7230bf5a31d6f15a24f09d57fd699e5751b07656f5bf46564da2ae5581938d552702d154e29be35477cf505474240f5432f1a95390f30b5373ebea5371b649529349015276c890523eaf585125ae9551038d0050c3cc6b507be69f5055883b4fd4d3264f0e1e124ecec3bf4eccebac4eb60b254d69c0aa
  | 6, 3 => 0x9e3ce2eb9e0dd0f89de209679dc6b4799d4a79b99b2f030e9afed4ec99f2e525997f444e98cf404a96f7241096b554f3951e408a933666a592a9ab049240ac7091f74a7290e5f0478fec5ffe8e6864ea8dc49b318d79cb198be59fef8b004c6c8adaa7d089d1c7a689742a4789495ae58941089e8905f7aa88a6ac04877c67a28751538d85a06a0d8556c4c284da11c8845ebb8f82e41c038285dbd1810c8a9980b50a55809dc8087f6be7db7f2ab5757e4786397c0fabbf7bb62e0c7a11d0a479f8eef377dc673a75747fa3748f271e74199d3b72ea459b72e75c1472e662d37256f7c071763e7270ce69b36f45c6056dc75fb86d843f9e6d4591cc6cf33a6d
  | 6, 4 => 0xc27d9044c2316b1ac21e993fc0f47c5cc0e9606abf7eb994bf2b8adcbeda629fbed50a2fbddebe0cbd872d74bd3bfa36bce85532b9933f65b90655ddb8a942b5b6a277c8b66eea0eb5dc798db5459872b4864830b465aa02b44a5c02b4425b7fb409299cb337ba55b3150a86b23d6671b1e2fe57b1559ba1b134d4e3b1268e5eb020f308b01f52d1ae48da03ae305622ad6758bead42a4c2ac8b8777ac824530ac69f1aeabd8b51fabd518a8abbbf75aabba6d9baa43779baa24e270a8f39de6a8ce3a8ba8728caca78f09c8a6cdb70aa5eff970a5c10a48a4692934a4076eb8a2692e96a25dc203a1288515a115118aa07b721ba03e1ba29f64a07d9e9d0498
  | 6, 5 => 0xe66c2647e5956d0ae4a385b1e39004d9e1b0153ee0f26bfce094bacbdff71c9adfc59862def31aa7dddd9895ddcd7b01dd37c74ddd31ae91dc935a64dc31f5b2dbf06928dba1d834dabb50abda52c769d897bdc8d8848f7ed82e7862d74e3edfd5eabcedd3898084d2c07d8ed1c2e434d0ce6f44d09ba963d00ef02fcfc8edbdcfb1b83dcf2a11dcce8cf6fcce8a7602ce7a6307cdf485c7cd98090dcc249f2dcc1e88bccbe8740bcab05241ca8c6c9aca547706ca4e995cc9a76856c96eb710c9589576c91846c5c8b0199ec7401d1cc6ac31eec69dce1fc5b00354c58ce619c54c2583c3d834cfc39e1e24c33f73f6c32d7018c3131dedc2ca5b10c2b9a5f2
  | 6, 6 => 0xff8129f8feb85afbfe139ae5fc741adefbe9c5bcfb9014b2fb81d7f0fb63a567fb21d64afa1329d7f7a2e7fcf73decaef70ce7e0f6af970df54cc731f5368a45f437451ff2d5741ff298c483f2762879f0fc0afdf0557428f04ea17aed823401ed46bf4ced31b6f9ed058ce6ec0f6548e9c994a3e8a74c1b
  | 7, 0 => 0x353e5e4c352e092b33837d2e32e8052732de9b8732d17fed31df1fc631d06647311e69063079448f302c08df2f062e492e4a3f0d2d624cf02d5bc8472c5c76402aa95f5929d7c059296f5727295019f828bb1c6c2798754a230430f022d621ba21e2452b20becc1920696a3f20551e271dd924751c1e203e1ae664d917f0928317db38f717ad359017a5a16216b3346d15d410b61420f9cf13cc6e111315aa9d12ea8edc1273c0d61135ebfb0f44d89a0f1eff980e96ca550e49e3010e2503250d6be8b10cf26ced0b4c967a0b08a5340a4417b20a16383f0a08b38609e58f8e089100cb076fc36705f830d4057f63920510e2c3029f64bb016d9bbd00d58af6
  | 7, 1 => 0x6e07ce726defb2a76dc657966bec228d6b7dde5d6a7fe23d6a685c4b6986e3ff6937222d6792c4c5672ae689665eb03a65df4920655a21e363e146f7631c1ba362fca410622e30105b1d7e1a5a8dea5b5a2e9eb5596a67335924b5e45877fa3e5796061d55eb9d8e5547de66552a29775312c5f152aebca3515fb182510a5f3b504f41914fbc72aa4fab78154ec473324d115c4b4ccc30344cb9ad1e4c84c99c4bf9ab854be6f2264b87b5b54a554e1d48bd299f48aae23847d3865b4746464b471ec39f467eca5d457a6637452ac91a42e4a6094251977341e6f0b93fb498393f9fce3c3c5510193b8df5893b00e4393ab0b2b139099b5138e9832b37366c44
  | 7, 2 => 0xa2f70a70a1e69e23a1914e09a17dfb94a0bbf2e49fc96e289f17957c9c6bc30f9c13a74f9994ebf698bfbb1e97f82a0797ae95f89770cbd39705bd12968c30b89653cc9f9653bfd195615faa94cf9d11943f6806942bd395941cf5fe92c6497b9121ec13910ed57c9105251c90d1231990440cec8ffee4748fdeb6248e4441b08c0bedae8b9f428d8b9f1f1f8b5e38998b4b631389fac1b7860e3ae185b6106884a9277b84781831843e018281a7458281858ed27fce3f957f0c20f67d5d0b597c57754e79a537ea798ea70d7956509a77ea49a5777c8d6875048c0f73d3084572a13f7c7267a01f7073f9227044ff2c6fac2bda6f208e186e9d282a6e61cbe5
  | 7, 3 => 0xd41123a0d3f609a3d394cfd8d25c33fed1bc1e68d1568cf2d0a7a5fdd0771b55d016714cd0090781ce73601dcd8c14fdcc248df4cba722e0cb9b1c88cb75c571ca119154c9ce02b6c8260f00c7b3dd99c76386dbc6f6dd37c6cc3afac69e5b87c681b198c605ea52c5bf37d0c44e9b15c1dd66d9c0ff0812bf278803bf0a26b2be9fbdfebe3072d3bdf5bf05bc028774bbfce8e8ba2f3eccb96ddd72b7eafa93b374562cb339200bb31456e9b246b316b17ddda2b135e975af658b46ae073f7fade03903add2b44aadae50ecac5b018fac09f384aaa2c341aa76a288a8efac5aa85ba7d0a81eb658a78fc8c6a74e9660a693f85ba640fa7fa4d37abca3b0cf3f
  | 7, 4 => 0xff7a642cff721fcaff37b180fee3345ffeaf9a4cfdc74d45fda323c8fd3467f7fc41fb02fac09c7ffab67884f93c1e68f883d8c9f802876bf776033bf6dcc6b5f6196d43f571a673f4f5ba5af0db5d0ff0aded20f013c108f00ba076efc00fecef59a335eecda2f7eec6a939ee67430eee4b17a0ec9f223aeb07a57eea835972ea324cbfea223379e9b8d737e8e49988e8d4aa45e841eceae8385648e55764d9e37e98fde36ea448e3670504e3146977e2bca707e2452de2e1ca46e0e0d85976dff4e7ecdf008af1decae4fdde0c1ab5dd3c2208dc479d5adb006d08da766f0dd96b6edad6c405c1d59a670bd4e869cad437d8c0
  | 8, 0 => 0xf93d9d98f079d4bbef8767c6eb47f42fe420c9d3d21051c1ce45d9ccc8dfd3cfc82dd68ec73b7667c1b8cce1ab306757a47b56399fa06e5394d6bacd8c0527e28a5210fb67187509488d4b2a3fff19e23bf04efc2e1c11bf20a7b9b4062ffba0018f4fc5
  | 9, 0 => 0x21617e83
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xedfd075de93e1a55df53b9c2cbe66cebc3deafa9c2bc2245c277cbbcbffea527bc5c44a7b21ce2b6b0daa7d1a9fdcce7a9991304a86b8d9fa5e7844aa40dedb5a2b1d667942a54e192f075e289b75ae3877162be5cb697c65c26cabb43e4c43635de0245336cbc202bcc01ee16dd3b96143e9bab0b8044e5
  | 5, 0 => 0x1a2eccfa1a1b6dd919e4003c19e0a36e1990af92197df91d191f581818dfab1418d9f11c184e2f6817ad359016fb638f16e084fe16c7678116a854ab15fa17bd15ba63bc14fbbc9114c05b31145979031401b8cb1343f6f1122a8b4a106280050fa945f30f531dc30f0cc81a0e93c3e10e7251530d94ae400d596da80d361c470d03324f0ce0d54c0ca8b75a0c86cc790b64321a0ac4f3810a1a5ffd096c185c08c24106086f26950834572b0829dd20081e6afb08121edf074b841106df756a065b9c73058ef5ab040ef32f03e1ca9103b2bb7f03696da20369563d0358d82902f965e0025a113801e71c7e01dc0b7c00c78271009e6b4300845839003079c5
  | 5, 1 => 0x398b1ba2390f2f0b3875f21b36555abc34e788543402f96733367cbd3318119332848d103143cc2230c90013307c32612ff2af3e2fb4b3782f1848552f057b962e30bff32e0df6e82d6d9a992c2b95522c19019f2b9125ad2b1a71862a77cf1e29f9e53f299566eb295019f82923967d279cb6cb26597a9c262209af25b55bf424e8177d23a921ec23a7eae022d621ba222390cd2200bf2c21617e832122be8d20ff75e720e489dc205c79b8201535bb1eec4a681ee89b1a1ecd726b1e91c3c41e54389a1e53825b1d85890b1d5e89a31d3eb6881d1eb0451d05a3fd1c9bbc4d1c71f6681c071c501b444f0c1b15d7cb1aeb9b8d1ad4a5651a937b2f1a4e6450
  | 5, 2 => 0x5b9a98185b451f2b5b0044c45a67e4ee5a18a30559389fe85914d7b257d0a451575639755715070f55d0397655c944d4552dc89d53be09f1538356ba522012b2506b636c5055883b503af2a4502a31064ffd4c864f53b9ab4f0f22ba4ec190ff4ea4d9ed4e80dae54e71affb4cdd60014c5e3d6d4c3ca65b4c2840714af75c2a4a3dcad14a0f1ef548efef7848c68152466f67c7458c1b8345109c654506e3f54228ac8e418d26734158c6e04114717341038bff40dead0e3fbc6d193f9fce3c3f6e4a043ee247eb3dc922693d7bf0363d53e92e3d3b58ac3cd0137d3cccbb2b3bd25e5d3bc6b5753b7f8b6d3b7d06413b575bc23b4840f43b218a80398bf957
  | 5, 3 => 0x7642a84e7638d1c27631dbab75cc5b0175bf373f7574baf074cdff99741fe11f73ebbd6f73b87d8773a5496c738b975672f82ecf7256f7c0723530a871c046e5717d55ee716995e87142e182712fc59c70d18c0870b1a3b570804bed7070714f6efac2b26ef0501e6ee184f86e8a135f6d9cbac06ca2b2356c7fc02a6c08b0146bf8c6366b7dde5d6b10a27d6aecfdf46ae8b34e6ac667106a685c4b6a1c8ef56a098aa36950246668b4f91e689d220e684289f367ef7b0f675a596a6751edf366237c2a657ecdf86560c11b65263b22650dfa18650b9894639c564b629a2ad4624255b560b413585fcfead85f00c8ff5e7592515e3df3775d64453c5c366a31
  | 5, 4 => 0x9dc85bef9d9a4d6d9d59b3af9cf6a5579c13a74f9bba2e119ab31e759a3cfb7c9909571f97ae95f8975768f8972dd97295d7ea259586646e955c0eea94dfe74e94503d7a93aa02c493838866933b6b5f9317738690fd49579032bd608f964ef18f771f0e8f2cfc3f8f15ff3e8e81899b8e73b1bb8e2c1f3c8c4d57048c0bedae8bd5147b8bc46f348a3541db8a0193de89bc2e1688a6ac04881af03d87bf49e886b18b7b86a988d5869d1639855f37a785409a4284666c52845ebb8f835a38918357963882e85d2c81f5086a810d552b7fd4c78d7fc668a07fa1ea637e00d4017c0be3937bec211a7b91e4c17a97405c7882e02f7826ceef781f7e8c77e09e8a
  | 5, 5 => 0xb5afc17fb4badac8b48b4d85b4806f05b325dd41b322172eb2d73d8cb25574e0b1b18cebb1708ff4b165a448b0dfea02b09eb79cb078708baf92e62caf8654dcaf7e643baf389079ad8d3cd5ad110889abbbf75aab4c795baaf044ceaa4a3d67aa27957faa0f3e02a9f52345a9dd9d29a9a1619ea8d64b29a8c33997a873e10ba7b523dca78fc8c6a74e9660a71ebd99a6cb7841a61c21cda577ea8da4dee627a4d80455a47edba1a469cc09a441ea25a4415077a42e6727a3b7196fa38c1478a32bce65a31ae594a30bc789a2bd7a67a25c52eba2356693a1ff12b5a1f4342da1845cd9a0d1fd4da0b52c21a05ff785a035ef549ff2e5c49e54e4899e13b223
  | 5, 6 => 0xd62efc0bd5266389d4b819e2d437d8c0d43575ecd3d93d3dd384b722d29331ecd2847593d2612cedd1681e01d0bbcb4fd0771b55cfc8edbdcfbcc9e7cf560b8ecf4751a0cea06f82ce0f522dcd860876cd128a73cceef418ccd6d3facb8cb999cb39aab5cafcf483c8a85379c850e726c84c56afc83694f3c79ad836c779c9eec709f364c6c2d262c67ee784c605ea52c56771b5c47ccd2ec4528725c3362f93c1c77251c1a742b1c1558a98c0ab881fc0379d31bf25ff6dbe6b06c2be49b153bdf5bf05bd88082ebd163b60bccb0615bc7f68d5bc425bd8bb5ebfefbacc498cbab4edfdba51f708b9802201b8412c70b796a5dcb6f170e8b68cfd43b5bf6496
  | 5, 7 => 0xfd794663fd549661fd352c92fca06264fc911f05fc8a8766fbc90ba7fb3472d1f9cbe02ff9a77451f865e3fdf561ebc7f5496928f2ad37d0f271f4e7f0e457d1f0557428ef6f3254ef663eebee9d0fb2ee322c95edfd3b6cebaae871eb1dc263eae2ada7ead62f5deac1638cea835972ea714a8ee9ee8d7ce9caa08ee939ab9ce8acad9fe836ffece7ca5957e6cd0fc7e62bf6fae58014f0e541af87e4d2fd28e3793da5e365e9f0e3489406e2c215fde0784f8edf7f2449df2c063ddf03ed62df015207debfcdf5ddee6b50dd947d68dd4a45d9dc7c288cdc68e95cdc48c356dc31e0c8db0994c8db0394c6da7db9cad9526d41d899db5dd865b6cad7e9c879
  | 5, 8 => 0xffd46551ff91fcb3ff80a7f1ff721fcaff045db7fed80b75fdf80f5bfdf63b69fddcaf66fd9b73f7
  | 6, 0 => 0x715fadc071413e506f3450406c686b306a98de90684b796064af30d062ffba005de76d505d6615405d4c74105ad2b2105896eca056cdc70055f7880054b57b0051fa39c051c91ff051960f204f0063904ed8f0204c0df4204b5f4f90466293004638e370460b27c04587dd304286e0d040ef32f0403f7b80400ce1203f3a4a903e129d203d0557e03c5a1c103b2bb7f039af471038c1c240347b88f03246c02031197910305c94802ff18bf02d4540d027ebda102747cb10236cece021a8bfa02167fbf01e744a001ca50b5019049ad018f4fc50181ed640133fae6012c390d00f3259800dd7e2000d5996d00cce35c00c84f9700c8245700b1f33200229331
  | 6, 1 => 0xe6662550e5bf3cf0e38be640e2bd19d0e1e97150de672eb0de12cdf0de114090daf01fe0d94ae400d7a5c800d6c0b140d04f8f20cd5e5610cb4f5550c4e256a0bfb52be0bf9c6b30bd52cbb0bc53b7b0b9f512b0b91bc3c0b8b59130b7bd0110b64321a0b3c67130b0e0f7a0adf71010ad4fabe0ac13ad30abdbcf90aa499fb0a9988930a9135bd0a5b22100a4711af0a22fb190a1bfaf609fef8e809e48a0909d8422c09ae78910986d3b4098643e80984b4f3097deb3a0957c0ba095644d3094426330920f4d1090e0a2a08e95e8b08b614de0834150f082865d50824c54008224f7e081ccfcd080eb45b07d5c148076f1056075becf1073ffaaf0719252c
  | 6, 2 => 0x16b38b811698b3db166e449c164c17f1162e11db15d4468a158331c9155897341555acde15395d9615244ba0150474c71500d66a14e6897c14d85cd814d7fbfb14bfa40414b8fdff145cebfe1420554b13e9f92613c4386d13b5573613a2d48a13645b001360175f13267d5812e528d512c5603812bf98db124a36681233a75b123372251225656f12188d5e1215fb8811fa773611b7539311872ee51171300b111f655a10e7c5c510bf3a491088dd791068b3b81067ac7d1066929e103f28d810339e67100df9ea0fdd1bcc0faaac1b0fa857a50f88e3990f801cdc0f7de9e70f522a6b0f3b241f0f0192640eecf2370ee7affd0edb04920eb9b9360e999f10
  | 6, 3 => 0x1df3be5a1dd924751dd7fef51dca3eba1d9a5ad71d7bbf871d359c9c1d2e80781d230eac1d2184181d1207651cf98ddb1cecd2eb1ceba7a41cc57f401cc4f2841ca9d8871c489ebc1c3968fa1c2cb19b1c0787441be995b41be40bc91b61a1181b4d57811b4901911b172f891aff53051aee8eba1aeb9b8d1ad6ac1b1ad143cf1a8a9c721a6a7ac41a5efafb1a52971f19fef2c919f1113219e0a36e19bd5494196754621952ae97192aea3918f5df4a1898f2c81894cdc51873fe0d1850403c184fcb0e1801653e17ad359017a25bdd177b436d177a34d7177614a1176cd57717591bd7172a2cc31706f73f16ff637d16fd1d8416f9ffa516f370c116ea30ef
  | 6, 4 => 0x24d7ac41248e95012459abed24591f3e23772048236a0b0223321c34232a3df1230430f022fc1f4622ec5ad222e0415c22bdf3a222a491d2221c5ceb221595a821e98e5721d2e26e217095102163986721617e83214b3c0d2143e14d2138983d211e744e21097a6320f5f10120ee624f20e78b2120bd87d820a7b9b420a06d172084a08e2067b19d205f3ab12057e59320551e27204b71181ff9a2ac1ff6eafd1fec46c51fd477e81fd340941fcd9f7e1f93975f1f8bedfd1f8ba43c1f77d4a51f6947241f5979b01f4f9f591f492cfe1f2d7f051f0b81bd1efadd311eeecaf91ed10de11ecd726b1e4812ce1e418ee91e34f2b91e174ac61e0fbb291e060f55
  | 6, 5 => 0x2c1884f82bfd7ffa2bf0701e2baabc7b2b80d1bd2b66cca92b6686b02b631c372b61a6bc2b5d88f02b1e11d02af9da022af8fcc62af73dbe2ae3273c2ac0a2912ac092992ab698882a9cca632a686e162a59229229f7daf029dd2b9b29da7827298c285a295019f8293c50cd292a293928ec098028c1af8c28b49e8228a5dd2d289968642886d286287466a42844b734281da12027c1001327b459d527ae9e662798754a277b9ba5277b042927796e2527729b742741fadc273d4fba2715f9f72710e1cc2704c1e02701505e268bf2e9266470a5265ada032641d421261b89fa25e2902325aa263e25a0638d258d86302551e556252f0bf224eccf7a24dac38a
  | 6, 6 => 0x33617d8b3347a1b733372856332daba13318119332e8052732d6025d32b56abf32af5e6d32a601b232a2f45d32673844323014043200cdbd31fac9fb31ed077a31ac333a316362d43104bd6630f5bbce30f3c6c430ec252c30bb5cad30a993b13079448f3069c57f303a4ff8300fe7d32ff179d82fe367d72fc680bd2f9e58e72f1848552f062e492efde0ca2ef3ab472ee95f4c2ed6c3412ed291a52eb59d432ea34c482e9dd0692e3d29ad2e21bdc82e1c11bf2dfad6c52df0a06d2dd5946b2dc195532d9b35922d8328532d127a812ceb643f2ce92cf42ca47c002c9a27132c969eda2c9316362c89c6c92c68ae922c633c0c2c4ff5e52c4565ec2c366b55
  | 6, 7 => 0x3a21ae673a1c97713a19a3293a1881aa39eafaff39a3c7a0398f2bf3396dc6893967adcd39556b1b39248324390c381f38e4951e38d8fc3f38d2e4c3387f809738456b643837e4183828fc133805e45637fd49be37db5fd337db5a8b37c587e5379af051377a781d376c9527376c32fb3726c32c371b11f2370663563695ecc936938b453684afc33660618b364ad0ef363b686635d2446d359886f6356844dd35645409353edbe6352405583513bec2350db5d5350a9bf734f50bd834e0c28834967916346d214534668de2345ca85e344ed1f73438edc3342dd3bd3404723133cb657633bb746233b4fb41338c72bf33898e993376f7f63374fa66336ca7e5
  | 6, 8 => 0x4070dfdb4066c3c94029d21f3fff19e23fbf65403fbb5bdc3f9fce3c3f9f7ee23f94a8783f811ae03f6e4a043f5a45283f5266ed3f2018ad3f168ea33f046a3f3ef2660a3ee6096d3e4ac2093e286e0f3e25f89e3e1477fb3de828f93ddb446d3d94a3853d879d2c3d6570ef3d64f2333d5fb7d23d5a353b3d568bac3d43f4ac3d3b03fb3d2e71a13d286b383d19af543d05b81a3ce4d3aa3cccb8c83c9bcfcb3c725f2d3c6af5ad3c66e2063c65e2d43c54b29e3c16149e3c107c633bf04efc3be649d63bcb98913bac08be3ba481263b5d14863b5c2b453ad6a09c3ac1856c3ab095873aa4b7af3a9634953a8e4f513a7e4cbc3a4cb9883a3ef9023a3cebcf
  | 6, 9 => 0x4797034347906d02476335604746519c47388f2c472e7ccd46eaf65446e67dcc46d9e7fd46c1a79846b69f5746acec984656f2ac46395d7e4622676345e23dc745e1a14c45bd43c34594691545623e9045407038451f8b014508266544dee79c44d4aae244b88a83449807bd447db608446fb0ea44349ec843f72fa543f6505543ec579f43e6b64443d48df343bd4e4443b9cf4743a1e74d43a0434b439e6ad84391fc9b436a476843583c5f4349341d4332e8f7432e54054312a01e42d268c942c96b7642b05bab426bfcd14251977342504c584248c45742061cca41ed9f3341e3992841a8e66441200e8d40f380ff40d0e2af40b84bb440968faf40760eab
  | 6, 10 => 0x4c8b73644c88e6754c6b450a4c66b4b84c60be4a4c46b6014c14d1a24c0c79954bf78de74bd89d464bb99f6e4babaf9f4ba4202c4b8854be4b80a0524b7364634b21c8b94b14f0a84b1196dd4ae07b2c4ad3ab5a4abcb6104a962d8d4a8f01434a8007904a5ed2554a47cc034a4141424a3be3834a2b8a6f4a216aa149dc270349d200e149af969449aec1a0499b61b549797f31496f1a35494f3b1e49482c7b492cae734922ab5a48e10dfc488d4b2a488c97c2488148b1487c08f94878b7724866050048553b0e484a7e3f4839cb684826e57d4825eeae48241c03481b7b5447efe83747eb806447d73d1247caadcd47b794bf47ad150a47a5e4be47a02cda
  | 6, 11 => 0x52a9417152a513f15284a4d252735f71526b911a52696bde5229c0ca51f7412151ed3bb051dd6c6651aca08e519682f25180709d511fd7f95114304650fa9a8f50f0358c50e74de750e33bc850abc5145071e32a504c5b7a503d88954fd7c18e4fc780c44fbcc2934fbc72aa4fb743794f904c294f7c24684f67a6b94f66df024f36d9684f3202b64f0ed7754effb19e4edc0ed24ed92d214eb17ae14e4431734e3c16a64e3332764e1aee6b4e0677874de227dc4dcc0afd4db3f0bd4db01e064da5ae5e4da0f5764d9a31e54d963c5d4d8f56cd4d675c554d5fdc714d56f0df4d487d114d43007b4d3723fe4d166ff44d03b6784cecb4fe4cc27a8d4c92e698
  | 6, 12 => 0x5cd260f95c9842355c666e4c5c6126c15bfba8305befd7455bdec7eb5bc527de5b2443e65af759f15aeb71715a94edc15a47aacc5a4604295a2e9eb55a0c6cb259f595ac59afd43c599f296b59909bea593dbea15924b5e4590b784458d57c9c58ca45de5868c69c583e9c04582ac46757f8a77e57f4671657b23d6757a9d4f957a6d8d85738d618571b05b85712fc6a56f77d9956f5b27f56ec474a56d12d4d566ff382566702f3565585ee55f2635a55f18b8b55c21ee555a6628155a63bd15564cfad554795ab5545efe954b832b654841be15441c6e85425ec385400655e53c89995537adaae53523eff52ffda4652e2c57352c417a252b412e252aa9e44
  | 6, 13 => 0x6553d23e6541c9366535823e652854a76520518c64eda2ce64d69c7c64cda5f864acfbf064965106644fbe606446bde664382310642a689c6401cced63e744a263c3834863b37d2063a6fb04639c564b63790072633381fe631b1f08630d76cb62f2821c62e564b962ce3ae0629dad0562637e60624bf31062454f2362364641620f90136209a07c61dbae9b61c0316d61b96ba161a946bf61a5a095615c19546126b4ab612171186118410360d070e760c46e96606104746044f26b5fe8babb5fa5cfc35fa0d8dc5f7eaade5f7944805f038ddb5ed2f29f5ed0ac9f5e8bd4d45e77a1e25e6378455e3d699b5e06c1945df895bc5ddd90cc5dc7a8c45d5192b7
  | 6, 14 => 0x6d28b2046d16f5c66d10b4af6d0477b36cfd57236cf48db16ce32d6e6ca6628b6c93aacf6c8e55d96c8899996bec228d6bdce2246bd69c586bce2a5a6bb7ffd46b9160736b89f09e6b7dde5d6b6831b96b2bfd876b1379f26ae43c316ace25606ac4198e6a9467876a8dd6af6a8afe8c6a718fa16a46b90469f232e969ed4c8f69e0427869ae977c699346f4695b1f0a69356fed69317f0a691094836908ed0b6906c6c368c2494268b8ce7668a468c26891b078684d7d9c68402141680775c867fa441467d5506767c28a5867a501b167840ba1673270526718750966fe866e66c785de668cf35966145d9b65fa1cfb65baf9056576d2f7656511dc656192ab
  | 6, 15 => 0x751959bc75155eca74ff4c4e74b3c11674a96f0d74a4b512749cd1ff749c863d7452424674288e6074205ee37404c03473efc66473cd54ec73b680b973a171fc739d1e0d738c4b3a733e5d757332d7af73130c4e72d2d50072a076b6728b8f3d72730f37726fbf5b7258b1b5722e7c2f7203e8dc71ee9f9671a1cce3719c5f51717f3d90714266b871350c0c7120bfd071109262710ac3b7710a95cb710a88e270de9d9d70d31e6670c4bdfd704c442e7044ff2c700e7b92700005ec6f9a5a3c6f94e9fe6f5cc4d56f34c9e96f2225516f0d98f76eb4280e6e9bc84a6e5b64ab6e43de5e6e256e256e0415676d9d31286d680c466d60c5c46d5e7d1c6d560b67
  | 6, 16 => 0x7c3923977bd53b0c7bca77067b9e5cae7b9bd40b7b91f0d37b79a9a97b75ef667b1229427b0634cd7b0430cb7aceb1d67ac7c3007a8374457a5126e57a474d2a7a40b2b77a2da8a47a1f040e79dd7b8d79b60aa579b1bec37980b0e77974b5c4796512fe79413e66792d1373790e806478e73ce378e00e7d78c3cec978c0948978b99e1078a6447e78a576777870f4cb781af6417801e28e77f8275177f570a177d5481277c82fdd77b9fd2d77b0ca7b77a5154b778199d077437360772c1f0c772a64d5770aaf8f7707430b7701e71676e9b94476c5a6ec76bee55a76b4bd9076a81efe7666ec987663261775f88e7975c8daad75ba372475b5b209758e5707
  | 6, 17 => 0x82c4541482b376ca82b06ca2828bf7808250deef824d43748212d52a81f5e3cc81e70fbf81be580981bd6a3581bb52a581aed20281ad221d81858ed2817dabfb8142412c8125ee93811c340981172cbe811580f680fd5ffc80ea241b80e4ab1680e2246c80825d66807e477280787bf280741b2e8033e6ef8024e8ca801f85027fca979e7faee2ff7f94042d7f52ae3e7f2a15af7f27a5697f1a3a367f152dd87f0b780c7efae8317ef850fb7ef53b1e7ef5075b7ee39f4f7e99ad087e98fb3a7e0e0b0a7e095cf67e062c097dc251f77db10f9a7da41b9f7d919c2e7d63393c7d5b769e7d3f35687d1eaf677cb9d8547c66255d7c636e9e7c4178917c397e8c
  | 6, 18 => 0x8909f791889eadce889ad0de889767b98888791d8887a3388884d600887b6528886721e388667d78885a873c88599e7888539d20883da9c48814eff487ff132987de031387d68c5987c98f9d87c6109887c52eeb87bd9a08878dcc9c8784d4ca8765b7968751d39887519fd186f6a1cd86dfad5a86d25e3b86aac5af8689afbd86531046863f63c5862e32a1860e3ae1860caed685acc7f88530b640851f68e1851e433485089827850594c384faace684f7aec884e6abfe84c4c32984b7f26f84b3e431848fdb4e848aa1db84636c5484496f758448bf6784471126840afe5a84070fc3838a2663835806438326c07282ed96f982de0a1d82cdf89b82ca43a5
  | 6, 19 => 0x9170f883915e8774914fb17d9139bdea9128642090e374dd90bdd9e190af00b690a829fe9087cdfb907bdc9f9078b0989065ca9990472f5e9026f8d28fe3fefc8fd9a39d8fcd90978fa9b80d8fa7dee98f8a93278f4e10cf8f39bb078f22abc78ef0b9f98ee83d5a8ec1a1f08e9210ee8e8752cd8e71dfe58e27ba248e0977028ddef6658dc4afce8daea01b8d6bdad08cfc64798cf7cf148cd812078cd7d23e8cc3c3a78c9434c48c4f5af58c38fd538c26f5aa8c257d548c20f7b78c1d137d8c1ba8488c0527e28bc6b4328b9bd6908b4c10ec8b48923d8b35f7688b2271da8b1dc39e8b09b6e08b0566578a5210fb8a51c4b58a1b79bc898ef6ad89702277
  | 6, 20 => 0x99032b0e98b858d49870418e9866c65b9863026c98512270984d0a9a981bde0c97fbbb5c97f412fc97e08be397c4903d97afa20d97737726976d10a0976c10949767b4bb9747399f96f5dd3e96f4d12996ecc73d96dc09f096d8676396c1279c969774b496658a169604bfdf95ec2560959e2ef095828f05957824069555491e9547ddde952610d5951b881f9517f2b894f69f1494d6bacd94b69db194b1ec22942dc8b9942bd39594229a85940ec96493f3c35793e73a8293a2323793838866936a622193358831932357a09310807393000efa92fcd162929660c792787b6c9269f4dd925527c2921ffc44921008d89201aebe91fafe6191d6e52e917aef99
  | 6, 21 => 0x9fa06e539f8f718d9f8aeadb9f89b8979f5aac099f4dd8759f49b8759f419edc9f3022249f250cc89f20f4069f0dfb279f00c71d9ea45c0a9e94178e9e8f706d9e864b949e5f3e4e9e4253699e29baff9e2390479e0c8c509dfbad4a9ddb7fd39dc9c2809db38ce99d98a7ff9d879ff59d6d3ae39d5f55a69d5f47129d5dcf5e9d1b0a999cf70a3e9cf593869cefba269ce88b419ce663629cce9cd19cc556429c2792309c1a6f0a9be6c60b9babf1549b59e2809b4071fc9b322cb09b18f1829af0981a9aee8d859accaa609ac70d469a88593a9a5d91019a460c209a4549469a04fb5399ddad1999db699299791da9994e62909934dbbb992d9dc49924f7dc
  | 6, 22 => 0xa6a9c5aea69abe27a6736c9fa661b638a6500016a63e7d75a63e77d5a633bb94a604df06a5df549aa5db5b18a5b14564a582e2a2a55345bea4fb7fcaa4e5d54aa4d37abca4be5752a4b747eda47b5639a44c8a9aa3fa1d8ba3b0cf3fa3937501a3831efca3526365a3502ef8a34e8894a3431c4ea33bf705a33041d1a32f731ea30cfd98a300c367a2ee9633a2e26d99a2c43c22a2a4aa66a260be49a24f4408a22a7d87a20e549fa1f5831aa1f37054a1f175f9a1d884c8a1c30d03a1a220c4a17dfb94a17c1e64a1375be9a118210ea0bdf78aa0b4481fa099afffa084c628a0812f0aa07c9be6a05945fba02deae5a019d86d9fef931c9fecd3779fc96e28
  | 6, 23 => 0xad646f7aad10dbe0acea9abaace9277facc741eeacbfa605acb7abd0acb2e403ac83bfa8ac770a7bac6ad3d3ac567b13ac2b3da2ac1451ebac13f7d5ac098d30abfacd24abecac21abaaf755ab7f5280ab44ca17ab37e728ab306757ab2787eeab275a45aad67499aad4676faad44154aa8cf548aa7398f4aa3bfd06aa0ea648a9fa3465a9f52345a9c12147a9b319afa9a06218a99c46b3a97d042aa96c9709a959bb84a94d748ca92eec2aa91cf6d4a8f53134a8f08f8fa8b2073ba89060b4a88ae006a85f2ffba8533a6aa833d8a0a822329ba7e4be1fa7db7596a7c49580a75fb396a74e9660a71a8a10a710f26aa707803aa6f07516a6d603f7a6c65c04
  | 6, 24 => 0xb49ff171b497d97eb48b7668b48b4d85b48aa0d6b469cf1eb431ad41b418916eb405976fb3d97927b39e8fc4b397fd65b38e230db38528e7b374b723b35a1d06b3546839b34019b4b33d1601b331eb1fb322172eb31f02ccb31c2b2fb2e71900b2c87156b2ae563fb2a103e7b24f2d7cb200423fb1f58c00b1e151f3b1dfa3e0b1cfdb9ab19ab722b155c074b139fb27b132b1d5b10c4c0fb0f9c963b0dac7d7b0a4ec97b03a78c9b0394685b0354bc8aff94663afdfb012afca4378af987f73af765e01af7522e2af3bf1bfaf0b9646aef55c44aef50bafaebc1a3eae6782e7ae3df413ae281d10adf3ec85adecfbddadcb7775adc110b4ada6982cada242f0
  | 6, 25 => 0xbe8cb0f7be010c67bdf630a9bdbbf45abd9082bdbd1003fcbd06a8fbbd03fbd2bcdacb90bc896faabc86d729bc75118fbc6b04dbbc5e6aaebc135a2fbc0dc43abbe4befbbbdd8732bb76802dbb5f8f7dbb5ca211bb54c3f5baef0a3fbac19e4dbab142aeba5e0ce2ba4ff006ba4d79b0ba2e1d76b9f17c65b9d888eeb9d50d92b9b43ad4b99e474eb99bafaab93a6df4b90d7f47b8fcead5b8f8ce10b8e3668eb87de8a4b87555f3b86c79b6b80483eeb7f2adf6b71b8f16b700e6e8b6ee0b63b6e21ec6b67a93d0b660d352b619a571b60c727bb5f9e29bb5f66c4fb5f0e11ab5ced478b5c328d1b5a75c9db542e0d8b5397ce2b516b71cb4b4ceb0b4a17d72
  | 6, 26 => 0xc62e187ac624d903c605ea52c5ec31bfc5959e49c564ca94c53bab85c53a83a7c52cbb1dc4e13b2fc4d56e02c4c7afb4c49190d9c4790c4cc4507f7ec437d9e6c430be9cc42f3e7fc42cb5ccc41fb009c3f580d7c3ee0afec3d034d2c3cbb91dc3c8acfec385719cc3238507c31335c7c311ca75c2ed2864c2e0463dc2dbc489c2d53392c2c80b0ec27af1e6c26fa85ac25f7887c214872bc20cb369c1ff4a7dc1f4ffb8c1dd66d9c1b8cce1c1abbe8cc139273ac0d2efa3c0a58f9fc05583f0c04e36e2c0259eedc0158f87bfe2210ebfdb0955bfaeffaebfa8128dbfa1ac3cbf1a98f1bef2f251bef1ff4cbed63e7dbed1347dbe9a9ba1be997d9cbe950c17
  | 6, 27 => 0xcebf27d6ceb09a55ceadd420cea25542ce9ecec2ce9737b9ce45d9ccce0f522dcdf9f439cdf0f738cda12909cd1aac51ccfabd39ccf1d066cc9ee55acc9e0831cc7f4c28cc6f2df9cc66c56bcc668241cc32fad5cc250d01cc248df4cc0c45b5cbf12bb8cb984d49cb8ff1edcb3b497fcb2b95c9cb08ee1dcab12ab4ca4dd53cca3d43ebca395db6ca2e7169ca1e026dc9fd1cadc98f3772c983545ac961ac67c9492957c8dfd3cfc8d56d84c8723d6ac8554c0bc844c3f6c83217ccc82dd68ec81d4572c8137c5bc7db490cc7bfefdac7b3dd99c7ad1a08c779c9eec745e041c73b7667c70927fcc700e760c6f6dd37c6af700bc6a06f08c67cb840c6572abb
  | 6, 28 => 0xd4754cb3d46e70d5d46aef76d4413844d43ea58cd437d8c0d3f81fd6d3bb7a9cd394cfd8d390bb76d37e13f1d358eec3d32a7fd4d3026fdfd300a97cd2ae909bd29c9269d2979654d289d282d2719122d25f4b2dd24e5750d23ceebad2312ef2d22ff50bd21051c1d1ebbe8cd1dca21cd1c4d789d18bd8f6d14f58f8d1092d0ed1089aa2d1016212d0d56382d0c70a7fd0c388e2d0acdbf7d0903d70d08b97a3d0771b55d072265ad06e2a63d05cee94d04feebfd0424319d0336ac8d01c7203cfcc6c6ccfbd5686cfb35498cf9489d7cf51d68fcf5147dfcf4a298fcf42a3dbcf315937cf226adccf1518a9cef1e157cee13876cec2f7b4cec209c5cec10326
  | 6, 29 => 0xdb6014ebdb417748db33a751db330a5fdaef44f1daecd1d9dae5e596dadf028bdaddff57dad59c42dab3741cdaab04d4da9ffbc2da9ae2b8da766f0dda6c80e0da404ff7da1e76b9da113a55d9dd4453d9c2a460d979142cd921cb58d8fe2e30d8eeec01d8d37b8bd8bf0c9cd89e39dcd86c6d2fd8308ea6d82ee3e2d829c8dad8230210d7fe37fdd7f56e2fd7d969efd7b0754ed77f670bd7439384d6f81094d6f7ac65d6d69ce5d6c405c1d6b33a53d6a232ded6a20011d69b6263d676b1f3d6347541d62187bcd5dd8d53d5cdd612d5c604d3d5a7c5efd5a487b8d5485016d53c34bcd50c05aad508d41ed4e4b0bfd4decc6dd4bfbc92d4aeb473d47fc2c0
  | 6, 30 => 0xe2fc2837e2f5fe77e2ef2dd8e2ec609fe2c9f769e27e7b87e2650a82e24a1e00e2452de2e21d558ee20d0ff2e1f37221e1d352fae193ab3ce1908464e17316d0e1535c8be132f77fe10feb72e0fb5bc5e0c282cfe0a5fd7ee072ee5ce06264dce0517763e03d0effe033785de01bb692dfdf452bdfc81fc3dfbe5655dfbade12dfa07f4fdf9ff10cdf9914c6df532ee5df51e330df3fff9cdf0e8717dec667a0deabddf5de85e6d9de743187de6d8e22de37913dddebf1e3dde2826eddcf8fe4dd4c6009dd46f148dd0c5942dd09c25fdce288c3dcdfa279dccf98d3dc888f12dc87a017dc86ffa8dc305d15dc257754dc01e4dcdbffd98edbcb1598db768f7d
  | 6, 31 => 0xea2d0593ea223379e9d62219e9bcce2de9b65a2de9949102e9864bace9779c1be971485ce9565c51e8e01c94e8d67f24e8ab10bee87d3d0ce859fe6de8385648e781200ee75b0e9ce759174ae73ef07ee71e2388e7068881e6f377c9e6c6c44be6c58bc8e6c1cb4ee6b5a105e69ea63ae6626523e658ed97e64c8389e6478f09e6413a13e633becee61a1658e5d31ed3e5b24c81e598a375e5711a1be56f4a80e4e94031e4e03a02e4dcab40e4cbe9a2e4c77633e48e82aee46ee038e45b3ec0e45600c8e4409ce7e420c9d3e3e1fa6ce3d2c26fe3b9d119e3aaeec0e3a7dface39f412ce387d2d4e379009ce362bcf2e34c2057e3450ac1e324b78ae302c793
  | 6, 32 => 0xf02c2f80f023feb0f002b95bf0026544efc58a91efb4040cef8954a5ef8767c6ef712550ef5b6be3ef55ea2aef55244def44736bef4277f5ef22d40def14b6b4ef0278deeee71f2beecf8df9eec8f1e9eec74637eec6a939eea328e8ee97b613ee817c32ee75cb74ee590207ee0c7ca6edda5884edd91395edd40499edcd2f19edbefff9eda0de5bed988c68ed8edb11ed8749a0ed70eb0fed6fbd26ed63f9f1ed61956eed47cdd8ed437ff5ed3af25eed0ada81ece26d39ecc9f989ec842985ec65199fec649e23ec2cf363ec27a940ec02bcbeebb6bfabeb7e4e77eb47f42feb05ebceeace04a7eabaa3baea8cd241ea89261fea84d95cea835972ea31ca78
  | 6, 33 => 0xf7c4574ef78a3a6bf776033bf76d41dff766f1c5f755084ff748b85bf732d395f71f5607f70c82cbf6ffba96f6e34cbcf6de5674f6bf8268f6ae2beff69407e7f6731e47f661da6ff63140fcf620a809f59f5768f59e45ddf594a15bf5770421f55b080bf53f24fbf50accaef4fc8026f4bfb239f4afea92f4a80ea5f4970e2ef45c6d43f3f259a4f3d44578f3d0de4cf38c43fbf349e56ef3368fa4f32e0975f329f34df32022d6f3037b7bf2c2df78f2b19a99f22fe81af1db9e39f1ac28a0f18740e0f16af63af168e5d0f15c8955f1371571f1211c46f111f2caf0d2853cf0b11da7f0aab745f0a1d26df0954208f0846cf8f079d4bbf064cecef04397aa
  | 6, 34 => 0xffffea94fff205e3ffe714afffd46551ffd0facfff8b36e7ff721fcaff65e874ff543273ff1e593cff088ff5feec169bfe8529f9fe5c5798fe4037ccfe38220ffe0d6a00fdf30de3fde37426fde21f8bfddbabfafdd82000fdd4183bfdb38803fdb11812fd8eee0bfd7a85a7fd3edaaafcf51763fc7bb2adfc3f5ce1fc34ed92fc22d2b3fbd7064cfbacf2f7fb57b6e7faff5739facc4223fab67884fab3bd6df9af8bb6f9aa2797f98e4dcff9859c83f97cfb52f968bdd2f93d9d98f8f0a430f8d901d8f8d78902f8d6302cf8be2487f8b83da8f8a33fd3f8949845f8687030f853bbd9f830adfcf809bd6bf7fbc470f7db06d2
  | 7, 0 => 0xf0ead360ee04b8c0edaaba30e8d9c1b0e550b770e2bd19d0de75f1e0de4cd140d6318410d2d34a50d117bf70d0d211c0ce43a660c8c18d00c70ab4c0c685d870c2ba1bc0c1e0fb00bfd29e20bcba88c0bca0ed40bb36be90b6c126f0b16ead40ac21ecd0aa499fb0a79b2480a6c9bc50a4da3ad0a39ffc8083137b5082865d507c5503007c04a72070b8b610702578a06cddd7d06a9c7c406505a4905d6c4a8057636d1056ad233055dfa220515cc3304f708c2049effb40493c4290457b14503bca05f03a832ad0379f65f0362b54c02be6532028e69e60247c871020db15301e84d9b01c6001801b2c1cc015f8259014f851f010a0d5900d4b33a00d487bf
  | 7, 1 => 0x1dd6a2221dd54cdf1dbcaf0a1d8bfa8a1d7671571d359c9c1d17eb751cfb57141cf9f2f71c3fcf2e1c071c501b71acbb1b1c29b31b0258cd1ac420a51aa53e2b1a85e84a19d7070119c7b4581939e4a7192509c018eb281118d5c57c18b112a418a2dbc918a174fb1894248718553b8c184fcb0e18269a46180c76d117c7484717b1e57817b1de77175955b2171a09dc16ffe83716f9a8b016af77c6163fb4f01626e11e161a6021160d881015f8dbed1585f021154e8da2152660af13fcd0521397969612da964512b0001312334a8711ec63dd1193a2b3118415ad1168a43010e1a572108ade8a1084134f106c54671032d57c0fef454b0f2719d70f17701a
  | 7, 2 => 0x2e0b8b012dc29db62da9eb812cde9d762cd498b72c9a27132bcc4b8b2b73ae932b4b82b92b3154af2b082d7d2ae4127b2ab19fbf2a77424629a5ce4f29985342296a77ea295269b72921f1db286d940f28616c6527a9369e275f05b4275679e326c60134261733d425a0638d2588243f24cd96ff24410ba823193f26230882ae230784f322ba46092280090f227b91fd224a6c2122434d8e224330a1221615b921f870752191336021617e8321265fb1210a21fa21022e8420e2636a20d03fae209ed33920953292202ceb241fd71eb71fae1b561f8fd97a1f8cd82d1f8ad2b01f89cf411f3d0cfe1ef017c61eb6765c1ea5a3a11e78934b1e174ac61ddcc293
  | 7, 3 => 0x3db9f70a3d90fd3a3d8426a53d80d7603d155eed3ce4d3aa3cb3fb203c7bd9793c67932e3c3f27613bfb10a73bcdc0793bc6b5753bb6e7703ba996fc3ba312d83b612dad3b368a2d3ac971323a757c0e3a1a05d839d4350e392da39f38bea99338a7f43a38a2ea3a38586a86383b36aa380607d137fa3bf737ee2f6b37db2d8737a1273e37771cb837602153371ffd6036c6c1c236c40b843650e1733630cb41362481db35cb0aab359ee432356ce6793517fd0534ac840b341dfdb833fbc31333eb711133b8109c332b1feb32f2db7c32e40c0532c5a3a731b5c2bf30feeab5305da944303a609e3007c8a22fadedac2f66044a2f29da852e9c58762e863010
  | 7, 4 => 0x4a3b72a94a34d0ca4a169a1149dd318d496e378149482c7b48eac49848a9c9e5483a5bca4826aaa648237d21480faf4147d492ad47c024fb478b922e47567e1d47388f2c466cc65e46526a4b462ca7c345c6c5f645858e0b4562877644d2a49744cd8ba644ab5101449afeff4493f08b44527f5b44134e1e43e1137943c841a2439e6ad843269d9042452c1041f16c7c41f0782041e3992841bb1616419e8170417107ed415dc592413efe12413e7adf40dba92140b3cf734093a4fb40886d3f407e9af8405d7b9a3ff7bcb13ff1904b3fb1d3803f815f653f5a45283f4be6643f4555133f3ee80c3ef4941e3ebe51233ebb18ef3e59796f3e4bb6b53e387937
  | 7, 5 => 0x5befd7455bdf3a955bc527de5bb888265af2ac975ac627ff5a47aacc5a2b112558d9928258b901d35868c69c582ac4675814c2a057458f9957272ed2564b3cd555f705b755c21ee555aeb3d555a6628155437e79550311a155020d4954eb756b5490a16754443504543886a7538f08b65336c4b3533667a7532e3a7852c9a3f152ae618d52a0fa6a528682f752013f0751fcbf6251ee8c0051ed3bb05191d777518b370f5137fb2d5120fd76511c1dd150fa9a8f5061616e504c5b7a4fd7c18e4f962bb74efb44a34ee3ca844ebbbb274e6984f84debab574c6f6acd4bbaf7794b47ae444b20f6124b125ce84b08fa384b0555454abb43d14a8116dc4a431ea9
  | 7, 6 => 0x6e3bb3b66e2317d96df4b5176de72d9b6dc335426d861f7b6d680c466d1dab076d102ffa6cd3a25f6cb2d9e26c3e957a6c32f9246b5d19136b522dfe6aa0eefd698a790c695b8898690b8274690000f768980c17688524ec685ec6806791bbf8674cea10673aa18966fbed7d66ee140866aeab3c65d47e88659b03596591f9d765768eb0654fb93864907a3e64589880640a2ac163ef110563e5f5956382f112630f6d46630453b562ce3ae0620a069361d08b6460bedd0f60aabfb26057c17c5fd4322a5fd3c0e15f9358725f5e99b25f13971e5eca3d6f5ebd30795deae25f5ddd91eb5d8c25c85d379fad5d316e245cf8756a5ce85d685cac16d55c6a8567
  | 7, 7 => 0x7c9b47687c3a8db17c18c1427b76f7587b1bf91d7a9ff4167a97405c7a5b834d7a48bd8f7a12d2b77a0b16867a02a0f579a9860c7960af4a790e546e78dca9cc77c6702677ab7b6b771c641576cfe0a376ba01fa7660e1e27613a9ab75fdb39475e1c2e575c42f18752176fe7516dd03751231d7745c9982741fd1b0741dd33b7404c03473faa94d73a10944739b37747393ac717354f8657348ac0c73347c5f732a39be72ec96b0728dc7d572628b7072564be5724e41e971d193e2719eece6715a4da07154cdd07106cc5470de9d9d70d3a4ff7042e570701fed406fc3250c6fb1b02f6fa3e4d76f79cb5d6f005d696eb9cbb36eb8c48b6e8de9e56e7efcef
  | 7, 8 => 0x8d739a238ce7822e8cd1dce28cc84f308c3b6f6f8c0527e28bcb870b8b5777db8b44f7918b423d8b8aed21de8ac260a58a5210fb89984c2c899318198949d35689408545890b1f4a88e389cb88b2e8c68875fe14882b406c8784d4ca877f6e9186afcee586ad418285865e5184c7bc7484a41de0847f2aae846eeb70846a736f840486538401b88f840049f783af7cba83a9c203838c013f83580643833d55c38339c0e4832882078312195e830c866c824d331081c552ef81762f4e81627c5e80f57ee980ab766b7fc1894a7f409ff17f2e8add7f27a5697f152dd87f1344f17ef4ad0a7ed2a5c77e5eeac07e35ad697e219d9d7d2b273f7cee23687cd36132
  | 7, 9 => 0x9f250cc89f1313949ee6a9849eb3a5f69e940df79e26dc099e1c30839d816ad09d5e30049d5350339cc3a3ad9cbe108f9c76784e9bf6c76d9b982b989b94aa399b8d1f639b748c6c9b124c229aa23d449a5d910199d4cfb399baad3899b85e0599a722fc99847e5c996276b498b1203b9866c65b982c4f7897fbbb5c979b9068976c1094975f5cd397462cc696d867639662c9ad964c511d964180a9959c7951957824069553abce952eb89c951a015d9517f2b894e78d8894be5f3794afd7e5948e69c294594ff193bf125d9332403b92fcc0fe92144c3a9201b06591824fb091411a0e90f64d1490cfbd668f3b9f518ed12b8b8eab171f8e18c7588dbcb4bf
  | 7, 10 => 0xaed669f7aec06d51aeb7af00ae73ab0ead702786ad333348ad26063cacfc53abacf264dfacaa2543ac825ab6ac1d3084ab46f4ebab40b2e1ab306757aadcc891aab94d16aa56b0eaa9ec70d6a9eadbe7a9dcc71aa9cb85d5a9615ca0a938dea6a90da511a9040e47a8ee6b68a89c927ca86a892ea84b1e56a7e6d9eba770a8eca76947a9a73b5481a72cb610a68749fea621f8e1a5daace4a5971b76a53af8c4a528afa3a4e0e174a4587316a419b5eda411e386a40e3f6ba3e1ce29a3c1916aa382dd5ea34b9d99a32b896ca2c3d4f9a1f58439a1f0a7fca19886b2a128a7f9a12692bfa118210ea1031744a0e7afb4a09d0b5aa0363b04a009f5a39fa06e53
  | 7, 11 => 0xc0daf5e4c0908743c07bd1dbc028f8a3bf64a170bf624b35bf36987cbecb72a6be93d5d5be3e09b2be05a9d9bdf13c27bd2c07aebce0beeebc89b1d9bc695ce3bbc1cbf0bb15ebe2bab142aeba604a67ba29a772ba214cf7b9b3eef6b9b39c35b99bafaab90fbe33b8a38d36b88b5bd3b80fa83bb7abab1eb713142cb6e6e40ab6decedeb6c32de6b6bdc2dab69bd9dab5fe58ceb5ea86b2b56fff38b56cc01eb500f34db46371abb4326b4cb40a6e1cb3ebd5dab3db175ab397c9f8b31b59d9b30aff43b23e2303b1e4b311b1bffe53b1973da2b16737dcb14ad11eb10c4c0fb0f73569b0db2196b05a0ff4afcc43edafa6bb21af50e1e4af255eecaf0b2ad6
  | 7, 12 => 0xd2236932d20c2d42d1c3e9cfd18a83d2d184dcd3d177cf2ed127ef32d10e6e61d0d88691d0a89e3ad0926fdecfe6266acfb53908cf9489d7cf7b0094cf4751a0cf4363c3cdca2ed6cd904cdccd74add0cd63e54bcc8240dbcc52fc47cc0df84fcbf525a8cbc28f32cb686ed4cb1923a9cafba60fca637ce4ca3d1929ca27ab9dca0b73d6c8ef46f0c87494b6c8657441c855f3d0c842cd44c82a1d83c819aaddc7fb9287c7f88532c77411bfc76568c0c741cdb8c7331069c640fbe1c595a012c56277fac52bd1ebc50a444dc46fd6d9c3ee0afec3d496f2c39158a9c3241344c318f198c2da3d8cc276dd0ec215485cc1a6c357c19def7bc16499bfc11ba2e8
  | 7, 13 => 0xe29dd9f4e29a57dde1d77d20e1908464e0cef8bae087f09de0566840e02b999de029195ae0264986df97c13ddf744c45df1105a1dea21067de8a28dade6816c1ddc2f20eddbf154add8a89b1dcfc5b14dc5c29fcdc4caa88dc1bebe8dc17fcc2dbc68846db829e52db49442ddb449c1ddae8a88bdad7398bdabb01c4da9e840eda962453da8db153da48a5b0d936e73dd92422a4d8ff4298d8fa3898d8d9ab71d8823293d85d8a91d8474888d814f6aed70a042cd6f089cfd688d8a8d63876add5b9d23bd576a894d54851d8d4e0f7a6d4b8f6c6d48982add455e4e3d389cb7ad31c2c96d305dfdfd300a97cd2f93e88d2c3096dd2a743b3d26a2f55d22f1c46
  | 7, 14 => 0xf3a820a8f34d67e2f243b004f17ac960f138bfadf09ff731f097a185f0756742f07275e5f03eb5e9eff000bcefc078a4eef99547eece187dee727ffcee6ea338ee5d229aee3a179fedc7af3fedb84eecedb0bbf3ed9dd071ed6bfe7aed2f251dece3752beccb79d6ec3610f4ec03be2feb7bdf95eb7844e1eb4e11fceb2f1d52eb19ef60ea8e2f60e9f398b3e956c778e952eb12e94b6ef7e8af2cb3e874f6d0e8543d37e7b9921ae78289dbe780277ee77d6f2ee73b03b8e70b247ae6cb71ede679dde9e65dcce2e62dff76e6269d33e5d911c6e5cdedffe5c91755e58c4f83e56884b4e5171a14e3b56dcde3a8cc76e3431644e32ad4b5e2deaa34e2af65f4
  | 7, 15 => 0xffdb509cff919ac7fec934fcfe6049e1fe2b1db5fe1e8481fddeb30bfda292c9fd669539fce59ee2fcce7ad3fcbb7f84fc7bb2adfc27d2cffc279a89fbb83733fb6e81c2fb673f8afb26f5befaf9c55bfad5b528fabc8481fab62d82faa326a1fa08faa8fa027900f9ca245af9c3c08df9a2f3d7f98a71daf9763586f92484bef903cb25f8efb676f8e3cd2bf83217c9f7c31e9ff715c242f6fb25f0f6cd428df65bfd73f5f369dbf5d87be2f5d4fae7f5844cf6f572896bf4477ad4f419d64cf3f2a432f3e4363bf3e33b65
  | 8, 0 => 0xfe5c5798d2dd2e01cc7c5401b4ec301ba43ca22d9a7222d48ed28c277ac4db557258b1b57033902c6a154d67649fba645f84023e53f02c7648f420993e4ac20938a7f43a2b9dd74a2a0c2e8621617e83195ca098026c869b
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x2804290000000004a810a402812008061264901500c520500190210411008050a42100c24c920200000011402148000000000000c0108a4880402c130080a9a2010020480201a2a00409053248090a42100d24402014090040000320420822010050105203a810a40000320422a042900d2041201
  | 5, 0 => 0x2088040000000000000000380000004000822040000001a9020900800c81080000000641100808000000180000007a608240400000008000000380000001429084014d1008050a42100d0484202001802104110080a9220100d30412010000000c00000004000000380000006a6908404000000129a2010000000007a488040000000010000000000000003000000100000001d8a6210080000003a810a40149100804000000000000001609804020000001c00000030000000842908402000000140000002000000040000000c0000001c0000002d348420100180210812008040062882d244020000000004c531080a902090100000003
  | 5, 1 => 0x100031040c0000000000000084090040400000002922010080000003000000040000001c0000001d4085200a498040281200800000000280000001a48804000032042298209010000000600000006000000118260101524402020000000e00000004000000252440201a688040200320420000000200000007a808240350104800000000000000004000000020000000c0000000304c0201609804020000001a9820900d3440202a810a400003044100000002000000060000000d453008040000000520412000000000d403148140064084540c12010000000e0000000a8242100214842010000000948104804000000300000005
  | 5, 2 => 0xa0000000000000008000000600000004000000180000003000000014290840148104800000000380000000001902074c1048069a4210000000006429084040000000c000000352041202a81824020000001c000000300041102000000034910080082201000000000100000006000000000000000520412000000001085210806a02090000000005a810a401491008040000003800000040000000000000018000000200000006001922040000001e9a84100000000050000000a0000001aa020900b14c420100000004c130080800000030000000740900400000000080062081800000060000001150214800000000352440201
  | 5, 3 => 0x190210000000000000002d2440200001882074d1008068242100000c0108a4880404411008000020881000c4103a810a4020000001c000000380000001a4a1840340214802a04290080000004000000000032040c0000003800c8103609804028120080a922010100000001a810a40150214804006088100000003a68804040000000c00000000000000000188206000000000000003000c4103a81924034c1048048220100800000060000000e0000001c000000080000005a0908404c13008080000003534402002088040400000018000000100000007000000040000001c0062081b04c02010018a20b50214804000000000000006
  | 5, 4 => 0x20000000c0064084514c020100000007491008000000002d35082010000000e0000000e804290000000003649904020000001902401000000000740900404000000200000002a148420100000000000000040000003800000080000000a0000001c000000400000001649904040032042000000038000000300000005501048050240100d04842000000000c000000180000002d3508201409004054520080aa020900000c4103a6908404852108000000003b24c82010000000a000000040000003800000070000001000000008000000200000002609804040031040c006488100000002a488040400000018000000180000008
  | 5, 5 => 0xa8082400c53108080000003000c0108a808240200000014000000000000005a488040350104804822010021484200a4082400000000029020901000000040000000f502148028242101104402020000000c00000004000000380000006a690040549100800000000280000005629884034d100804000000300000007000000000000000c0000001d34402010000000ec921480a9020900d250c2010000000a000000199240101000000030000000c000000140000003000000020000000d5021480000000025404120160980402852108080000004520412020000000949100804000000400000002a6880404c93208090a4210100000006
  | 5, 6 => 0xa819240350214802a020900800000060000000ac9320804000000410440200a60824034c104804000000300000004000000080000000c0062081d244020000000005503048040000001904402010000000e003004200000000800000070000000e00000018006408400000001a4880400812008040000001000000064290840000000010000000400000007a48804040000001a9220100800000070000000ec921480a9262101524402020019021150104804000000300000008000000080000001800428815244020200000002c53108040000003d34402020000000c00000016982090080000008a09084040000001c8220100d40c1201
  | 5, 7 => 0xa010a4000000001c0000003000c0105a49804028521080a8262101000000010000001000304412a2201008000000300192205402148000000002324c82020000000c8120080aa0209005304120240900400000000040000000d40852010000000c000000140064881000000040000000c411008050a4210110440202a8192402411008040000003000000010000000d49100801024010100000006a408240285210802a0209005444020020880400000000000000000504842010000000c000000008220100800000070018a20b4c10480800000025408520000000008003244080000003800000050018a20a85210800000000253508200
  | 5, 8 => 0x22048020120880402000000169a201000000000500000007452008090240100d4085201
  | 6, 0 => 0xe0000001c00000020000000862988402120088029a201010000000300000007412108000000001000c11020000000a0000000c0000000d000a20000000010812008000000004000000050901c4004110080000800800000e1020000000f491008040064080d244020000000008000000200000003000851020000001000008400000000200000008000142000020440814031000000000200024201503048000000002800000030000000e0000001800000008008510200000006c13008041c0310080006101000000040030040800000040000000442908400000000200042081000000000000000a00000022902090000000006
  | 6, 1 => 0x40080400000000100009080000000030000000e0000002000000038380a20000000008000000100000003000000020000000c120288040000004000000070000000c000000180000001800000040000001000000020000308080000003000000100000000c0000001801041000000000a0000002000000020000000300000011481048069a20100000000080000000a00000020000000300000004000042020031040e806290000000006a6a104000000001c000000180000006a4880400000000140000003058412010010a201454208000000001800000000000001150214800000000300000002000000000000000e8a80100324c0201
  | 6, 2 => 0x10a20400000018000308000080101000000094021480000000030000000300000010000000140000002801001010000000f490088028262100d2440200a40824000031040800628808000000800000006000000080060084000c01020000420200048404000508080000008a2a104020000001c0000001800000080000000e00008400240110000000004a48804034901880000000018000a1010700c4020000001c0000004000000050000000d4121080400000040000000600000004000000200080080514c8201a69084000000001000420800000000620880402003004140020080314c4202000000000000000e922010080000004
  | 6, 3 => 0x14021480000000030000000800000006000000200000001800000054088240000000016a06490050484202a81024014c10480400000035050c201090044020000001c0000003000000070000000e0000001482201010000000500102204000000180000003800000060010a204000000100000003000000080000000c004304040000002000000030000000e00000014000000200000004a4a0840200000022a06090080000005000000080000000c00648815100a20000000010002004040000001800000050000000200000018000000400000006000000100000001e922010080000006a488040400000008000000180000005
  | 6, 4 => 0x400000016922090085840201000000080a0088000000001d00c52010000000c000000210a4210000000003a400c40150214804000000300000002000000060e0288000000002800c8102000000014d1008000000002000411010000c2040041040024031000000000500000010000000200000001a14842000010a20200000022902090053484200000000060002840400208800000a100000000080000000c00000028000000500000010000000200000001d2402201a488040000000016a04290080000004000000060000001000000040000000300102202000000100000003800061000018820200000014000000280000001
  | 6, 5 => 0x800400404000000200108101000000100000001c000000000000000000000040010040000050805150c201a2980402000000028860900000021010000000c0003840400000030000000300024202002044000000001d40c1200a4a184020000001000000022148420000102204000084080000002000000040000000e000000228064900514022000000000a0000000d0220900d2441201000000100000000800000025344020100182202000000180000002a14842010000000d5021480288649005108120140900401452008000003080000000030000000800210400000000280000003000000094c104808000000200000003
  | 6, 6 => 0x749300806a0649008000210200000006000000128a0110080000006000000040000001800000018000000700080205502148029a20100038062000000000e0000000a928010020480201a488040545200804822010080000007000000080000001800000020000000000004202002144000000004000000030000000a000000101401100534842020010a20200000010000000400000001000000000000001800000018000000400004200000084000060881000061010019021000000020000000280000008000000034c1048000064880800000030000c200162148002403100000021010000000600000020000108080000007
  | 6, 7 => 0x6c13008080020880800021000000c2040000001c1401100800000060000000c000000100000002800121010000000d40018800000000280000008000000040000840a9a20100000000030000000c000000180000001a1484200a80824014c1048040060880800021000000000c120188040000004000411020000000c00100400000108100000003000000020000000e9a20100000c01010000000c002144040000001800000080000000041100808000000280006102a69084040000001c0000001800000040000000c00018404000000400000008a29004020000001c0062882d34402000010a2020000001c000000080000004
  | 6, 8 => 0xc0000001c0000003800000020000000c0000000c0000002800c110200000008120388000000002800000030000c2040000001692201000000000700082204000000180000001001081010000000c0000001c006008402806200a810a400812008080082080000000060000000941420800000508100000003000000040000000c000000300000003a0a0840000000010000000400000004a49884020000000c0000001801001010000000a0000000000000038000000600180204000184000020080800000080000000e0000000c0000002000121010020020200000008000000180000005a019240140028800000000180041101
  | 6, 9 => 0xa0a08402003244088220101000000030000000b4d4208000000000800000070000c202000484040003080800000078618a4034d10080800000038000000200000006000000000000001800c010100082200000184000003080800000020000000b481048040000000000c11020000000400104408000000400000005000000095032480292201008000000500000008852048000000002800000080000000b4001880400000020000a1000000c2040000001400000008000000800000011502148000000004000000030000000950214804004208000000005000000080000002000620818180220162988403511008029a2010100000008
  | 6, 10 => 0xd412108000000001800c91020001c2020000000400000018000000200000004000000140000003800000070000000800000014000000210440200000000101203880000000040000000600000000000000140000003800000030000000a0000000c000000400000001a6908400000000140000003d40412000000000600324408000000300000002208804020a0188000084080000000040000000a0000001a9220100800061000020820000008408000508150484202002002020000001ea02090051508201000000095021480400400800000000500000009414208040000001000000080b10a40000000020000000180000002
  | 6, 11 => 0x6001004040000003800c0102000000000000001800000030000000300000008000184000000002000c41010000001000000018000000100000003000000000000001c000000180000007000000000000000c0000004000000040000000c0000000c2c4290000000008000000040000002000000030000a1000000000e000000040000002d04c420100000010000000200000004540852000000000a852048040000001800000030000000600430404008208080000002000000100000000c000000180002100000000094540080000000020008010200000010060088000003081000000030000000a0000000c000000200000008
  | 6, 12 => 0x1022020000000c1c0510000000001a010a400000000129a201000000000300000006000000229a42100000000030000000a00000010000000300000002a010a4000000001a9201100d244020000000000000000190a4210154085200a40824040000000c000000380000003a2a004020032042000200800000000600014202000000200000002530412010000001148104806828610084802201a480c40200000018002088100000006000142020000002000000018480e2010000001000000000000000000000006a4880400002004000000004028062010000000800000012a0609008000000400000006000384040000002a1484200
  | 6, 13 => 0x800038404000000200000007a29804020000001a982090000000003002082020000001c0000000000000050010a20200000012a060900000000080000000949430804000508080000002a0908400000000100000000000401010000c2040000001000000018000000820880400000000000000002000000070000000a0000001d0220900a04802000000c200000000100000002000000060b10240000000000000000280000004000000074d2108040000002000000060000000d4d1008001c0110080108100000000080000000c000000180000003a20144000000001000000028000000800000008000384080000001d00c5201
  | 6, 14 => 0x881200800000000080000008a280440200000006a042900000000070000000d4d1008000080080000000080000000a000000201c0110005881201a6880402c1300804000000180000003000000060000000c0009080000c110100000006002144090a421008000000800082204000084040001080000000000000000a000000180000002000000030000000600314408000000400000007409004040032040c000000400000003208804020000000c000000300006100070144000000001800000040008110000000007501048000000002000000030000000b402148040000004000000040000001000000010000708080085100
  | 6, 15 => 0x4200004104040000000000000066499040441100800000000280000008000000094121080000000000000000300000008c13008081401100800000020000000c00000014000000380000005208804000000000c00000028380a2010000000481200800000000154041200a6880402000000229820900800000020010a20012018804000000352440200a69084000000000c0000001000000040000000a0000001c0001081524c42010000000c000184000064880800021010000000e000384080000003000000020008020200000010000000200002100000000080000000c2405100000c81030000000800000022a06490080040101
  | 6, 16 => 0x10004204000000003800000030000000e000000180000003d40412000000000e000000140000004540852000000000c000000229a20100d344020200004202000284000062880800811020010820200000022922010000000006a2102400411008028064900800000050000000e000000200060080d44402010000001000400400000000200000006000822020001840000000020000000500000002000000000000003800061010000000f491008080000002525002000000000e000000100000003000121000000000a00000008000000400000007000000060000000c0000002800000040000000e0000000c000000380085102
  | 6, 17 => 0xa09084054d1008000000002800c41030000000f5021480400000018480a20000000009414108069280100d1480202208804040000000a92201000000e1020000000a000000100000004000000060020820200000020000000300000008000000060031440618629008480e201a0014400000000000000002000000080000000b49100804000000200000006a09084000000000c000000200000003000042000000001aa042900800000030000000400000020000000200041102a8192400000000180000002d40412000018820600000006800310080000004000000080000000c0000002800000050000000d49008804000000280000008
  | 6, 18 => 0xc000084050a42100000061000000000e000000080000000800021010000000c000000090a40900d2041200a80824020000001400208808000000500000008060088000005080000000040000000e0000001c0000001800000060000000a00008408000000300002101a888040000000018000308100000000000000020e0188000000002000000060000000c0000000c0000001000000080000000e000000110a4090080000008000042040000002000000010000610100000010000084050a4210100006100a4082404c531080400000000008110240900400000000180000002000000050008220150104800004088000006102
  | 6, 19 => 0xe0000000400000020000210100000006000000029a4210000006102a48804040000000400000008000e1010000000a00000020004008080000007a0908400120388040000004540852000000c2000000000c0000004000000080000001000000020000000280000001a4a08401501048001403100800000050b10a400000000200000003000000060001420400000018000000180000006a680440200000014000000100000001a4880401501048000005080800000030000000e0000001c0000003000c5102000142020000000c0003081000000040000000b402148068005100800000060000c2020000000c0000001d4440200
  | 6, 20 => 0xa80824000000001c2c429008000000800080205501048000000002000c0105000000100000001c0000002540852000000000200000010004288000000003000000094400880000408808000000300000008000384040000002000000070000000400028408000000300000003a8192400000000040000002000061000000000c001044080000004000000070000000000000011024010000006101001022020000001c0000004535082000000000e0002840000010800000000503004400000000000062880d04842000018a203502148000001081000811010000000c0000001e8a80100848062000000000a41100800000000300000004
  | 6, 21 => 0x6000000110a42100000000010000000e001004029020900000000010000000200000010004008100041101000000114810480000800800008510000000009400188000000003000000040000000f412108000c01100800000030001420200000018000000300000003000802054021480400050810380a2010018a2044110080000000028001210000000002000000200000003000000040000000a0000001c0000004510812000000000600200408000000200000004629884040000001000000018000000300000006000000100005081514c8201000000020000001c0000004058402000000000c00000008000000200000003
  | 6, 22 => 0x800000018000000403802200000000064110080000620818000000700000008162048048220100304c020100000008000000100000003000000020000000d4d4208000001081000000030000000c000000200000003800000080000000c812008080000004000000070001c202000000000000001800000040000000b491008080000004540412010000000e002004069a2010000000007000000080000001c0007081000000060000000a0000001c0003081000021010000000e000000100000000800000040000000d402148040000002000000050000000c0000000c00000040008110100000010000000080001080d4085200
  | 6, 23 => 0x10a20350104800000000180100100000042020020040800010808380a2010002420200000010000000400000005a6880402000000140000004000000070000000a0000000c000308080006100000242000000000c000000200000003000000060000001c0000003800c5105a810a401493108040000002800000080000000a00000014000708100000000a09084000000000c0007080800000070001c202000000100000001800000010000000c00028400000000400000006208804000000000400000025250c2010000000a000284080000002000000080000c2000000000c0005080524402000019220400000014000000180000004
  | 6, 24 => 0xa4980402c93208080080080800000080000000c0000001282421008000000300000006003204050240100000000050021820200420404000708100000005a0192402000000200007080800000040000000a000000108220100800121010000000600000010000000280000008000822000e0088028864900800000010021020200000004008208000000002a6082404000000140000004000000050000000a85210800000000080000008a40824000000000400000018000000600082202000000080062881000841020500c400c932080a8242100504062000000000a004004040000003800000050010020000104404822010000002101
  | 6, 25 => 0x11491008000000003000c41010000000d49310808000000100000004a6880400120288001c0110080000003a690a40200214408000308080000006a4a0040200000014002088090440202000000100000000000000028004110200000006000184068242100000000020000000a0043040400000030000a1000000000f4021480000000021044020000000002000000140000003800000080010a2040000001800000038000000300000006c920480400000019044020000000010000084080000004000000080000000a000000140042080000000080000000f443048040000001800000080000000a00000018000000331441201
  | 6, 26 => 0x10000000129220100000000030001c20400048404002008000000007000000074121080000000021044020100000008852108080040880000000060b08240149100804000000400000006001002000000000800000001044020000000004000000080000003000000030000000c00000010000000300000003000000074d210802a020900d2402201000000080000001a8a841000000000800000006000000180000001800000030000000c0e0188000000004000021010001c204000000200000004000851010000000e0000001a92201000480220100014200003204080000004214842024290840481200800000000352041202
  | 6, 27 => 0xa480440149100800000308153508200000000100000001c000000100000003000000060000001800000018000000200004204c930080400648810000000500000006004304041c0310000000001000000100000002000000030000000609004401511008069203100000000040000000c002144000000002d008520000000011491008050240100000000030010a20400000020004088100000001a800c400000000080062081540c12000000000e0000000800000040000000309014400000184040003080304c0201000000060000000c000000400000004000000040040040400000008000000300000006000000200001080800c8101
  | 6, 28 => 0x100000001a9a20100000000060000000e000000200000001800021010000000e00100400000000300000006a80824000001840000000038480a20100000010162148040000002d00c52000000000f49100800000000200000004002002000000001000000020000000800004201494108040001080000000080008220200314404000000380000004000000000000002000608808001210000000008003204080040880000c41010000000749100800000000000000004000142020000001800000028000000300190206000000210240100058852010000001085210800000000300000008a4082400000000082c2090080000001
  | 6, 29 => 0xc000084010a40900000401010000000e000000200005081314c42024090040000000014006008400000005000000040000001400000020000000300000010852108000000000d2041200a0990402000000100060084000000020000000e000000200000002800000040000000a0000000c0000001000061010300440200000020000000200000007000000020031440800820800380620100004204000000169201100000000040000000800000010004288100002101000000080000001c00000035140220100000006003004140000000d3085201629884040000001c000000102802200a488040081200806928210000000000
  | 6, 30 => 0xb491048029220101000000050000c2015032480000000020000a1010000001145008800000000300000003a21024000000001000000028000000000000006002144000000004000c510100000010002004040000003b24c8201001002000000001a8a40100000000060000000c000000140000002800000040b08040000000014002088000000006a6a104014941080400000008000a10200000008003004040000004000000060000000150214800000108000000005a488040400000020000000254041201000000100000001c0064881000000030000000a0a0088040000002800c9101000042054400880400050808000a100
  | 6, 31 => 0x8020545008800002088100000003208804000030440400000040000000700182202000000180000001828022000000000550214804008008000000003a2980402000384041c01100800c91020000000a00000020000000251402201000000060000001800090800000e1010900c4000000002000200810000000500000010000000040000004000000074290840000410402902090020480200001802020000000c000000300041102a6a1040341210800000000400000000000000060031040c0000001800000000000000c000000200000003001081000000000c00008408822010000000007000000100000000a902090021484200
  | 6, 32 => 0xf4c2148000060081520412010021020000300414000000200000007a68804000000001014031000000000200000004000000000003080800000050000001000000000002088100000008a49804020000001800648808000000300000008000000080000001800c51020000000c000384080020080800000070000000400000012922010000000004a4882402000284000001080800000070000000e000000188220100801041010000000750104800000000400000005000142040000001c00000020000000520880400001044029820901000000040000000c85210800000000352041200000000080000001c000000200000007
  | 6, 33 => 0x6003004040000003d408520000180202000384068003100000000060000000c000000100000000000000010000000c000000001c01100800000070000c204852108000000001520412000000000e000000229220100535082000000000a0000001000000000000000600190206000000069a4210100000007000000094d10080a90209000000000100182204000000000000002000c81080000000d41018804000000180085100a000c40000000020004208080000003000000020000000c0003081000000020000000a0000001800000045150c2010000000600000010000000380000004000000100000000ea042900a1484201
  | 6, 34 => 0x52041200000000000000001c0000002304c02020000c202000000140000001524402010000000a0000000c0000003800000050000000400000014000000000000002208804000021440400000020000210200004202000000080000003000801020010a200852048000000003000841020000000600000020000000100002101000000080000000c00000028000000600000007400188000000003800000050000000a000000100000003a048020000000010000000100c0110000000006000802000002840800648815348420000000011491008000000002000061000000001000000010000000280000007
  | 7, 0 => 0x600018404004208000000003000000040000000c00000040000000800192204000084040005080000000010000000e0000001400200810000000800000008004004000000002001041000000000800028400000000400002102000000080000000c00090800008510100000008004104000000003000000030000000000324408004088000100100000802040000000400000040000000600000006000000000009080000061000010a200000000200000004000000050000000800000010000000400002100000000060030440800000040000000400000010000000140040880000000000000000600028408000000100000008
  | 7, 1 => 0x1822000000000c000000080080100001082040000002000000040004110000000004000000100000001000000040010a200000000080062080800000040000000600000008000108080000008000000060010440800000010000a100001022000000002000000020000000200000010000000080000002000000080020020000314404000000080040100000000100043040400050800000000100180204000000000009080000000050000000c00000020000000200000008000000020000001000428810000e100001002000040040400000040000000300190202002144000060081000000030000001000048404000108000000003
  | 7, 2 => 0x1c20200210400002008000002102000142020000000c000000400000008000000060000000c000000200000003000000000000840000000010000610000000008002044000082080000000070018a20000000020000508000000003000000060000840000000028000610200000006000000200042081000c9100001882040000000c0000002000000030000000c0002840000800800004010000000004000000200000000000000020000000400000014000000400000004000242000000000c000000100000004000000020001840000000020000000100000004000000080000002000000040000000800000008000000280002100
  | 7, 3 => 0xa000000180005080000061020010a200000000100000003800000080000000e00304408000000180002102000000040000002000000010000000400000000000000180042880000000050000000800000008006488080084100000000040000000800010800004010100000006004204000040881000000030000000a00000010000000400006100000042000000000c008008000000004000000040000001400000040000000600014204000484000082080000c1101000822000000002000000018000a1000000000c0010040000000020000000400000002000000040000001000061000000000800214400000000200000008
  | 7, 4 => 0x6003004080009080800c91000010820000000010002008000108100001022000000001000070800000000800000008000000100000001800000020000000a0000000c0000002000411000000000e000000100001081000000030020820000304400002088000085101001082000003840800000040000000800000010000000040000000800c010100000004000000140000002000000020019220400000004004288080000008000000000000000800000018000610000080204000184000000001800c5100002082000000001c00000018000000400000006000000100000004000000000000001000100400000000180000007
  | 7, 5 => 0xa0000001000000020000000300208200000484000000002800000070000000c00000020000000200000003000000080000000800000018000000800100204000000200001080000000030010a200000000140042080000c4101000000100000001000000030000000300082204002044000000001800061000000000600000020000000100000002000000080021440000000028000a100000000000001840000860808000a1020000000600410400000000180000004001002000000000c0042080800000050000000a0000001000000008010010100000006000000200000001800000030000420400028400000000300104101
  | 7, 6 => 0x20030440400000020000000000000006000000040000002000000020000c200002144000000002000021000000000e000084000000001800000030000001000204404000000200006102000802000000000c000000000108100000042040000000c00050808000000400000010000000200000004000000070000c204000000200000002000000080000000400000010004088000041100000000060000000800000018000000800000010000000100001080000000040000000e000184080042080000000040001c20000204400000000200000008000000080000000400000000000a1000000000e00000008000000200100100
  | 7, 7 => 0x142040000000c0060080800000050000c200000000080000001000000020000000800104400004088000000005000000080000002000000000000000800082200000284000000003000021010000000a0000000c0000001800021010018a200000000080000001800000040000001000000008000000100000005000000060040040000000038000610000000006003244040000004000851020000000800000020008408000040101000242000000002000628810008110200004200000000200000002000000050000000e00000020000308000000008000000060000001c004088000000007000000040000000c000000200041100
  | 7, 8 => 0x40010440800628800000000800000010000184000003080000000080000000e0000000c00000018004110000004200000000180000001000000030000000a0000000c00000018010810100082200000384080000004000021000000c20000008400004008000000000000822020000000400000018010410100192200000384080003080000000070000000600000010000000200108100000000040000000c00200800000000400004200000000140040081000000030000000a00028400000000100084100000822000000001400000018000210200000010003044000007081000000010021020000000020000108000000008
  | 7, 9 => 0x8000000200000001800851020000000600000010000000180000008000000080000001400000020000000000100200000000100000002800c9100000042000000000c00000010004010000000008000000000000001800811000001c20000018408008408000000002000000100000001000000040000a10000000006000184000000001800000040000000c0000000400030800000a10200000008001044000000000801041000000001000000004000000300006100000042000000000c00000018000000100004200000000100000001800021000000c2020000000800000008000a1000021020000000010004088000000005
  | 7, 10 => 0x800000014000000180000002002102000000000800400800000000300000006004104000000001800c51020000000a0000000800000020000000800000008000000200000004000000020000000600000008002088000000008000000040000002000030810000000500000004000284000000004000000080000000400000018000108000000003000000100000000800000008000e10000190204000000180000004000000060000000200000008000000080000003001022020001840800000040008510000000008000184000001081000000040000000e000000100020081000000010000000c0000001c000000400000003
  | 7, 11 => 0x2002000000000c00070800000000800000006000000180009080000411010000c2000000000c00000018000000400000006000084000005081000000040010020400000014000000180000004000802040000002000428800000000800000008000000080000004000000050001c2040021040800000038000a1020000000e000000140000002000000040000c20000000020000000000000008000822000000000c0040880000000050000000e00000020000308000000008000000040000001c0001080000c51020000000200000018004208000000005000042020000001800000020000e1010000000a000000080000000000c4102
  | 7, 12 => 0x10220400000008000000100100100001922000004840000000000000000800000010000084080020080000121000000000e0000000c0020880000000020000c2000000000c0001080000c9102000000060010040800608800008010000000006000000180003080800000050000000a00214400000000100006100000000100000000c000108000000002000000080030440800050800000e10200000004000000000000001800c51000000000c0002840000000040000000500000008000284000000000000000040000000400000000000000100000004000000060000000c000708100000006000042000001840000400810000a102
  | 7, 13 => 0x10020000000008000000000000005000000040000001400000018000000400000010000000080001081000c81020000000a0021440800000010000000800014200000000200062880800061020000000600000020000508000006100000000080000000c0001081000000030000000e0001840000000040000e1010000000600000010000000400002100000042000021440800428810000a100000000100000000c00000040000000800100200000000200000002000c010200000000000000080000001800000000000c202000000200000003800000030020020000008404000000400000004000000080000002000000018000a100
  | 7, 14 => 0xc20000200400000000180000002000000100000000c00000018000000600200200000000100000000000000040018820400048400000508000000008000000060031440000000010000000600080202000000200020881000801010000000400028400000308000000002000000040000000c00000040000000200210200000000180007080800c410200000008002144000000001800c9100000142020020040000200800000000300000004002104000000003000000030000000e0000001c00000018000000300000004003144080000001000000020000c200003204080001080000000040018220000210408000508000000005
  | 7, 15 => 0x2144000000002000000030008020000210400000000200080100001022040000000c000308000000004000000080000000c00000018000e102000000020040040000050810000000400000006000000100000004000000030001c20000018408000000200012100000802000000001000820800000000700000010000284000003081000000030008020000008400000000000000003000000080020440000000040000000400000000000000200000001800851000000000800000020000708080000008
  | 8, 0 => 0x10000000200000000000000000000000800000000000000000000000000000100000000000000020000000000000000000000000000000000000080000001000000000000000000000000000000000000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 60
  | 9 => 52
  | _ => 0
def NN : Nat → Nat
  | 3 => 23
  | 4 => 140
  | 5 => 272
  | 6 => 414
  | 7 => 317
  | 8 => 25
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 30
  | 5 => 522
  | 6 => 2237
  | 7 => 1011
  | 8 => 22
  | _ => 0
def facts : List SliceFact := [(Restriction7.dom, Restriction7.roots, Restriction7.goal, 8), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 8), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 7), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 6), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 6), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 6), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 5), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 5), (Restriction1.dom, Restriction1.roots, Restriction1.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 248, 8, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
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
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 23 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 11 12 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 23 → dat.check 3 i = true := (range_split z3_0 z3_12)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_132 : ∀ i, 132 ≤ i → i < 140 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 8 132 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 140 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_12 z4_24)) (range_split z4_36 (range_split z4_48 z4_60))) (range_split (range_split z4_72 (range_split z4_84 z4_96)) (range_split z4_108 (range_split z4_120 z4_132))))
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
private theorem z5_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_264 : ∀ i, 264 ≤ i → i < 272 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 8 264 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 272 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 (range_split z5_36 z5_48))) (range_split (range_split z5_60 (range_split z5_72 z5_84)) (range_split z5_96 (range_split z5_108 z5_120)))) (range_split (range_split (range_split z5_132 (range_split z5_144 z5_156)) (range_split z5_168 (range_split z5_180 z5_192))) (range_split (range_split z5_204 (range_split z5_216 z5_228)) (range_split z5_240 (range_split z5_252 z5_264)))))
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
private theorem z6_384 : ∀ i, 384 ≤ i → i < 396 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_396 : ∀ i, 396 ≤ i → i < 408 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_408 : ∀ i, 408 ≤ i → i < 414 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 6 408 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 414 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 z6_36)) (range_split (range_split z6_48 z6_60) (range_split z6_72 z6_84))) (range_split (range_split (range_split z6_96 z6_108) (range_split z6_120 z6_132)) (range_split (range_split z6_144 z6_156) (range_split z6_168 (range_split z6_180 z6_192))))) (range_split (range_split (range_split (range_split z6_204 z6_216) (range_split z6_228 z6_240)) (range_split (range_split z6_252 z6_264) (range_split z6_276 (range_split z6_288 z6_300)))) (range_split (range_split (range_split z6_312 z6_324) (range_split z6_336 z6_348)) (range_split (range_split z6_360 z6_372) (range_split z6_384 (range_split z6_396 z6_408))))))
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
private theorem z7_312 : ∀ i, 312 ≤ i → i < 317 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 5 312 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 317 → dat.check 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split z7_36 (range_split z7_48 z7_60))) (range_split (range_split z7_72 (range_split z7_84 z7_96)) (range_split (range_split z7_108 z7_120) (range_split z7_132 z7_144)))) (range_split (range_split (range_split z7_156 (range_split z7_168 z7_180)) (range_split (range_split z7_192 z7_204) (range_split z7_216 z7_228))) (range_split (range_split z7_240 (range_split z7_252 z7_264)) (range_split (range_split z7_276 z7_288) (range_split z7_300 z7_312)))))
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
private theorem z8_24 : ∀ i, 24 ≤ i → i < 25 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 1 24 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 25 → dat.check 8 i = true := (range_split z8_0 (range_split z8_12 z8_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 1 0 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → dat.check 9 i = true := z9_0
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, dat.check s i = true := by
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 10 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 5 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 10 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 10 :=
  dat.lower 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction22
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaeaea88eaaac888eac8ea88ea88c888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320265757102059730318470218759311257840, 10, 14)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction22.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (312259105410070777041897135494245435528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [4, 6]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115035

theorem PEqualNP.Outside.L_meta_115035 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312259105410070777041897135494245435528 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312259105410070777041897135494245435528 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312259105410070777041897135494245435528 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312259105410070777041897135494245435528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115035.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 6]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [14, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
