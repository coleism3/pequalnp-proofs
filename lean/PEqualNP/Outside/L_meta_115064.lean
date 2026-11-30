import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115064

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
def dom : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def goal : Nat := 0xaa00a80088008800aa000000800000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (3, 67), (7, 23), (7, 71), (17, 49), (19, 23), (19, 51), (19, 83), (21, 23), (21, 53), (33, 49), (35, 51), (35, 99),
  (37, 53), (37, 101), (39, 55), (39, 103), (65, 67), (69, 71), (69, 101), (81, 83), (81, 113), (85, 87), (85, 117), (97, 99),
  (97, 101), (97, 113), (1, 23), (1, 49), (1, 51), (1, 53), (1, 55), (1, 67), (1, 71), (1, 83), (1, 87), (1, 99),
  (1, 101), (1, 103), (1, 113), (1, 117), (3, 119), (7, 119), (17, 119), (19, 119), (21, 119), (33, 119), (35, 119), (37, 119),
  (39, 119), (65, 119), (69, 119), (81, 119), (85, 119), (97, 119), (1, 119)]
def dictW : Nat → Nat
  | 0 => 0x8800880000000000880088000000008800000088000000880000008800008000800080008000800080008000802200220022002200220022002200220a000a000a000a000a000a000a000a0000aa000000aa000000aa000000aa00000000aa00aa0000000000aa00aa0000000000000000aa00aa00aa00aa
  | 1 => 0xa000a000a0000000a000a000a00000a000a00080008000a000a000800080a000a00000000000a000a000000000a0000000a0000000a0000000a00000880088008800880088008800880088880088008800880088000000880000880088008800880080008000800080880088008800880000000000000000
  | 2 => 0xa800a800a800a800a000a000a000a0a800a800a800a80000000000000000a800a800a000a000a800a800a000a0a800a80088008800a800a800880088a000a000a000a000a000a000a000a0a000a000a000a000a0000000a00000a000a000a000a00080008000800080a000a000a000a00000000000000000
  | 3 => 0xaa008800aa008800aa000000aa0000aa00880088008800aa008800880088aa000000aa000000aa000000aa0000aa000000aa00000000000000000000aa000000a0000000aa000000a00000aa00000088000000aa000000880000aa00000000000000aa000000000000a800a800a800a800a800a800a800a8
  | 4 => 0xaa00aa0000000000aa000000000000aa00aa000000000000000000000000aa00a000aa00a000aa00a000aa00a0aa00a000aa00a000aa000000aa0000aa00a000aa00a000a000a000a000a0aa00a000a000a000aa00a000a000a0aa00a00000000000aa00a000000000aa008800aa008800aa008800aa0088
  | 5 => 0xaa00aa00aa00aa0000000000000000aa00aa00aa000000aa00aa00aa0000aa00aa00a000a000aa00aa00a000a0aa00aa0088008800aa00aa00880088aa00aa0088008800aa00aa00000000aa00aa008800880000000000000000aa00aa0080008000aa00aa00800080aa00aa0000000000aa00aa00000000
  | 6 => 0xaa00aa00aa00aa00aa00aa00000000aa00aa00aa00aa00aa000000aa0000aa00aa00aa00aa00aa000000000000aa00aa00aa00aa00a000a000a000a0aa00aa00aa00aa00a0000000a00000aa00aa00aa00aa0088008800880088
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xd4dbffff321cf39f8ffffe1ff81ef0ffffe3f80ffc1fffffc00ffff
  | 1 => 0x2800000019800002000000001c008100000060037eb4ffffff3388
  | 2 => 0x29600000198ee002000000001c0081000000600300000000000000
  | 3 => 0x23200000c1e3000608000003c0180c0000000780010100000600180
  | 4 => 0x2b240000cde30c50400001980600a81000033600314000000660000
  | 5 => 0x2b240000cde30c50000001980000ae90000337ec301cb000000fc77
  | 6 => 0x20200000c00300002000000001c0000000000000015db000066fdf7
  | 7 => 0x30380000f003f0052c00000331dcc0e00003c00fc18000000780000
  | 8 => 0x3b240000fde30c564800019bc6180c00000007800195f000078cdff
  | 9 => 0x400000070000008000000e000000ecf00003f78ff1c1c00007e01f8
  | 10 => 0x43c0000701fc008000000e0000010f10001c07f0321e0000380fe00
  | 11 => 0x7c000007fe0000e7f0000fe3ffe1af90001f37fc321eb000380fe77
  | 12 => 0x7c000007fe0000fe48000fffc619f080001ff80c03f4b0003ffcc77
  | 13 => 0x1ff00001ffff003e1c0003ff01f8
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x9535321cd20000e6061ea01400003c215806b8000007c0057ba
  | 1 => 0xfffe50a1019841fffc1950a113cbfff92a211604b0000d02b543308
  | 2 => 0xfffe5fa95799effffcbf52af33dffff97e255e46bffff2f80ab8845
  | 3 => 0xffff68cac9e325fffed5959bc65bfffd830a278807fff8464605192
  | 4 => 0xffff6acacde32dfffed5959bc65bfffdaa2b3704b7fffb50166a004
  | 5 => 0xffff7fcbdff3affffefe07bea117fffdebaf37edb7fffbff5effdf7
  | 6 => 0xffff88fce0af75ffff19f9e15febfffe03d282b947fffbff5effdf7
  | 7 => 0xffffdffdf7bfffffffbffbef7ffffffe33f3c2bfd7fffc602780040
  | 8 => 0xffffeecefde3adffffd5fddbdefbffff83daa7b947fffeffefbdfff
  | 9 => 0xfffff0f7a9fe51ffffe00f52a003ffffbbfbf7bff7ffff77f7ef7fe
  | 10 => 0xfffffff7fffedbfffffe0ffea117ffffebffb7fdf7ffff87bd4ff28
  | 11 => 0xffffff07ff508bfffff9fff3ffebffffebffb7fdf7fffffffffffff
  | 12 => 0xfffffff7fffedbffffff9fffe75fffffff3fffcebffffffd7ffecf7
  | 13 => 0x3ffffffdffffb6ffffffffffffff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0xbdb50f184b3a2424e97563
  | 3, 0 => 0xbd93cb4c6894b4d288cb4ca890b4bdb34b4a1d4094bed7544be97584a1d4484bec7554a1d5854be130b4
  | 4, 0 => 0xbe8753296fa1d38b5be87532d6fa1d4c95be87512d6fa244cb5be87d32d72a1d40b5bec7531d6fa2274b5be87552d7599d4cb5be87572d6fa5d4cb5aa87532d6fa2374b5be874f2d6fa204c65d287132d687564cb5c28753216fa1d6055c687532d6fa1d5135be17532d6fa2530b5ce87532d6fb994cb5beb7532d6fb5d34b5be77532d6fa1b4cb5
  | 4, 1 => 0x2fa1d48b5be879d4d6fa1a4cb5
  | 5, 0 => 0xbe87532c46be87532c06be87532c760287532c05be875334b6be875c4cb6be881d4cb602fa1d4cb5be87532c36c2fa1d4cb602fa1d2c35be875340b6be87532c66beea1d4cb602fa132c25be87532c16be87584cb6beda1d4cb6d6fa1d4cb6beca1d4cb6be875330b6be87594cb602fa1d4c45be87532c56be895d4cb6be899d4cb6be87532c2602f7532c15be87532c86d2fa1d4cb6cafa1d4cb6
  | 6, 0 => 0x2fa1d4cb5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xf1b70afbd197fba37f20354841419ee5
  | 3, 0 => 0xfd51d9e7fb59261af4e440dcaf85414a98a8c96d6dcd2e816878bcad66fb224561e5f52637c54162279cd6aa00b7c7ca
  | 4, 0 => 0xee59566fec92b6ede4a090e2e2d1cf45dc9aa777d1c33948d16f280bc03d4ce4b6bf8e3aa24312b29e323a8395b0dbdb872241d88311606e82ffe7887ee834fd74dcf799723b9006719adf126cc7c8255f1edfd45ac9b59d598654c853a5d1f04d565a0a41678d8b318d9d732e1860b52a78f2412977aa0e251a5cca24487ee50f6a7b1f0cc39d8607b1b5aa
  | 5, 0 => 0xfc983cc7f3490a09e0fcfae7dceddb44d87f5be5d78053d3d1d7681ed1c33948cbf7d487b1fd29aeab07bb97a56c8773a4adaca794904b08913279da8393c42e7f3fd8287e73675c7c30623a75ba6b6a708759b26256e1596229e1835b382f5e57d98b2c43c2e3453c671a3f2ebece4424356b93169c6a3c01d4340d
  | 6, 0 => 0xd1c33948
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
  ⟨dom, goal, roots, pairs, 54, 6, 120, widthAt, 1, 32, 0,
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
def dom : Nat := 0xff00ff000000000000000000000000
def goal : Nat := 0xea00a8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (97, 99), (97, 101), (97, 113), (98, 99), (100, 101), (102, 103), (102, 118), (112, 113), (114, 115), (114, 118), (116, 117), (116, 118),
  (96, 99), (96, 101), (96, 103), (96, 113), (96, 115), (96, 117), (96, 118), (97, 119), (98, 119), (100, 119), (102, 119), (112, 119),
  (114, 119), (116, 119), (96, 119)]
def dictW : Nat → Nat
  | 0 => 0xaa00aa000000000000000000000000aa0000000000000000000000000000a000a00000000000000000000000008800880000000000000000000000005500550000000000000000000000003300330000000000000000000000000f000f0000000000000000000000000000ff000000000000000000000000
  | 1 => 0xee0000000000000000000000000000ec00ec000000000000000000000000e000e0000000000000000000000000cc00cc000000000000000000000000cc0088000000000000000000000000cc0000000000000000000000000000c800c8000000000000000000000000c000c0000000000000000000000000
  | 2 => 0xfa00f0000000000000000000000000fa0000000000000000000000000000f800f8000000000000000000000000f000f0000000000000000000000000f000a0000000000000000000000000f00000000000000000000000000000ee00ee000000000000000000000000ee00cc000000000000000000000000
  | 3 => 0xff00f0000000000000000000000000ff00cc000000000000000000000000ff00aa000000000000000000000000ff00a0000000000000000000000000ff0088000000000000000000000000ff0000000000000000000000000000fc00fc000000000000000000000000fa00fa000000000000000000000000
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
  | 3, 0 => 0xd65074d51274d55874d35874f51474ed1864d51c74b51874d61854d51874fc9874d51674d4d874dd1874d5d874a3d874d52074d52244e51874
  | 4, 0 => 0xd50e24fea8c3a835460d354628ebaa30e15d518732ea8c39575461c4a0d51874d522c3aea8c41d754930ebac51875d51871aea8c39141a61c29ed51875eea8c3aea8c381759a30ea0a30e04
  | 5, 0 => 0xd51874
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xf5ce94b5f0714df0edf260c4cebf107fc92271acc840f6dcc3b3ef05aad939caa3309434779deb0769e4234564be850061cbf4ad6035c8545284d8e848baed50426d21802e7e09b52858be5d
  | 4, 0 => 0xfbb1fedbed782b8bd34ab739ac7eae239d127d6498743544972594ef952a4a36779deb0776f8234a69b4febd602fd8705d33f8a9454a61363a9bc6ca3587190432548b3a1e04e7eb057f065304bb30ba00e47504
  | 5, 0 => 0x779deb07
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
  ⟨dom, goal, roots, pairs, 32, 5, 120, widthAt, 1, 32, 0,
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
end Restriction1
namespace Restriction2
def dom : Nat := 0xff00ff0000000000ff00ff00000000
def goal : Nat := 0xea00a80000000000ea000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1324055902107822182681362917658460160, 35, 99)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xff00ff00ff00ff0000000000000000
def goal : Nat := 0xea00a800c800880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xcc00cc0000000000cc00cc00000000
def goal : Nat := 0xc800880000000000c8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (35, 51), (35, 99), (38, 54), (39, 55), (39, 103), (50, 51), (50, 54), (98, 99), (102, 103), (102, 118), (114, 115), (114, 118),
  (34, 51), (34, 54), (34, 55), (34, 99), (34, 103), (34, 115), (34, 118), (35, 119), (38, 119), (39, 119), (50, 119), (98, 119),
  (102, 119), (114, 119), (34, 119)]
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
def dom : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def goal : Nat := 0xc8008800c8008800c8000000c00000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1059244721686257746202512105549070336, 19, 51)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0xf000f00000000000f000f000000000
def goal : Nat := 0xe000a00000000000e0000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xf000f000f000f000f000f000f000f0
def goal : Nat := 0xe000a000c0008000e0000000c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1246170260807362054355896594763612160, 21, 53)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xff000000ff000000ff000000ff0000
def goal : Nat := 0xea000000c8000000ea000000c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc, 14), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal : Nat := 0xea00a800c8008800ea000000c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (3, 67), (6, 22), (7, 23), (7, 71), (17, 49), (18, 22), (19, 23), (19, 51), (19, 83), (20, 22), (21, 23), (21, 53),
  (33, 49), (35, 51), (35, 99), (37, 53), (37, 101), (38, 54), (39, 55), (39, 103), (48, 49), (50, 51), (50, 54), (52, 53),
  (52, 54), (65, 67), (66, 67), (69, 71), (69, 101), (70, 71), (70, 86), (81, 83), (81, 113), (82, 83), (82, 86), (84, 86),
  (85, 87), (85, 117), (97, 99), (97, 101), (97, 113), (98, 99), (100, 101), (102, 103), (102, 118), (112, 113), (114, 115), (114, 118),
  (116, 117), (116, 118), (0, 22), (0, 23), (0, 49), (0, 51), (0, 53), (0, 54), (0, 55), (0, 67), (0, 71), (0, 83),
  (0, 86), (0, 87), (0, 99), (0, 101), (0, 103), (0, 113), (0, 115), (0, 117), (0, 118), (3, 119), (6, 119), (7, 119),
  (17, 119), (18, 119), (19, 119), (20, 119), (21, 119), (33, 119), (35, 119), (37, 119), (38, 119), (39, 119), (48, 119), (50, 119),
  (52, 119), (65, 119), (66, 119), (69, 119), (70, 119), (81, 119), (82, 119), (84, 119), (85, 119), (97, 119), (98, 119), (100, 119),
  (102, 119), (112, 119), (114, 119), (116, 119), (0, 119)]
def dictW : Nat → Nat
  | 0 => 0x3f003f003f003f003f003f003f003f3f003f00000000003f003f000000003300ff003300ff003300ff003300ff3300330033003300330033003300330f00ff000f00ff000f00ff000f00ff0f00ff000f00ff00000000000000000f000f000f000f000f000f000f000f0000ff000000ff000000ff000000ff
  | 1 => 0xcc000000cc000000cc000000cc0000c000c000c000c000c000c000c000c0c0000000c0000000c0000000c00000aa00aa00aa00aa00aa00aa00aa00aaaa00aa00aa00aa0000000000000000aa00aa0000000000aa00aa00000000aa00a00000000000aa00a000000000a800a800a800a80000000000000000
  | 2 => 0xfc000000fc000000fc000000fc0000fa00aa00fa00aa00f0000000f00000f000f000f000f000f000f000f000f0f000c000f000c000f000c000f000c0f0000000f0000000f0000000f00000ea00ea00c000c000ea00ea00c000c0cc00cc00cc00cc00cc00cc00cc00cccc00c000cc00c000cc00c000cc00c0
  | 3 => 0xff00ff00c000c000ff00ff00c000c0ff00ff0000000000ff00ff00000000ff00f000ff00f000ff00f000ff00f0ff00f00000000000ff00f000000000ff00cc00ff00cc00ff00cc00ff00ccff000000ff000000ff000000ff0000fc00fc00fc00fc00fc00fc00fc00fcfc00fc00fc00fc0000000000000000
  | 4 => 0xff00ff00ff00ff00f0000000f00000ff00ff00ff00ff0000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xbf3f7f3fffffe7fe3ff3ff8ff9f9f8000000003ff1ff8000002cccd8ce7ffff9c78f0ce0e3e31e1e3e0fffffc1fc07e0ff00f
  | 1 => 0xf7f7e7f9ffffff3ffcff8fff8bb80738000000f9f0007c7c0037f7eff3fffffe7ff3ff3ffc3fabab4b91fffff25f99b919e10
  | 2 => 0x19500000000000f8cd00000000800b8000000007000037c00000005000000000000001b00000108000000000003018000000
  | 3 => 0x20204030000006003003000f004040c030000006001803800380000000000000000000000000032a2f5a0000001f19a0dfddd
  | 4 => 0x40c080c000001801c00c0070004840f830000006701803fc038a8a968dc00001b40cc8dcc3de5050b06c00000d806606e01ee
  | 5 => 0x60e0c0f000001e01f00f007f020eac06000000c07e66e00380133327318000063870f31f1c1c9191318c000031838618e0e0e
  | 6 => 0x7afafaff00001fd1ff2ff37ffb878707c00000f80fe07c03fc1bbbb7bdc00007bc7cfbdfdfdedddc000000003de3e7c000000
  | 7 => 0x7f08ff0600001ffe030fff8073f807f8000000fff0007ffc001f3f3f3f800007f87ff3ff1ffcf801f80000003fc0001ff8000
  | 8 => 0x1fffe030000007ffffff001c00fffe000000003fffffe000000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x3e71837e1df1cb8cc800000001f3801bf0ef825042400000000c9460c6870c60e322000000001c6000ec03e094009
  | 1 => 0x76538b3f1cb58fcc8800000003b01c59f8442c7e2400000000178ca25fc27d33b03200000000a805125a110919810
  | 2 => 0xffffffff7f700b7f9df04a084ffffffffbf05c5bf8442f7e243fffffffdf02e2db42217b7121fffffffedee014ef2be094109
  | 3 => 0xffffffffa1cd7680f60b313f37fffffffc4d63a6071a53819bbfffffffe0631d2038828c0ccdfffffffefef796ff3bebdfddd
  | 4 => 0xffffffffc18e7c81e20e347337fffffffffd7fffff5e7fffbfbfffffffeaff5db4bddedccfdfffffffff53daed81ee96e27ee
  | 5 => 0xffffffffe1cf7e81f60f357f37fffffffffff3fffffff3f3dbfffffffff36b9f3978f39f1cddffffffff935cf983c69ce8e6e
  | 6 => 0xfffffffffbffffdbff7ff7ffffffffffff8e7ffc4ff07daffdbffffffffbffdfbdfdffdfdfdfffffffffdfe03defefe094109
  | 7 => 0xffffffffffafffffebcffff7f7fffffffff07cfff8447ffe243fffffffff7bfffb7ff3ff7ffdfffffffff81f3fda111ffb890
  | 8 => 0x3fffffffffff9fffffff9f9edfffffffffffe03fffffe094109
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x59124da4883
  | 3, 0 => 0x71644c469848c44d12c9468e2884
  | 4, 0 => 0x71344c2d5a60e30a585c4d1315f69838c581344c255e68e3085
  | 5, 0 => 0x81a551306681c69138c601e69838c579a61344c679a551302602071344c5
  | 6, 0 => 0x81e6d53cc681e69545031c079a61544c602079a64e31a079a5d544c781e69544c15c081e75344c602079530401a079a551303781e6994d131e079a55134c702079a304058081e44c040681e69551131e079a551307702071a55131a079d69138c7
  | 7, 0 => 0x81e69544f31e079a551300781e6da55131c081e695304681e69544c05e079d69544c702079544c01a079a551304781e69544e31e079a55344c781e69955131c081e6913016
  | 8, 0 => 0x81e69544c6
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xade755a25fa3c499
  | 3, 0 => 0xf4d32b8def19f70b9da269cd346404e1
  | 4, 0 => 0xe48e3fb8c3da375379f5006875a18ed02d1a660d28d84414
  | 5, 0 => 0xb5991ad78eec34a08d97c89564c146a24e6a4845494f8e07
  | 6, 0 => 0xf832eb4beb6b3533e72c1859dedca320c986d829c919bc0fc8192d81bd7e7895b621e391b606212d50c8e0ff4e22ba8330fcb93d19ab20580ec6a6060e3784cc0db5d41a
  | 7, 0 => 0xcdf3483cc25ec409a6708e5c9d07a0418ec4d0b98d0124467fe19efb77509fd95e5e664b5b3ee4c03870f2e41085e0e9
  | 8, 0 => 0x5f6ac6a7
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0xfe5b9c3ff8ce1884f8be9fe2f2025cd2c78e7dd7c6e6695bbff966d2b35315c3b141526ca976367d93719cfc8bccb315826c93d87a1b54d176e5eba667e2153367e0c82d669df4d26357df325f6ac6a72e755a092693dd94209921c61d6e8717151f11de0bd6b86508b445a9
  | 6, 0 => 0x6d89fdbd6a1981d96931f9ed6607140e6248956d5f7ef57d5f6ac6a75d9d75ba5d1b92f0599f61e65976521054b95ee154a66bb454844e7d4ceab109490acd014862337247748ce246c84fa7467f08ac46682c8646581d51432505d842a674fd41af400d40efd4a03f45211c3de59d613bcde26b3af440e93ac61bd63ab010593aab10ab3925683c384651f236aac39332553a062e56069b2d8b925d2cca0bf82a03826a29e06df428686a81283fd5f72756b92c247ae7941e83c1f71dbf214f1bb2003b1b2050ac1a39a53914711765128f518a111fd8e80ce765870b2cb61c0a96528f07f3b88e07f038b9062733660435b6fa010f8f6b00992009004e431c
  | 6, 1 => 0xf26206f3f1a92a3cf0f4bb29e8dfbcbde77d4a81e581188be23832aedfac3b60dcb2fd1ad4d85819d3afa495d34a0effd27beae3d1b8d68ecfa6c530cf283455cb5f5ef8ca0ea79ec5073f77c3f66017c3439304c25ec409c0324496bc420b4eb925a2b8b6240db9b4f5e069b372491eb280c3eab2557165b202330fb0434e2baf8a5787ad930e97ad5f7427abc4929aa9c8eceaa28d66c2a1d35e249b5b7d0e9b3521da9889914a94a0d50991caa17c9181537e913d61f790dffacf90bd5b06901039088ec4d0b98e18a3e88de109b28dc5bace8be457218a3fca2688dcf37e85b27f24815b28b87980766478ddbb2977f8615877509fd97251c20d6eb361a2
  | 6, 2 => 0xff3621edfe2ee711fdf00de0f99d17fcf8a132c7f70eda7ff67d9671f4d9a651
  | 7, 0 => 0xfeb4cee1faa97858f9d921ebe02247b5d32dd09cce6fd4f8c0a6f64cbd30ed8dbc4208acb43fbc91affa25fcaa92c5f8a81ddd70a6b4beec95ad35659209eb96918b5abb815417a0805adf978019b43275c5f56c66574eb065a0f6155f6ac6a75423a84553f22a93462bc3c53f7ed6b3213647e61f1cc226156485180d2668aa0a9f670c
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x852108000000000324c8202a610a400000000110a421008000000120880400812008029842900204802000000000b50104800822010000000004649904020000000c0000001a14842000000000081200800000000121484200a808240041100800000000221484202
  | 6, 0 => 0x20000000c0040080000000010010a2040020440000000000000a1000000000800000010000000100000004000000080000000c0000002000000020000000400000004000308000000000001082020000001000050810000610000102200000000140000002800841010000000800310408006408080000005001902020000000400010800008010000100200003144080062080800c91010000c200000000080000000800851000000000200000008002008000006101000000040002840000640808000000400004200000000100020880000000020000000a000000140000000000c81020010020000100400000708080085101
  | 6, 1 => 0x80000000400000000004010000000004002144000000001000000000010220000210408002088000002100000000060032040800030810000210000108204000000140003080000841000010a2000000001400000018000000500000006000284000000000800000030001c204000000000005080000c41020000000600008400006208080006100000000060000000c00000008000000500000000000000100020080000c91020010820000028404000000180084101000000040000001000400800000000500000006003204080000001800841020000000800314404000000000000001000000060000000c000000000041100
  | 6, 2 => 0x6002104000042080000401000001420000000000004208000000005
  | 7, 0 => 0x100000000000000000000000800000010000000400000008000000080000000000000000000000000000008000000000000004000000000000001000000000000000200000000000000080000000000000040000000800000000000000200000000000000040000000000000000000000200000004000000100000000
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
  | 2 => 2
  | 3 => 4
  | 4 => 6
  | 5 => 6
  | 6 => 17
  | 7 => 12
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 27
  | 6 => 136
  | 7 => 33
  | _ => 0
def facts : List SliceFact := [(Restriction0.dom, Restriction0.roots, Restriction0.goal, 7), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 7), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 7), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 5), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 5), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 34, 6, 120, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction0.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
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
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 34 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 10 24 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 34 → dat.tagsOK i = true := (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 2 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 4 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 4 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 6 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 6 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → dat.check 5 i = true := z5_0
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
private theorem z7_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 12 → dat.check 7 i = true := z7_0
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
end Restriction9
namespace Restriction10
def dom : Nat := 0xffff000000000000000000000000
def goal : Nat := 0xeaa8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction10
namespace Restriction11
def dom : Nat := 0xffff0000ffff0000000000000000
def goal : Nat := 0xeaa80000ea880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(5192217630372313364192902785269760, 69, 101)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0xffffffff000000000000000000000000
def goal : Nat := 0xeaeaeaa8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(338958310939602478766428906920565800960, 97, 105)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xf0f00000000000000000
def goal : Nat := 0xe0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (69, 71), (69, 77), (70, 71), (70, 78), (76, 77), (76, 78), (68, 71), (68, 77), (68, 78), (69, 79), (70, 79), (76, 79),
  (68, 79)]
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
end Restriction13
namespace Restriction14
def dom : Nat := 0xf0f00000f0f00000000000000000
def goal : Nat := 0xe0a00000e0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(4886793063879824342769790856724480, 69, 101)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction13.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def goal : Nat := 0xe0e0e0a0e0c0e0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(320260870308994712681591341082172456960, 70, 86)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xf0f0000000000000f0f0
def goal : Nat := 0xe080000000000000e000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1137795174466405143674880, 7, 71)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction13.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0xf0f00000f0f00000f0f00000f0f0
def goal : Nat := 0xe0a00000e0800000e0000000e000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4886793063879824343034704439541760, 69, 101)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xffffffff0000000000000000
def goal : Nat := 0xeac8ea880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f0f0f0f0f0f0f0, 60), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction17.lower
end Restriction18
namespace Restriction19
def dom : Nat := 0xff000000ff00000000000000000000
def goal : Nat := 0xea000000c800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc, 14), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction19
namespace Restriction20
def dom : Nat := 0xffff0000ffff00000000000000000000
def goal : Nat := 0xeaea0000eac800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338953139004072225094913792896307036160, 81, 89)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeaeaeaa8eac8ea880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (65, 67), (65, 73), (66, 67), (69, 71), (69, 77), (69, 101), (70, 71), (70, 78), (70, 86), (72, 73), (74, 75), (74, 78),
  (76, 77), (76, 78), (81, 83), (81, 89), (81, 113), (82, 83), (82, 86), (84, 86), (85, 87), (85, 93), (85, 117), (88, 89),
  (90, 91), (90, 94), (92, 93), (92, 94), (97, 99), (97, 101), (97, 105), (97, 113), (98, 99), (100, 101), (102, 103), (102, 110),
  (102, 118), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110), (112, 113), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (64, 67), (64, 71), (64, 73), (64, 75), (64, 77), (64, 78), (64, 83), (64, 86),
  (64, 87), (64, 89), (64, 91), (64, 93), (64, 94), (64, 99), (64, 101), (64, 103), (64, 105), (64, 107), (64, 109), (64, 110),
  (64, 113), (64, 115), (64, 117), (64, 118), (64, 121), (64, 123), (64, 125), (64, 126), (65, 127), (66, 127), (69, 127), (70, 127),
  (72, 127), (74, 127), (76, 127), (81, 127), (82, 127), (84, 127), (85, 127), (88, 127), (90, 127), (92, 127), (97, 127), (98, 127),
  (100, 127), (102, 127), (104, 127), (106, 127), (108, 127), (112, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127), (64, 127)]
def dictW : Nat → Nat
  | 0 => 0x444444444444444400000000000000003f3f3f3f3f3f3f3f000000000000000033333333333333330000000000000000333333330000000000000000000000003030303030303030000000000000000022222222222222220000000000000000111111111111111100000000000000000f0f0f0f0f0f0f0f0000000000000000
  | 1 => 0xa0a0a0a0a0a0a0a00000000000000000888888888888888800000000000000008080808080808080000000000000000077777777777777770000000000000000707070707070707000000000000000005f5f5f5f5f5f5f5f00000000000000005555555555555555000000000000000050505050505050500000000000000000
  | 2 => 0xe0e0e0e0c0c0c0c00000000000000000dddddddddddddddd0000000000000000cccccccccccccccc0000000000000000c0c0c0c0c0c0c0c00000000000000000bbbbbbbbbbbbbbbb0000000000000000aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaa88aa880000000000000000aaaaaaaa000000000000000000000000
  | 3 => 0xeeeeeeeeeeeeeeee0000000000000000eeeeeeeecccccccc0000000000000000eeeeeeee000000000000000000000000eeee0000cccc00000000000000000000ecececececececec0000000000000000eaeaeaeaeaeaeaea0000000000000000eaeaeaeac0c0c0c00000000000000000e0e0e0e0e0e0e0e00000000000000000
  | 4 => 0xffff0000ffff00000000000000000000ffeeff00ffccff000000000000000000ff88ff88ff88ff880000000000000000ff80ff80ff80ff800000000000000000ff11ff11ff11ff110000000000000000ff00ff00ff00ff000000000000000000f8f8f8f8f8f8f8f80000000000000000f0f0f0f0f0f0f0f00000000000000000
  | 5 => 0xffffffffff88ff880000000000000000ffffffff000000000000000000000000ffffff88ffffff880000000000000000ffffa0a0ffffa0a00000000000000000ffff8888ffff88880000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x49126440000000c63020c7830380004485000000000000f071c03bdb52a50fffffffce7220c883200b6cd9b3fffffff39ce1f387ce07
  | 1 => 0x24a912a0000000318dd03060dc4ffdfff7ffffffffffe3fffffe3fdb56ed5fffffffce722fcf9f23b5b540000000000ce722f0000000
  | 2 => 0x493264c0000000c631e0c7831f8ffffbfbffffffffffffff8fffc7fffbb7affffffffffff0f8e3fc449322480000000c631e0c0831c0
  | 3 => 0x40400000000000000700038000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffff
  | 4 => 0xdb56ed5fffffffce722fcf9f23b0004485000000000000f071c03b0004000000000000000f00000000004000000000000000f0000000
  | 5 => 0x2000800000000001c000001c0fffbb7affffffffffff0f8e3fc424a912a0000000318dd03060dc4002000800000000001c000001c0
  | 6 => 0x24a952e0000000318dd03760dfc002448d00000000001cf071c1fb002400800000000001cf00001c0002040c00000000001c007001f8
  | 7 => 0x24ad5af0000000318ddf377cdff24ad12a0000000318ddf3060dc424ac0000000000318ddf0000000240110000000003180003060000
  | 8 => 0xfbd3a70ffffffffe7e20f883e0071c38700000000f83e00f803e00493264c0000000c631e0c7831f8493264c0000000c631e0c7831f8
  | 9 => 0x7e03f800000000ffc000fffc00075c39700000000f9be00f863e0071c38700000000f83e00f803e0071c38700000000f83e00f803e00
  | 10 => 0x7ffc0000000000ffffff00000007fc3ff00000000fffe00ffffe007e03f840000000ffc000fffc0387e03f800000000ffc000fffc000
  | 11 => 0x7fff8700000000fffffff803e00
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x4444810421022460103000000005554a144a522e4e192320000000000000000000000000000000000333264d18c61d183c607
  | 1 => 0x88810a0a52980a0c298000000007776e5d5ad63f5e3d63700000005554a144a522e4e19232000000055540004a522e0410020
  | 2 => 0xccc58b0e739a2e6c39b00000000bbb36edbdef9db8fef87000000088810a0a52980a0c2980000000088810a0a52980a0c2980
  | 3 => 0xfffffff444c9124210624701078fffffff222a54b108451112444dfffffff000810200004001000480000000ddd5ab4ef7baeeedbbb2
  | 4 => 0xfffffff777ef5f5ad67f5f3d67ffffffff777ef5f5ad67f5f3d67ffffffff777ef5f5ad67f5f3d67ffffffff777e0005ad67f0410020
  | 5 => 0xfffffffcccd1a2e739e2a5c29e8fffffffaaab5ebb5add1b1e6dcdfffffffaaab5ebb5add1b1e6dcdfffffff88891a2a529c0a1c29c8
  | 6 => 0xfffffffeeefdfbf7bdf3f7e7dfdffffffffffffffffffffffffffffffffffffff1a2ffffffa5d29e8fffffffcccd9b2e739e2e7c39f8
  | 7 => 0xffffffffffffffffffffffffffffffffffffff5ebffffffb5f6dedffffffffffe000ffffff0410020fffffffff015c0ffc108b5f4100
  | 8 => 0xffffffff0f1e3cf83e84fa0be92ffffffff0f1e3cf83e84fa0be92fffffffeeefdfbf7bdf3f7e7dfdfffffffcccd9b2e739e2e7c39f8
  | 9 => 0xfffffffff01fc0ffc108fffc100ffffffffff1ffcffff8cfffff92ffffffff2fbf7ff8bed5fb2fedfffffffff0f9f3ef83ec4fb0beda
  | 10 => 0xffffffffffe000ffffff0410020ffffffffffbfffffffddfffffdffffffffff4dfd2ffd16afffd178fffffffff2bfcbffc559fffc54d
  | 11 => 0xffffffffffff7fffffffff3feff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x9975524aa05514
  | 4, 0 => 0x9e581e496b9e585f5ae7958496ba626955b2a81549688a0792589c5d5496b9e581a5
  | 5, 0 => 0xae79607d26ae78a17ce6ae79607ce69e281f74e6ae79605126ae789848e6aea9605526ae78e05526a2281549069e28195526ae789a54f6ae88a15526ae896055269e26154906ae88a07ce6ae98955126ae789548b6a6281549069e279755269e581549069e281f40e6ae789f60e69e27585526ae79205526ae789b5126ae78a068e69e281e48e6ae79615526
  | 6, 0 => 0xae789f61549c0ae78921406ae78a069549eb9e281548379e281551241eb9e281548270278a055025aba2281548e702b9e280915a78a07dd5527ae78a07d539c0ae88a055260278a079549a78a05521447ae78955123deb9e281548c70278a049015ab9e281548879e281549039eb9e28154817ae78a06d549eb9e281855279e28154903dc0ae78985526ae78a055229eb9e28154d27ae78a155239eb9e281f48e7ae796055239eb9e281548d7ae98a05523dc0ae98a05526
  | 6, 1 => 0x2b9e254901ab9e281448e702b9e58154980ae78a07ce6ae78a05521de78a055240570278a048511809e25524006ae78a059549eb9e281548679e281549025e78a07d54907
  | 7, 0 => 0xae78a05523deb9e2815485702b9e255201ab9e28154897ae78a07d549eb9e2815512702b9e281525809e2815490602b9e281215ab9e281548e7
  | 8, 0 => 0xae78a05526
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xdceeed9027e7b067
  | 4, 0 => 0xec46c616e439641aaf7c969885fb66d77af69140612d2cf82b347541089a5bee
  | 5, 0 => 0xfeb39d4ffb751766f5be63a5ed1a6178e1178312c6b849e4becac894ba47814cab2d746e895de4627c9085e376640a4f70ad568e6c0a75876aa4ca875e788dfb52870ff14249e55436fda4e136470d8c303e81852b81cba028e6557a228031ae20a2b2961fd60f3a03827962017da36d
  | 6, 0 => 0xfe74ba7af853365ef5b4367defabaa76d9360f9bd603929ad34cd5f0d229649bcfa739f2c9e893c2c3562770bb417c3eb684c659b5580abaaad909f3a3f9d1069da562019d8792829d12814b87e909da8041276a781d5c3171b96b856a9a9d5f6841cdf6555a96ff550dad0754f0091e53f5d18b5307bb3f4d82c0d8469487e945eef3ef3c272c6638df04602b779e7823c4502719992de318b956b915ef509b1302a2f80cfe4fee0a61be4801b70e45
  | 7, 0 => 0xf84c2d519570bb8b91968d8c82c350617aaea52f5d128af25c7faa3c3034545d1362fa7c0cefe9c9
  | 8, 0 => 0xefa17d4e
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xf1fd79d75b161f98
  | 5, 0 => 0xf81f43f8f552bb57f2c77b65efa17d4eed941396e6ce36d3e1310d83dcafc3a0db2e0efdd942edf5d3be1a3dd0ea3e0bce4ec7e5cde4c8c7cb922b24c0711028bf594caebf16cd7ebca5a111bb9d593db986c755b8b80f65b75a013fb0409a70af8b58c2aa8de797a9bd3c27a8201f42a50ef1e4a0004c799ea9af0e9a2147589564917391dcc90a85d9f1427fd1653b7721da9773864e8170b567786f5d9d376a133ad46a027b9a645c87135ecf40895e53fb0c59989d71596457c85713dfdd56fd274b5406eda54aa9971a49bc17333bfdc14d3a57ab193475ba3e33eb37fa3034545d2f25059f2b779e781172e7f20cb6320d0705bcdc06a5dcaf04bfb5ff
  | 5, 1 => 0xfd5da977fac05824f96acc95
  | 6, 0 => 0x74d5454e73c899e971756e7e70e5eac66d6bb4b66bf297936960e1146814ce7e6586247464f343be609d0e645f6b37ed5f4bd86a5e49cde45d253cfa5bed38c45b71aa6b598e704958a69ca74e4911e44c9e6d404bbeb15c4489c20e4474e55e44363468419c046a3f7a54163f7774333dbe31a13dafbaaa3a70ad2438a7eddf35e5f93d353257d53044c3a52ecac6282eb6289e2b862b14281bb13326eda7d1265ac71b2596765024a5767f244404ce21bc48511d3f22fa1bdc97a61bd693fe1966636f176c1485166367421563834b12e90b2612b537ef115cc9ef0f48b5ec0d6f96010c1a782c0ad45ff406578c4505c1275004a7d0c101ef936e00bfc6d3
  | 6, 1 => 0xeca56501e49b982ae2ebf9ace2d8f289e2697b54e151a343ddc1ca9edd9ecafddd3e175bdacfe942d71f0508d6cb06a8d50839f5d344e2acd0e010e3d0c9f2e0cf9f8124ce61ee99cb997b77c815c229c573a155c414f9b2c3433d50c2274a30c122220dbdb0ca75bbb2f9c5bb6075b4b1ef0220b0d88737b0177bebaf8b58c2ad013c87ab50d171aa8de797a887e7ada671e36fa388b541a2461b7aa20e1cde9de4550d9d15a48e9c88fbaf9b4118e19a0a270e9854aaeb963883fd9570bb8b94a9de908b36e9e38a897852898eb1d08871e816876c823d83223eb182c3506181f9c0ec819aaf977f0666067e832c367d655db77c3c91ce7b983a5f79254d15
  | 6, 2 => 0xfb6aea3efa34be9bf8aaa4eaf43776abf3335a80f251554eefa17d4eef8e932fed3845b7ed103450
  | 7, 0 => 0xf9ddd615f81516d0f553222ef49f80c6efa17d4edb49c097c51de0f9bed5b13ebea7fe26b9a1e78cb97c9a2db1be7e3fa3438132a2461b7a9a3d12338b06a4688782eb1a82b0664181a34e67815f13d5808f4afe7fc73813715c2b116abdfa6268b2219f5417078153918ac24e6626c94459b3f04107d8883e738ef73ba9babf389276062cd8dda72721ad531813c59814b0c4af
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x28a80101d1500203
  | 5, 0 => 0x2088040148104800000000180000000002002060000000c0000002000c11030000000951100808000000010440201a8082402000000129a4010000000001000000060030440c00000015204120220880400000000140000001000000050000000800000008000000100000005000000054d100808000000280100100a40824015120080a9a2010110440202a2a00400000000168a8010000100103a4880405454008069a201010000000020880404411008028a8010000000004a80824014520080a8a801018000000100200207481048029a20100520412000000000545400806902090000100101a408240200000014000000100000001
  | 5, 1 => 0x12a22010100000002
  | 6, 0 => 0x600210408004208000000002002002020021040000400800000000400108200000084000005081000061010000c20000000008000000280041101000142000000000000800808000000100004200000184000020880000000040000000800000000000000180000002000000080000840800800800010010000200202004004000080080000000030000000000008408002088000084100000042000001840800050800000000500014204000000040080081800061000000000a000084080000001800401000000420400000004000000200000000000000080000000c0020881000000020000000800000010000000200080100
  | 6, 1 => 0x4204001044000000002001001030000c2040000000c00200800000a1010000c20000400400000000200040100000000060000000c00000008000000400000000000000140080080001001010010820400000010008008000080100002002000000000c000000180000005002002020000000c00000008000000400000006004004000000001000021010000c200000184080000001800000020000c2000010040800000028000000200014200000000000000000000061000020020600008400000000080041100001002040000001000208800000210000000008004004000080080800021000000000200400404002008100100101
  | 6, 2 => 0x18010010000000004000000100000001001001000000000000008400004208100000004
  | 7, 0 => 0x400000000000000000000006000000080000000000000020000000000000000000000000000002000000060000000000000000000000100000000000000080000000800000000000000400000004000000000000002000000060000000800000000000000100000000000000040000000800000010000000200000008000000080000002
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
def facts : List SliceFact := [(Restriction3.dom, Restriction3.roots, Restriction3.goal, 7), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 7), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 7), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 6), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 6), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 45, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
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
end Restriction21
namespace Restriction22
def dom : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaaaaaa8aa88aa88aaaaaa00aa80aa00
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(225972207345681573661799998709552949760, 1, 9)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction22
namespace Restriction23
def dom : Nat := 0xffff000000000000ffff00000000
def goal : Nat := 0xeaa8000000000000ea0000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction23
namespace Restriction24
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xeaa80000ea880000ea000000ea00
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5192217630372313364474373467013120, 69, 101)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction23.lower)
end Restriction24
namespace Restriction25
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeaeaeaa800000000eaeaea0000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338958310939602478784803873775702507520, 33, 41)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction25
namespace Restriction26
def dom : Nat := 0xcccc000000000000cccc
def goal : Nat := 0xc888000000000000c800
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (3, 11), (3, 67), (6, 14), (7, 15), (7, 71), (10, 11), (10, 14), (66, 67), (70, 71), (70, 78), (74, 75), (74, 78),
  (2, 11), (2, 14), (2, 15), (2, 67), (2, 71), (2, 75), (2, 78), (3, 79), (6, 79), (7, 79), (10, 79), (66, 79),
  (70, 79), (74, 79), (2, 79)]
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
end Restriction26
namespace Restriction27
def dom : Nat := 0xcccccccc00000000cccccccc
def goal : Nat := 0xc8c8c88800000000c8c0c800
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(63381562870755778374931316736, 6, 22)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction26.lower)
end Restriction27
namespace Restriction28
def dom : Nat := 0xcccccccc00000000cccccccc00000000
def goal : Nat := 0xc8c8c88800000000c8c8c80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(271166648751681983027843099020562006016, 35, 43)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction28
namespace Restriction29
def dom : Nat := 0xcccccccc
def goal : Nat := 0xc8c0c800
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction26.lower
end Restriction29
namespace Restriction30
def dom : Nat := 0xcccccccccccccccc
def goal : Nat := 0xc8c8c800c8c0c800
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(14757395255531667456, 19, 51)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction29.lower)
end Restriction30
namespace Restriction31
def dom : Nat := 0xcccccccccccccccccccccccccccccccc
def goal : Nat := 0xc8c8c888c8c8c888c8c8c800c8c0c800
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (3, 11), (3, 67), (6, 14), (6, 22), (7, 15), (7, 23), (7, 71), (10, 11), (10, 14), (18, 22), (19, 23), (19, 27),
  (19, 51), (19, 83), (26, 27), (26, 30), (35, 43), (35, 51), (35, 99), (38, 46), (38, 54), (39, 47), (39, 55), (39, 103),
  (42, 43), (42, 46), (50, 51), (50, 54), (58, 59), (58, 62), (66, 67), (70, 71), (70, 78), (70, 86), (74, 75), (74, 78),
  (82, 83), (82, 86), (90, 91), (90, 94), (98, 99), (102, 103), (102, 110), (102, 118), (106, 107), (106, 110), (114, 115), (114, 118),
  (122, 123), (122, 126), (2, 11), (2, 14), (2, 15), (2, 22), (2, 23), (2, 27), (2, 30), (2, 43), (2, 46), (2, 47),
  (2, 51), (2, 54), (2, 55), (2, 59), (2, 62), (2, 67), (2, 71), (2, 75), (2, 78), (2, 83), (2, 86), (2, 91),
  (2, 94), (2, 99), (2, 103), (2, 107), (2, 110), (2, 115), (2, 118), (2, 123), (2, 126), (3, 127), (6, 127), (7, 127),
  (10, 127), (18, 127), (19, 127), (26, 127), (35, 127), (38, 127), (39, 127), (42, 127), (50, 127), (58, 127), (66, 127), (70, 127),
  (74, 127), (82, 127), (90, 127), (98, 127), (102, 127), (106, 127), (114, 127), (122, 127), (2, 127)]
def dictW : Nat → Nat
  | 0 => 0xcccccccccccccccc0000000000000000cccccccc00000000cccccccc00000000cccc0000cccc0000cccc0000cccc0000cc00cc00cc00cc00cc00cc00cc00cc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c088888888888888888888888888888888
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x63187000000001e0781e007f00294a2400000000cc330cc030600210c18000000001c0701f000f800054a00000000000000e73c73
  | 1 => 0x1ff800000000007ffff80000000f83f0000000003ff003fff0000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffffff0f0f8f1e4791e297f147fffffe66663e7cd334cca72657fffffeaaaadaf55d5755f10ef9fffffeaeaedad55354d5e77cf3
  | 1 => 0x3fffffffffc0007ffff81084085fffffffe01fe03ff003fff1000
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 6, 0 => 0x2c6886
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 6, 0 => 0xf6deb6b
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0xec6be652e945952aaaae96d78734ecb725d115ab16e07a5c0f6deb6b0e78771f0d085421
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x27081
  | _, _ => 0
def widthAt : Nat → Nat
  | 6 => 22
  | _ => 0
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 9
  | _ => 0
def facts : List SliceFact := [(Restriction5.dom, Restriction5.roots, Restriction5.goal, 5), (Restriction27.dom, Restriction27.roots, Restriction27.goal, 5), (Restriction28.dom, Restriction28.roots, Restriction28.goal, 5), (Restriction30.dom, Restriction30.roots, Restriction30.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 6, 3, 128, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction27.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction28.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction30.lower⟩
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
end Restriction31
namespace Restriction32
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0e0a0e0c0e080e0e0e000e0c0e000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320260870308994712698952717649727979520, 6, 22)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Restriction32
namespace Restriction33
def dom : Nat := 0xf0f0f0f000000000f0f0f0f0
def goal : Nat := 0xe0c0e08000000000e0c0e000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74566544553830327499919196160, 6, 22)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction33
namespace Restriction34
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeac8ea8800000000eac0ea00
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74567682349004793905062932720, 10, 14)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction33.lower)
end Restriction34
namespace Restriction35
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeaea0000eac80000eaea0000eac00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953139004072225113288479380256849920, 17, 25)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction35
namespace Restriction36
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeaeaea00eac0ea00
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(14757395258967641292, 12, 14)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction30.lower)
end Restriction36
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaeaeaa8eac8ea88eaeaea00eac0ea00
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 9), (3, 11), (3, 67), (5, 13), (6, 14), (6, 22), (7, 15), (7, 23), (7, 71), (8, 9), (10, 11), (10, 14),
  (12, 13), (12, 14), (17, 25), (17, 49), (18, 22), (19, 23), (19, 27), (19, 51), (19, 83), (20, 22), (21, 23), (21, 29),
  (21, 53), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 41), (33, 49), (35, 43), (35, 51), (35, 99), (37, 45),
  (37, 53), (37, 101), (38, 46), (38, 54), (39, 47), (39, 55), (39, 103), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46),
  (48, 49), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (65, 67), (65, 73),
  (66, 67), (69, 71), (69, 77), (69, 101), (70, 71), (70, 78), (70, 86), (72, 73), (74, 75), (74, 78), (76, 77), (76, 78),
  (81, 83), (81, 89), (81, 113), (82, 83), (82, 86), (84, 86), (85, 87), (85, 93), (85, 117), (88, 89), (90, 91), (90, 94),
  (92, 93), (92, 94), (97, 99), (97, 101), (97, 105), (97, 113), (98, 99), (100, 101), (102, 103), (102, 110), (102, 118), (104, 105),
  (106, 107), (106, 110), (108, 109), (108, 110), (112, 113), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121), (122, 123), (122, 126),
  (124, 125), (124, 126), (0, 9), (0, 11), (0, 13), (0, 14), (0, 15), (0, 22), (0, 23), (0, 25), (0, 27), (0, 29),
  (0, 30), (0, 41), (0, 43), (0, 45), (0, 46), (0, 47), (0, 49), (0, 51), (0, 53), (0, 54), (0, 55), (0, 57),
  (0, 59), (0, 61), (0, 62), (0, 67), (0, 71), (0, 73), (0, 75), (0, 77), (0, 78), (0, 83), (0, 86), (0, 87),
  (0, 89), (0, 91), (0, 93), (0, 94), (0, 99), (0, 101), (0, 103), (0, 105), (0, 107), (0, 109), (0, 110), (0, 113),
  (0, 115), (0, 117), (0, 118), (0, 121), (0, 123), (0, 125), (0, 126), (1, 127), (3, 127), (5, 127), (6, 127), (7, 127),
  (8, 127), (10, 127), (12, 127), (17, 127), (18, 127), (19, 127), (20, 127), (21, 127), (24, 127), (26, 127), (28, 127), (33, 127),
  (35, 127), (37, 127), (38, 127), (39, 127), (40, 127), (42, 127), (44, 127), (48, 127), (50, 127), (52, 127), (56, 127), (58, 127),
  (60, 127), (65, 127), (66, 127), (69, 127), (70, 127), (72, 127), (74, 127), (76, 127), (81, 127), (82, 127), (84, 127), (85, 127),
  (88, 127), (90, 127), (92, 127), (97, 127), (98, 127), (100, 127), (102, 127), (104, 127), (106, 127), (108, 127), (112, 127), (114, 127),
  (116, 127), (120, 127), (122, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0x303030303030303ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000ff00ff0000000000ff000000ff000000ff000000ff00000000ffff0000ffff0000ffff0000ffff000055550000ffff000055550000ffff00005555000055550000ffff0000ffff00000000ffffffff00000000ffffffff
  | 1 => 0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f000000003f3f3f3f000000003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33333f3f33333f3f33333f3f33333f3f333333333333333333333333333333332a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 2 => 0x5555777755557777555577775555777755555f5f55555f5f55555f5f55555f5f55555555ffffffff55555555ffffffff5555555555555555ffffffffffffffff555555555555555555555555555555555050505050505050f0f0f0f0f0f0f0f04c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4444444444444444cccccccccccccccc
  | 3 => 0x8888888800000000888888880000000088888080888880808888808088888080808080808080808080808080808080807f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f77777777777777777777777777777777707070707070707070707070707070705f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f57575757575757575757575757575757
  | 4 => 0xa8a8a8a8a8a8a8a80000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000a0a0a0a000000000a0a0a0a000000000a0a08080a0a08080a0a08080a0a080808f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8888888888888888888888888888888888888888888888880000000000000000
  | 5 => 0xaaaa2222aaaa2222aaaa2222aaaa2222aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0000aaaa0000aaaa0000aaaa0000aaa8aaa8aaa8aaa8aa00aa00aa00aa00aa88aa88aa88aa88aa88aa88aa88aa88aa00aa00aa00aa00aa00aa00aa00aa00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a800a800a800a800
  | 6 => 0xaaaaaaaa000000000000000000000000aaaaaaa0aa00aa00aaaaaaa0aa00aa00aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa0a0aaaa0000aaaaa0a000000000aaaaa0a000000000aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa0000aaaa8888aaaa0000aaaa8080aaaa8080aaaa8080aaaa8080
  | 7 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa88aa88aa00aa00aa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaa00aa00aa00aaaaaaaa80808080aaaaaaaa80808080aaaaaaaa00000000aaaaaaaa00000000
  | 8 => 0xc0c00000c0c00000c0c00000c0c00000c000c000c000c000c000c000c000c000bbbbbbbbbbbbbbbb3333333333333333bbbbbbbb33333333bbbbbbbb33333333b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3afafafafafafafaf0f0f0f0f0f0f0f0fafafafaf0f0f0f0fafafafaf0f0f0f0faaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 9 => 0xcccc8888cccc0000cccc8888cccc0000cccc8080cccc8080cccc8080cccc8080cccc0c0ccccc0c0ccccc0c0ccccc0c0ccc88cc88cc88cc88cc00cc00cc00cc00c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0c8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000c0c0c0c000000000
  | 10 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcccccccccccccccccccccccccccccccccccccccccccccccc0000000000000000cccccccc00000000cccccccc00000000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0cccc0000ccccc0c0cccc0000cccc8888cccc8888cccc0000cccc0000
  | 11 => 0xeaea0000eaea0000eaea0000eaea0000eaea0000c0c00000eaea0000c0c00000eac0eac0eac0eac0eac0eac0eac0eac0eaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaea00ea00ea00ea00ea00ea00ea00ea00e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0e0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0
  | 12 => 0xececececccccccccececececccccccccececececa0a0a0a0ececececa0a0a0a0eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0eaeaeaeaeac0eac0eaeaeaeaeac0eac0eaeaeaeac0c0c0c0eaeaeaeac0c0c0c0eaeaeaea00000000eaeaeaea00000000eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaa
  | 13 => 0xf0f03030f0f03030f0f03030f0f03030f0a0f0a0f0a0f0a0f000f000f000f000eeeeeeeeeeeeeeeecccccccccccccccceeeeeeeecccccccceeeeeeeecccccccceeeeeeeecccccccc0000000000000000eeeeeeeeaaaaaaaacccccccc00000000ecececececececececececececececececececececececec0000000000000000
  | 14 => 0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f000000000f0f0f0f000000000f0f0f000f0f0f000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f00000f0f0c0c0f0f00000f0f0a0a0f0f0a0a0f0f00000f0f00000f0f0a0a0f0f00000f0f0a0a0f0f00000f0f08080f0f08080f0f08080f0f08080
  | 15 => 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0f8f8f8f8f8f8f8f80000000000000000f8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f0f8f8f8f888888888f8f8f8f888888888f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f333333333f3f3f3f333333333f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 16 => 0xfcfcfcfcfcfcfcfcfc00fc00fc00fc00fcfcfcfcfcfcfcfc0000000000000000fca8fca8fca8fca8fc00fc00fc00fc00fafafafafafafafaf0f0f0f0f0f0f0f0fafafafaf0f0f0f0fafafafaf0f0f0f0fafafafaaaaaaaaaf0f0f0f000000000fafafaaafafafaaaf0f0f000f0f0f000fafa0000f0f00000fafa0000f0f00000
  | 17 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000ff00ff0000000000ff000000ff000000ff000000ff000000fefefefefefefefeaaaaaaaaaaaaaaaafefefefe00000000aaaaaaaa00000000fefcfefcfefcfefcaa00aa00aa00aa00fdfdfdfdfdfdfdfd5555555555555555fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 18 => 0xffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ffaaffaa00000000ffaaffaa00000000ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ff00ff00ff00ff00ffa0ffa0ffa0ffa0ff00ff00ff00ff00ff88ff88ff88ff88ff00ff00ff00ff00
  | 19 => 0xfffcfcfcfffcfcfcff000000ff000000fff0fff0fff0fff0fff0fff0fff0fff0ffeeffeeffccffccff00ff00ff00ff00ffeaffeaffc0ffc0ffeaffeaffc0ffc0ffeaff00ffc0ff00ffeaff00ffc0ff00ffccffccffccffccffccffccffccffccffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ffc0ff00ffc0ff00ffc0ff00
  | 20 => 0xffff3333ffff3333ffff3333ffff3333ffff333300000000ffff333300000000ffff0f0fffff0f0fffff0f0fffff0f0fffff0000ffff0000ffff0000ffff0000ffff0000c0c00000ffff0000c0c00000ffff000000000000ffff000000000000fffcfffcfffcfffcff00ff00ff00ff00fffcfffcfcfcfcfcff00ff0000000000
  | 21 => 0xffffaa00ffffaa00ffffaa00ffffaa00ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffff0000ffff0000ffffa0a0c8c88080ffff0000c0c00000ffffa0a000000000ffffa0a000000000ffffa0a000000000ffff000000000000ffff8888ffff8888ffff8888ffff8888ffff8888ffff8888ffff0000ffff0000
  | 22 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc000ffffc000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000ffffaaaaffff0000ffffaaaaffff0000ffffaaaaffff0000ffff0000ffff0000ffffaaaa00000000ffffaaaa00000000ffffaaaa00000000ffff000000000000
  | 23 => 0xfffffcfc00000000ffff000000000000fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000fffff0f0ffff0000fffff0f0c0c0c0c0fffff0f0c0c0c0c0fffff0f000000000fffff0f000000000fffff0a0fffff0a0fffff000fffff000ffffccccffffccccffffccccffffccccffffccccffff0000ffffccccffff0000
  | 24 => 0xffffff88ffffff88ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffff0000ffffff00ffff0000ffffff00ffc0ff00ffffff00ffc0ff00ffffff00ff00ff00ffffff00ff00ff00fffffcfcfffffcfcffff0000ffff0000fffffcfcfcfcfcfcffff000000000000fffffcfcccccccccfffff0f000000000
  | 25 => 0xffffffff80808080ffffffff80808080ffffffff55555555ffffffff55555555ffffffff00000000ffffffff00000000fffffff0ff00ff00fffffff0ff00ff00ffffffaaff00ff00ffffff00ff00ff00ffffffa0ffffffa0ffffff00ffffff00ffffffa0ffc8ff80ffffff00ffc0ff00ffffffa0ff00ff00ffffff00ff00ff00
  | 26 => 0xffffffffff000000ffffffffff000000fffffffffcfcfcfcffffffff00000000ffffffffc8c8c8c8ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffc0c00000ffffffffc0c00000ffffffffc000c000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaa00aa00ffffffffaa00aa00
  | 27 => 0xffffffffffffffffff00ff00ff00ff00ffffffffffffffff0000000000000000ffffffffffff0000ffffffffffff0000ffffffffffc0ffc0ffffffffffc0ffc0ffffffffff88ff88ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x81fc07f03fc03ffffffffffffffe007ffe0007ffe007fffe0001fffc0fc03f81d001fffffffffffffff003ff00003fff003e3000000fffe07e01e80ff00fffffffffffffff801ff80001fe2001ffff80007fff0007ffe0007ffffffffffffffffc000003ffffffc0000003fffffff
  | 1 => 0x9244891ffffffffffffffffffffe10841e1038407ffffffffffffffc71e3c78e3e3e3ffffffffffffff07c1ff07fc1ff07c1fff07ff07fc38f000071f0000000000000000003e0ff800000003e0fff800000001c00f003800f80000000000000001f00001ff00001f000001ffc000
  | 2 => 0xdb56ed5b696e697fffffffffffff9ce45f9f3e4779ce41c79f079048002242800e2a0e000000000000000000f071c03b00000ff077b003edf767ddbe767e7fffffffffffff9cff1f9c3ff1f9cff07f9c3ffc1f6d9b366db1b3b1fffffffffffffce7387ce1f381ce73807ce1fce07
  | 3 => 0xffdfff7ff9fff9fffffffffffffffffc7fffffc7ffffc1fffffff07bfee0007fce00000000000000000fffe3f0000000fffe0ff00000001b66dd9b6c6dec600000000000007bde187bf1e1e7bde07e7bfe781db7bddef6f3dcf3ffffffffffffff39f8ff3e7f8ff39f83ff3e0fe0f
  | 4 => 0xfffbb7affa3aba3fffffffffffffffffe1f1c7f89fffc601f109f182499124493931380000000000000c631e0c0831c0c631fe0c780c7e092a44a924a464a000000000000018c6e818306e218c618e183e186c495225492d232d00000000000000c63740c183710c637c70c1f0df6
  | 5 => 0xffffb7fffb7abb7ffffffffffffffffffff1c7ffffffc7c7f109f1cffffdbdffd7d5d7ffffffffffffffffffff8e3fc7fffe31ff884f8dfffefffffe8ffffffffffffffffffffff87ffffffffff1807ffffffffff76f5fffffffffffffffffffffffffc3e38ff13ffffffffffffff
  | 6 => 0xfffffffffb7efb7fffffffffffffffffffffffffffffc7c7ff0ff1ca499326491931180000000000000c631e0c7831f8c6303e0c780c0e3fffefeffebefebffffffffffffffffffffc7ffe3ffff18ffc7ffc6fffff7f7ff4f5f4ffffffffffffffffffffe3fff1ffff8c0fe21fe31
  | 7 => 0x4800000000000000000000000000000000038380000000000000000200820000000000000000000000000000001c000078070000000000100010000000000000000000000000000000e0000000381fffffffff7fff7ffffffffffffffffffffffffffffff8fffffffe3f
  | 8 => 0x4000040404000000000000000000000e0000000038000e000e05b66cd9b6e6cee7fffffffffffff39ce1f387ce0739cfc1f387f3f1c00000000120412000000000000000000000000000000e0e003c038c0000000000000000000000000000000000000000000000000000000
  | 9 => 0x4040000000000000000000000000000e0007000000000000000000020200282028000000000000000000007000380001ce007000720000101000000000000000000000000000038001c000000000000000000000000a000000000000000000000000000000000073800000000
  | 10 => 0x48104800000000000000000000000000000383800f00e300000000000000000000000000000000000000000000000000000000000101001614160000000000000000000038001c0000e7e03bc039c00008080000000000000000000000000001c000e000000000000000
  | 11 => 0x448500145414000000000000000001e0e3807600001c60ef6004800224080062a06000000000000000000f071c003000001f077b001c000120000015000000000000000000000038e000000000003bd800000008080000000000000000000000000001c000e000000000000000
  | 12 => 0x5000000000000000000000000000000000039c00000000000024000242a240000000000000000000071c0000001c1c077b0718000120001215000000000000000000000038e0000000e0e03bd800000009000080a88000000000000000000001c7000000070001dec1c0
  | 13 => 0x400000000000000000000000000001e000000000000000000000000000000280000000000000000000000000000000001ce000000000000121001415140000000000000000000038e01c0000e7003bd8390000090000a0a80000000000000000000001c7000000073801dec000
  | 14 => 0x4000005c0000000000000000000001e000000000039fe0000000000200000000000000000000000000000f000000000000000000000000100000170010000000000000000000780000000000e7f80000380000800000b80000000000000000000003c000000000073fc0000000
  | 15 => 0x448500000000000000000000000001e0e3807600000000000000000224280000000000000000000000000f071c03b00000000000000000100000170000000000000000000000780000000000e7f80000000000800000000000000000000000000003c000000000000000000000
  | 16 => 0xdb56ed5b6d6e6d7fffffffffffff9ce45f9f3e4779ce79c79f079e4db66edbb6c6cec7fffffffffffff39ce1f3f7ce3f39ce01f387f381edb366cdb776763fffffffffffff9ce70f9c3e7039ce7e7f9c3f9c0e000890a00b8a8b8000000000000000003c1c700ec00073fc1dec1cf
  | 17 => 0x36d5bb56da5b9a5fffffffffffffe73917e7cf91de739071e7c1e413b6addab6dbdcd2ffffffffffffff39c8bf3e7c8ef39cf3ff3e0f209
  | 18 => 0x2000800600060000000000000000038000003800003e0000000f800100040034003000000000000000001c000001c00001f1c000007c00080020018001800000000000000000e000000e00000f80000003e0004000000c00000000000000000000070000000000007c000000000
  | 19 => 0x240110048491800000000000000063000060c0000630383860f8000120088024208c20000000000000031800030600003181c00307c070092244892424642000000000000018c608183060218c600e183e180c4102040820202000000000000000c03000c003000c030000c000c00
  | 20 => 0x24a8000496800000000000000000631ba00000000631be380000000121088424308c3000000000000003181c030601c03181f00307c07c090844012184600000000000000018c0e0183000018c0f80183e00004802200900230000000000000000c60000c180000c600000c1f0000
  | 21 => 0xb6ed9bb6ded9defffffffffffffe739fbe70f9f8e739fe3e70fe7fbdb76cd9b6f6cec7fffffffffffff39cfdf387ce0739cff1f387f381c92a44a925a465a000000000000018c6e818306e218c6f8e183e1bec4952254000000000000000000000c63740c18371000000000000000
  | 22 => 0x10206003c283c00000000000000001c007001f80001ffc077807f80081030018001800000000000000000e003800fc0000f80000003e0004001000e000c0000000000000000070000007000007f8000001f0
  | 23 => 0x4800000540000000000000000000000e3800000000000ef6000000000000000000000000000000000000000000000000000000000000080020018001800000000000000000e000000e00000f80000003e0000890a00b8a8b8000000000000000003c1c700ec00073fc1dec1cf
  | 24 => 0x24008007c0060000000000000000039e00003800003ffe00000f80012004003e003000000000000000001cf00001c00001fff000007c0009000001f000000000000000000000e780000000000fff80000000000890a00b8a8b8000000000000000003c1c700ec00073fc1dec1cf
  | 25 => 0x24a912a497919680000000000000631ba060c1b88631bff860f86fb125420224bc20280000000000000318dd00700038318dffc07000720009123401f151f00000000000000000e7838e0fd8000fff83bd83fe004891a00c000c0000000000000000073c1c707ec0007c0000001f0
  | 26 => 0x24ad12a000000000000000000000631bbe60c1b88000000000000001256242a4b400000000000000000318ddf071c03b318df1c0000000092a54b925e565e000000000000018c6e81bb06fe18c6ffe1bbe1bfc4952a5c000000000000000000000c63740dd837f000000000000000
  | 27 => 0x49126449212621000000000000018c60418f060718c601c18f018042081222410101000000000000000c03000c703038c030000c000c00092b56bd25a465a000000000000018c6ef9bbe6ff98c6f8e183e1bec495a25492fa32d00000000000000c6377cc183710c637ffcc1f0df6
  | 28 => 0x48226009062600000000000000018c03818f000018c03e018f000002401302480130000000000000000c60000c780038c600000c780000120098024149800000000000000063000063c00006300e7063c000009004c012084c08000000000000031800031e0000318070031e001c0
  | 29 => 0x493264c0000000000000000000018c63c18f063f0000000000000002498000493800000000000000000c631e00000000c631fe00000000124099024809880000000000000063180063c1800631800063c060009044c1120c4c0c000000000000031807031e007031807c031e001f0
  | 30 => 0x49300009278104800000000000018c63c000000018c63ff800f00e36dbb76edb7b737bfffffffffffffce73efcf9f3fbce73fe3cf83cfe76ddbb56dbdb9a5fffffffffffffe739f7e7cf91de739ff1e7c1e4129264c9924e4c4e0000000000000318c7831e0c7e318c7f831e031f8
  | 31 => 0x493264c927a727800000000000018c63c18f063f18c63ff98ff18ff2499326493931380000000000000c631e0c7831f8c631fe0c780c7e124c9930000000000000000000006318f063c18fc0000000000000009264c9924f4c4e0000000000000318c7831e0c7e318c7ff31e031f8
  | 32 => 0x493664c927e627000000000000018c63df8f063f18c63fff8f018fc249a242c93800000000000000000c631ef071c03bc631fe0000000012419b1648098800000000000000631807e3cf81de31800063c060009004c012004c00000000000000031800031e0000318000031e00000
  | 33 => 0x6dbb76ec30303000000000000001ef7be1efc7bf9e078001e001e0036ddbb7000000000000000000000f7bdf0f7e3dfc000000000000001860d1930c0c0c00000000000000781e007b81e1c781e00078007800926cd9b24e4c4e0000000000000318c7bf1e7c7ef18c7f831e031f8
  | 34 => 0x6dbc000005c00000000000000001ef7bfe000000000039fe000000036ddbb7000000000000000000000f7bdf0f7e3dfc000000000000003ffefdfbfe8eae8ffffffffffffffffff87ff1ffe7fff1807c427c60db76eddb6f6f6f00000000000003def7c3df8f7f3def7ff3dff3dfe
  | 35 => 0x71c3870e38383800000000000001f07c01f007c01f07c001f001f0038e000071c000000000000000000f83e000000000f83e00000000001c00e003800e00000000000000007c00007c000007c000007c000000db7efde00b8a8b80000000000003def7ffdfff7fc00073fc1dec1cf
  | 36 => 0x71c3c74e3dbd3d80000000000001f07c01fe07c71f07f9f9fef1fe738e1e3a71c1c1c00000000000000f83e00ff03e38f83e000f800f801c70f1d38e0e0e000000000000007c1f007f81f1c7c1f0007c007c00e3870e1c70707000000000000003e0f803e00f803e0f8003e003e00
  | 37 => 0x71c7cf5e3dfd7dc0000000000001f07c1ffe3fc77f07f9fffef7fe7b8e3e7af1c1c1c00000000000000f83e0fff1fe3bf83e000f800f801c71e1c38f7e0e000000000000007c1f07fc01f007c1fe7ffc007c00e388001c7b800000000000000003e0f83c0000003e0ff3fc0000000
  | 38 => 0x71c3870e38383800000000000001f07c01f007c01f07c001f001f003af5cbd75f5cdf40000000000000f9bfd0f863fc4f9bff1cf87cffd9c78e1e38f8e0f800000000000007c1fe07c01fe07c1ff807c007fe0e3870e1c70707000000000000003e0f803e00f803e0f8003e003e00
  | 39 => 0x7dbbf6ee00380000000000000001ff7be1ffc7bf9f000001f0000003cf9f3e79f9f1f80000000000000fe3fe0ff83ff8fe3ffe0ff80ffe1d7be5eb8e0e0e000000000000007cdfeffc31fe27c1f0007c007c00e3cf0f1c7ff07c00000000000003e0ff3fe00ff03e0fffffe003ff0
  | 40 => 0x7e00000fc0000000000000000001ff80000000001ff8000000000003f000007e0000000000000000000ffc0000000000ffc000000000001f7efdfb8e0e0e000000000000007fdff87ff1ffe7c1f0007c007c00fbf6eddc70000000000000000003feffc3df8f7f3e0f80000000000
  | 41 => 0xff57fd5fe97fe97fffffffffffffffe45ffffe477ffe41c7ffff904bfaa0007f4a00000000000000000fff22f0000000fff20e300000003fb3fecff63ff63fffffffffffffffe70ffffe703ffe700fffff9c0efc07f01f807f8000000000000003ff0003fff0003ff00003fffc000
  | 42 => 0x7e00000fc5000000000000000001ff80000000001ff839c000000003f000007e0000000000000000000ffc0000000000ffc000000000001f80fe03f12ff1200000000000007fe0007ffe0007fe0e0e7fff838cfc07f01f807f8000000000000003ff0003fff0003ff00003fffc000
  | 43 => 0x7e03f80fc03fc000000000000001ff8001fff8001ff80001fffe0003f01fc27e29fe280000000000000ffc000fffc038ffc1ce0ffff0721f80fe13f00ff0000000000000007fe0007ffe01c7fe00007fff8000fc00001f80000000000000000003ff00000000003ff000000000000
  | 44 => 0x7e07f80fc5ffc000000000000001ff801ffff8001ff839fffffe0003f03fc07e01fe000000000000000ffc00ffffc000ffc0000ffff0001f810003f17000000000000000007fe00780000007fe0e7f80000000fc08001f80000000000000000003ff003c0000003ff000000000000
  | 45 => 0x7e23f88fc63fc600000000000001ff8381fff8381ff83e01fffe0f83f01fc07e01fe000000000000000ffc000fffc000ffc0000ffff0001f81fe17f17ff1700000000000007fe007fffe01dffe0e7fffff839efc0ff0bf807f8000000000000003ff003ffff00efff00003fffc000
  | 46 => 0x7f30000fe7000000000000000001ffe3c00000001ffe3fc000000003f81fe27f01ff000000000000000fff000ffff038fff0000ffffc001faafeabf5aff5a00000000000007fe6e87ffe6e27fe6f8e7fff9becfd57f01fad7f8000000000000003ff3743fff0003ff37c73fffc000
  | 47 => 0x7fb8000fc0000000000000000001fffbe00000001ff8000000000003f99fe67f39ff380000000000000fff1e0ffff1f8fff1fe0ffffc7e1fccfe03f9cff0000000000000007ff8f07ffe0007ff8ff07fff8000fe60011fce000c00000000000003ffc7800000703ffc7f8000001f0
  | 48 => 0x7fc3870ff8383800000000000001fffc01f007c01fffc001f001f003fddff77e01fe000000000000000fffdf0ffffdfcffc0000ffff0001feeddbbf00000000000000000007ffef87bf1efe7fe000000000000ff72255fce000000000000000003fff7c0c183713ffc7f800000000
  | 49 => 0x7fc3ff0ff83ff800000000000001fffc01ffffc01fffc001fffff003fe1ff87fc1ffc00000000000000fffe00ffffe00fffe000fffff801ff0fe03fe0ff0000000000000007fff007ffe0007fff0007fff8000ff870e1ff0707000000000000003fff803e00f803fff8003e003e00
  | 50 => 0x7fc7870ff8383800000000000001fffc1ff007c01fffc001f001f003fe1ffa7fc1ffc00000000000000fffe00ffffe38fffe000fffff801ff0e1c3fe0e0e000000000000007fff007c01f007fff0007c007c00ff870e1ff0707000000000000003fff803e00f803fff8003e003e00
  | 51 => 0x7ffc000fffc00400000000000001fffffe0000001ffffffe00000e07fffdbd7fffd5d1ffffffffffffffffffff8e3fc4ffffffff884f8c1fff0003fff000000000000000007fffff80000007ffffff80000000ffe70e1ffe707000000000000003ffff83e00f803fffff83e003e00
  | 52 => 0x7ffc000fffc00000000000000001fffffe0000001ffffffe00000003ffe0007ffe00000000000000000ffffff0000000fffffff00000001fff1217fff151700000000000007fffff838e01dfffffff83bd839efff8001fff800000000000000003fffffc0000003ffffffc0000000
  | 53 => 0x7fff800ffff80000000000000001fffffff000001ffffffff0000003fffbb77ffe00000000000000000fffffff7e3dfcfffffff00000001fff0023fff001800000000000007fffff80000e07ffffff800003e0fff8011fff800c00000000000003fffffc0000703ffffffc00001f0
  | 54 => 0x7ffff80fffffc000000000000001fffffffff8001ffffffffffe0003fffc3c7fffc1f00000000000000fffffff803fc0ffffffff800ffc1fffe1c3fffe0e000000000000007ffffffc01f007fffffffc007c00ffff0e1ffff07000000000000003ffffffe00f803fffffffe003e00
  | 55 => 0x1fffffff8e0e0e000000000000007fffffffffffffc1f0007c007c00ffffffe000000000000000000003ffffffffffffc00000000000000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x3f80fc01f03e007dee0007dfe007eb6a0001faf800000000000000010007e00401f0028800003edf00281000000fd7c000000000000000080020007c0f8014400001440001f29280007cb6000000000000000000fff8001ffc000003efbff7c0000003ef77fff
  | 1 => 0x4440813fffffe1084181030405fffdedfff7ff7d8000000000000001e1c3861f006007c17b05f416d07c1ada05ee0690000000000000000f0e0000f800003e0bd820801003e0d6d021100000000000000000007800e007c01801f042017d04001f0292817b80a0
  | 2 => 0x155528514a550a94a45c9c3246494a41c69c06904800000000000000eeedcbae73b875ad63f5e3d6375ad60ff5e73583c00000000000000337665d319cc38c6b1f8c1eb1b8c6b05f8c39ac1e00000000000000199932698c660c63187460f181c631807c61cc607
  | 3 => 0x1dddb975ce770eb5ac7ebc7ac6eb5ac1febce6b07800000000000000eeec000e738005ad63f04100205ad60ff04220000000000000000006666c59631983294a19ab12a1aa94a07e2b38281c000000000000002abb50ea94ea1d2958fd38658dd29583dd380d60f
  | 4 => 0x222042821088514a530141853014a50601410941800000000000000111021419ce67ca52980a0c2980e738f60e78ce3e000000000000000aaa34e9a52a955ad6c8d8736c2dad618e587a586c00000000000000444085056b55ea94a602830a602d6b3c32c6f2cf2
  | 5 => 0x223542d210d85b4a774d41877654a747434109d1c800000000000001116615b085c2ba52f95a0c2f87a52e315a084b8dc000000000000008881fff8423ffd294c07df7fefd2941807deefffe0000000000000044408507fffffe94a602830a603fffbdbffeffefb
  | 6 => 0x37756ad35add5bdef75dddb7765def47c7dd0fd1c800000000000001998b1618c662ce739a2e6c39b0e7383e0e684e0e000000000000000bbb36edb5aed5def7cedc7f7c3def718fdc7bdc6e000000000000004cc89524a532a6b5ae32a36ae0ab5a8c0ea21ea31
  | 7 => 0xffffffffffffffc88a8000a520002108a20000000210b83800400007fffffffffffffe4410a8452815010804011240481081c0811780703ffffffffffffff000810208402800002000800240000e0000840380000000000000007ffbf7efbdfebffffefffbffedffff8ffffbdfe3f
  | 8 => 0xffffffffffffffd10224092904a08400808e0009084038808e100e07fffffffffffffe6674e9e7399d318c65d193c64f18c7c1f197b1f1fffffffffffffff222a54b2948a908422888922268842e0e08bc0b8dffffffffffffff91152a58000000421144449113400040400100104
  | 9 => 0xffffffffffffffd99bb56c000000a528e6ae4a8fa000212000800827fffffffffffffe889922494a25442106247010784211ce047084723ffffffffffffff444c912000000210831238083c000084000000201ffffffffffffffa2260002528001084188100008108473801000000
  | 10 => 0xffffffffffffffdc9ebd7de577aeb12caab65acbeb12f87ab6f2be7ffffffffffffffee0e1c38e0bb975816045a0961258164255a11592fffffffffffffff666ed5b6b59ab294a39ab92a3ea94ae7e2bbc2b9dffffffffffffffb3376adb02cc594a51cd5c951f540552d1494154e
  | 11 => 0xffffffffffffffddd53d51ee578ab5a45cbe7a464b5a51d6bef6944ffffffffffffffeee65e9af71bc35ac61d5f3c6075ac685f5f7b1a1fffffffffffffff7700f407b81e02d60042f9e0002d604252fbd8101ffffffffffffffbb3f7afb82ee5d6a59dd7cb59fd605d2d5694574f
  | 12 => 0xffffffffffffffddd30001ef4000b5a0d40820040b5a39d408440007fffffffffffffeee55e96f793d25ac4595f3c44d5ac5c5e5f7b171bffffffffffffff772af407bc9e02d622caf9e0002d62e2f2fbd8101ffffffffffffffbb847a13de0f416b01217cf01216b071297dec1c0
  | 13 => 0xffffffffffffffdddf8000000000b5acfe0820040000212000000007fffffffffffffeeef9c38f7bb975ad66e5e196325ad7cef5e33592fffffffffffffff774cf527bd1ea2d68352f9e83c2d68e752fbda391ffffffffffffffbba67a03de8f016b41a97cf00816b473a97dec080
  | 14 => 0xffffffffffffffdddfb871ef772eb5acfebc32c64b5af9febc66b25ffffffffffffffeeefdc38f7bb975ad67f5e196325ad7cff5e33592fffffffffffffff777e1027bdc282d6b3f82880342d6be7f82950381ffffffffffffffbbbf0003dee0016b59fc10400816b5f3fc1088000
  | 15 => 0xffffffffffffffdddfbd7dc1772eb5acfebe7acfeb02e96ab4a2ba7ffffffffffffffeeefdebe0000005ad67f5f3d67f000109000400413ffffffffffffff777ef5f7bddcbad6b3faf9eb3fad6be7faf39ae9fffffffffffffffbbbf7afb82ee5d6b59fd7cf59fd605d2d5694574f
  | 16 => 0xffffffffffffffd5572c596b55aa94a4dc9e324f494a79c69e169e4ffffffffffffffeeefdebe6319835ad67f5f3d67f18c709f18731c1fffffffffffffff777e64d7bdcc1ad6b3f8e1e313ad6be7f8e398c0fffffffffffffffbbbf7afbdeef5d6b59fd7cf59fd6b5f3fd7ded7cf
  | 17 => 0xffffffffffffffe20046023008c14a020143802014a0140143180507ffffffffffffff010204100c418a02880a002880a028500a000a143ffffffffffffff777ef5f529542ad6b3faf9eb3fa529879a721a61bffffffffffffffbbbf50a3deea156b59fd38648c96b5f3fd388d209
  | 18 => 0xffffffffffffffeaaad7ae3188f16b5ba363cdb9b4a53e2143994fa7ffffffffffffff55563455ad478b5add1a1c29c8b5adf1ca1aca7c3ffffffffffffff88891a28c623c5294e050e14e45294f8050c653e1ffffffffffffffc444000463000294a700000000294a7c000000000
  | 19 => 0xffffffffffffffea8ad702b52ac16b0aa363c82016b0bc3963f80507ffffffffffffff5412b855a8570b58140b1e4148b581e08b1fc0783ffffffffffffffaa235c9ad0ab15ac288d8f2282dac250e58fe094dffffffffffffffd155ab5d03546ac2b346c49b336c0b5452c142d56
  | 20 => 0xffffffffffffffeaaa8002b5a0016b5ba200000016b5be3800400007ffffffffffffff5512bc55ac578b5a9c0b1e69c8b5a9f08b1fca7c3ffffffffffffffaa895c0ad62b05ad4e058f20805ad4f8458fe0141ffffffffffffffd515ae5d681582d61546c791536d606862c7f01a4
  | 21 => 0xffffffffffffffeeeedfbef7bbf77bdfbb73fdf9f7bdfe3f73ff7fbfffffffffffffff7774c9b7bd983bdefdd183c607bdeff1f1873181fffffffffffffffaaab5ebad6abd5ad6e8d8f36e6dad6f8e58fe5bedffffffffffffffd555af58000002d6b746c79b73400040400100104
  | 22 => 0xfffffffffffffffc3c78f3c1ff3ff07d09f417d25f07ca4bf423f2dfffffffffffffffdddfbf7def77ef7bdf3f7e7dfdf7bdffcf7fcf7fbffffffffffffffcccd9b28c623c739cf173e1cfc5294fc050c653e1ffffffffffffffe6668d167391e39ce78a970a7a39ce7f8296329f0
  | 23 => 0xffffffffffffffffc07f03fe0fc1ff8211fff8201ff81495fffe0507fffffffffffffffe02301ff0460ffc108a5d0100ffc0a4aa5ae0283fffffffffffffff8f9fbefc7ffffe9fe27de5fed7e9ff92fdcefff7fffffffffffffffbfffbffdfff7febfbfffcffbffebff7fffdeffdf
  | 24 => 0xfffffffffffffffffffefbffffffffffffffb7ff5fffffffff7fffdffffffffffffffffffe345fffc78ffffffa5d29e8fffffffa5aea7c3fffffffffffffffffe000fffc007fffff82080107ffffff82110001ffffffffffffffffbffefffeffdfff5dfffff5dffff5fbfffffd7ef
  | 25 => 0xfffffffffffffffbbbd7afbdeaf5ef7be76bcdbdbef7bff96bf96fb7ffffffffffffffdddd225def254f7bdf34701078f7bdffc47284723ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc6311e3ffffffffffffe94a7e4287329f4
  | 26 => 0xffffffffffffffffffd7ac000001ffffff6bedbda000212000800827fffffffffffffffffdebf5ad000ffffff5f3d67fb5adf9c00600413ffffffffffffffeeefdfbef7bbf7bdef9fbf3efefbdeffe7bfe7bfdfffffffffffffff777efd8000003def7cfdf9f7f400042400100104
  | 27 => 0xfffffffffffffff3116643384cc9ce2245cf82261ce215c1cf188547ffffffffffffff899b26580e61ce238e2e7038f8e0395a0e200e563fffffffffffffffffffffad6abd7ffffffffffffdad6fce58fe5bedffffffffffffffffffaf5ffff5ebfffffed7db7b7ffffffed7fadf6
  | 28 => 0xfffffffffffffff3226603398cc1ce5381cf80201ce53e81cf180507ffffffffffffff989b3259c0660e71162e7c1178e701ac0e78c0683ffffffffffffffcc4d980ce53307388b173e00907388f7073c60141ffffffffffffffe604cc167219c39c05039f005239c079039e301e0
  | 29 => 0xfffffffffffffff33366c8000001ce73c5cf873f0000210000000807ffffffffffffff99980019ce000e739e20400020e739fe004000003ffffffffffffffccc19b0ce733e739cc073e1cc8739c7b073c671f1ffffffffffffffe644cd167319e39ca7039f0a7239ca7d039e329f0
  | 30 => 0xfffffffffffffffbbb952fbde2a5ef7be62a488dbef7bff82af02e37ffffffffffffffbbbb76dbdeefdef7beeefdbbfaef7bfe3ef8fefe7ffffffffffffffdddca14def542f7bdf7270c91977bdff1a701a413ffffffffffffffe666cd967399f39ce78b9f0e7e39ce7f839e339f8
  | 31 => 0xfffffffffffffffbbbf7efbdeefdef7be7efcfbfbef7bff9eff9eff7ffffffffffffffdddfbf79ce67cf7bdf3f7e7dfde739ff0e7cce7f3ffffffffffffffeeefdfb0000007bdef9fbf3efe800084800200209fffffffffffffff777cd977bd9f3def7cf9f0e7e3def7ff39eb39f8
  | 32 => 0xffffffffffffffffffe6cbfffcf9ffffffcfa73f1fffffffcf5dcfc7fffffffffffffffffdebf9ce000ffffff5f3d67fe739ff004400413fffffffffffffffffffffce733e7fffffffffffff39cff873e673f9ffffffffffffffff80cc07fc1983ff04239f40403ff0292b9eb80a0
  | 33 => 0xfffffffffffffffbbbf7ef81ee3def7be7efcfbfbe07ab69e4a1eaf7ffffffffffffffdddfbf6000000f7bdf3f7e7dfd000109000400413ffffffffffffffe6efd7be07b8f795e79fb93e7ef81eada79287abdfffffffffffffffffffffe7399f3fffffffffffff9ce7fc39f339fc
  | 34 => 0xffffffffffffffffff8001ef7001fffffe0820040b5af9fe08440007fffffffffffffffdffffee0bb97ffbff7ffeffff58174b55a515d3fffffffffffffffeeefdfb8422147bdef9fbf3efed2949c850625269fffffffffffffff777efdf7bddfbdef7cfdf9f7f7def7ff3dff3dfe
  | 35 => 0xfffffffffffffffc3c78f3c1ff3ff07d09f417d25f07ca4bf423f2dfffffffffffffffe1e0001e0f800f83e840000000f83e52500000003fffffffffffffff001e00f003c07c00007d040007c000007d088001fffffffffffffffffffffbdeef5fffffffffffffd6b5f3fd7ded7cf
  | 36 => 0xfffffffffffffffdbffdffedffbff57deffe5fdfff57fbfbfef3feffffffffffffffffedffeffe0ff9ffabef7ff2fefff83f5b5fa51fd7ffffffffffffffff4fdf3ef07fcffd1f737f85f7d7c1fad2fd08feb7fffffffffffffff97dfbff83fe7fe2fb57ecbfb7fe0fd4d7e947f5f
  | 37 => 0xfffffffffffffffdfffdffefffbff5fdfffe7fdfff5ffbfffef7feffffffffffffffffefffeffe0ff9ffafeffff3fefff83f5b5fa51fd7ffffffffffffffff7ffe3cfbffcffd7f7fff0df597d7feffff19fcb7fffffffffffffffbff0007dfe003ebfbfc1040083ebff7fc1088000
  | 38 => 0xfffffffffffffffffc7ef3ffffffffff19ffb7f25fffdedfff7ff7dffffffffffffffff5f7ffffafffffdbfd5fbeffdffdbff3dfbfdfffffffffffffffffff8f9fbefc7ffffe9fe27de5fed7e9ff92fdcefff7fffffffffffffffc78fde7e3fffff4fe13ef2fe4bf4fbc97ee77efb
  | 39 => 0xffffffffffffffffbbffefc00f01ff7be7ffdfbfbf002121f4a20827fffffffffffffff9fbf7dfcffffff3fe6ffcbffaff3ffe5ff9dffefffffffffffffffffffffff07fcfffffffffffffffc1fadafd28febffffffffffffffffffffdf7ffffffffffffff6ffebffffffffeffffb
  | 40 => 0xffffffffffffffffc04603fe08c1ff82114ba0201ff814954b5c0507fffffffffffffffe00001ff0000ffc1080410000ffc0a4a04220003fffffffffffffffeffffff07fcfffdffbfff7ffffc1fadafd28febfffffffffffffffff7fefdf83e003feffdfdf9f7f7e0fd6d40100104
  | 41 => 0xffffffffffffffffd57f53fe5fcbffa65dfffa665ffa55d7fffe954ffffffffffffffffea8001ff2800ffd32e0410020ffd2aeb04220003ffffffffffffffff33fcdff8ff1ffe38efffe383ffe352fffff8d4fffffffffffffffff80fe07fc1f83ff0423fff0403ff0292bfffc0a0
  | 42 => 0xffffffffffffffffd30003ff4001ffa2d40820041ffa3dd408440007fffffffffffffffe98001ff0000ffd16a0410020ffc1aca04220003ffffffffffffffff2bfcbffcbf97fe2acfffe2a6ffe2f2f7fff8bcdffffffffffffffff95fe5ffc1f83ff1567fff1537ff0696bfffc1a4
  | 43 => 0xffffffffffffffffdc7f73ff7fefffae19fffae25ffadcdffffeb75ffffffffffffffffe9bfa5ffa7f4ffd16afffd178ffd1eeaffff47a3ffffffffffffffff4dfd2ff83f07fe8b57ffe8bc7fe0d657fff8341ffffffffffffffffa6ae17fc1183ff45aad7d05a3ff06b2a97b81a0
  | 44 => 0xffffffffffffffffdfff03ff7fc1ffaefffff8241ffafdfffffe0507fffffffffffffffefff81ff07e0ffd77ffffc120ffc1adaffff0283ffffffffffffffff7e000ffdc007febbf82080107febf7f82110001ffffffffffffffffbf0007fc0003ff5dfc1040083ff06b681088000
  | 45 => 0xffffffffffffffffe27f8bff8ff1ffd391fffd391ffd3e95ffff4f87ffffffffffffffff03fc1ffc7f8ffe988fffe980ffe8f4affffa3c3ffffffffffffffff7ffdfffdffbffebbffffebbfffebf7fffffafdfffffffffffffffffbffefffc1f83ff5dfffff5dffff06b6bfffc1a4
  | 46 => 0xfffffffffffffffff30003ffc001fff3d40820041fff3fd408440007ffffffffffffffff9bfe5ffe7fcfff9eaffff9f8fff9feaffffe7e3ffffffffffffffffabfebffebfd7ff6ecffff6e6fff6faf7fffdbedffffffffffffffffd5fe07ff5f83ffb767fff0403ffb7d7bfffc0a0
  | 47 => 0xfffffffffffffffffb8003fe0001fffbf60820041ff835b408440007ffffffffffffffff9bfe5ffe7fcfff9eaffff9f8fff9feaffffe7e3ffffffffffffffffcdfc0fff3f07ffcf57ffe0907ffcff57fff8141ffffffffffffffffe68d17ff91e3ffe7aa974a7a3ffe7faa96ba9f0
  | 48 => 0xfffffffffffffffffc78f3ffff3fffff19fc37d25fffdedffc67f2dfffffffffffffffffdfff7ff07e0fffdfbffffdfdffc1adaffff0693ffffffffffffffffefdfbff80007ffefdfbfbefeffe0d6d02310209fffffffffffffffff7af5fff8003fff7eed7db7b7ffe7fe81188104
  | 49 => 0xfffffffffffffffffeffffffffffffffbbfffffbfffffeffffffffffffffffffffffffffe3ff9ffffffffff8cfffff92fffef6ffffffbeffffffffffffffffff1fc0fffff07fffc67ffe0807fff7b7ffff8141fffffffffffffffff8fde7fffffffffe33ff6fe4bfffbdbffeffefb
  | 50 => 0xfffffffffffffffffff8f3ffff3ffffffffc37d65ffffffffc67f2dffffffffffffffffffbffdffffffffffeeffffffafffffefffffffeffffffffffffffffffdffefffffffffff77fffffd7fffff7fffffff7fffffffffffffffffef1e7fffe7fffffbbf86facbfffffbff8cfe5b
  | 51 => 0xffffffffffffffffff840bfff0a1fffffe0a200d1ffffffe0a540e07fffffffffffffffffe141fffc28ffffffa4d29a0fffffffa4a6a0c3fffffffffffffffffe000fffc007fffff82080107ffffff82110001fffffffffffffffffef1e7fffe7fffffbbf86facbfffffbff8cfe5b
  | 52 => 0xffffffffffffffffffc603fff8c1ffffff4ba0241fffffff4b5c0507fffffffffffffffffe041fffc18ffffffa4128a0fffffffa422a143fffffffffffffffffef5ffffdebffffffaf9eb3ffffffffafbdaf9fffffffffffffffffff70e7ffee5ffffffd78658cbffffffd78cd64b
  | 53 => 0xfffffffffffffffffff803ffff01fffffffc30041ffffffffc660007ffffffffffffffffffbf7fff800fffffff7f7dfdfffffff04620413ffffffffffffffffff5ebfffe3c7fffffdafb6f6fffffffd2f753e9ffffffffffffffffff8d17fff1e3fffffe974a7a3ffffffe96ba9f0
  | 54 => 0xffffffffffffffffffff03ffffc1fffffffff8241ffffffffffe0507fffffffffffffffffff7dffffffffffffffdbffafffffffffbfffeffffffffffffffffffff7fffffcfffffffff9ff7ffffffffff39febffffffffffffffffffff1e7fffe7ffffffff86facbffffffff8cfe5b
  | 55 => 0x3ffffffffffffffffffffff07fcfffffffffffffffc1fadafd28febffffffffffffffffffffff8000003ffffffffffffc00042400100104
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0xa4926338155363c94b403ca4b3b3c663273c7593d3
  | 3, 0 => 0xc64b3b254c688633e4cc8155404a48f622c4a495492c4c68663404ad8f4b3b4c8ad4b404a492493b4a48f63274ac8f4b404a490593b4a4914b3b4ca84553b49b8662404a490593d4c6593b20475553e364d8ca4b404d9c759404dcc663294c6493b274c7786d3d4
  | 4, 0 => 0xd4c48649405a49578552c5a48f4b3b255cda49065595c778553e3d5d8ad8f4b405d8a49249405c68f8662405c6958649405d8a49059405d9a49059405cdc69059405a48f88633e5a48f88623f5a49278553b5d8a4914b405d0c68649405d7c68649405a490786d3d5cdba8f4b405d8ca8455405c6784b3e3b5c6786d3b205a48f8663405dc9b5855405dc9b8862405c659553e3b5adaa8f4b405cc7555403e5cdc6865d405c684553b255bb8f8155405
  | 4, 1 => 0xa4905940385a4a19549405a48f49382c5ca78553e3b5dcc6493b295d5ad8f4b405ad8f84553b5a48f8665395c8ad8455405cdc48649405a48f593b205d8c649402758f86625e405dac68649405c688493e3b5a48f6240275d8c64b40255a49184553b5d8c58649405c678553b275c778553e3b5d4a48f65275c68649403b5dbc38649405c67e553e3b5cdca8f4b405cdc79059405a490786d3b5cdad8f654b5dca48f63295a48f493b275c678553e3a5
  | 4, 2 => 0xd8c65940205a4967855365ad8f4b40385a48f8762405c678553e365d8c6a149405d9c7786d405a4a18f62405c678553c385
  | 5, 0 => 0xcda48f654b256d8a490786d406d9a490786d406ad8f78553e3b6d4a48f8665406cdc690786d406dca48f78622b6dc9b786255406c8ad7855403e6d4a48f4940276cda48f49402c6d8a48f4940276cdc68649402a6daa48f8649406cdc3a48649406cdc68f4940276dcc68f8862406cda48f4940286d8cdc68649406a48f88493e3b6ad8f845540386cda48f8660496d8a48f4b40256a48f8649400e6cea48f8649406dcc6958849406cdc68f4b40256cda48f8662406a48f874940386a48f78553b276cdc58f8649406a48f594038206
  | 5, 1 => 0xd4a4a18f49406a48f78553e366d8a4a18f49406cda48f6e4b406d8a4918455406cdc6a18f49406cdc790786d406cda48f724b406a48f8862403e6a48f866240386bb8f7555403e6a48f88493f386d8c6785540276d8c77855403e6d9c77855403e6a48f866149406a48f864940396d4a48f88653e6a48f7862553f6a48f864940056dca48f493b296dcccc65549406dcc69c7855406cdb78f8647406dba28f8649406adaa8f8455406cda48f6549276cda38f8649406d1a48f8649386cda48f8549406a88f78553e3b6d8c67e55403e6
  | 5, 2 => 0xcdaf8f8649406dca48f8865396d5a48f4b40256dcc0a48f49406cdb58f86492d6cda48f6559206a4a1957855406cdad8f554b406dca48f6240296cda48f865d406a48f7855382c6cda4988649406a48f84553b256cd8f865f49406cbc67855403e6dcd4a48f5a406d8ad8f8455406dc8f5e5855406dc8f88625e406dcdac68849406cfa48f8649406cdc68d8649406d4a48f8749406dcd4a48f65296cda48f8a49406d3a48f8649406d8a48f5940206c68f864940386d2a48f8649406cda4a08f49406cdc68f5940206d8c68849403e6
  | 5, 3 => 0xa48f494038276cda4907859406cda4928f49406b0a4907855406cdb68f864940600cdad8f4b405a4958f864940600a48f8662405c69d785540386a48f4b4038256cda4908f59406a48f8b8649406bfa48f8649406d0a48f8649406d8c6a48649406d7a48f8649406cda4918f4b40600cda49059405cdad8f6455406dcc6955855406cda4907864406cdada48f4b406a48f784b3e3b6a49078553e3d6a48f786d3b206cdca8f8455406c695786b55406a4948f8649406d8ca7855403e6cda48f865c496a48f59553e3b6dcd8c64940296
  | 5, 4 => 0xdca48f8662406cda48f8949406a48f8649403b6a48f866249406d8a4927855406ccc67855403e6cda48f594c406c695867855406a48f58553f386a48f7e553e3b6a48f776254406d8c6784b403e6dc8f805855406cda49786492a6d8c6786d40206d8a48e8649406d4a38f8649406cd8f864940046d8c65955403e6cdc6998649406cda49f8f49406cda4998646406cdc1a48f49406d4c68f8649406d8c68f8649406a490786d40386cda48f86651d6d8c6845540256b1a48f8649406d4a48f8648406cda4865b4940600d8c68649405
  | 5, 5 => 0xa4a18f4940386dda48f8862406cca4967855406
  | 6, 0 => 0xcda4998f8649407dcbba48f4940217cdc68f5955403e7cda48f554b40257bba4968f7855407dbcda48f8649407dca48f786254407cda48f864947407d8a48f845540257dcbea48f6255407dcc68f884940387c6bb8f7855403e7cdc68f84554025700d4a48f864940600d8a48f8649406cdb4a48f784b40700cdc68f8649406cda48f864940387cda4a18f8649407a49d8f78554038700cda48f4940076dcc68f786255407dca49a8f7862407dca48f886240387cda48f78553e0a7dda48f884940387dca48f864940387dca4958f5855407dca48f884940397dccda48f49400d7cdc2a48f8649407cdc6a48f8649407
  | 6, 1 => 0xcdb5a48f864940700cda48f4b40256cda4978f8649407cda48f864946407cda48f7d4940217cda48f494029277cda48f864948407cdb4a4907855407cdad8f5549403e7cca48f7855403e7cda4907849403e7cda48f645540257ddbba48f5549407cda4928f7855407a4958f867855407cda48f864940067dccda4938f49407cda4968f784b407dca48f625855407cda48f8649401d7d8a48f784b403e700cda4864940066d8a48f786d40207bbb48f7855403e7cdc68f784b403e7bfa48f867855407dca48f786c4a407cdc68f786d40207cda48f8e8649407cda4968f5955407d8a48f5955403e7cda48f864940137
  | 6, 2 => 0xcda4968f7e55407a4a18f785540387adaa8f7855403e7d8a48f7e55403e7cdc68f7e55403e700a48f864940006cda4908f786d407dcd4c68f8849407dcbba48f5449407b0a4968f785540700cda48f86400f6cda48f8649402a7d9a4907855403e7c6b08f7855403e7d6cda48f8649407d4cda48f864940700cda490786d406d8cda48f8649407dca48f835855407dca4958f884940700cda48f494027600dca48f8862406dc8f78625e55407dcc6bb8f5549407dcbba49a8f49407cda48f847255407cdb98f7850403e7dca48f776255407ddd4a48f8849407d1cda48f8649407cdb4a48f7e55407dcd4a48f8649407
  | 6, 3 => 0xcda48f684940267cda4968f8849407cda4a28f8649407d4a48f8849403e7cda48f8649400f7d8a48f8849403e7cda48f8c864940700dccda48f400d600a48f864940386cdc68f8849403e7cda48f86654940700cda48f5940206cda48f864940037cda4918f8455407dcc68f585540387cda48f786440207d8a48f785540277dca48f886249407d5a48f784b403e7cdada48f8455407cdb7a48f864940700cda4a18f4940600cda48f8649136cdc68f785540277cdc7907855403e7bba48f5549403e7cdc78f7855403e7c68f786b5540387dccca48f5549407dca49c8f7855407dda48f585540387cdbe8f7255403e7
  | 6, 4 => 0xc68f86785540387dccda48f7b49407cda48f8649402d7dda48f786255407a4958f786b55407cda48f764b403e7cdca8f7855403e7dcd4a48f4940297dcd8a48f4940297dccdc68f4940297dcd4a48f8865407cda48f864940007dca49e8f6255407cba48f7855403e7cda8968f7855407dcbca48f5549407d8a88f7855403e7cdad968f7855407cda48f8d864940700cd8f864940036d8ad8f7855403e7cda48f785940207b0a48f785540207dca48f8849400e7dca48f585440387dccda48f886240700cdad8f8455406ddcda48f4940297
  | 7, 0 => 0xa48f8678554000700dc8f55400803007dca48f78555240388dccda48f554940358cda48f7855403e0f8cdb8a48f7855403e8dccda48f785540228dccda48f786f55408dccda48f88494840800cda48f8849403e7cda8a48f7855403e8dccda48f7f55401d8dccda48f7869401d800dca48f585540387dccda48f785540308dca48f78625540388cdada48f7855403e8dca48f78554140388dca48f78715540388cdb7a48f7855403e8cda48f847655403e800cda48f785540277cda48f5549403e258dccda48f785543408dccda48f8849401d800dca48f400b08007dca48f83786c5540800a48f786b5540387dca48f78554940398dccda48f785540318dca48f7855403802800dca48f551308007
  | 7, 1 => 0xcdb9b48f7855403e8cda48f785550403e8cda48f786a55403e8dccda48f7855402f800dccd8f400b08037dccdbea48f494021800cda48f86785513700dccd8f55130803700dca48f88494000700dca48f554015087cda48f787455403e8cda48f7855403e108dcd4a48f784940218dca48f78554a40388dccda48f78735540800dccda48f494029700dccda48f88400f7008f7855403e03007dccda48f787055408dccda48f78524021800dca48f40380b08700cda48f554014087dcbea48f554940388cdb4a48f84785540800cda88f7855403e700dccda48f130b087cdbda48f7855403e8dca48f7858554038800cdad8f7855403e7dcd4a48f55494026800a48f78403e0b007cda7a48f7855403e8
  | 7, 2 => 0xdca48f884940387cda48f7855403e018cda48f785545403e800bba48f7855403e700cda48f845540257dccda48f78565540800dca48f78130b007dccda48f7855401e8cda5a48f7855403e8dccdbda48f55494080000cda48f8649406dccda48f785544408dcb7a48f785540388dccda48f7855401a8cdb4a48f785540208cda48f765549403e8dccdb7a48f884940800dccda48f884913700dca48f78625540700cd8f78403e0b03700cd8f86785540037cda48f7849403e208dcd4a48f7855401d8dccda48f78554f408dccda48f785540098dccda48f785540168cdb2a48f7855403e8cda48f78554b403e8cda48f78685540268cdbeb48f7855403e800a48f8678554038700dc8f55403808037
  | 7, 3 => 0xdca48f78554f4038800cda48f7840140b700cda48f785540077dca48f78745540388dccda48f785540238dccda48f745540268dccda48f7855400c800a48f55403e08007dcbba48f7855400b8dccda48f7855402e8cda48f785955403e800dc8f78400b03007cdc2a48f86785540800cda48f784b403e7dccda48f79785540800dc8f7855130300700cda48f786d40207dcd4bea48f554940800dccd8f884940037dccda48f7b7855408dccda48f785540348cda48f785542403e8dccda48f78674026800cda48f5955403e7dca7a48f785540388dccda48f786655408dca48f785540380f8cda48f786455403e8dccda48f8849400f800a48f78554014007dccda48f785540178b4b0a48f7855403e8
  | 7, 4 => 0xdca48f7855400f0e800cda4907855403e700dc8f7840380b03700cda48f403e0b087dccda48f694940268dca48f785549400e800cd8f78554014037cdbea48f5549403e800dcbba48f5549407dcbba48f785540218dccda48f786255408dccda48f785540118cda48f787255403e8cda48f7855403e128dccda48f785541408dccda48f78715540800dccd8f78130b037dccda48f78554e40800dca48f7840150b7dccda48f767455408d4a48f785549403e8dca48f78554035338dca48f78554440388dccda48f7c5540218cda48f785552403e8dccda48f78554d408dccfa48f7855401d800dca6a48f78400b7dccda48f7855400a8cda48f827855403e8cda48f86785540388dca48f78625549408
  | 7, 5 => 0xdccda48f785551408dccda48f785540188cda48f7d785540218dccda48f764940218cda48f78554029278dccda48f7855401c800cd8f55403e08037dccdaea48f5549408dccda48f7f4940218dcd4a48f7855400f800cda48f7e55403e7dcaba48f78554026800dcd4a48f884940700dc8f78554015037dca5a48f78554038800dcbba48f78400b7dccda48f88494038800b0a48f7855403e700dcbba48f7855137dcd4b7a48f7855408
  | 8, 0 => 0xdccda48f7855130b80000cd8f7855403e03700dccd8f8878554003800dca48f7855402100800dccda48f78555313800dccdb7a48f785540800dccd8f78554008038dccdb9a48f78765540900dccda48f765540088dccda48f78554026199dccda48f78555340219dccdaea48f785540269dccda48f785540211f9dccda48f785540261d900dca48f88785540388dccda48f7855494840900cda48f785549403e800dca48f78554038088dccdb9a48f785540269dccda9a48f7855402190000cda48f78403e0b700dccda48f5540260880000cda48f8678554070000dccd8f55400803700dccda48f88785513800dccda48f78400b08800dca48f7855400b00800dcbea48f78554038800dccda48f785513088dccda48f785549401d900dcb3a48f78554038800dccdbea48f78400b8
  | 8, 1 => 0xdccda48f78554038089dccda48f787655400b90000dccda48f78130b7dccda48f7869554026900dccda48f78745540800cda48f786d55403e8dccda48f78554940219dccdbea48f78554038900dca48f785540260080000dc8f7855400300700dccda48f7840210b800dccda5a48f5540088dccdb9a48f78554038900dccda48f554038088dccda48f785540260b900dccd8f7855400b038dccda48f7855534026900dccd8f7855534003800dccda48f7855401b800dccdbda48f785540800dca48f7855494000800cda48f787655403e800dca48f837855403880000dca48f78400b00700dccda7a48f785540800dca48f785540380b800dccda48f7855400f800dccdb8a48f78554080000dca48f785513007dccda48f785553494090000dccda48f884940700dccda48f7853400b8
  | 8, 2 => 0xdccda48f78494021800dccda5a48f785540800cda48f7855403e14800cdb9a48f7855403e80000dc8f785540380370000cda48f55403e08700dccda48f785540328dccda48f7855494026900dccd8f7855494003800dccda48f765549408dccda48f78765540219dccdb9a48f78554008900dccda48f7840260b80000dccd8f78400b037dccda48f7f7855402190000dccd8f7855130370000dca48f785540157dccda48f785549400f900dccda7a48f78400b800dca48f7855494038800dccda48f55494026800cdb4a48f7855403e800dccd8f785540210380000dca48f7840380b7dccda48f785540211b900dccdb9a48f554008800dccda48f7849400b8dccda48f887855403890000cda48f785540147dccdb7a48f78554940900dccda48f57554008800dccda48f785549138
  | 8, 3 => 0xdccda48f785552408dccda48f7855494038900cda48f785553403e800dccda48f7840380b8dccda48f7855400b08900dcbea48f785540008dccda48f7855534008900dcb9a48f78554000800dccda48f7855401980000dca48f554008007dccdbea48f7855400b900dccdaea48f7855408dccdbea48f78555340900dccda48f7a78400b800dccda48f7855401d8dccda48f7876554026900dccd8f7876554003800dccda48f55400b08800dccdb3a48f785540800dccda48f55534008800cda48f887855403e800cda48f847855403e800cda48f7855403e08800dccd8f7855402603800cda48f7855403e378dccda48f7876554940900dccda48f7876400b800cdbea48f7855403e80000dcbba48f785540700dccda48f78765513800dca48f786c5540388dccda48f785540380b9
  | 8, 4 => 0xdcb9a48f7855403880000dca48f55403808700dccda48f55494008800dccdbea48f7855138dccda48f78554021089dccda48f785540262490000dccda48f400b08700dccda48f78554035800cda48f7855403e20800dccd8f7855403803800dccdb9a48f78551380000dccda48f5513087dccda48f785540211d900dccdbea48f5549408dccdbea48f78554021900dccda9a48f78554080000a48f7855403e00700dca48f8878554000800dccda48f55402108800dcd4a48f78554940800dca48f7855400800800cda48f7855403e25800dccda48f78554029800cda48f7855403e0b8
  | 9, 0 => 0xdccda48f7855400b8dccda48f78555340800cda48f7855403e7dccda48f887855408dccda48f785540088dccdbea48f7855408dccdb9a48f785540800dccda48f5540087dccda48f785540388dccda48f787655408dccda48f78554026800dccd8f78554003700dca48f785540387dccda48f78554940800dccda48f78400b700dccda48f7855137dccda48f78554021800dca48f785540007
  | 10, 0 => 0xdccda48f7855407
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xd4992878d4915829c2cb713b652e699a335b5ac9264b33b3
  | 3, 0 => 0xf8856967dbdaafcdcf3115f9cefe7e20c5ebc5cbbdb9e688abe2fb83a6bb000ba4877f6c9acbea549a7356539896afc38e76b0e37d71b81c5d92b86e5bddb8d64ccb934c2058345914ff0ebe125574fc044143cd0349b1bd02f16a61
  | 4, 0 => 0xe7026a58dfe8e48cdebb841edc7eaf4ed42f9ac1cc35705ec4264a05bf1385aabefe4e8dbe8031c6b43c22d7b31a56e1b0a1ba29b07526fdabc906c1a968f5dfa8560e8ba6b9ff65a2cecf1d9ec52e3c9ab202e797f6d9728da83d7c8837b55779c4a71e776e62f876ed1d65753ce671731f44d06bb1d3586aba4148684dfca967f85d5b6167424a5ff5f8f25fd2f9105df90bfa5bb3a0a754582490538203de4a6f4b89486754e747e7fa1f43661996434b3f584143790d4002fbeb3e4756073a03058b3978c1ee3883ef842f2258262d425d402d399cc12971c9fa252a76131f5d3c271f529aea1d98e8f51b1210921af7f22912d632f210c8b7e905a1b863
  | 4, 1 => 0xfc9c3870fb923a3dfa4eb618f7387e37f31784def2acfde3eefbabaae8fb9ce1e7bb057c
  | 5, 0 => 0x5b13249d5a8814695a1d8d6e57226e3f568aa489551c521d539354135390616e51e84ae351dd24c05168949351007f0b4e95d3604a82a80b4a034d434382462e429d29d340762e76401d4e1c3c73bdfc3ba02a4c39ec249038bffe0137c06e6e365fcbe433555f1431f68a952d21ab152d1df3c12c78d82b2b81ffe329954c422732423f250d8b95248e30cd2333413722556531200c50441e65d9661e2c6ff91e0b45bf1b807d9b1b64b11c1a8ae66c18f9c41217e5b688179930a11589ab1b1541e65a1497ff7f1470dbeb1339964c1292049a11a84a2f0fc69e160f8488630dec04760c2f2e050ac562c50abf7ae906f584350635bdc7053e235702a7dd6c
  | 5, 1 => 0xb925fbddb6fffdb9b6c778cab641a44ab54a7feeb3310c41b1dfdb14b000aac9ae87eaabae61b387aad6a921a2d1e2cfa1a2fce8a1739516a0ed1c3ba0e95179a0b6aa419fe4c0819f070fab9e59433b9b5b77b79a6c1cb194aa2c4c938b911d90e259858fb1b17a8eff1b198c7c1f958c4f54728a56c03a8509788084003fe582d5b73480d3682680486dcd7c5862e47c2803497b786c247b64610b7b0928407a4edee37a46c27d7a37009d7967f1c278394774780e1986779e1c2f759f5adb73f6ef29726c3de272619ca5723509796ededac56d29d68d695005f368dcc27668305260646e8cac640cc7fb633f09dc6216bc0461f558435f0b8caa5b99abe5
  | 5, 2 => 0xf8b8a2dff7e2b6e6f631f80df61c9350f5e65efef518cd07f3788781efd3a10fedb742aee865f689e5eac808e32a9441e13536a9de486f93dd0a41e5dbf9e10cdbf04f5bd9426f1ed88e3d91d699d6aad3e21b8ecd698e19cbdc55b5cb9ddfd9c9b19d05c927450bc5998b9ac4a3f46bc3a8a106c33c4c0ac0995d0dbf049bb3bece270fbe18d10db9b20bcb
  | 6, 0 => 0x677089d6674409b062dec2235d6e840d5bcc6e2a5ab027cc58cdd832588d1c1056ddf1755527d23953325981531a0d1a52fd97865242f5494d5b57934bc5fd3749843fa547f44b7e47627f3346c5f033447ad17040d4149740b2fea940a9a5003f79961f3d1e79673bc885c73bb1c3583afd91cb385397b234da1da434ccf719334ce540302c48752fd8e2532f1c25af2ca29a772b386c362ad00764294eda2e2809ec98258ec63f24feec582427e5182308b1472218328521229b561cf2c0521c2160051a7c80e71610833b15f87a3614e9d3aa141bbb6913da042d139d073c129ef6fa079fbce405d9994e05c9d2c6045d0c4f03c3fc6b035e352f035c7075
  | 6, 1 => 0xc6adf29ac683b57ec5c1472ec3ffd29fc3f101b1c30a3b70c0dab3c0c04c1fb3bfbdb0c7be09001fbc551654bb8a3395bb6bf1d2b8f9f8c3b729018eb700eacbb60662ebb53869fdb4fca127b2af6b33b1c48858b19af908b1062044b105279aae9af5acad032b83acf1fc45a7ced96ca15cb41ba0308d8c99c9d21a9899fa9d947f55db94341f5e926256469105dbcd8c04a07c8915b9c0877cdfcf87596e16871112f586d85f7c807924f9806a539d7f95d2667e5daa1d7dfee4ca7cd702a57c8af72f7be16b767aff87af739fbd907208520671c08d45713b71b4705cc6fa701b0fbe6bd3aff06bb5e5286a2eb30a69fa3ea269c720bf697dcaaf68341b0c
  | 6, 2 => 0xfeba865bf9ec1a71f85967a8f6bc8bf5f66faaa4f6497da5eebea8acec66669feb70cf70e66f941fe41547ade3d489e0dfd57adbdf0eabbadecc1f15db75cb58db52a507d67d6069d49a6618d430e162d303e65bd2a570cdd1e7175ed1446adfcddd4d89cc7f5d65cb745ac3c91064ab
  | 7, 0 => 0x58ea3e4257cb8bb353909da9525ae1b7522a5e81517efcf64c819cc34bdfe6ef4ad59c3c49ef59d8495edbab4760da104602c4a043d8772542ee4d2542ee3b0a4239077541f02ca341c86f863f7b96ec3db72de6358b069a354bcc3d35360ed432d010a12eff9d632d45d4842ac2e5b12a8151f527ccac14250fe31724b0c4c32491363f23ef806b2348663322c08d4b213a9a22201b0d7d1e380f421da88fbb1a8dbaae1a87a70a1a0b2111189b623515c280ac13a7a87912fd31381276dc4b11bc6265116ac5420f97e3630f0e20c90e8ccc270d83ce850af0eee4098c9b0c0885d2af070f36df05dc0f68044d80570336e15e0311fc8700e9e44b00c4bf4d
  | 7, 1 => 0xb21f1705b214861ab0655029b054c7e4aed6d24dae51e011ab9acc9fa8866397a7077b4aa5a3e883a372c676a078ffeb9ed9b1ae9bf83d0a9b1bd6f09a2e885998306a4397a64dfb95f0c3de956796f0924c2c3292472968917988178c57893e8ba6b0fc8a9185f58830865b87ce407485b0e42d83d9a804836aaf16821a7a75817d93438122fce580b0537480a68c037f8758327ec57cf17d4e3ecd7b577d377a552740797ab66678a006f076f4ff2b76040d0275de5ed474328f2473b2bcb473846ad472c602c0709a6254702b0ab96fac5de16ed7cc956d5ff69b6b016d2e6948634e66eb7acd65d2ba4663d0590962296f1961fc59815b392d465a977772
  | 7, 2 => 0xfe46d463fa2b28f3f747eaa9f6dbd9a6f62ba44bf598b56cf3a18b39f313426df13e303aea8b0819e8834767e7f7f902e3d81501e35922e4e14b1379df2f5f4bdc3c6363dadc5108d8e4e7b9d85e8ec0d7f75df7d79298c8d720f6f2d6c141add02f3625d01e3feecef4cfa6ce55e004ccdb6de5cba7c4f4cb593274cb10e7f7cae0a722ca4ee270ca4d1b6bc87a398cc869666fc74813aec678d958c3885ea8c2d9a7aec1ae59e9be12a902bdb11553bc5279faba76c2d0ba269edbb8a1e20bb63e1031b600d9a4b5f7fd66b4123f0c
  | 8, 0 => 0x70e0aa586db70c7b6cd88bfd6baab2a469371e0d68fdbfec6462b50a63adfcdd626d93cf61c86f055f9b69385c547b085a9be19e59c56d2058808de457db691a54d6727354314da94fcb43744d1e16e649af714b47561d344613e4c744e82579448907254368387f4112dc843ff34fdf3e9dade73c184fef3a5fe96c3751041d34b0a7fc317a79d3316c405d31608b2231068c8b2ee6632b2a950ad32a2be57a295570fc24e1973523c969c622eca2292163d27c201dca421cf90fc219678fbd19617c191621da3814f566e3149f3611149a3047141ef265141b836f1379cd9b0e417f3f0db4c1470cc0417808ef2cbd076a49b5075fa7be03fcdae9008213cc
  | 8, 1 => 0xdc2abc5cdb163872d8c830d5d64eeca0d58cdd46d24735b6d1e2c1d5c9351a77c8ab97f9c85ea5f9c85a2fcbc6b6a2edc4b0145ac404dde1c3e7cb06c3645ed2c2bf3a08be71a00ebcdf3112bac7849db6032389b43b8b8caf2bedffad88bb71ab66030caaa63c4ea5def07ca1f94084a07ece659f9478ea9e8430329e27089f9c8a990b9a2d69a299a79b5998e725459870660c9810b0c795df9cd9956fbdb794ca98ed938aff16925756259201b64590a871e590034d1b8cb9acb989b8d58987c84872848ab93c8339980b805768527e54807f7d27c8ce7c7bb2c47b901c807af43a037ae6790d77ea4f6177b7dfe27363f534725e3fe3721f221d719fd7cf
  | 8, 2 => 0xffdd117eff069d00fb60cfe1fa379c3afa2d26f0f976364bf699840ff663edcbf3380bdcf32f362cf12580fbf04f0c7def10c195ee2e2266ecfa7975e9763f82e65f5231e65118bbe311e9b8e2b1ea10df79e331de944f64de69b789dc724c46
  | 9, 0 => 0xfc4a8ea8f8a07337d5e99f61d5db65ebcf043061c1d182e6b8bf67a7b7e8f329979e5bba672e5f9651f7e0ff5152bc353cdf8b9a3939be7b347272a92e27fb1720ead85206379493
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xb3310c41b000aac99fe4c081
  | 5, 0 => 0xeaac13cde19cadceddcac2b8d7e07864d195d73dd0a150ebcfbe8c34cc9dd4b0cb745ac3c2547500bd332cfcbbdbbc44bb8a3395b03f96c9a79994609d0dc1d39900cc349182f86c901a2ef18dc6fed286109bcc839816e9824e5bc378a006f071fe0a8371c08d45674409b05ef6b1d15bc9299d51cf69c64f60fd964f2b950737e68278367c280132f8e10c1e7e26271870a4d517084b8314edcfe712478bf90dd6eef20d6d83d509e62940
  | 6, 0 => 0x541d8d6b53294f91528db5425221d62e50eca0f550c21ff24e9e54204d93f2f34d52493b4c45c1cd47dd3af64595f5db44fea2164463132e431510df426c478e411aa44540b44cc73f5003853ddb6b3e3dd747233dcaa3b23d809afa3a5fe96c3a23993b39e06e053998a944386d343232d010a132505147309ebd412fa0f13e2f972b172c5f30ae2be910a22a8151f525d099f72315f8a8218c184b20f380f0201d768b1eb0429f1e4f7c651d71627e18f5fc6516cc21d91619072714484791141b836f13a7a8790fa767ce0f9f0bfe0c7d31ac0c3e56760b3355910a07cb570a07778208d5723807023a5906349f6402ef624f02dc73990231b6ad00fd7a68
  | 6, 1 => 0xa2ada099a233dcafa1340b7fa07ece659fd734ef9f3a0d589e141ec29bf83d0a9bc93b3e9b66020c9a61ffbc9a4f253099d963aa9859b926984bf82b95d7d7f093551ce791d2e0508f1da7298d87afd58ca663368c57893e8a0be4e189238f3e88dbca7d8795ccc686cb564e84fc2e8684a21614838ea73c83624f94833c4a27826c618a82368d5180a68c03808e098b7fad3d357ed2a9407e5f46e87c6132b27c29f17979f1512579edba78795f5ddd79463f3776f88309735bf4e3719efbcc70fa19f4709a62546f8d65406cce20d46c977812688c00c466d668c564f683fa6423082063bfbf1a61a550e15f4372645be675995a190ec3596b054754a1785c
  | 6, 2 => 0xfce42e54f9bc3dc7f98050eaf662f123f5c1e1c3f5af9ea5f516db83f505b5dff3cf6617f1b800e8efa863ceeeee037eeeddd63ded68ed61e8834767e6c8ee29e68c5feee6111494e315e6e1e2abeef4e28f97fbe1cdd9bae112ff0edf4e141add836de1dadc5108da75df99d9b30b91d9a5c89bd9a59904d6d8edffd67ddc39d41f0ac6d3eb3ce4d3a1993ad3753315d3321b5bcf546e58cd55f1a4ccdb6de5cc89fea2caeba2efc8997040c6a50209c2792077c10c4de1c0a42101bfbf04a6b9f9a2a6b8243a8db81e9946b6e74a52b5ce917ab5b52458b148a25fae91e510ade80c08aaca1249a6b6b62aa5401854a44307eba2ce9d54
  | 7, 0 => 0xef476040ecffef90ea8c7150e9acaab0e80bd940e1bd4710e03822b0dea72130dd44cc40dd10ae20db54d5d0d9db9950d85dfb30d1c33200ccc914b0cb877220cab1afc0c7f19010c3d61c50c2924e70bc5b1920b968c3d0b86c3bd0b1e17670b0574dd0afe039f0af1235c0ad3b6fc0ac657090a71b9000a320d520910556d08bb5e7e08b40010086f4f4208440485078a800506d1bb8e069dfb94067991f3063794930630ca3305d1b3e205d1600005d0a90605429d3e0506c8be0476aa2004077d4303fcdae903cdb3bd0387450d034927570343c5d502ec06550293f7130224898301d50ac201ca7aff01b2462101a68f3400e948ea0013997000130228
  | 7, 1 => 0x1e8f61481e4e221f1e2b81f81db209d01d0d5cdc1c01c67a1be6899a1be5d01c1bcb1e011b5d489d1b3d8c8e1aa430541a0f3cc719ad28b7199eaec5197a61491900f4e218f1983d18b58a431808da5c1806eff517a56df8175ce7f51753fd661729ac2716fa14e316e54e49162576bc1621da3815b8fe4e15a61916155b2063155878761547f0f514f9ce6014dada5c14810a5c141a1fba13cbdd47134d58761348eb4713338405131eb46312ab254911eb4c3811e6198e11cefd1a11b9b27311805452115876a611049d2310ba806610a68b2b108324591059e5121050b23c102f8f7f0fdaff2a0fc941d00fc190ed0f74b3680f5011c70f1b3a0f0f122bb7
  | 7, 2 => 0x29db927429a4c26929306c522923d7422867bbc1280cbb7e280201ff279a3e052719dca526d714e526d5242426a0f806264d9ef0263ba26525b1f93b25aa5d3425876160255afdcf24cb115d24a659d324a13eaa249ea49f244bb34d2445950c242af49b23e1f5b323d8c16723be9dbb23970a2b239384cb238ff61d2376a4132307bf3222c560e022acc2ac228c8f74226d7d8d226928532252221422478b5821d5d99421cb3b3c21ae08b721942258217ed196217d32af20ead85220c055a720a921e320a3efff204f9343204b7c9920382f1d202ba8741fe5daac1fcf702f1fafd28b1f6ba9c91f2e66891f1175951f04d30f1ec56b851eb7c6a61e928fad
  | 7, 3 => 0x388a258f3885e18138360f14381ed65a376cb65437421e1e370c582b36caa0ef362ff38e35ebe1d3359b2128358a62cc35489466350c99a434a0c9e4349c76be349a82e4347272a9344b3ddc33c774aa33b9aa86339d168c3387090133847d60335176c4332c539b332c01f832ef2c1432bc1e1b32abb9ea323b69ef323564fd32283a8131a2e4423095d33d3093e9592ff301122fa94cc12f7892502f3534182ee6632b2ed099662ea80e0c2e92d4392e36469d2e27fb172de9fe032dce262a2d742d402d21cd412d0dfb732cc0a3da2c50f7382c2992f32bb00e802b87f1a32b87033b2b49a1872b3b37ea2b1c69162ac931462a64694329fc7cac29e4b49c
  | 7, 4 => 0x43d4109443c42a274368387f4344a03043015ab342affe08425b485c422a3619422a2fbf4205894741d70fd741c3d20b419401874169b9ab412ccfbe411e22514116874f4112dc84410c2d6d40c42bc6409798c34093452d408d48c040839c4b407822ef400bf2203ff940e03fa8357d3f8087043f5aaf3e3f4479fe3e96e5213e62313f3e54bda83e42b90e3e220a023daec2b73da14df23d8197a23d60ee0f3d3e7ae03d28f46e3d032aab3cdf8b9a3cad51bc3c687e5a3c2676863c0d937c3bd152e83bc36d1b3b9802db3b9209dc3b79540f3b52b16e3ae14be13a8d0d623a55b5b33a48b0e63a351e7a39d9d41139b88d523960f5ee3939be7b38af95bc
  | 7, 5 => 0x539dee265340cfa952cc145552ad4714528bf04051f7e0ff51ed029751ece3305152bc355107381c50e16ba55082696e501e7d1c4ffc56194ff268834fe8e0964fb5a7314f983c944ee75c214ecdc19a4eb0d1634e80cf9a4e2fa15f4df54ef84ddfc3894dc0a4264d4b17094d1675874d00499b4cd8cc8e4cb62d264c3773104c218af64bd5ef2a4bb5c01c4a90c98d4a86f0f04a7bd4ea4a6968de4a48dd994a37f1dc4a1966064a09f4a7499109f54955af42486f84c24836b4d44803dde247fbc01e47070be346bf85b846700ec94643b87245d70f9f45a3a9cd457a9999455183d5450d2d7144e333b944e2ab734489072544797c2d440cbf3b4400277a
  | 7, 6 => 0x601d656c600886425fc392f65f9c5ee75f941f8d5f34f3355f29919f5eb2743b5ea9f9065e85b7ef5e7c3e1d5db3f3685d301c7e5cbe1ff25cb6baf05cabbe8e5c78d19a5c611eb75c56303f5c3001845bfe72e55bb7da1e5b9baf7d5b6518ec5b27fc735b106d935abe50655a3002915a2e80475a2835d45a09784259e6eba859db786d59847c9e58ef825f58d5b13c58b9d54258b98b18586234ac5845769458375ac2583375bd58276aa557bce4a157bb70b257b6c7f957ae826557ab2853579360275762118056fecba256e76e5156c910cd56c35a39563ce015556b7440555d815a553faee4549af0bf544a1e135422e68154014b6b53e89772539fb70c
  | 7, 7 => 0x6bdfff0e6bdb45206bcc73d46b13e66e6aeca8886a595ce56a4766e56a37fc026a002db769e0932769371e0d692fef7768d413b168c6c4ca68b2dc0c688b67e167f0061067e01040676d1cb46769241b672e5f9665f224ef65cc0e9b659e55636588dffb657c0a9965747504656bcbf66561c5786551d3e4649863cd649411ae648be12a63eeece46388df48637c54496345a16f62e8c7d862cb6ec362a5dfcb626cf92d62652f99624ce5fd621702b061ff31fd61edc4a261c700d66190b62a616d99dc61611ebe614a4f2c613cc3ad612e9709612c7bb760a473b360a38f91608f9fc2607f25f06071090860658b2260608a27604f019c6044be6e60379a00
  | 7, 8 => 0x7bee520a7b100bf37aa039ff7a8fc3f67a7bd15d7a6bd4a37a4a29357a2473d17a2144d679f1512579ebb90879c11d03796eafdc791ed49d789823aa789069c57851ccd8774a5a067671361e7652ddef764f6fb77610745676075a7775c5b7e375abd48b757b427b754c4d117500149b74e5882e74504c0773f936e973a4c4ac73811ae5733dda067279929f72495d3071f958b871451fc7712e2c5f70fc6618705182ab7015e2976fa7ee846fa68c616f9869236f653b7b6f3937536eedc6ab6ea8e4e26e90a3d06db246cd6db0131d6d62b2fa6d4ab2086d3d54786d26b66c6ceeeb8d6cbce08d6cacef1a6c8e6f886c882f616c6a5f6c6c66dffa6c2cf10e
  | 7, 9 => 0x85ff3b1f85f18be985f057e585ed6f3485d8e69b85d08452859b0a038588014285544cfb8528c6a184f4e0ac84c43f4984ad50c28467d0d884088a7583d6039583cfb495839416c783821d3282cdfaaa826247e08243a85e823378c78215a8798202398e81f48fca81eb109e81bbf036814ac53b81472d5780b8df358098528d80949afe7ff3a55b7fd58c0d7fb96ea97fb3d6997fac15717faba1007fab767c7f90ca977f6a5e357f67de9a7f61caf67f50065f7f3341477f04652c7f01fa557eabedd07e91b32b7e49e99f7e276b737e15b55b7e14f8d07d67f4ad7d39d27c7d2bd44e7cbbadb07cb256a97c86176c7c84e8077c80a6107c4989ea7c1e92e8
  | 7, 10 => 0x925b60a592427dce921eaa13921003c591f8d3e891af7b7b916dc43f90a65a7f90967db19092b3a09032bd1e901fce558fbb44288f4f514b8f11565e8eb00ef78e99cdcf8e73c70b8e494e948ded55aa8dcd482b8d1bef048cf798978cc22aa28ca663368c630fda8c0d665e8c00c5668bf8063c8bc345098bc1f9c68bb896518b2ea6cb8b2ae8978b1474218abd89988ab489f48a9290598a905dd88a5952bc8a56ebe48a319f478a1f048a89e0ab46899a9cbc893eb9fa8913fcfe889c94a0888c628688731ee8886e5aba87e09e0787c3573f87b5429a878129aa873d3ce5872ed4fa8716e3ca8710f9b686ede72a86ec4bef86ea0d808698729f86334325
  | 7, 11 => 0x9ed5739f9ed41d539ed10ad89de1c3029dc8732a9d40370f9d06eeb09ce78f209cc7cbb79c7b2b319c4403d99bd6aae89bcafd8d9bbe73419bbaa0429b2f25949aefa0599a84535f9a71d92e9a2d69a29a1add249a197f5e99ecc1af99e546e099e3d1f799a99a1799a79b59999bf73c99971e039994e5f3996b8830994a892398eb0f0898d1a0e39898d07b98869346979e5bba97624a3997338e35971ade2f96e8ed4b96e546a696d7e6a396b964f196b0b6cc96a2956a9695e8a89660616c965f9dfe965a48949629447e961ee9c195df9cd995d7d7f095ae79e0958416ed952d805c95061a779448cecb943bc0bd93d4e42793d065929317e26e92e63466
  | 7, 12 => 0xa9faf8c4a98d3820a9811645a96fa183a8dc15bda8d35597a8d0f3d9a89185eda863c776a85a4709a8491b12a8355e8ba822bbf7a7da12c0a7d0f710a78c2139a78334f9a781b6c3a77e33fea7610cbca73d9141a70e3e24a6de608ba6c281f5a6ba08bea6a7cd5ca669bbdba5d97fada5cafe57a5c0afa3a5946c5ca4bdf210a4bd4952a47b9945a45c4c87a40f88a4a4077c7aa3cd363fa3a7604da35e6a93a35d5fd9a3292f8ca31b3963a3148c89a2b95954a2a96024a292e90ba287f615a27de17ea270c962a2189ecca1be13d7a19c672ea15515cda0f92244a0da67d5a0ba0d73a07ece659f9500b59f774fc09f341a509f1c18759ee682319ed7ecf4
  | 7, 13 => 0xbbaef544bba17da0bb5c35dbbad54f03bab81c7eba819f0bba5b83ddba2fc9c1ba194a24b9cc3a74b9a3334db92610a7b8bf67a7b8831a24b81b895cb7e8f329b79cdc84b78edef5b757b192b734f26db71214f3b6c5985bb6ab936ab61770a3b58d5068b54efd4eb5424c8eb5088cccb3f635d4b3ea9edbb32537e8b31cb9ccb30446b4b2c4950bb2ae1ca8b29fda94b18bffbab14ac45cb12e5c53b10867edb0c87b79b05dec0fb0429751b01b69c3aff810b7afc3c410af8711efaf41a130af2bedffaf22c75aae935fd8ac7085d2ac3c2466abcc673fabca0e88abb03100abacbe1cab747039ab70324fab4d6aa2aaded328aa6f36f3aa5d1bc5aa50993e
  | 7, 14 => 0xc9657a82c8b87687c864d72ec80690c0c7f481e0c7daad2dc7d6890cc7a00fa9c79ce800c77d20d4c766f541c73aaaa7c7350625c6c2748ac6c1715cc6b6a2edc6b3e8b5c6b3303ac6880aa3c61896e8c6157980c61539abc5bb8095c5722a56c55d8a8dc51c52f1c4bfd788c4ba2247c44572a5c3e7cb06c3342998c2e4fa1dc27af334c222b5cec1e4107fc1d182e6c1b43c9ec180da29c10c4de1c0963ebbc082130dc07a68d7c02e61c6c0006182bfdd54f0bfab926fbfa8576fbf6f76afbecd91b6bebbef77be917527be741068bdf52dcbbd2dbeffbd1cc4adbd1a6f0bbcf1e001bce2d52ebca11df2bc9e17d5bc754a41bc45a1b8bbfc6201bbb15464
  | 7, 15 => 0xda209b16d9fd0e39d9b36095d975f183d94fb4a8d87f6e13d8723694d80fc68ad7fc9dc4d7de099ed7a026acd768f791d7502641d7250e5dd7190953d68bab69d6790e4ad676fcdbd66b01d6d662998bd64294d5d5efb305d5ed6d15d5e99f61d5db65ebd59f15bad57901dfd4b02145d46db395d434a7d3d3f0797ad3a2db53d39faae0d3404087d2dc71fbd2bcbad8d267bc40d1b9a983d14f491ed132cb67d0d67f60d0d12c84d076ca1bd0487398d008f837cfbcb103cf9b27efcf497608cf16dbc4cf043061cef5f59acdaaddabcc71f6d2cc4e9a7ccc360e68cb0a4f1acaab30c6ca8523d8ca6f0effca6303e7ca36f72ec99dfd20c99cd68fc98a6220
  | 7, 16 => 0xe7653356e74179b6e70d12dfe6e99194e680c9e6e602a5fde57dfb2ce4ffbc24e4ff6cd9e496c0b3e4943599e49264a9e4249887e3f6ab1de3a842e2e3a1bae8e374a8f4e352f160e34ab947e30df89ce2ef1cbce2e27dd2e2aec9d7e2848168e25fc309e21f06fce1b12dd1e1a55b0fe1a06110e117310fe0ef11a7e0d910e1e0c54530e040ab67e02b2492e004cf1cdfa58d96df83d4d1df2e5a9edef346c5de49910ede48d3c8ddea9e3edde14281ddd72f66dd838ff4dd7bb30add768847dd3076e3dd200cf4dd07576ddcfd46b0dcce3deedc724c46dc4f9116dc463ac6dc2abc5cdc037b99dbaddb42db655c23db28d332daad9165daa8a8edda64b752
  | 7, 17 => 0xf46c2485f449880ff4350797f40950dbf3522ba8f34c9c89f3467201f338940ef2fab59ef283ace3f2594b6bf1ff3bcbf1db5569f16c4873f166306df128c74df114f15ff0c1ff70f0bd8e4bf09f6ffbf065cf0df04a31b4f009e937efd8b19aefbb9e1def9280d9ef8429c6ef5947aeeed0b7eeeec59075ee7e08d8ee2e2266edc93d7cedb7ab4ceda00ea3ed9d52aded8e5ed8ed5dd20ded0b9b8bed0b5f32ecf84eb2eccad0e1ec4fcfcbec300be1ec00b598eb24901ceb0ebcaaead77649ea8a0300ea0ecb6ae9ec327ae99b6a4ce99570eae9953ddce9763f82e916ea5be8f05f7ae8a2505be885d010e875e445e8697e8ee80a603ae7ea98a6e7bae52a
  | 7, 18 => 0xff195a58fed62262fed2267dfe8276e7fe5d9885fe5a3ea2fd5bd256fd5bb043fd20cd60fd20b065fd02ae43fcbd7447fcb4cda1fc9388e6fc792d8dfc4a8ea8fc0fa8d7fb770cf4fb700c94fb593563fb3d9e85fb11570afb0848b2faf35239facae7cafacadc56fa67b3c4fa0dcea7fa00c6cdf9dc209ff9ae877af98b4df3f96331a9f9564d90f9357504f9199c7bf8a07337f85a25f9f84dd7daf8136d78f7fc5207f7ef0d24f7db0388f7b40ccdf78e2c79f78c69eaf715ba8ef69ee804f68e1bfff68cd995f663edcbf64997d6f63adbedf61f0536f5f9f688f5c1e1c3f5a0ab4cf590d7fff56b327ef50cc7bcf4ef4994f4e10543f4873ac0f47284d5
  | 7, 19 => 0xff9e849fff772842ff369eb3
  | 8, 0 => 0xf74b3680ef2c3240eacb4e20e4fb8b50e24d1280e01e1400d7fac5e0d77857f0d6516340cfa1c960ce3a1940cd260b50c5fb4c20ba1486e0b2993850aafb8ab0a6ce5cb09500125092b8f9c091d9dc209162607090ad98d08f86c73087a92bd085e1272083e2abb0836a7ac082ff145079868f00793278c0771061307332d7c068f62ed05e9753405e0a7e505bdf1830577d0a305495f9e05139941050a336704fe9eb4049d6dc8049046450414db5503e47f3b033be0eb032e794b032b33c202d2deaa02b6199202545a120238056b01b0605f0189e042016dcc220158bbbb014df15e011295f001045c7a00b899dd00b084d1006abfe40046e71f0002033f
  | 8, 1 => 0x1eae64c41e9935611e35f3271e342a0d1e32c8bd1e083b981e0782221df4b1791dcbe20e1dc0855b1d90ce5d1d7e0a4a1d625d581d0749381cd92ebb1c8006ca1c25709f1bcc21c51bbb5a841bba68451b4f4f561b3864871b2f53181a68275a1a2beea61a0191af19f3583919c6c4dc19ac1cc91986c9dc195342a318d5444418b58a4318a750cd1822065417d98272178c4f2f1757bc7216e7228116358f3814b9c6cf148bf6d1145f7d2214556bda145042191412badf140be64413e3525113b04710131c22af1310d67013104e3e12d11c2712a84d06127c0d19125bef451211f22111d1d88811d01b4311448ad510409b26100581e10fbb5b380fb0f3fc
  | 8, 2 => 0x2d61a0772d4211c82d0605d62cfe8baa2ce940be2ce5cc8a2c91b97a2c87e8562c7b3ab82c34a3f12c2ea6ad2bf09ce82bb00e802b9cfffe2b8df1b82b3a2f9d2afe8f892af4fe912ac965be2ab77d3a2a60d84a29d4001429a4c269298bea712954703928ed15c028b524ff284791a4280a416127c86ce0277385372759b559274ffa9b271e46cd2625bb4826090c9525b927b025998c78251dd74624ed1fbb2478b27c244f8538242c3cd823f3ea9723d7257f237910ba237879ae235b4fbf2342f58f231d7619230adf9f2300b10122fca62922e9eb6b22ae0416228e34cd225ac53f223bf66b21d7fc3b21cbe9842147529c20d7c7051ee4195c1eb12ddc
  | 8, 3 => 0x3e4fc0b33e3f48e83e3944cd3e0b1cca3d70ba303d5885c43cb865853c7b23013c3cbf563c369c323c1289173c0c633c3b9177683b6c5e193b38d1943b1fb4cf3b15cef03acd28b63a944df23a5455dd3a50f01e3a38b3513a1bee393a05752039f6b4383976f1273960505638e726bc388dcca53878c85f37b3d72f37a329a037a253e1372c3fc836eb9195367185c234d0a83334a00cf733f2621c33e75136338d7836336c71be333e00b932e1bc8532e1276332ce0f31328b6f77321f9e9d321183ae3211652731e3fe8931d5c513319a664031695f9d30270e303020a33c2fc44b4a2f9ab8592f626d3d2f01b5e72e9f1a022e61ab732e06a5692da7f732
  | 8, 4 => 0x4d8f19884cd27fc54c98e63c4c8dec6b4c6f1d974c58ec8d4c58b0ad4b9c8d104b11b40a4a4f86e14a36c10049e94c6949b3d4d6496bcee649037f7548b8297248a9effc4827d8a547f3ac87475c30d84747e3be472e7e774633237845c1b3754522009744a9d84743df43f54396e01d437bd12c435d02584341184b431eface42e6806942d1e15342a55cae42868dda4279d60441d2ba72418ae39e4179bcf2416b837c41557511411e2251410fe8db410dc2ff41040b2841015d3940f323c340c863e540b0974a4070ae34406c6b6f406280f64020f0203fc26b603fbe1d0e3f1cb1063f16798a3f15bd663ee191483ede9eb33ed789053eb2da7b3e900908
  | 8, 5 => 0x5ebbab095dfa4c645c68973c5c611eb75c40c0bc5c3ff5205c31bbaa5bfd8f8c5b9baf7d5b6a4c3e5ab618ce5aa291025a5e36e45a583a115a376bf659ffe03c59fbe69559c22dac59c099e659a1cb125990cfb45950f1a6591d08e258dd22bd58c4358d58bb51985894d29f585579655844edd057edc10f57e926fa5766865b5704611556bb0f825633740755fee27c55a300195594c6a3555a86205539458555265a02549ad25f549420bb543b020353f6f41853f405c653cb4be35391ece85351cf4e533f63ac531e003a52895896519ed554517b26a4516d1ac95147c3295111f1704f82b7604f7777b04f66692a4f3bf3b74ebd91194eac42e24da8f443
  | 8, 6 => 0x6ae3be766ac4f2876ac452016a8d91556a81586f6a6fc41c6a54174c6a27a2076a0cf10a69edbb7d692d72af6808822967daac3967c29c5a678dbf05677f119867624c80670c5de266ee380766c6fe036669df0d65c7801a6552dbfb65266fab6502caa064b99d7b64622438643090c863edbcfd63dc6de263d4f62763b8310f63b6c334638bafba6373ede56332ef67632331bf631ce2926303779762a76eed6231f3bb62024a2361d650cc61d1a3376190b62a617824c86141fc0d6105122060fb2eb960f664b360e46fcf60d8ddd860a608e66097cf70607c86716079009c606b878f60658b22602079f25fd269615fa4d81e5f7d64a05f4728b05edbf819
  | 8, 7 => 0x7aae34467aa6ecf27a9692c77a467e04796af876795cbf0079061ea478dbb979788a64f77859d3ef784884eb783b872478166bf177ffad0777dded8477c6195877a412667796625a7786c4c7773e5d8b76d9ba57769b9c9b75e033d17545a4ee74ec57d07469e82c743f0c277415e35273fb28e373dc2e14736fb840736897a972903af6728589767268cf16723fed6571925a987179741c715c1a07714f526b70f3e5f970d44f52702fb54b6f8de9936f3416f46f1918b96f08fe476ef8ac436ed286146e0f76f86e0c18906dcb0d2d6d93889c6d743f776d1abf656cacef1a6c9eb5a46c8e6f886c89e82c6c0f35376c078e116b8e49d56b6efd486b57cced
  | 8, 8 => 0x889f072c888972e9888204a78873cb31884555a28810e0768706f82d86e8295986aff2b3866edea0865afeb985f0f54b85cbfaf5857d3b6285544cfb85480ab084fd79cf84cf08ca84abef3184a2e5e684639289844c6c59842f0dc18427055183f8944c83a7478f835cdcbc833e0de882abde0182a0e467826cb84981e5add581dd16ed81a8ce8d819c95a78193b2e7817e227c80f77de880f3754e80494b6a801d00d07fabefdb7fab767c7efc41e87efbdaf17ef6c8f67eeda17b7ec29cd87e6c33c77e5dfa517e584fb77dfe730f7d51b0c97d5127667d20d78e7ceecddf7ce5377a7ccece6f7c05a95d7c03ef607b7aea557b493b557b1cf2827ad3bdb1
  | 8, 9 => 0x9982eaf0995c7e07993fb8ef99158ad698d9eac298d8ebcf98a5411d98472a3c9838f0c698226551981755e49802775197fa38e197e25c989793c34c97383e0897188d8f96c870f9960fd34d958416ed95341da394f7792d94c3cbe193b962639322a3da930dde619309a8f892168f8a92085614916943e19161bb3c915b0a6b91341b4490f3fe1890d52f44906cd1d1903509b78f84cd5a8f63c2f08e5b58088e0f950e8da08ca58d89ffd38d7205bb8c8dea528c7af5e38c59be348c1f5b428c02962a8be55dee8bdcf9e08b31208a8b0ee9708aafdb068a83d4e18a5dfa538a319f478a225a3f8a05908d8a00cbd889c08607893a5f5588c5758988ad97d0
  | 8, 10 => 0xa7ed4b39a7a4a166a78fea8da7412e11a740fcbaa70d01f3a6b9760fa6aacc1fa69993e6a670b501a63c6279a55cca38a4cd230ea4c9dc0ca472c40ca46e416ba4517c53a4432fc8a36c5929a2fe22daa2f89961a2a63d0ca22a26a8a227ae5ca219cce5a2197813a1eb070ea1b2aec7a1943298a123079da0f68528a0d2b4e7a0ccfbc8a0a4390aa0108010a002903a9ff6874a9fcbe7bd9fb5a3069fa6f5999f8a30819f68a8679f3a0d589f19213d9f161c089e1dad089e0f73929d5b89a39d43c23b9d40370f9cfae44c9cd4a2cb9c76cc119c4f5c8e9c21cc4c9b9120009b4242899b13d1849adfc0409a7e89479a7ced2e99f9873899b818a8999d6ed3
  | 8, 11 => 0xb71feed7b711c482b68033b8b5f3f617b5d464eeb4cd6360b47e50d6b476c6dbb44f9fd4b44a24b8b42bd361b42017b7b3efe003b2f89cb5b2f024d0b2be76c8b249daa6b1eed1ecb1da5124b0dea830b0a205ccb079e8efb06ec013b06e6befb035bc26affc86dbaff810b7afbc3e86afae15abafaa3173af74ec45af49d023af1db489aee2f3eeae4c096dadf24027ad7f7afbac103e19ac08488cabe0c65eaba741d7ab887303ab4651e4ab3ba194ab38d87daab81ef7aa3fce94a9fa4a78a9e68176a9df1707a9b8eda8a97efeaaa9100cf8a90f95a8a9015c32a8ec3f60a874d702a86fa92ba8667fefa84de9a8a83a5d7fa82953faa8140e8aa7f74972
  | 8, 12 => 0xc3f62800c3d7592cc3d095ffc373f89dc335e159c328bebec31187b3c301b53bc2c75249c2bcb9dbc2738eeec26484bcc1b73913c1965639c174a990c149ce2ac11744f5c0efa638c0d480dec089b454c02b4a30c0285a94c01a211ebfe5cb00bfe0fc02bfb33fd6bf90143abf5be81cbf48148cbf2edc2ebf100d5abeed4ca9bec66fd8bea81983be8a94b9be833bb1bde8fa0cbde201dfbdd4b347bd87fe90bd2c63efbd0f9ed7bce2d9c6bc98ec52bc873f25bc6a7a0dbc00cc2dbba33fefbb9df91bbb477f8abb2a57afbb2052a9bafdfe12bac8c868babe7ac0ba949c4ab9e80642b942eb94b8f31f33b8e4649cb8c595c8b8777ed1b7ca3328b7ae280b
  | 8, 13 => 0xd3833d98d3607d44d2be7d27d28110d4d279f976d2781cf6d275a6bbd262e286d2461d6ed24594e7d1c91836d1b141b7d1ab700dd1a9542cd103437ad0de2fded0362e71d004750ecffd0e34cf7084efcf3ad4e5cf043061ce6ba23ace2cc8fdce234b17cd9e00d8cc9ae539cc8d94e3cbc6697ecb926da4cb3e456ecb35c262caee856bcaa1a423c9fd13e2c9f2e714c99bcf93c96ef595c96d6cb8c9657a82c95bff45c8988117c888a0d0c85258bcc81f031ec7cc73b7c7b25522c79bf51fc78b1d3ec77d264bc74d3fa8c710b930c7027fbac6c56eabc6800fbec512e76cc4f802ddc4de855fc4c66b10c4ba2247c4abe8d1c47e9c4fc46c3167c4214646
  | 8, 14 => 0xe1bce15be1bc52e1e1531603e0c0605de0ae0758e060e4afe03f03e7e0152f3adfdc89dbdfb3be4fdf030dccde2c994eddb3ec0edda5b298dd84ae39dd17c87bdcf5070fdce45980dcbb1790dcb44a84dc957bb0dc796054dc6a7cd2dc6412d0dc480f84dbf056e6dbb64e08db34783ddb21a509daad9165da943fc1da905ee0da6a469cda41b0e6d9fce9a7d95d8adad93e8c61d92b03e7d91cca71d8f342b7d8ce4479d8b9f75fd84e36bed840fac4d81a0aa0d7f3cbbed7da7904d7a911f4d774e5d6d76a8646d752b38ed73a36a7d6ce7d0ed6aa8f7dd697600fd65cc860d5efb305d556ae6ad537e7d6d511b8b5d477408fd44210b9d405a20ed3a2db53
  | 8, 15 => 0xf1578a1bf09f62d2f08585f2f0764fc6eff21729efd60c0cef77f0e0eece37fceea04ff0ee85c37eee4528b4ee1bda18edfdd747edb29d47ed84b555ed83200ded71a877ed508937ed28ea7aec53250eec0f9158ebd223c1ebc412aeeb391cdaeb1b118eeb13f301eae0c1d8ea6ea30aea43cb30ea3d7e83e9e891b9e9c78d06e9a79f97e97364a9e93c20a5e91ee5f9e8bb30b8e89cf02be882482be8160beee815290be8081a6ee7d16286e7b2ef8fe79cd046e7752a62e770f61de70ad7efe6e7c04ee6e16d9be68af3d9e68949dbe63c48d1e5f1c72ae4dc7b0ce4bf9bf8e46a47cce45de0e6e45822c9e3e85e36e348632de2df2e6ae2871892e24bfa0b
  | 8, 16 => 0xff29201cfef63af0fe6c91c6fe49a1c1fdf1af4ffda2f005fd9a9d90fd68515efd5bd256fcf578c6fcd759f5fca68050fc4a8ea8fc37445ffc1f0c10fc17ec32fc00e577fbe1d7bdfb974956fb8b5289fb3d9e85fb0a1c8ffab4de0bfa9f8650fa7a7565fa660d3ff9f8dd78f9d5509bf9430052f9196d61f90c7bc3f85f301af76ff88df6efe800f6cffd84f688f309f65c08bef6434438f63adbedf5c1e1c3f5793a14f56b327ef566aea4f55cf908f547d686f521ac97f5081779f4b962fbf49da91ff4350797f4260e40f410ce99f3e69ccbf3d45af6f39b6382f398bae2f36f638bf2e325eaf2857fe8f1fcaee5f1eac91bf1cbfa47f191ebe5f1874119
  | 8, 17 => 0xffb82d63ff8bf32eff3d1675
  | 9, 0 => 0xfd8c2e70f9034649f7c0f4dcf5c1e1c3e6e8fb92e49264a9e0009cf6ddcf75e4c8e7d80ac1fff3ebbdf5ef6ab81f6c9eb1eed1ecb1418643af6b4932a85a4709a1649e549ed41d539e44762999433ad895c6afa98c85317c8aab6e5f807e4b48805f7c747c1837827be40b6477cfa2d2757b427b68906bd46151ff5460f664b360d99f9b51bc40eb4faac72242e3220139d9d411388dcca529120b7428166d1d2675dec51c0587e8154374e006716fb1
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x2104270a8010280084109
  | 5, 0 => 0x18d50081b1aa010300084109001082120000001f12a0102e014d2010000000e000000240042084800841090010821200500414004208480084109002802060021041f1aa01036150020542908402002104270a80102a14842010000000b854008170a801028014010600108212002104240042083e4540204c029a408002104240042084e254020500108212002104240042084e15002060010821200210424004208480084109
  | 6, 0 => 0x4004004140000001001401050028020d9110080800a0082800000070020020d8450480800a0083001401060020020d895008140000004e50412020028020989100813222010161480204000000040050041c00800818000000500108212005004170a801028014010700000012000000090a42102615402020028020a00500414008008280000009c290040841100808000000480108107000000138950080b1220102001051050000000d9031480b0282101001401050000000a00400414000000090440202c82804060021041c00a008300105106002802038540080b0a8010280000006c6a8040c41100808008288280084107
  | 6, 1 => 0x20a20a0000001000a0083800000060020020a00000010000000200140106002802080000002482201016148020400000012852108100042084800000020020020a0050040f1220102000841090000000e00500414822010100140106c2a0040c004004140000004904402020010820f8450080000a008280140105429084020021042400a008321484204c88804058550080400a008300000007001082120000001f1aa01010008410900000013844048080000004e35442020028020f91100808008288300140107c818a404002104270a80101801401060028020c41100808822010100000002c028a4040050041c0000004e5041202
  | 6, 2 => 0xa208380000007429084060000000c0000000001051050000001200400417088090100000009c2282404005004108220101000841070000001394104808000000480084109c028a4040021041f1aa010300084109c028a4054150080800a00830014010720880404005004100000003a14842040020020c002104240000004e44402020021020f845048080000002001401030000000400000018000000280084107ca0824054551080b22201010000000700000004000000100000004800841090010820e0040041400a0083e444020200280208005004180000002800000090000000f91500813222010100000009
  | 7, 0 => 0x1002060040040000a0080e4540201000000060001840c0000002869002000018a2040000000400000000000000442908400120188000000002620c5200ca9084038550080000a008280000005420804019032480000800818000000500080204000000268082100000000070000000a0041040c00000008000e102000000080040040c00a00824000a20000280206120088010a421004008420000000008005004100000004800000060001c205941048080000004a1080200000000120000001f106290000000009000000040000001f28209012148420000004204004044080082081c00062000000001200000020000508180000004
  | 7, 1 => 0x140000004000000090000000f8031480034a0100650852000000000e0000000800a0081800000050000000d082108000000001650852040000000400000000000908080012103c428040000000027284290000140106000802080000001434a0100038062000000c2041202880000a6881018022000000000e0000840b0aa0100000000090010820e005004140000001640c92000000000a841008000000004800000020000000c000000080000004e20c5200c2a804000040040000000028008410700000008004004140c0110000000002000000100e0088000003081000000090000000a00000022004290000100106
  | 7, 2 => 0xa02104000000001c8220101635402000000000400400414000908180084107c6a80400842008000000003640c92000000000e0041440800a208163540200000822040000000000000036150020000000002852108000080081801401040021020600414412004210000140100801084000020040c0001081001401060000000a0000001d082010065109201429084000000000600051000580a20142100400000184080080080210802000000001200500418000000100000002c6a80400000000231a051000000000500210206000000000080081000000040000000c005004150a42100400062000001c2040004840800a0082c000e200
  | 7, 3 => 0x421004020e0188031280100000c51020000c2059031480a1042100420842000000000a0040040c00a0083c00062000000000e060088000000001000000040000000e0000001400a008280000009a0024400000000180000002800000010000000200000018000000480000008000802060002840c1c01100000000050001c204005004180000003800c1102000042040000000000420820000000700000010004004140000003801001000000c2040000000800000028000000900000000000000240000002001401070000000a00000000000000100140101208804041a4008000000004000000064210040200000024240710000000009
  | 7, 4 => 0x20020b00018800000108100140104c6a004018d0288000000003a14842000d28040185400800000000400100105000000134031480000a008280016101000000081a21080000a0082000021040000000b4002880000a0082e51092010000000a841008000001081e25402010000000e005004100000002a1484204c018a4000000840400200810014010600000010852108000062881000000070000000a1a5008000042082000000020000000b403148000000001000841040000000a0050041c34a01005000a20000000000004004140000002d008420100280204000000180020081000000030028020f80314800000000280000002
  | 7, 5 => 0x20020c000000180000002d000a2000000000a0000000b224210003802200000000060050041712a010082806201000000121a4008000001081e44842030028020a0000001f20a01000688020000200206120288000000000d00c92000000001348210804000308165085200000042058d20080000a008300000005ca212402000000140000003c248420100000005403248030aa010080100100050044020000001b1020100001081030020020a00000000004008200000006000000121a5008000000002000000050000c2060000000c34a0100500c92000000c204841008028062900000000020000000a0000840a8005100640c9200
  | 7, 6 => 0x600500414006088100000007000000040031440800a00838000000200200207402148000020081001401010d100401895008000000004640c5202000802040000000b2820901001401050000000c00008408000000280000003a00144000000002400a008180000002002002060042040c0000003644842000000000140214802800510080000004c2a80402000000140000002000000070700c4000000001800a008262540200000000080000001680051000000a1040000000b905008000000001e5085203002802080050041c0003081800000020021a20580314800008008180000004000000040000000800a008200000009
  | 7, 7 => 0x9014401915008100000000214842010000000a0050041800a0080000000080000001200038408000000280140106c890840000500417206490000000004000242041a21080000030826204020000000008004004140080081800000090000000a005004180000003001001050020220940424804000000480080104c010a40000048410000000300000008000000120000001f1082900800000060000000400500403086490000000007a010a4000050041c00000008000000600000010000284100000002e50852030028020000000002000710021484201000000040010040800a0082000000050000001000000016800510062540200
  | 7, 8 => 0x280202004004171020100000000030000000e0000000400a008300000006002802060000001e804210080000006429084020000001800070810000000500000002000000041401100000000070018a2050821080000608810000000700024204000000080080082e40c920000014206c92108000000002e40c92000000000e0000001200421000000000700000012000000243440100000000020000000d94214800000000280006102c6880400000000131a40100000000050028020c00000012000310021484201090144020000002400608810000000400000011903248000000001000000060020020588100800000308106880200
  | 7, 9 => 0x8018a401912108000080082800841070000000f404148040003081000000060000000b00028802800310050104200c219240000000013224210000040102000000120000000800030810014010300000011803248000080081e2140200000802080030440b004290000140100002802080000002000000030000000600000005400188000000004800000020000000b8432480000000030000e1020000000784324800004208200140104ca10a4080000001400a00820000000600202204000000080080083000000070020820441100808008208100140106429084060a0188000020081600c92000002420400000026808210000140104
  | 7, 10 => 0xa002440012018800000000300000000c6880400c9210801924210061500200a0108400120288000000003801401050000000c00000022006490021040201000000080041040800800818000000600100208004004180000004000000050000000f8550080400200820000a103090044000021040c0000003800000020020a204000000140000002e40c9200002002010003880310a0100000411020000000c0000001b1a80100500122000028020600500416800310050084200c81924000040041a800310000000004000000100000001d0a42101800000080000001188500800000000380000008c010a4000000001400a0081e4484200
  | 7, 11 => 0xa0000000c2c03100800000060028020e0000001c008688165484201000000040043440a000510000100100002802080000001708a01000008410700004204000000140000003000000060500c400005004100000004e00c9200000000040040041400000048380a20000000002003044080000000000021040000000c0a00880000800830580220100000004000000180042082000000070000420400000008000000461140200649084000050041800000036110920100000012852108000000002a10402010000000a00000008000000380000004c8280400000000110a4210080000007ca10a4060a00880000a008000140103
  | 7, 12 => 0x210206005004140003081001001030000000a00018408000000080084104849084020000000f2064900001401060000000e005004010a42100800c51020020020a000000071a8010000000003000000080040040c0062881001401010000000e0050041000000000000000700000012000000150a4210200000005000802040000001c0000003000401020000000c000000080000004c00c52000000000e0000000e0042900000000050000000e0000002400000014000a200ca2124020000002400000020014010300000005402148040080080000000010000000400000018000308200000004c22804000a018803006490065085200
  | 7, 13 => 0xd0804000000001280051000000610200280200000584080000002000000054290840600000022000510000000006000000060a008802800310000000006ca10a4000000001800400818000000700000012004004140080082801401070000000200400418000000463484200000042040000001800a0080800000060000000e0000001c00a008380140103ca10a400000000040000003610c920000004204005004100080083001411020000000a0050041400000028000000700014202120388028009100400c92000000000c0000001800010808010510500000012000000200000003800401030000000a0001840c0000004d0084201
  | 7, 14 => 0xa000000231a80100000000070000000c0050041400800830000e102002802000000002400000024000a2000d108401944248040c0110080000008ca10a40800400414000000380002102c6a0840000000018000000200040102a0108400852108002401100000000020029a204001004080009081800000020000000e0000001280421000000000300200206000000240000003d000620042908401002148000009081000000060000000c000000240000001001401010500c4008521080400208810000000900024204000000168003100000000060000000d40210802804210065085200000242080000000c1c0510005812201
  | 7, 15 => 0x2802094003880000050818010010200080204002104131062900000000070000000600104408000108263484200000000100000001c0000002800c5102ca10a4000000001c00a0083801001020000000c0000001c3420100000000010000000a00000026800310080000007002122080001841000a008300000002000000098d42080000000038000000400000010000000080080083000000080001c2040000000000030816504120200000012004004140000003214842010000000a0000001800a0081800000020020020c0050440b128010004806200c680c4000002841000000030004010400000010003044080042083c0006200
  | 7, 16 => 0xf942148000009081400062000000000e852108040000004600852000000000e000000183442100000000020021a204000000180020081048022010000001000500400000000400140103c8880404852108000080082e11402000028020a1200880034a010080040102000142080040040c0000002800000020002c204005004100000003000c11020000000c0000002400030810004010300000009952108040003082214842000028020a0000840800820815000e2000000000c000084080003081800c1102a000c400000184072842900654842010000000c000000241c051000014010700000002000000180042083a1484201
  | 7, 17 => 0xc000000040000002a1484201a02104001a10080000000048014010303004400005004068009100c00c520000000010005004100000002c000a2000002420800000020004208180000008000000080010440a0003100001401040000000b002108000080083620c5200000000100050040c00a0080800000060020020c00100408000000380140105002002060000001b1a03100000000024290840800000004000000200002102000000080000840d0a42101d010820000000004005004002403100800000010d108401894008000000004000c5102000042040050041800a0082001051040900c40000000020240710000140103
  | 7, 18 => 0xa0050040c0000004800000070000000394214800000000280000006000822040000001c0000001a14842000000000c0000001c00840818000000500210206000000080040082001451020000000d00324800008008300105106000242080000000b2884900801001000000000a0040040e8007100000000040000000a00514408000000100000006000000080021040c34201000014010300280202842008000000003801401030000000b0021080000800828000000700280206411008080000003000061020000000f8d40080000000008000000000212208000000240000001214842000000000e0000002400a008000000005
  | 7, 19 => 0x50041800a008200140106
  | 8, 0 => 0xa0000000c00000038000000200000004000484000007081000801000000000c0001840400000010000e1000010820000200404000000100108100002002000051040400428808010010000000008000000100020080000000060000000800500410000b080800000050000c2000000000c0020082001481010010a2020000000c000000180000006001082000000001800800800000a103000000040000000c0040082000061000000000a0000001800000020000000000000008004004000005080800000050000000a0000001800420800000a10400004200000000080000002800000040000c20000410400000000280000006
  | 8, 1 => 0x60000001400400800010910100000004002104000000003001001000000000600400400000708000000004000000060000000800000030000610000014206000084080000001801091010000000400000008000000280000003001002000050040c0000003000000040028020200038400000000280000003002802060021440c0080081000000040000000600000008000b080800021000000000600000014000000000080100000000060000001c00000028000a1000001c20000000018000000180040101002902020041440400000030000000700000004000284040005081800000040021020600400400000000100000004
  | 8, 2 => 0xc0000001c008488200006101001922000000000c0000002800000040002c20200000014000000200000004000000040000001c000000280000006000142000000001000820800000a100000802040020040c00000038000000400288202000284040000001000000040008020400200400000000280000007002802000000000800000028000000400024204000084080040080001001000001c200004144100020080001051040000000a00000018004208000104102000042040002841000a00818000a1000010a20600000014008408000006101002002000050040400000028000a101001082000052040400a208080006100
  | 8, 3 => 0x20000001800200808000a100001082080000001c0082081800841000000c200000000080040080800000050001c2000041040c00000028010010000000006000000140000003001081000000000a000284100005080000801000001420200000008000708000000006000000060000000c0003080001401010001420600000018000b08080000005000000020032440000000028000000200000006004204000000003000000070000000e002104040000002800000020000000e0000001800a00800008510000080202000084000001080800000070010a202000184040084080001001000000000a00000008000000100000007
  | 8, 4 => 0x280202000284040000003800000030000000c000000180000003000000050000000a0004840c000000200084101002102000001840c0009081801401000000000a000000180064880000000070000000c000000080000000800000040000c202000000080084880800000000000000600414404000000100000002000000000000001c0005080000000060001c204000284000000001801401040000000c0000001800a008200085104000000080021040000a008000000005000000040040040c0000003000000020000c206000000100000002800000070000000e0001840c0062880000c51000028020200008404008288080000005
  | 8, 5 => 0xe000000180000000800000020018a200005004000000003000851000000000e00028400000308080080101000000040000000c00428808000210200000008000000080005080000000060000000e000000080007080000000050020a202000000180062881000000040000c200000284040000002800000050000000600424404000308080104102000000040021440c00000030008010000014200004104000007080000401010010020200008408000000100012100000242020000001400800800014410100080202000000180084080001401010001420200000014000000380000002002102000002840c000308100105101
  | 8, 6 => 0x6002144040080080000000060001420800000010006488000000004000000080021040400a4080800000020000c208000184040000002800061040000000a0000000c0000002800000050000000a00018408006488000006101000802060001841000828808000000400014202004004000000002000000050008020600028404000000300084101000000040000001000000010008010100024200000484040084880800000030000000c00008404006288000000005000142060000001000000020000000700280200002144000001082000000060001420000000014000b080801001000000000200210404000000380002101
  | 8, 7 => 0x2882020002840400000018000a10000280200002144000009080000000000000c2060041040c004208080000002000142060000001000a40808000000200000008000484040005080000061030000000e0000001c004288080000002001822040000000c006288000006102000000040000001400000030000a1000000000a000284000000001800021030001420200000008002008080012100000042060003840800000020000000500000008000000140005080801081000000000e0010040000200818014010300280202004244040000003800000020000000a000000180042080800000020000000200000014008208000000003
  | 8, 8 => 0xa0000000800a0082000851040002c202000084040003080000061010000000c000000080042081800121030000000e000000040000003000801010018a2000000000c0000001000121010000000e0020041000648800000a1000000000c00048410008208000144101001002020001840000030800014010000000004000000180005082000061030010a2020040040c0062880000000040001420000400400008008180000004002802060041040000000028010410000280200002144000000002800c51020010820600000018000000100040102000802000000000c004208180006103000000060000840c006288000040101
  | 8, 9 => 0x800008410000108000000002002002000000001400a2080801401000010a20000000010000000380000006000000040052040400200800000a10000000004005004040040081800000040010820000324400004008180040100001082020000001400000028000000200082204005004000005080000000060000c20200048400000b080800061000000000600214404000000280006101001922000000001c00000020014810100024200001004100009080000401040000000a0031440000000028000610200014200000000140000003000000020000000c00008400006488000000007002002000000001800000010000a101
  | 8, 10 => 0xc202000000140000001800401000000c200001004000003081000841010000000a0000000c000b080800000050000c200000000180000003800841040000000a005104040000001000c5100000802020000000c00050800000a1000000000a0021440000000030010410300000000000000100001080000000070018a2000000000800000020000610400014200000184000000002800061040000000a000000080000002000801030000000a0050040000428800000a100001002080000001c00090810000000600000004000184040082080000000050001420000000018000000200000004000000080000000c000108200140101
  | 8, 11 => 0x400028400000308080006101000802020040040800010800000000600000008000084000003081801041000000000c003144080000000000000030028820200000008000b080800000010000000600000018004208000000004000042020000001c00000028000000700200200000184080000002800121030000000c0001841000000038008010000000004003244000042080000801010008020000100404008408180012101000000080001840400000010010810300182204003244000009080000000050000c2040050040000428800000610000108200000000100000003001401010000000c00500400000000200100100
  | 8, 12 => 0x1082000000001800848808000000200200200004204000001080801001000000000400100400000000300012102000242000000000c00000010000000200290202001004040082080000c51000000c204000000080042880000000030002c202000284000000003000841000000000a0001840000030808014010100000008000184000000003800000050010a20000000008000308100000006001002080020040000090820000000200024208000384000062880000000040000000a00210404000508000000007000000080001840000000028000610000014202000284000042081800021000000420200008408000308000000002
  | 8, 13 => 0x8020800048404000000200000006000000060000000c00090800000000400210200000284000000003800000020000000a0000840000050808010010000000008000000080000002800061000000000c00000018000908000002101001082020000000c00a0080800000020020820000200400000000380000005000000080000001800200818000000400192200004144040020080000000050000c202000284040003080001401010000000a00000014000000000100100000000020050040400000030000000200082204000000180000002000c91000000000400410400004008000000002000822040001840000200800000e100
  | 8, 14 => 0xc002104000000003000021040020820000400400000000380006101000000020000001800828808000a10100000004002144000003081800000020000c200005004040042080000801000000000c00210400002008000000005000000080004840400800818000a1000000000600000018002008080000000002002060000001400840800001210000108202005004000042880000000060000000e000000140000003000c1102001002000001840000000028000e1000001c2000000001800000038000210300014200000084000000001000000050000000e0000001c0000003000801000000c20200000014004008080000002
  | 8, 15 => 0x24202000084080001080000121000000c2000000000800000020000000300000008000000180009080000061010000000a0000000800000030000000200004204004204000020080000000060020a2020021041000000000000a101000042040000001400a00820000a1040000000c00028410004208180000004000042000000000c00a408080040100000000040002840400000010000e102002122020000001c0001080800000050000c200000000000080081000061040021020600200404000000300006100000242020040040c004208080000004000000020000001c0003080000000050008020000410400000000380084103
  | 8, 16 => 0xa00000018004008080000005002082040010040c0000001000000040000000a000484040000001800061000000000a0000001400428808000000400014206000000100042080000000030000000e0020040c000508180000005001002000000840000000020000e1000000000e0000001c0000001001001000000000a00000014000308000140101000042000000001c000000380000000001002000000000800200810000000600014202004244040009081000841000000000600000014008488200040100001082000000000800000010010010000108202002104040000001800801010021020000000018000000100140101
  | 8, 17 => 0x28404000308000000007
  | 9, 0 => 0x80000000000000040000000800000000000000000000000000000000000000000000000000000400000000000000080000004000000020000000c0000000000000000000000200000008000000080000000000000020000000000000000000000100000006000000000000002000000040000000000000000000000080000003000000060000000c0000000800000040000000200000004000000100000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 28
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
  | 2 => 6
  | 3 => 23
  | 4 => 73
  | 5 => 163
  | 6 => 156
  | 7 => 180
  | 8 => 152
  | 9 => 18
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 3
  | 5 => 43
  | 6 => 190
  | 7 => 1219
  | 8 => 1091
  | 9 => 44
  | _ => 0
def facts : List SliceFact := [(Restriction9.dom, Restriction9.roots, Restriction9.goal, 9), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 9), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 8), (Restriction24.dom, Restriction24.roots, Restriction24.goal, 8), (Restriction25.dom, Restriction25.roots, Restriction25.goal, 8), (Restriction31.dom, Restriction31.roots, Restriction31.goal, 7), (Restriction32.dom, Restriction32.roots, Restriction32.goal, 7), (Restriction34.dom, Restriction34.roots, Restriction34.goal, 7), (Restriction35.dom, Restriction35.roots, Restriction35.goal, 6), (Restriction36.dom, Restriction36.roots, Restriction36.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 222, 8, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction25.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction31.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction32.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction34.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction35.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction36.lower⟩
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
private theorem tagChecked_216 : ∀ i, 216 ≤ i → i < 222 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 216 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 222 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36)) (range_split (range_split tagChecked_48 tagChecked_60) (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)))) (range_split (range_split (range_split tagChecked_108 tagChecked_120) (range_split tagChecked_132 (range_split tagChecked_144 tagChecked_156))) (range_split (range_split tagChecked_168 tagChecked_180) (range_split tagChecked_192 (range_split tagChecked_204 tagChecked_216)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 6 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 6 → dat.check 2 i = true := z2_0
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 73 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 1 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 73 → dat.check 4 i = true := (range_split (range_split z4_0 (range_split z4_12 z4_24)) (range_split (range_split z4_36 z4_48) (range_split z4_60 z4_72)))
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
private theorem z5_156 : ∀ i, 156 ≤ i → i < 163 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 7 156 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 163 → dat.check 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split (range_split z5_36 z5_48) (range_split z5_60 z5_72))) (range_split (range_split z5_84 (range_split z5_96 z5_108)) (range_split (range_split z5_120 z5_132) (range_split z5_144 z5_156))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 156 → dat.check 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split z6_36 (range_split z6_48 z6_60))) (range_split (range_split z6_72 (range_split z6_84 z6_96)) (range_split (range_split z6_108 z6_120) (range_split z6_132 z6_144))))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 180 → dat.check 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split (range_split z7_36 z7_48) (range_split z7_60 z7_72))) (range_split (range_split (range_split z7_84 z7_96) (range_split z7_108 z7_120)) (range_split (range_split z7_132 z7_144) (range_split z7_156 z7_168))))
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
private theorem z8_144 : ∀ i, 144 ≤ i → i < 152 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 8 144 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 152 → dat.check 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_12 z8_24)) (range_split z8_36 (range_split z8_48 z8_60))) (range_split (range_split z8_72 (range_split z8_84 z8_96)) (range_split (range_split z8_108 z8_120) (range_split z8_132 z8_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_12 : ∀ i, 12 ≤ i → i < 18 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 6 12 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 18 → dat.check 9 i = true := (range_split z9_0 z9_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 10 i = true :=
  span_ok (by decide +kernel : span (dat.check 10) 1 0 = true)
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → dat.check 10 i = true := z10_0
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, dat.check s i = true := by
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
def target (x : Fin 7 → Bool) : Bool := (312259107945408405833414364495926585856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [6, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [14, 1]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115064

theorem PEqualNP.Outside.L_meta_115064 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312259107945408405833414364495926585856 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312259107945408405833414364495926585856 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312259107945408405833414364495926585856 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312259107945408405833414364495926585856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115064.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [14, 1]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [16, 15]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
