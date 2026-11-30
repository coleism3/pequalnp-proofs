import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115046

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
def dom : Nat := 0xa000a00000000000a000a0
def goal : Nat := 0xa000800000000000800000
def roots : List Nat := [272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (7, 23), (7, 71), (21, 23), (21, 85), (69, 71), (69, 85), (5, 23), (5, 71), (5, 85), (7, 87), (21, 87), (69, 87),
  (5, 87)]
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
def dom : Nat := 0xa0a0a0a000000000a0a0a0a0
def goal : Nat := 0xa0a0a08000000000a080a000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(49518357150052470141883555840, 5, 13)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xf000f00000000000f000f0
def goal : Nat := 0xa000800000000000800000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(193431082617392461491732640, 22, 23)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xf0f00000000000000000
def goal : Nat := 0xe0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f0f0f0f0f0f0f0, 60), (0xff000000ff000000ff000000ff00, 8), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xf0f0000000000000f0f0
def goal : Nat := 0xe080000000000000e000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1137795174466405143674880, 7, 71)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction4
namespace Restriction5
def dom : Nat := 0xf0f00000
def goal : Nat := 0xe0800000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xff00ff0000000000ff00ff00, 24), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction5
namespace Restriction6
def dom : Nat := 0xf0f0000000000000f0f00000
def goal : Nat := 0xe0a0000000000000e0800000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74566544553830327495876935680, 21, 85)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0xf0f0f0f0
def goal : Nat := 0xe080e000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction7
namespace Restriction8
def dom : Nat := 0xf0f0f0f00000000000000000
def goal : Nat := 0xe0a0e0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction6.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0xf0f0f0f000000000f0f0f0f0
def goal : Nat := 0xe0a0e08000000000e080e000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (5, 13), (6, 14), (7, 15), (7, 23), (7, 71), (12, 13), (12, 14), (21, 23), (21, 29), (21, 85), (22, 23), (22, 30),
  (28, 29), (28, 30), (69, 71), (69, 77), (69, 85), (70, 71), (70, 78), (76, 77), (76, 78), (84, 85), (86, 87), (86, 94),
  (92, 93), (92, 94), (4, 13), (4, 14), (4, 15), (4, 23), (4, 29), (4, 30), (4, 71), (4, 77), (4, 78), (4, 85),
  (4, 87), (4, 93), (4, 94), (5, 95), (6, 95), (7, 95), (12, 95), (21, 95), (22, 95), (28, 95), (69, 95), (70, 95),
  (76, 95), (84, 95), (86, 95), (92, 95), (4, 95)]
def dictW : Nat → Nat
  | 0 => 0x70707070000000007070707050505050000000005050505030303030000000003030303020202020000000002020202000f000f00000000000f000f00030003000000000003000300000f0f0000000000000f0f00000000000000000f0f0f0f0
  | 1 => 0xc0c0c0c000000000c0c0c0c0a0a0a0a000000000a0a0a0a0a0a0a0a000000000a000a000a0a0a0a00000000000000000a0a0a00000000000a0a0a000a0a0000000000000a0a00000a080a08000000000a080a080808080800000000080808080
  | 2 => 0xf0f0f00000000000f0f0f000f0f0000000000000f0f00000f0c0f0c000000000f0c0f0c0f0a0f0a000000000f000f000f0a0f00000000000f0a0f000f080f08000000000f080f080f030f03000000000f030f030f000f00000000000f000f000
  | 3 => 0xf0f0f0f000000000f000f000f0f0f0f00000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xb6dfffe73e7cfc923fff0870e0638ffff83f80ff03ffffc003fff
  | 1 => 0xffefffffffff1fed5fffff8f18b6d9fffe73e7c2048800001c381
  | 2 => 0x400000001c000200000000e000040000000038002000000001c
  | 3 => 0x249800063060f012a0000070e740800000038000040000001c000
  | 4 => 0x49600018c19f02498000c60c1f36d9fffe73e7c29240003183060
  | 5 => 0x79e0001fc1ff038e0000f80fe01b6e0007bc78fc964000319f060
  | 6 => 0x1fc80007ffe0c0fc00003ffc000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xc9031a34c000020008408000000e383d80ee00000fc003def
  | 1 => 0x3767deddb18001122a50a108000548a5326420002a45299321
  | 2 => 0xfffdd3ab4cbd6fffee185845e23fff66ea95ab7bfff913042449c
  | 3 => 0xfffeadd6b366f7ffeedd5af5ef7fff76aad7a66bfffbb016bc210
  | 4 => 0xfffff7ffedff7ffffdfff7bf7fffffddbf7b76cffffe6df9cb967
  | 5 => 0xfffff7ffedff7ffffe38f84fe23fffefffbdfbfffffffdffffb77
  | 6 => 0x3fffffbffff6effffff03ffc210
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x4ded3c49eb4c4de94
  | 4, 0 => 0x2d07b50a0bd1ee4041ed5262b37b96d07b12b8bc9ee5
  | 5, 0 => 0x62ce28d71683dc96c5a307b9818839455cda0f715819b41e65cda0f721b16941ee6041ee081419b41c55c5a0f715816838a050660f72971683dc26c5a0f71d8107b9405c5a0f71181783dc05062cf30d418b41c5505a0f7356d07b98560620f3054189c1ee5061ee185418b40c55c560f7298167b9835
  | 6, 0 => 0x66d07b9716ac1ee6062d07b971683dc56062d079971683dc86062cf70d41883dc15062d071541883dca5
  | 7, 0 => 0x18b41ee5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x4846de5a3fb360d70988c0bf
  | 4, 0 => 0x74dcbaa85a6041e2332bd1b81c7a41f21a98bb4717be6d3d
  | 5, 0 => 0xf494b5a7e067bdc2cc993dc9be7d59d09fd21b9795c304b48e5267b889fb1f6e686273276638dec4594ad7a852dc04844ca17ec84165d7353c9b3c383944a488253836f82492159e241edb971fb19ad51f25db5d1e419dcd1d254e5f178b29bd0a1b244a079edfbc075f355001285cd5
  | 6, 0 => 0xadd5bfcd68937655674e7bde594ad7a84f3bc0c547cb23c93c3196b0353809781fb19ad5061a3ad9
  | 7, 0 => 0x674e7bde
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xe314d8ef449cc09c3a01dbce2a76bec1173f1c680d1afe1c
  | 4, 0 => 0xcc86e0cfc0042a12b095d649add5bfcdac3e8dffa93f0b6e6b68b30e69192e4e674e7bde6530f8bd56b624243dfc88933d683ff435fdd13b1f25db5d178b29bd1670c866157bf2f50b6b39b70b590140061a3ad904c4a49902ab2c53
  | 5, 0 => 0x908218fe903fef988690044282b8da9f81a4891d7f0ebce17c6a5ac77a2a10af78cd4860767eccb5721264926d02e46e6a0e925a68937655674e7bde66d9de4c66af449b52274f624f3bc0c54f30af504df0efe24a66942849b8aba9499e9d1b47cb23c942e57e1b42bfa6b941e994fc413e62bf40608c3c3c3196b0388778f237eeefde3641c2db355728d5353809782d5c97862c8bd3d52876f479267ba07f24f8731c2088cd54202800ac201927bc1e3a51a91b7de28f19cde986192f89a9159cad86143286ea12e7b6071212462210eaf1b41063e5b20dc06d200cc1e9ee0afe1b690a204848086affa20781c007061a3ad904ff8678042f20230175fc9a
  | 5, 1 => 0xf9d9484df4d45afaeb7266a4da018965d9c737c3d835bdccd7b30dbad75337edd346a597cb1100fec12f28efc0a9cd1cafa4423faf1aba44add5bfcdaa077243a975016ca64d7f02a3a7cf2da39487eda272a3c49e9c80f99e43f47d9dc2d5379d54e68e9c58eca49af2633b98021fcb947833d1
  | 6, 0 => 0xf9d9484dda018965d7b30dbad346a597a272a3c47c6a5ac74df0efe2499e9d1b42e57e1b41e994fc388778f23641c2db267ba07f202800ac10eaf1b4
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x200649023008020142882400801008061260101b1485200
  | 4, 0 => 0x40020080800c510000000002001044000060080800c51000010a200000000021260101800c0101801924040020040400000000000000500000004001004040060082800c51000019220400000000006288000041100
  | 5, 0 => 0x8000000140064881000000010000000a0000000400000010004010100000000000000000040080800c510000000000000000040000000000000000019220600324410000000000000002000000000000000800000028000000100000000000000080000000800000040000000000000004000000080000001000000020000001000000000000000200000008000000040060081000000000000000a0031440000000010000000100000002000000080000000800000000008220000000000000000000000004000000000000001000000028000000000000008000000000000001800000020000000000300408000000080000005
  | 5, 1 => 0x100000000000000000000000000000020000000200000000004008080000001000000000030040c00600828000000400000002000000040064881000000050000000400000000000000180000000000000020000001400400808000000300000002000000040000002800c5100
  | 6, 0 => 0x400000000000000000000002000000040000001000000000000000a0000000c0000002000000010000000800000000000000180000002
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def NN : Nat → Nat
  | 3 => 3
  | 4 => 6
  | 5 => 28
  | 6 => 10
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 6
  | 4 => 23
  | 5 => 93
  | 6 => 15
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 5), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 5), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 26, 5, 96, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffff0000ffff0000, 48)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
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
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 26 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 2 24 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 26 → dat.tagsOK i = true := (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 6 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → dat.check 4 i = true := z4_0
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
private theorem z6_0 : ∀ i, 0 ≤ i → i < 10 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 10 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → dat.check 6 i = true := z6_0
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
end Restriction9
namespace Restriction10
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0e080e0a0e080e0c0e000e080e000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320265757027492047969465424854248325120, 22, 54)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeaaaea8800000000ea88ea00
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74567682349004793905062932720, 10, 14)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0xa000a00000000000a000a000000000
def goal : Nat := 0xa00080000000000080000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (39, 55), (39, 103), (53, 55), (53, 117), (101, 103), (101, 117), (37, 55), (37, 103), (37, 117), (39, 119), (53, 119), (101, 119),
  (37, 119)]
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
end Restriction12
namespace Restriction13
def dom : Nat := 0xa0a0a0a000000000a0a0a0a000000000
def goal : Nat := 0xa0a0a08000000000a080a00000000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(212679724511123123943406352172989808640, 37, 45)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction12.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xf000f00000000000f000f000000000
def goal : Nat := 0xe000800000000000c0000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(830780173871574702903931063175741440, 102, 103)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction12.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xf000f0000000000000000000000000
def goal : Nat := 0xe00080000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f0f0f000000000f0f0f0f0, 28), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction12.lower
end Restriction15
namespace Restriction16
def dom : Nat := 0xf000f000f000f00000000000000000
def goal : Nat := 0xe0008000a000800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(1246170260807362054288341569560903680, 86, 118)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction15.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0xf0f0000000000000f0f000000000
def goal : Nat := 0xe080000000000000e00000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction16.lower
end Restriction17
namespace Restriction18
def dom : Nat := 0xf0f0f0f0000000000000000000000000
def goal : Nat := 0xe0e0e080000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(319019586766684685897815441807591342080, 101, 109)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction15.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def goal : Nat := 0xe0e0e08000000000e0c0e00000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (37, 45), (38, 46), (38, 54), (39, 47), (39, 55), (39, 103), (44, 45), (44, 46), (52, 54), (53, 55), (53, 61), (53, 117),
  (60, 61), (60, 62), (101, 103), (101, 109), (101, 117), (102, 103), (102, 110), (102, 118), (108, 109), (108, 110), (116, 117), (116, 118),
  (124, 125), (124, 126), (36, 45), (36, 46), (36, 47), (36, 54), (36, 55), (36, 61), (36, 62), (36, 103), (36, 109), (36, 110),
  (36, 117), (36, 118), (36, 125), (36, 126), (37, 127), (38, 127), (39, 127), (44, 127), (52, 127), (53, 127), (60, 127), (101, 127),
  (102, 127), (108, 127), (116, 127), (124, 127), (36, 127)]
def dictW : Nat → Nat
  | 0 => 0xf0f0f0f0000000000000000000000000f0f0000000000000f0f0000000000000f000f00000000000f000f00000000000c0c0c0c000000000c0c0c0c000000000a0a0a0a000000000a0a0a0a00000000030303030000000003030303000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x5240001981860041800003800f814a0000039c73ef9fffff1ffc1
  | 1 => 0x1f000007ff8000c700003c03f00
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffe6cf9a5a65fffeadeab98efbffeadaaa7bcf20005485519c41
  | 1 => 0x3ffffc07ff9041ffff1e3c93f14
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 5, 0 => 0x163216c6886
  | 6, 0 => 0x58d15
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 5, 0 => 0xf04fd54fd07da691
  | 6, 0 => 0xcc3ec187
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xcc3ec187
  | 5, 0 => 0xfcca7eb4f215d230ecc0dc2ce4ef721ce2b367bbe0a84dafdeed2572cc3ec187c8f48dcabbca6da0b305a8d9a0b23deb9acd43c08c6dc76887396d00833acd957fbe3aaa6effb40f65dc81215be98f135bc40c0c59e8bf004d15743e44b212b72a04e86d27a1999a1be40f581bbbe0a11962ffaf0b674d0e06cd1a490524edd0
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x80e43045a4db4914
  | _, _ => 0
def widthAt : Nat → Nat
  | 5 => 22
  | 6 => 19
  | _ => 0
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 1
  | 5 => 32
  | _ => 0
def facts : List SliceFact := [(Restriction13.dom, Restriction13.roots, Restriction13.goal, 5), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 5), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 5), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 6, 3, 128, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 6 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 6 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 2 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → dat.check 5 i = true := z5_0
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
end Restriction19
namespace Restriction20
def dom : Nat := 0xc000c000c000c000c000c000c000c0
def goal : Nat := 0xc000800080008000c0000000800000
def roots : List Nat := [226854911280625642308916404954512140970, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (7, 23), (7, 71), (22, 23), (22, 54), (38, 54), (39, 55), (39, 103), (70, 71), (86, 87), (86, 118), (102, 103), (102, 118),
  (6, 23), (6, 54), (6, 55), (6, 71), (6, 87), (6, 103), (6, 118), (7, 119), (22, 119), (38, 119), (39, 119), (70, 119),
  (86, 119), (102, 119), (6, 119)]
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
end Restriction20
namespace Restriction21
def dom : Nat := 0xf000f000f000f000f000f000f000f0
def goal : Nat := 0xe0008000a0008000c0000000800000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (7, 23), (7, 71), (21, 23), (21, 85), (22, 23), (22, 54), (38, 54), (39, 55), (39, 103), (52, 54), (53, 55), (53, 117),
  (69, 71), (69, 85), (70, 71), (84, 85), (86, 87), (86, 118), (101, 103), (101, 117), (102, 103), (102, 118), (116, 117), (116, 118),
  (4, 23), (4, 54), (4, 55), (4, 71), (4, 85), (4, 87), (4, 103), (4, 117), (4, 118), (7, 119), (21, 119), (22, 119),
  (38, 119), (39, 119), (52, 119), (53, 119), (69, 119), (70, 119), (84, 119), (86, 119), (101, 119), (102, 119), (116, 119), (4, 119)]
def dictW : Nat → Nat
  | 0 => 0xf000f000f000f00000000000000000f000f00000000000f000f000000000f0000000f0000000f0000000f00000c000c000c000c000c000c000c000c0c0000000c0000000c0000000c00000a000a000a000a000a000a000a000a0300030003000300030003000300030
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x2a3a003341f308080003003011a6000c3d8fd5c5ffccbe0c
  | 1 => 0x7f0000fff00070f000fc0fc04ccc00c38e3c
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffff6fb757f7ffff27a306f5fffefd5dfd9f00009048a808
  | 1 => 0xfffff8fff90affffc6fe0fe0ffffb7ebaefd
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 5, 0 => 0x1ac21758d16
  | 6, 0 => 0x6b195
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 5, 0 => 0x9d9e33b45f94f989
  | 6, 0 => 0x6e36df31
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xa379c3906e36df3134e45f1a1f0d957d
  | 5, 0 => 0xe1a9b55fd9f01a0cd5c24391ced77ad1cea8fbaac5fe1a8b9c91d35874f301ce6fd9919e6e36df316837f3a54ee978ae4d274bbe41e02d5c41c34caa3f6fdc452905bdc3287738e2267629301d3a4f3c14f34bf00e7a99d90cfaff9b0668a013
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x14
  | 5, 0 => 0x8042060b68011241b
  | _, _ => 0
def widthAt : Nat → Nat
  | 5 => 22
  | 6 => 19
  | _ => 0
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 4
  | 5 => 24
  | _ => 0
def facts : List SliceFact := [(Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 5), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 5), (Restriction0.dom, Restriction0.roots, Restriction0.goal, 4), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 7, 3, 120, widthAt, 3, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xcccc0000cccc0000cccc0000cccc, 14)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction0.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 7 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 7 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 7 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 2 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → dat.check 5 i = true := z5_0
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
end Restriction21
namespace Restriction22
def dom : Nat := 0xff00ff0000000000ff00ff00000000
def goal : Nat := 0xea00880000000000c8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f0, 28)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction21.lower
end Restriction22
namespace Restriction23
def dom : Nat := 0xa0a0a0a000000000a0a0a0a00000000
def goal : Nat := 0xa0a0a08000000000a080a0000000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f0, 28)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction23
namespace Restriction24
def dom : Nat := 0xf0f0f0f000000000f0f0f0f00000000
def goal : Nat := 0xa0a0a08000000000a080a0000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(13344406542812168665394392702260346880, 40, 41)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction23.lower)
end Restriction24
namespace Restriction25
def dom : Nat := 0xffff000000000000ffff00000000
def goal : Nat := 0xea88000000000000ea0000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4886793063879824343034704439541760, 42, 46)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Restriction25
namespace Restriction26
def dom : Nat := 0xffffffff000000000000000000000000
def goal : Nat := 0xeaeaea88000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(320265757027492047952103783377152245760, 106, 110)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction18.lower)
end Restriction26
namespace Restriction27
def dom : Nat := 0xcc00cc0000000000cc00cc00000000
def goal : Nat := 0xc800880000000000c8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f0, 28)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction20.lower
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
    (by decide +kernel) (by decide +kernel) Restriction27.lower)
end Restriction28
namespace Restriction29
def dom : Nat := 0xff00000000000000ff000000000000
def goal : Nat := 0xea00000000000000c8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc, 14), (0xf0f0f0f000000000f0f0f0f0, 28)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction20.lower
end Restriction29
namespace Restriction30
def dom : Nat := 0xffff000000000000ffff000000000000
def goal : Nat := 0xeaea000000000000eac8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953138925153547608845486851159490560, 49, 57)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction29.lower)
end Restriction30
namespace Restriction31
def dom : Nat := 0xf0f0f0f000000000
def goal : Nat := 0xe0c0e00000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f0f0f000000000f0f0f0f0, 28), (0xff00ff00ff00ff00, 56), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction20.lower
end Restriction31
namespace Restriction32
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeac8ea0000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(17361641477096079360, 42, 46)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction31.lower)
end Restriction32
namespace Restriction33
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeaeaea8800000000eac8ea0000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (33, 41), (35, 43), (35, 51), (35, 99), (37, 45), (38, 46), (38, 54), (39, 47), (39, 55), (39, 103), (40, 41), (42, 43),
  (42, 46), (44, 45), (44, 46), (49, 51), (49, 57), (49, 113), (50, 51), (50, 54), (52, 54), (53, 55), (53, 61), (53, 117),
  (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (97, 99), (97, 105), (97, 113), (98, 99), (101, 103), (101, 109), (101, 117),
  (102, 103), (102, 110), (102, 118), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110), (112, 113), (114, 115), (114, 118), (116, 117),
  (116, 118), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126), (32, 41), (32, 43), (32, 45), (32, 46), (32, 47), (32, 51),
  (32, 54), (32, 55), (32, 57), (32, 59), (32, 61), (32, 62), (32, 99), (32, 103), (32, 105), (32, 107), (32, 109), (32, 110),
  (32, 113), (32, 115), (32, 117), (32, 118), (32, 121), (32, 123), (32, 125), (32, 126), (33, 127), (35, 127), (37, 127), (38, 127),
  (39, 127), (40, 127), (42, 127), (44, 127), (49, 127), (50, 127), (52, 127), (53, 127), (56, 127), (58, 127), (60, 127), (97, 127),
  (98, 127), (101, 127), (102, 127), (104, 127), (106, 127), (108, 127), (112, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127),
  (32, 127)]
def dictW : Nat → Nat
  | 0 => 0xaaaa888800000000aaaa88880000000088888888000000008888888800000000777777770000000077777777000000005555555500000000ffffffff0000000055555555000000005555555500000000333333330000000033333333000000000000ffff000000000000ffff000000000000000000000000ffffffff00000000
  | 1 => 0xff00ff0000000000ff00ff0000000000f0f0f0f000000000f0f0f0f000000000eeeeeeee00000000cccccccc00000000cccccccc00000000cccccccc00000000cccccccc000000000000000000000000c0c0c0c000000000c0c0c0c000000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa000000000000000000000000
  | 2 => 0xffffffff000000000000000000000000ffffcccc00000000ffffcccc00000000ffffcccc000000000000000000000000ffffaaaa00000000ffff000000000000ffff000000000000ffff000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xffebb747ffffffffff88f8e3e306dab7697ffffffce723be7cf904607f01ffffffff801fffc000ffff0007fffffffffc000001fffffff
  | 1 => 0x4890000000000000071c1c70000004800000000000000000e3bfffffdbfffffffffffffffff8e3ffd7ffffffffffffff11fffffff
  | 2 => 0x24a80000000000631b880000000001000600000000001c000000f80005122e00000000001dc1c7073e002800000000000000ee0000000
  | 3 => 0x71c38700000001f07c00f803e0024993270000000c631f863c18fc092f44b400000018c6ffcc1837dc495225a0000000c6371060c1bee
  | 4 => 0x7eabfad0000001ff9b88fffcdf73f540000000000ffcdc400000001f85fe000000007fe01dffff0000fc07f000000003ff0001fff8000
  | 5 => 0xfff80000000003fffffe0000000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x44410914a5300a0c2830000000015545054a5233270c9044000000001f80f801f6ec000fd7600000000003ffc000001f7dfdf7
  | 1 => 0xfffffffbb96f64b588dd5f3c5c77ffffffc88b2b210844c88922e380000001bba6a6f7bdd9bbb6e8e200000008883ffe94a601f7dfdf7
  | 2 => 0xfffffffd5560016b5b9900001047ffffffe2228d8a529c850e14f83ffffffeeefbdbad6b3fd7cf5f3ffffffff777c0016b59fe0820208
  | 3 => 0xffffffff879e3ff07d22fa0be59ffffffff332cdce739f873e1cfc3ffffffffffd7d7fffffed7db7ddfffffffaaaebead6b73363cdbee
  | 4 => 0xfffffffffd7ff5ffdbddfffedf77ffffffffeb000ffedee82080823ffffffffefff07febbfffff0699fffffffff03f83ff0489fff8144
  | 5 => 0x1ffffffffffc003fffffe0820208
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 6, 0 => 0xa41ee624ee083dcc4918147b1490b028f7244160520f5244d07b9ac4a1c147b9830b01ee62501604a0f7312c0a41ee189a0f7312813820f7250269c1ee6250f483d8b525e307b9894381ee624206a41ee624ae083d8a4818107b92203020f730606
  | 7, 0 => 0x83dcc4a1a907b98b4b820f731206a41ee624cf483dcc4a1c147b9890b02907b1496a41ee6244e0a41ee489a9383dcc4b82907b9836
  | 8, 0 => 0x2907b9896
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 6, 0 => 0xf4033348b1aa7998a6989273a03bdded91b5d34b8462aa40830b2e7d786a1613724b77a56e286f556665e85f638756eb60fc85bc60d164675ad439c9456a31b4384f1a1536e427123087728c1356c31c
  | 7, 0 => 0xfb22b802f21010f8c822d3a3bb08db1d900c449e37d73f042951346225d3115022f47fdc2069aead05c3d06c
  | 8, 0 => 0xba8fe0f3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0xfc39b82efb22b802edb2ef3de10ccb14d69955a2d5148e78ba8fe0f3ba41f75c8d302ab36b237d9d469aad9b3ea6ad142ac8b1f2295134621f333e841eae7132192713b218f8fa0e01e0729a
  | 6, 0 => 0x526f80ab525ae5e251a3f4524fdaeea44ef243c04ece9cde4c0889d54a4d7fcd49cf3cfa49cb1aa947e3bb8e469406344656a77b45ebbf7243cfd33142cdaa0f40de6bcb3f6b10213ed117bf3dbac08a3c2406903ac6b4b336e143ad356b34db3303322332f6e0b032a2e8072bb750ad2a9844b929ca2e8c27ebe45626eb9d1826e501e025e7e06725d311502457cff41f53654d1ec982561beaf0e21af485f51a4162ba1a3f1ecd19e6760919c0536119b53f2e16619dd21640d4dc149f2daf11c80ed311aac32310a29b5f0f6349030ddb68fc0c2674fa0b9f192908b2c74d07512f350735044106076f9505ee353c056597f303afae04009e74c4002688e5
  | 6, 1 => 0xa7100393a6f508d7a6ac874aa2a10d4ea1c485929d9f374e9c7209999c6eeb299c461ce59bb856859bae2c8b9a175040997e207598581aeb97ec1d2797545e3a96fbfc8f965dab8c95e4b1629595dff6949464bf9481b769947e0912940c3b5591f9ee3e8f5811138f2b021c8f035d578eaeb0268764108c8726dd4386233d45858630b384f87f427f297c2d7e9303417e096b0479af204d748523db74335c537376a7f2717e7eb96ec621686ec4727e6ab693a769e40b7169bda0c7696f06ca68cd802f67d80233667ab776645b7a9462f87417623760ab61f8ccbd5f7a51055d9025e65d6416735d0c603f5c9bbf915c677a0d5a10ee625757b4535486587a
  | 6, 2 => 0xfce65652fcc18ecffba41a77fb9bb22cfb644412fa7fd3a4fa41586cfa224746f8856852f7e200b3f743b5d2f5ac69d1f4c6c3cff4b8e4a3f4b01ad2f3b9d2b1f3760d3cf22e46bff1e2c537f124e8edf09b05f6efb0c7a3ef4fb54becd2362fecc4e41ceb1b9e20e8332172e77882a0e7590d47e04d4070df88ee07dc4b2d94db508944da9f96bed923722bd8b2f9c3d825455fd7e73549d7d8f335d5238537d21f05dbd1a71e7fcf963466cf71edf8cbcdb3aeca749945ca56ebf2c9b38453c845cca0c77ded71c65f46eec58b5651c440b303c3c45c56bf25da50becec5fdbe6b4667ba8fe0f3b2022089b1debafeaffea9a2ad20182ea807134ba7a04a63
  | 6, 3 => 0xffd59adfffc4e7c6fecd980d
  | 7, 0 => 0xf43720a8d92d7c52d922681fd40c56a0d00fc450cd4891edc81ff03ec00b9db5bb114368ba8fe0f3b09211deb0082ee7a7a04a63a6e5ab919abdb23597461c26911447708edf16e989c414e38920ad4486eb166284f87f4267743c3c666231c8620e363f5d0c603f5bdc141a5bb345d659847931550308e733a0854432e3d0e3292ac9b8283aa92016c4dd440f481795004b94bc
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x200000002001001030000000c000000180080080000000000000000a000000200080081d40c52000000000f503148040000000000000050000000000000020000000100000006
  | 6, 0 => 0x2002020000002000000000000000800000004000000040000002000121010000c202000000200042080800000080000000a000000100000003000841010000000a000084040000002800000020000000a00000008000000300000005000000040000000c00000040000000400000002000000140080080800000050000000e000000000000003000121010000000a000000180042080800000020000000e00000004000000200000005002002020000001400000018010010100000002001004040000002000000060000000a0003840000000010000000400000000000000200042081800000000000000c00000010000000280104101
  | 6, 1 => 0xa0040040400000018000000500000004000000100009080000000050000000a000000200000003000000040000000e0000001400000028000000000108202001004000000000000000050000000c0000000000090808000e10100000002000000140000003000000020000000a00100404000000400000002001082020000000c000308080000003001082060000000800000028000000500000008000384040000002000000050000000800000014000000280012100002002020000001000800800000000500108202000000080001080800061010000000c000000140000002000061010020020200314404008008080000005
  | 6, 2 => 0xc20000000010000000280000005000000100000000000000018000610000108202002104040003080000841010000000600314400002008080084103000000040001840400000020000000500200202000000140003080800000050000000e0000000800000028000000500200202000000080000003000000080000000a000000080007080000000050000000c000000140080081800841010000420200000014000000280000005001082080000001400000040000000400108208004004040082080001001030000c200000000140000004000000020020820200000000000000380000008000000060000000c000000280000005
  | 6, 3 => 0x14000000300000005
  | 7, 0 => 0x1000000000000000400000008000000400000000000000100000000000000000000000000000004000000080000005000000000000000000000018000000500000000000000040000000800000010000000600000000000000080000000000000080000000000000028000000400000006000000000000000000000010000000200000004000000180000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 6 => 39
  | 7 => 39
  | 8 => 34
  | _ => 0
def NN : Nat → Nat
  | 6 => 20
  | 7 => 11
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 19
  | 6 => 195
  | 7 => 37
  | _ => 0
def facts : List SliceFact := [(Restriction19.dom, Restriction19.roots, Restriction19.goal, 7), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 7), (Restriction24.dom, Restriction24.roots, Restriction24.goal, 6), (Restriction25.dom, Restriction25.roots, Restriction25.goal, 6), (Restriction26.dom, Restriction26.roots, Restriction26.goal, 6), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 5), (Restriction28.dom, Restriction28.roots, Restriction28.goal, 5), (Restriction30.dom, Restriction30.roots, Restriction30.goal, 5), (Restriction32.dom, Restriction32.roots, Restriction32.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 21, 5, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction25.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction26.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction28.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction30.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction32.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 21 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 9 12 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 21 → dat.tagsOK i = true := (range_split tagChecked_0 tagChecked_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_12 : ∀ i, 12 ≤ i → i < 20 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 8 12 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 20 → dat.check 6 i = true := (range_split z6_0 z6_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 11 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 11 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 11 → dat.check 7 i = true := z7_0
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
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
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
end Restriction33
namespace Restriction34
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal : Nat := 0xea008800aa008800c8000000880000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1246170261097508678281985287001211120, 50, 54)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction21.lower)
end Restriction34
namespace Restriction35
def dom : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def goal : Nat := 0xe0e0e080e0a0e0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (69, 71), (69, 77), (69, 85), (70, 71), (70, 78), (76, 77), (76, 78), (84, 85), (86, 87), (86, 94), (86, 118), (92, 93),
  (92, 94), (101, 103), (101, 109), (101, 117), (102, 103), (102, 110), (102, 118), (108, 109), (108, 110), (116, 117), (116, 118), (124, 125),
  (124, 126), (68, 71), (68, 77), (68, 78), (68, 85), (68, 87), (68, 93), (68, 94), (68, 103), (68, 109), (68, 110), (68, 117),
  (68, 118), (68, 125), (68, 126), (69, 127), (70, 127), (76, 127), (84, 127), (86, 127), (92, 127), (101, 127), (102, 127), (108, 127),
  (116, 127), (124, 127), (68, 127)]
def dictW : Nat → Nat
  | 0 => 0xf080f080f080f0800000000000000000f000f000f000f0000000000000000000e0e0e0e0e0e0e0e00000000000000000c0c0c0c0c0c0c0c00000000000000000a0a0a0a0a0a0a0a00000000000000000808080808080808000000000000000005050505050505050000000000000000030303030303030300000000000000000
  | 1 => 0xf0f0f0f0000000000000000000000000f0f08080f0f080800000000000000000f0f00000f0f000000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x41000001c00e0000000000003efbfffff8ffc7b6fffff8f8e7
  | 1 => 0x52400033030c0a48000660618034c00003f38f8490000070718
  | 2 => 0xf800007ff80018e0000f00fc031c0001e01f80
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfff56ed53d35fffe0488048424002a44ab0b280002a54a8c8a6
  | 1 => 0xfffcfdf36f6f7fff9b366969cbfffffffffffffffd5ab573759
  | 2 => 0x1ffffc07ff9003fffcf9f2dfc6ffff8f1e49f84
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xa8754
  | 4, 0 => 0xa96435a87435a86525
  | 5, 0 => 0xa864306a8643160a86415a8654360a86305a864326
  | 6, 0 => 0xa86435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x43f71c1b
  | 4, 0 => 0x72431e4e6d8d2aaa3c019079
  | 5, 0 => 0xfc932020aba10a59a2f65a5694c07b808f22127c65979f08
  | 6, 0 => 0x483acc68
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xfc965ada87861e4b80283bf07da410305ffadca64ab574b0483acc68
  | 5, 0 => 0xfbba458beed1d317eaade4d7e403a9b6dc494d1dd8e2c93ad5feacd1c7fe7cc6c3975e74c0ae1d98a51df3e59fe7a2538d773b7482a9a13a786484f46af30565623a7b925fd224e9511590aa4eedd875483acc68479d79473df7bb313cf3ae0632b7553f2e9e9e152838d03e1cae48cc16c94ea108b0cb05
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x2760
  | 5, 0 => 0x41dc14dde014013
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
def facts : List SliceFact := [(Restriction16.dom, Restriction16.roots, Restriction16.goal, 5), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 5), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 5), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 128, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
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
end Restriction35
namespace Restriction36
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeaeaea88eaaaea880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(320265757102059730301108577278172856320, 74, 78)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction35.lower)
end Restriction36
namespace Restriction37
def dom : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def goal : Nat := 0xc0c0c080c080c080c0c0c000c080c000
def roots : List Nat := [226854911280625642308916404954512140970, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(255215669472769777312150586777848037376, 6, 14)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Restriction37
namespace Restriction38
def dom : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def goal : Nat := 0xc800880088008800c8000000880000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(996936208878006942625588229600968896, 50, 54)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Restriction38
namespace Restriction39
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
end Restriction39
namespace Restriction40
def dom : Nat := 0xcccccccc00000000cccccccc
def goal : Nat := 0xc888c88800000000c888c800
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(63381562870755778374931316736, 3, 19)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction39.lower)
end Restriction40
namespace Restriction41
def dom : Nat := 0xcccccccc
def goal : Nat := 0xc888c800
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction39.lower
end Restriction41
namespace Restriction42
def dom : Nat := 0xcccccccccccccccc
def goal : Nat := 0xc8c8c800c888c800
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(14757395255531667456, 22, 54)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction41.lower)
end Restriction42
namespace Restriction43
def dom : Nat := 0xcccccccccccccccccccccccccccccccc
def goal : Nat := 0xc8c8c888c888c888c8c8c800c888c800
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (3, 11), (3, 19), (3, 67), (6, 14), (7, 15), (7, 23), (7, 71), (10, 11), (10, 14), (18, 19), (22, 23), (22, 30),
  (22, 54), (26, 27), (26, 30), (35, 43), (35, 51), (35, 99), (38, 46), (38, 54), (39, 47), (39, 55), (39, 103), (42, 43),
  (42, 46), (50, 51), (50, 54), (58, 59), (58, 62), (66, 67), (70, 71), (70, 78), (74, 75), (74, 78), (82, 83), (86, 87),
  (86, 94), (86, 118), (90, 91), (90, 94), (98, 99), (102, 103), (102, 110), (102, 118), (106, 107), (106, 110), (114, 115), (114, 118),
  (122, 123), (122, 126), (2, 11), (2, 14), (2, 15), (2, 19), (2, 23), (2, 27), (2, 30), (2, 43), (2, 46), (2, 47),
  (2, 51), (2, 54), (2, 55), (2, 59), (2, 62), (2, 67), (2, 71), (2, 75), (2, 78), (2, 83), (2, 87), (2, 91),
  (2, 94), (2, 99), (2, 103), (2, 107), (2, 110), (2, 115), (2, 118), (2, 123), (2, 126), (3, 127), (6, 127), (7, 127),
  (10, 127), (18, 127), (22, 127), (26, 127), (35, 127), (38, 127), (39, 127), (42, 127), (50, 127), (58, 127), (66, 127), (70, 127),
  (74, 127), (82, 127), (86, 127), (90, 127), (98, 127), (102, 127), (106, 127), (114, 127), (122, 127), (2, 127)]
def dictW : Nat → Nat
  | 0 => 0xcccccccccccccccc0000000000000000cccccccc00000000cccccccc00000000cccc0000cccc0000cccc0000cccc0000cc00cc00cc00cc00cc00cc00cc00cc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c088888888888888888888888888888888
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x638c3800000000f03f07801f8014928900000000330c31980618009219300000000038e301f071e000050a00000000000000738077
  | 1 => 0x7ff00000000000fffff80000001f03f0000000003ff001fff8000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffffff8787c78f23f078a5f88bffffff99998f9f34d39994e999ffffffd5555b56abaeb55f175e3fffffeaeeedaf5534d6af3a6f7
  | 1 => 0xffffffffff8000fffff81080113fffffffe01fe03ff201fff9000
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 6, 0 => 0x2c6886
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 6, 0 => 0xf6deb6b
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0xfe9be8b1ecbd2b39e945952aaaae96d78734ecb76154692425d115ab0f6deb6b0f26f03e0e78771f
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x50b229
  | _, _ => 0
def widthAt : Nat → Nat
  | 6 => 22
  | _ => 0
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 10
  | _ => 0
def facts : List SliceFact := [(Restriction37.dom, Restriction37.roots, Restriction37.goal, 5), (Restriction38.dom, Restriction38.roots, Restriction38.goal, 5), (Restriction40.dom, Restriction40.roots, Restriction40.goal, 5), (Restriction28.dom, Restriction28.roots, Restriction28.goal, 5), (Restriction42.dom, Restriction42.roots, Restriction42.goal, 5), (Restriction39.dom, Restriction39.roots, Restriction39.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 6, 3, 128, widthAt, 3, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction37.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction38.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction40.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction28.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction42.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction39.lower⟩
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
end Restriction43
namespace Restriction44
def dom : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def goal : Nat := 0xe0e00000e0a00000e0c00000e0800000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320260870234428168145122390149808783360, 22, 54)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction44
namespace Restriction45
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeaea0000eaaa0000eac80000ea880000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320260870308994712698952717649727979520, 26, 30)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction44.lower)
end Restriction45
namespace Restriction46
def dom : Nat := 0xf0f00000f0f00000
def goal : Nat := 0xe0c00000e0800000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction6.lower
end Restriction46
namespace Restriction47
def dom : Nat := 0xf0f0f0f0f0f0f0f0
def goal : Nat := 0xe0c0e000e080e000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17361376567555522560, 7, 23)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction46.lower)
end Restriction47
namespace Restriction48
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeac8ea00ea88ea00
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17361641481138401520, 10, 14)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction47.lower)
end Restriction48
namespace Restriction49
def dom : Nat := 0xa000a00000000000a000a
def goal : Nat := 0xa00080000000000080000
def roots : List Nat := [272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (3, 19), (3, 67), (17, 19), (17, 81), (65, 67), (65, 81), (1, 19), (1, 67), (1, 81), (3, 83), (17, 83), (65, 83),
  (1, 83)]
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
end Restriction49
namespace Restriction50
def dom : Nat := 0xa0a0a0a000000000a0a0a0a
def goal : Nat := 0xa0a0a08000000000a080a00
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3094897321878279383867722240, 1, 9)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction49.lower)
end Restriction50
namespace Restriction51
def dom : Nat := 0xf0f0f0f000000000f0f0f0f
def goal : Nat := 0xa0a0a08000000000a080a00
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3106986764541866412710955530, 8, 9)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction50.lower)
end Restriction51
namespace Restriction52
def dom : Nat := 0xffff000000000000ffff
def goal : Nat := 0xea88000000000000ea00
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1137795174466405143736560, 10, 14)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction52
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaeaea88eaaaea88eac8ea00ea88ea00
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 9), (3, 11), (3, 19), (3, 67), (5, 13), (6, 14), (7, 15), (7, 23), (7, 71), (8, 9), (10, 11), (10, 14),
  (12, 13), (12, 14), (17, 19), (17, 25), (17, 81), (18, 19), (21, 23), (21, 29), (21, 85), (22, 23), (22, 30), (22, 54),
  (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 41), (35, 43), (35, 51), (35, 99), (37, 45), (38, 46), (38, 54),
  (39, 47), (39, 55), (39, 103), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 57), (49, 113), (50, 51),
  (50, 54), (52, 54), (53, 55), (53, 61), (53, 117), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (65, 67), (65, 73),
  (65, 81), (66, 67), (69, 71), (69, 77), (69, 85), (70, 71), (70, 78), (72, 73), (74, 75), (74, 78), (76, 77), (76, 78),
  (80, 81), (82, 83), (84, 85), (86, 87), (86, 94), (86, 118), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (97, 99),
  (97, 105), (97, 113), (98, 99), (101, 103), (101, 109), (101, 117), (102, 103), (102, 110), (102, 118), (104, 105), (106, 107), (106, 110),
  (108, 109), (108, 110), (112, 113), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126),
  (0, 9), (0, 11), (0, 13), (0, 14), (0, 15), (0, 19), (0, 23), (0, 25), (0, 27), (0, 29), (0, 30), (0, 41),
  (0, 43), (0, 45), (0, 46), (0, 47), (0, 51), (0, 54), (0, 55), (0, 57), (0, 59), (0, 61), (0, 62), (0, 67),
  (0, 71), (0, 73), (0, 75), (0, 77), (0, 78), (0, 81), (0, 83), (0, 85), (0, 87), (0, 89), (0, 91), (0, 93),
  (0, 94), (0, 99), (0, 103), (0, 105), (0, 107), (0, 109), (0, 110), (0, 113), (0, 115), (0, 117), (0, 118), (0, 121),
  (0, 123), (0, 125), (0, 126), (1, 127), (3, 127), (5, 127), (6, 127), (7, 127), (8, 127), (10, 127), (12, 127), (17, 127),
  (18, 127), (21, 127), (22, 127), (24, 127), (26, 127), (28, 127), (33, 127), (35, 127), (37, 127), (38, 127), (39, 127), (40, 127),
  (42, 127), (44, 127), (49, 127), (50, 127), (52, 127), (53, 127), (56, 127), (58, 127), (60, 127), (65, 127), (66, 127), (69, 127),
  (70, 127), (72, 127), (74, 127), (76, 127), (80, 127), (82, 127), (84, 127), (86, 127), (88, 127), (90, 127), (92, 127), (97, 127),
  (98, 127), (101, 127), (102, 127), (104, 127), (106, 127), (108, 127), (112, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127),
  (0, 127)]
def dictW : Nat → Nat
  | 0 => 0x3f003f003f003f003f003f003f003f003300ff003300ff003300ff003300ff003300330033003300ff00ff00ff00ff0000ffff0000ffff0000ffff0000ffff000000ff000000ff00ff00ff00ff00ff000000ff000000ff000000ff000000ff00000000ffffffff00000000ffffffff0000000000000000ffffffffffffffff
  | 1 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000ff000000ff000000ff000000ff000000ee00ee00ee00ee00ee00ee00ee00ee0088008800880088008800880088008800770077007700770077007700770077005500ff005500ff005500ff005500ff005500550055005500ff00ff00ff00ff
  | 2 => 0x505050505050505050505050505050503f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3377337733773377337733773377337733337777333377773333777733337777333333ff333333ff333333ff333333ff333333333333333333333333333333330f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 3 => 0x66666666666666666666666666666666626262626262626262626262626262625577557755775577557755775577557755557777555577775555777755557777555555ff555555ff555555ff555555ff5555555555555555ffffffffffffffff555555555555555555ff55ff55ff55ff55555555555555555555555555555555
  | 4 => 0x8888888888888888888800008888000088888888888888888800880088008800888888888888888800000000000000008888880088888800888888008888880088880000888800008888000088880000880088008800880088008800880088007777777777777777777777777777777770707070707070707070707070707070
  | 5 => 0xaaaa0000aaaa0000aa000000aa000000aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa00aa00aa00aa00aa88aa00aa88aa00aa88aa00aa88aa00aa22aa22aa22aa22aa22aa22aa22aa22aa00aa00aa00aa00aaaaaaaaaaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa0088888888888888888888888888888888
  | 6 => 0xaaaaaaaaaaaaaaaa0000000000000000aaaaaa88aaaaaa88aa00aa00aa00aa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aa00aa00aa00aa00aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aa008800aa008800aaaa8888aaaa88880000000000000000aaaa0000aaaa0000aaaa0000aaaa0000
  | 7 => 0xc0c0c000c0c0c000c0c0c000c0c0c000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb3333333333333333bbbbbbbbbbbbbbbb0000000000000000bbbb3333bbbb3333bbbb3333bbbb3333aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa88aa00aa88aa00aaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 8 => 0xcc44cc44cc44cc44cc44cc44cc44cc44cc00cc00cc00cc00cc00cc00cc00cc00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c0c8c0c8c0c8c0c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0c8c8c888c8c8c888c8c8c888c8c8c888c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000c000c0c0c0c0c000c000
  | 9 => 0xcccccc00cc00cc00cccccc00cc00cc00cccccc0000000000cccccc0000000000cccc8888cccc8888cccc8888cccc8888cccc8888cccc8888cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cc88cc88cc88cc88cc88cc88cc88cc88cc88cc88cc88cc88cc00cc00cc00cc00cc88cc00cc88cc00cc88cc00cc88cc00
  | 10 => 0xcccccccccc00cc00cccccccccc00cc00cccccccc88888888cccccccc88888888cccccccc88888888cccccccc00000000cccccccc00000000cccccccc00000000cccccc88cccccc88cccccc00cccccc00cccccc00cccccc00cccccc00cccccc00cccccc00cccccc00cc00cc00cc00cc00cccccc00cc88cc00cccccc00cc88cc00
  | 11 => 0xdddddddddddddddddddddddddddddddddddddddddddddddd5555555555555555dddd5555dddd5555dddd5555dddd5555cccccccccccccccccccccccccccccccccccccccccccccccccccc0000cccc0000cccccccccccccccc0000000000000000cccccccccc88cc88cccccccccc88cc88cccccccccc88cc88cccccccccc00cc00
  | 12 => 0xeaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0eaeaeaeaea00ea00c0c0c0c0c000c000eaeaeac0eaeaeac0eaeaeac0eaeaeac0eaeaea00eaeaea00eaeaea00eaeaea00eaeac0c0eaeac0c0eaeac0c0eaeac0c0eaeac0c0ea00c000eaeac0c0ea00c000eac8eac8eac8eac8eac8eac8eac8eac8e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 13 => 0xeeeecc00eeaacc00eeeecc00eeaacc00eeeeaaaaeeeeaaaaeeccaa00eeccaa00eeeeaaaaeeeeaaaacccc0000cccc0000eeee0000eeee0000eeee0000eeee0000eeee0000eeee0000eecc0000eecc0000eeee0000eeee0000cccc0000cccc0000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeac0eac0eac0eac0
  | 14 => 0xeeeeeeeeeeeeeeee0000000000000000eeeeeeeeaaaaaaaacccccccc00000000eeeeeeaaeeeeeeaacccccc00cccccc00eeeeeeaaeeaaeeaacccccc00cc00cc00eeeeee00eeeeee00eeeeee00eeeeee00eeeeee00eeeeee00cccccc00cccccc00eeeecccceeeecccceecccccceecccccceeeecccceeeeccccaaaa0000aaaa0000
  | 15 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f000f0c0f000f0c0f000f0c0f000f000f000f000f000f000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecceecceecceecceeeeeeeeeeeeeeeeee00ee00ee00ee00eeeeeeeeeeeeeeeecccccccccccccccc
  | 16 => 0xf3f3f333f3f3f333f3f3f333f3f3f333f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f0a0f000f0f0f0f0f0a0f000f0f0f0f0f080f080f0f0f0f0f080f080f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f000000000f0f0f0f000000000f0f0f000f0f0f000f0f0f000f0f0f000
  | 17 => 0xfafac8c8fafac8c8f0f0c0c0f0f0c0c0faf8faf8faf8faf8faf8faf8faf8faf8fac8fac8fac8fac8fac8fac8fac8fac8fac8fac8fac8fac8f0c0f0c0f0c0f0c0f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f888888888f8f8f8f888888888f8f8f888f8f8f888f8f8f888f8f8f888f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3
  | 18 => 0xfafafaf0fafafaf0fafafaf0fafafaf0fafafaaafafafaaafafafaaafafafaaafafafaaafafafaaaf0f0f000f0f0f000fafafa00fafafa00fafafa00fafafa00fafafa00fafafa00f0f0f000f0f0f000fafaf8f8fafaf8f8fafaf8f8fafaf8f8fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafac8c8fafac8c8fafac8c8fafac8c8
  | 19 => 0xfcfcfcccfcfcfcccfcfcfcccfcfcfcccfafafafafafafafafafafafafafafafafafafafafafafafafaf0faf0faf0faf0fafafafafafafafaf0f0f0f0f0f0f0f0fafafafafaaafaaafafafafafa00fa00fafafafafaaafaaaf0f0f0f0f000f000fafafafaaaaaaaaaf0f0f0f000000000fafafafa00000000f0f0f0f000000000
  | 20 => 0xff55ff55ff55ff55ff55ff55ff55ff55ff33ff33ff33ff33ff33ff33ff33ff33ff00ffffff00ffffff00ffffff00ffffff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000ff000000ff000000ff000000ff000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 21 => 0xffaa0000ffaa0000ff000000ff000000ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff00ff88ff00ff88ff88ff88ff88ff00ff00ff00ff00ff88ff88ff88ff888888888888888888ff88ff00ff88ff00ff88ff00ff88ff00ff888888ff888888ff888888ff888888ff77ff77ff77ff77ff77ff77ff77ff77
  | 22 => 0xffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaffaaffaa0000000000000000ffaaff88ffaaff88ffaaff88ffaaff88ffaaff88ffaaff88ff00ff00ff00ff00ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ff00ff00ff00ff00ffaacc88ffaacc88ffaacc88ffaacc88ffaacc88ffaacc88ff00cc00ff00cc00
  | 23 => 0xffccffccaa88aa88ffccffccaa88aa88ffccffccaa88aa88ffccffcc00000000ffccff88ffccff88ffccff88ffccff88ffccff00ffccff00ffccff00ffccff00ffccff00ff00ff00ffccff00ff00ff00ffccaa88ffccaa88ffccaa88ffccaa88ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaaffaaffaaffaa
  | 24 => 0xffeeffaaffeeffaacccc0000cccc0000ffeeff00ffeeff00ffeeff00ffeeff00ffeeff00ffeeff00ffccff00ffccff00ffee0000ffee0000ffcc0000ffcc0000ffccffccffccffccffccffccffccffccffccffccffccffccff00ff00ff00ff00ffccffccff88ff88ffccffccff00ff00ffccffccff00ff00ffccffccff00ff00
  | 25 => 0xffff000088880000ffff000088880000ffff000000000000ffff000000000000fffafffafffafffafff0fff0fff0fff0fffafffaffaaffaafff0fff0ff00ff00ffeeffeeffeeffeeffccffccffccffccffeeffeeffeeffeeff00ff00ff00ff00ffeeffeeffaaffaaffccffccff00ff00ffeeffaaffeeffaaffccff00ffccff00
  | 26 => 0xffff3333ffff3333ffff3333ffff3333ffff3333ffff33333333333333333333ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000000000000000ffff0000ffaa0000ffff0000ff000000ffff0000ff000000ffff0000ff000000ffff0000aaaa0000ffff0000aaaa0000ffff0000aaaa0000ffff000000000000
  | 27 => 0xffff8888ffff8888ffff8800ffff8800ffff8888ffff8888ffff0000ffff0000ffff8888ffff88888888888888888888ffff8888ffff88880000000000000000ffff888888888888ffff888888888888ffff8800ffff8800ffff8800ffff8800ffff5555ffff5555ffff5555ffff5555ffff5555ffff55555555555555555555
  | 28 => 0xffffaaaaffffaaaaffff0000ffff0000ffffaaaaffffaaaaff00aa00ff00aa00ffffaaaaffffaaaa0000000000000000ffffaaaaaaaaaaaaffffaa00aa00aa00ffffaaaaaaaaaaaaffff000000000000ffffaa88aa88aa88ffffaa88aa88aa88ffffaa00aaaaaa00ffffaa00aaaaaa00ffff8888ffff8888ffff8888ffff8888
  | 29 => 0xffffccccffffccccff00cc00ff00cc00ffffccccffffcccc0000000000000000ffffcc88ffffcc88ffffcc00ffffcc00ffffcc00ffffcc00ffffcc00ffffcc00ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0c0c0c0c0c0c0c0c0ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaa00ffffaa00
  | 30 => 0xffffff00ffaaff00ffffff00ffaaff00ffffff00ffaaff00ffffff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00ffffff00aaaaaa00ffffff00aaaaaa00ffffff00aaaaaa00ffffff0000000000ffffff0000000000ffffff0000000000ffffddddffffdddd5555555555555555ffffccccffffccccffffccccffffcccc
  | 31 => 0xffffffaaffaaffaaffffff00ff00ff00ffffffaaaaaaaaaaffffff0000000000ffffff88ff88ff88ffffff88ff88ff88ffffff8888888888ffffff8888888888ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffffff00ffffff00ff00ff00ff00ff00ffffff00ffffff000000000000000000
  | 32 => 0xffffffff88880000ffffffff88880000ffffffff88008800ffffffff88008800ffffffff33333333ffffffff33333333ffffffff0000ffffffffffff0000ffffffffffff00000000ffffffff00000000ffffffccffffffccff00ff00ff00ff00ffffffaaffffffaaffffff00ffffff00ffffffaaffffffaaff00ff00ff00ff00
  | 33 => 0xffffffffaaaaaaaaffffffffaa00aa00ffffffffaaaaaaaaffffffff00000000ffffffffaaaaaa00ffffffffaaaaaa00ffffffffaaaa8888ffffffffaaaa8888ffffffffaaaa0000ffffffffaaaa0000ffffffffaa88aa88ffffffffaa88aa88ffffffff88888888ffffffff88888888ffffffff88888888ffffffff00000000
  | 34 => 0xffffffffff88ff88ffffffffff88ff88ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffffff000000ffffffffff000000ffffffffccccccccffffffffccccccccffffffffcc88cc88ffffffffcc00cc00ffffffffcc00cc00ffffffffcc00cc00ffffffffaaaaaaaaffffffffaaaaaaaa
  | 35 => 0xffffffffffffffff8888000088880000ffffffffffffffff8800880088008800ffffffffffffffff5555555555555555ffffffffffffffff0000000000000000ffffffffffaaffaaffffffffff00ff00ffffffffffaaff00ffffffffffaaff00ffffffffffaaff00ffffffffff00ff00ffffffffffaa0000ffffffffff000000
  | 36 => 0xffffffffffffffffff55ff55ff55ff55ffffffffffffffffff00ff00ff00ff00ffffffffffffffffff000000ff000000ffffffffffffffffccccccccccccccccffffffffffffffffcccccc00cccccc00ffffffffffffffffcccc0000cccc0000ffffffffffffffffcc00cc00cc00cc00ffffffffffffffff8888888888888888
  | 37 => 0xffffffffffffffffffff0000ffff0000ffffffffffffffffffccff00ffccff00
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x803c00f1e3e3c7fffffffffffff8000ffc0003fe0ff83ff07fe0ffc01e007801f003fffffffffffffc0007fe0001ff00001ff800007fe000fffc0007fffffffffffffffe000000ffffff80000003fffffff0000001ffffffffffffffffffff0000000000003ffffffffffffff
  | 1 => 0x8e1c3871e0e1c1fffffffffffff83e01fc0380fe0ff801f00fe00fc51e1478d1f0a3fffffffffffffc1907fe0141ff079c1ff807707fe2850a1478f8f1fffffffffffffe0c807700a03b83fe0ffc1ff83ff03f80fe03fc07ffffffffffffff003fff800fffc000fffe0003fff
  | 2 => 0x2400480000000000000000000000000000038e00000e7471e3c78f0d1e1bffffffffffffc1f07fe0fc1ff07fc03883ff00c638f1e3c30f8a1fffffffffffffe0f83ff07e0ff80700ffc1c403ff1c50f143c7c78ffffffffffffff07c1c403f06201ff07fe0ffc1ff
  | 3 => 0x8e3c78f1e3e3c7fffffffffffff83e0ffc1f83fe0ff83ff07fe0ff871e3c78000000000000000000001f07fe0fc1ff0000000000000003801e007800f0000000000000000f800007e00003fe00001ff80000878a1e2c7c78f80000000000000181ff83a07fc1df07fe0ffc1ff
  | 4 => 0xdb7eadfbb7f56ffffffffffffffe739fff22e7ff9f3e7ffc8ef9ffedab56adda5ab4bfffffffffffff39c8ef917277cf9f208e477c846dbf66fd9bfb37fffffffffffffe739fff3867ff9c3e7ffce079fff6d9b366cd8d9b1fffffffffffff39ce079c3383ce1f381e703ce0f
  | 5 => 0x4922648891122200000000000006318e031e63018106060c7018107fefdfbffe7efcfffffffffffffffff8fff1fe7fffffe0ffc7ff87f7dfbf7efd6dfadfffffffffffff9fe7ffcff9ffe7ff91c73ffe463b7fd5ff77b6af6fffffffffffffce7fffe45ffff3e7f8e391dfe31
  | 6 => 0xfffffffedffebffffffffffffffffffffffffffff1c7fffff11ffffff5ffd7ffffffffffffffffffffffff11ffff88fffffffffffffffffaffebffffffffffffffffffffffff88ffffc47ffffffffffffffffd7ff5dba3d747ffffffffffffffffc47fffe23e38f8c1fe23e20
  | 7 => 0x24bd52f569abd3400000000000018c6ffcdd1bfe6ef987137fe618801a206890d1a1a00000000000000007ee0e01f7071c03883f700c7fffffffff6ffedffffffffffffffffffffffffffffff1c7ffffc63fffffffdbb7d76ffffffffffffffffffffffffffe38f8e3fe23e31
  | 8 => 0x3fffffffff6ffedffffffffffffffffffffffffffffff1c7ffffc629264c9932326460000000000000c631f863cc7c31e0c0e18fc3030
  | 9 => 0x0
  | 10 => 0x14005120a141400000000000000001dc0000ee0e3801100ee008800000009170a2e0000000000000000000000000071c1cf8077077c0000000000000000000000000000000000000000000000000000000000000004800900000000000000000000000000000071c00001ce
  | 11 => 0x120024000000000000000000000000000001c700000738000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 12 => 0x1224144800000000000000000000000000e3838e00ee0e7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400280000000000000000000000000001c7000001dc000
  | 13 => 0x140050000000000000000000000001dc0000ee000000000000000000000000000000000000000000000000000000000000000000000000000048005000000000000000000000000000038e000003b8000000000000000000000000000000000000000000000000000000000
  | 14 => 0xdb56ad5bb4b5697ffffffffffffe7391df22e4ef9f3e411c8ef908800a00289170a2e00000000000000000ee000077071c1cf8077077c00500140000000000000000000000007700003b800000000000000002800a0000000000000000000000003b80001dc00000000000000
  | 15 => 0x4000000200000000000000000000001c0000000000007000006dab56addb7ab6ffffffffffffff39c8ef917277cf9f3cfe477cf7f6d5ab56ed2d5a5fffffffffffff9ce477c8b93be7cf904723be422b6ad5aa00000000000000000000ce723be45c9dc00000000000000
  | 16 => 0x20408003020600000000000000000e001c030000003e007000f000002000012102400000000000000000000e000000001c703800738008102000c081800000000000000003800700c000000f801c003c00040000006000000000000000000001c0000000000007c00000000
  | 17 => 0x24a952a4490a92000000000000018c6e20dd1b1060c186037106101040810204040800000000000000c03000600c003000c0018003000008102000d081a00000000000000003800700c000000fb81c003dc0040810006040c00000000000000001c0038060000007c00e001e0
  | 18 => 0x24015004400a80000000000000018c0000dd000060c000037100001040810205240a40000000000000c03000600c003000dc71800373882040810202040000000000000060180030060018006000c001800410204081010200000000000000300c001803000c0030006000c00
  | 19 => 0x24810204480810000000000000018c6000c0180060c180030006001240000224000000000000000000c630000000003060c000000000090054011092a12000000000000063000037400018300e38dc4039c4802a00880150000000000000003180001ba0000c1800006e20000
  | 20 => 0x24815204480a90000000000000018c6000dd180060c180037106001240a90224054800000000000000c630006e8c003060c001b88300092054810202040000000000000063180037460018006000c001800490204089010200000000000000318c001803000c1830006000c00
  | 21 => 0x24a902044b4810000000000000018c6e20c0180060c1bee30006001254000225a00240000000000000c637100000003060df70000073892a000112d00000000000000000631b8800000018306fb80000000495000089680000000000000000318dc40000000c1837dc0000000
  | 22 => 0x24a952a4400a80000000000000018c6e20dd1b1060c000037100001254a95000000000000000000000c637106e8d8800000000000000092a408112d20520000000000000631b8830060018306fb8c001b9c495204089690200000000000000318dc41803000c1837dc6000c00
  | 23 => 0xffebffaedf5ebebffffffffffffffffe23ffff11f1c7feeff11ff77ff5ffd76e8f5d1fffffffffffffffff11ffff88f8e3e307f88f883ffaffebb747ae8fffffffffffffffff88ffffc47c71f183fc47c404952a54896952d0000000000000318dc41ba3620c1837dc6e20dee
  | 24 => 0x20408123034600000000000000000e001c03000e383e007ee0f00010000091800000000000000000000700000000071c1f000000000008102000d081a00000000000000003800700c000000fb81c003dc0060818207060e00000000000000001f803807c01c007e00fc01f0
  | 25 => 0x3440d003020600000000000000000fdc1c03ee00003e007000f0001a0000018000000000000000000007ee00000000001f000000000008102048c0d1800000000000000003800700c0038e0f801fb83c000008002400680000000000000000000003800001c700000fdc000
  | 26 => 0x24015004400a80000000000000018c0000dd000060c000037100001200a80220054000000000000000c600006e800030600001b88000000d103448f8d1f00000000000000003f70700fb838e0ffc1fb83fe006881a006040c00000000000000001fb83807dc00007c00e001e0
  | 27 => 0x24810205680950000000000000018c6000c018006ef980030ee600120aa82a20054000000000000000c600ee6e807730600001b88000090554151002a00000000000000063007737403b98300000dc400004802a00ac0178000000000000003180001ba0000ddf00006ffc000
  | 28 => 0x24815205680bd0000000000000018c6000dd18006ef980037fe6001240a90224054800000000000000c630006e8c003060c001b88300092a54a912d2a5a0000000000000631b883746c418306fb8dc41bdc4952a5424002800000000000000318dc41ba36201c7000001dc000
  | 29 => 0x24bd52f0000000000000000000018c6ffcdd1bfe00000000000000125e002a25a00000000000000000c637fe0000773060df70000000092554951202a40000000000000063187737463b98306000dc41800492a04a89010200000000000000318c3b98031dcc1830006000c00
  | 30 => 0x24bd52f56bebd7c00000000000018c6ffcdd1bfe6ef9bff37fe6ff925ea97a25a54b40000000000000c637fe6e8dff3060df71b8837b892f54bd02020400000000000000631bff3746ff98006000c001800497aa5e896952d0000000000000318dff9ba37fcc1837dc6e20dee
  | 31 => 0x4822608983130600000000000006300e031e03018f003e0c7e00f0209122440989130000000000000300c7018e3180c0031f06380c781040910204048800000000000001806000c71800600180031c06000820408102020400000000000000c03000600c003000c0018003000
  | 32 => 0x4932040993902400000000000006318fc30060018f063f0c0018e024990204c9c8100000000000000318c7e1803000c7831f86000c00124c000264e000000000000000018c63f000000063c18fc000000009204c8132026400000000000000c6300063cc0031e0c0018fc3000
  | 33 => 0xdb56ed5bb4b7697ffffffffffffe7391df3ee4ef9f3e411cfef908a4993264c9c9938000000000000318c7e18f31f0c7831f863f0c7c124c811264e408000000000000018c63f0c0183863c18fc30006000926408132722400000000000000c631f8600c0031e0c7e181c3000
  | 34 => 0x493264c993d32780000000000006318fc31e63e18f063fec7e18ff24980004c9e0024000000000000318c7e0000000c7831ff0000073924099026494c9200000000000018c6000c7980063c18e3b1f8639db6eddbb76f6edefffffffffffffce73fbe7dcfdf3e7cfe39fdf3f1
  | 35 => 0x4822608983130600000000000006300e031e03018f003e0c7e00f024993264c9e993c000000000000318c7e18f31f0c7831ff63f0c7f9048912204d489a0000000000001806380c718c060018fbb1c063dc8244891026244c0000000000000c031c0638c603000c7c18e031e0
  | 36 => 0x49026409901320000000000000063180031e60018f06000c7e180024993264d9e9b3c000000000000318c7e18f31f0c79f1ff63f7c7f924c99326ce4d9c00000000000018c63f0c798f863cf8fc31fbe3e09044c11346a68d0000000000000c601c063c06031e707dd8fdc1ee
  | 37 => 0x493264c9b3936700000000000006318fc31e63e18f3e3f0c7ef8f8248b322cd979b2e000000000000318c0ef8f3077c79f1cfe3f7c77d24599166404c8000000000000018c6077c7983be3c180031f860009204c8136026c00000000000000c6300063cc0031e7c0018fdf000
  | 38 => 0x49360459b3f02000000000000006318fdf0060ef8f3e3ffc001800249b022cc9c8100000000000000318c7ef803077c7831f86000c00124d001664e000000000000000018c63f700003be3c18fc00000000926800132700000000000000000c631fb80000031e0c7e00000000
  | 39 => 0x6dab76addb5bb680000000000007bdee23df7b11efc7beef7f1ef7249b326cd9f9b3e000000000000318c7ef8f31f7c79f1ffe3f7c7fd24d993664e4c9c00000000000018c63f7c798fbe3c18fc31f863e0926cc9b327264e0000000000000c631fbe3cc7df1e0c7e18fc31f0
  | 40 => 0x71c3870e1c1c3800000000000007c1f003e07c01f007c00f801f0038e1c38000000000000000000003e0f801f03e00000000000000001c00e00380070000000000000001f00000f800007c000003e000000db76eddbb7b76f0000000000000f7bdfc7bef7e3df8f7fdefe3dfe
  | 41 => 0xffebffaedd1eba3ffffffffffffffffe23ffff11f1c7c60ff11f107debd7afde5ebcbffffffffffffff9f8eff17e77ff9fe08fc77f847c7fe1ff87ff0ffffffffffffffff07ffff81ffffc01ffffe007fffe3870e1fffffffffffffffffffff83e007c0f803ffffffffffffff
  | 42 => 0x71c3870002400480000000000007c1f003e07c00000038e00000e738e1c3870e0e1c00000000000003e0f801f03e00f803e007c00f801c00e00380970120000000000001f00000f800007c000e3be00039dfffffffffb7ff6ffffffffffffffffffffffffffffff8e3ffffe31
  | 43 => 0x7003800e001c0000000000000007c00003e00001f000000f80000038e1c3870f2e1e40000000000003e0f801f03e00f803fc77c00ff39c70e1c387070e00000000000001f07c00f81f007c01f003e007c00e3870e1c3838700000000000000f83e007c0f803e00f801f003e00
  | 44 => 0x71c3870f3c1d7800000000000007c1f003e07c01fe3fc00f8eff0038e1c3870e0e1c00000000000003e0f801f03e00f803e007c00f801c20e083ca975520000000000001f01800f806007f8e6e3be3b9b9ce107041c1038200000000000000f80c007c03003e003001f000c00
  | 45 => 0x71d7875e1c1c3800000000000007c1f1dfe07ceff007c00f801f0038ebc3a800000000000000000003e0f8eff03e77000000000000001c70e1c3cf975f20000000000001f07c00f81f007f8ffe3be3bff9ce3870e1c3838700000000000000f83e007c0f803e00f801f003e00
  | 46 => 0x75c3870e5c1c3800000000000007cdf003e07c01f0c7c00f801f003a01e807212f4240000000000003e60001fe8000f8601c77f880739c78f1e387c78f80000000000001f07f80ff1fc07c01ff83fc07fc0e3af0ebe7dfafb8000000000000f83e3bfc0f9dffc7ff3ff1dffdf
  | 47 => 0x75e8000e5f400480000000000007cdfe20000001f0c7fee00000e73af400072fa00000000000000003e6ff10000000f863ff700000001d70f5c39797af20000000000001f37c00ff5f007c31fe3bfc47f9ceb87ae1cb83d700000000000000f9be007faf803e18f801fe23e00
  | 48 => 0x75ebd7ae5f5ebe80000000000007cdfe23fd7f11f0c7feeff11ff73af5ebd70e0e1c00000000000003e6ff11febf88f803e007c00f801d7ae1c397d70e00000000000001f37f88f81f007c31ffbbe007c00ebd70e1cbeb8700000000000000f9bfc47c0f803e18ffddf003e00
  | 49 => 0x75d7d754400a8000000000000007cdf1dffd7cee60c000037100003ae1eb87be0ffc00000000000003e6f801febe00ff7fe007ffff801d70f5c39707ae00000000000001f37c00ff5f007c31f003fc47c00e807a01c803d000000000000000f980007fa0003e180001fe20000
  | 50 => 0x75ffd7fe5f5ebe80000000000007cdfffffd7ffff0c7feeff11ff73affebff0e0e1c00000000000003e6fffffebffff803e007c00f801d7fe1d797d70e00000000000001f37ffff81f3bfc31ffbbe007c00ebafaebcb83d700000000000000f9be3bffaf9dfe18f801fe23e00
  | 51 => 0x7e00000fe0000000000000000007fe0000000001fff800000000003f000007f0000000000000000003ff0000000000fffc00000000001e7df9f7e7e7cfc0000000000001fc7ff7ff9ffbffc1ffc3ff87fe0f3ef0ebf3f38700000000000000fe3ffbfc0f9dffe0ffe1f003e00
  | 52 => 0x7e03800fe01c0000000000000007fe0003e00001fff8000f8000003f01c007f00e0000000000000003ff0001f00000fffc0007c000001f800003f8005000000000000001ff80000000007ffe000003b8000fc00001fc000000000000000000ffc0000000003fff00000000000
  | 53 => 0xff57fd5ff4bfe97fffffffffffffff91dfffe4effffe411ffff908ffabfeadda5ab4bfffffffffffffffc8effff277cf9f208e477c845f80fe03f807f000000000000001ff8000ffe0007ffe0003fff8000fc07f0000000000000000000000ffc0007ff000000000000000000
  | 54 => 0x7e00000fe2400480000000000007fe0000000001fff838e00000e73f01fc07f00fe000000000000003ff0001ffc000fffc0007fff0003ffaffebff47fe8fffffffffffffffff88ffffc47ffff183ffffc41ffd7ff5dba3d747ffffffffffffffffc47fffe23e38f8c1fe23e20
  | 55 => 0x7e03f80fe01fc000000000000007fe0003ff8001fff8000fffe0003f01fc07f00fe000000000000003ff0001ffc000fffc0007fff0001f80fe0000900120000000000001ff8000ffe00000000e38000039cfc07f0000000000000000000000ffc0007ff000000000000000000
  | 56 => 0x7e14005fe0000000000000000007fe01dc0000effff800000000003f000007f1200240000000000003ff0000000000fffc1c700000739f800003f8005000000000000001ff80000000007ffe000003b8000fc07f01fc4bf890000000000000ffc0007ff0003fff071dfffc1ce
  | 57 => 0x7e17f85fe01fc000000000000007fe01dfff80effff8000fffe0003f0bfc2f000e0000000000000003ff00efffc077f8000007c000001f85fe1400000000000000000001ff8077ffe03b800000000000000fc2800bfc000000000000000000ffc03b80001dffff00000000000
  | 58 => 0x7e23f88fe31fc600000000000007fe0e03ff8301fff83e0fffe0f03f11fc4001810300000000000003ff0701ffc18000001f003800781f85fe17f8bff170000000000001ff8077ffe03bfffe0e7ffff83befc2ff0bfc03f800000000000000ffc03bfff01dffff0001fffc000
  | 59 => 0x7eabfaae081c1000000000000007fe6e23ff9b11f001800f8006003f55fd5000000000000000000003ff3711ffcd88000000000000001fa0fe83fa07f400000000000001ff9800ffe6007ffe6003fff9800fd07f41fd03fa00000000000000ffcc007ff3003fff3001fffcc00
  | 60 => 0x7fc0000ffc000000000000000007fff000000001ffffc0000000003fe00007fe000000000000000003fff800000000ffffe0000000003ffaffebb747ae8fffffffffffffffff88ffffc47c71f183fc47c40fd57f55fd6bfad0000000000000ffcdc47ff3623fff37ddfffcdee
  | 61 => 0x7fc3870ffc1d7800000000000007fff003e07c01ffffc00f8eff003fe1c387fe0e1c00000000000003fff801f03e00ffffe007c00f801ff0e1c3ff070e00000000000001fffc00f81f007ffff003e007c00ff80001ff802800000000000000fffe000000003ffff80001dc000
  | 62 => 0x7fc3ff0ffc1ff800000000000007fff003fffc01ffffc00fffff003fe1ff87f00fe000000000000003fff801fffe00fffc0007fff0001ff0ffc387070e00000000000001fffc00ffff007c01f003e007c00ff87fe000000000000000000000fffe007fff80000000000000000
  | 63 => 0x7fd7875ffc1c3800000000000007fff1dfe07cefffffc00f801f003fea002ffe000000000000000003fff8ee000077ffffe0000000001ff0e1c3ff970f20000000000001fffc00f81f007ffffe3be007f9cff80001ffc80090000000000000fffe000000003fffff1c00001ce
  | 64 => 0x7ffc000fffe00000000000000007fffffc000001fffffff00000003ff5ffd70e0e1c00000000000003ffff11ffff88f803e007c00f801ff5ffd7ff07fe00000000000001fffc77ffff3bfffff003ffffc00ffaffebc3838700000000000000fffe3bffff9dfe00f801f003e00
  | 65 => 0x7ffc000fffe00000000000000007fffffc000001fffffff00000003ffe0007fff00000000000000003fffffe000000fffffff80000003fffab57fffd5a5fffffffffffffffffffc8b93bffffffff23be423fff80fffffc07ffffffffffffffffffff800ffffffffffe0003fff
  | 66 => 0x7ffc000fffe14000000000000007fffffc000001fffffff00ee0003ffe0007fff00240000000000003fffffe000000fffffff80000739fff0003fff80120000000000001ffffff0000007ffffffc000039cfff8001fffc0000000000000000ffffff8000003ffffffe0000000
  | 67 => 0x7ffc005fffe00000000000000007fffffc0000effffffff00000003ffe002ffff00000000000000003fffffe000077fffffff80000001fff0003fff85000000000000001ffffff0000007ffffffc03b8000fff8001fffc2890000000000000ffffff8000003ffffffe01dc1ce
  | 68 => 0x7ffd52afffea9680000000000007fffffcdd1b11fffffff37106f73ffe8107fff40800000000000003fffffe600c00fffffff98003001fff4083fffa0400000000000001ffffff3006007ffffffcc001800fff800bfffc28b8000000000000ffffff80001dfffffffe01dc1df
  | 69 => 0x7fff870ffffc3c80000000000007ffffffe07c01ffffffff801fe73fffc387fffe1c00000000000003fffffff03e00ffffffffc00f801fffe1c3fff80000000000000001fffffff81f007ffffffc0000000ffff001ffff8000000000000000fffffffc00003ffffffff000000
  | 70 => 0x7fff875ffffc3800000000000007ffffffe07cefffffffff801f003fffc387fffebc00000000000003fffffff03e00ffffffffc77f801fffe1c3ffff0e00000000000001fffffff81f007fffffffe007c00ffff001ffff8000000000000000fffffffc00003ffffffff000000
  | 71 => 0x7ffffff000000000000000000007fffffffffffe000000000000003ffffff800000000000000000003ffffffffffff000000000000003fffffffb747ae8ffffffffffffffffffffffffffc71f183fc47c40ffffffe00000000000000000000ffffffffffffc00000000000000
  | 72 => 0x7ffffff4480a9000000000000007fffffffffffe60c180037106003ffffffa20054000000000000003ffffffffffff30600001b880001ffffffd02020400000000000001ffffffffffff98006000c001800ffffffe00480090000000000000ffffffffffffc000071c00001ce
  | 73 => 0xfffffffedd1eba3ffffffffffffffffffffffffff1c7c60ff11f103fffffff0e0e1c00000000000003fffffffffffff803e007c00f801fffffff80070000000000000001fffffffffffffc000003e000000ffffffe896952d0000000000000ffffffffffffcc1837dc6e20dee
  | 74 => 0x1ffffffff807f000000000000001fffffffffffffffe0003fff8000fffffffcb83d700000000000000fffffffffffffe18f801fe23e00
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x3000c38030000026400013203c834c05320c60000000000000000018006000000000132000099000010400000420000000000000000003fff000ffe000000fbffff80000003efffffe0000000000000000000007fffff0000000000003efbfbeffeefef7
  | 1 => 0x1c1070408010016013403809a086800c009a0060000000000000000a182860000000901ba0140dd0410104004404200000000000000005001400e00c004804400a02202fa051016e810800000000000000007e01f80f81f003edd800feec000fd760003f7b
  | 2 => 0x830a0c280300040264050132024830c01320c60000000000000001a002800800001d048809404404d00200244000000000000000000080c0030400000a029904004c806009201000210000000000000000400000070060050100020000007902880a64084
  | 3 => 0x3c30f0c3803003e0b741781ba0be834c05ba0c60000000000000001e187860000001f05ba0bc0dd041010400440420000000000000000f003c00e00c00f824405e02202fa051016e81080000000000000007861e187006007c16e82f037417d06980b7418c
  | 4 => 0x1557555d41542a5293fd22a5fe9c3261948cc98c800000000000000aaa2aa8a0aa152948cc9152664e19208a466484400000000000000333cccf323346318c9f18634f8c1e383c6078e1e00000000000000199a6669919a318c6078c3183c60f181e303c60f
  | 5 => 0x22208082122045294c029852014185060a601410000000000000000eeebbbae4ee9d6b58deb1d66f5e3d60fac6f587c000000000000005d5155454550a9ea6664ca933276c91453332422000000000000002ae8aba286a8d4a7ab3245ed99386e862919ba31
  | 6 => 0x2223808e122045294e669853334185268a6014940000000000000011104041fffffe94a6014c2900fbefefbffbbfbdc0000000000000088820208e88d14a5300a6148050f345929ccd148000000000000004441010424408a52980530a402830a0c14c02820
  | 7 => 0x3774d5d353746f7bdd9bbaf6cdddb7471eecdd18800000000000001bba6ae9a9ba37bdeecddd7b66eedba38f766e8c4000000000000008d821608488114ed344a6b4a2526941829a2504000000000000000446901a426c0da53b91530ec8a830e8e34c03a31
  | 8 => 0xffffffffffffffc8802a00a80b00840000450000224810411320427fffffffffffffe404101042444840100020040010004410800110800000000000000ddd3574d4dd1bdef766eebdb3776dd1c7bb3746200000000000000666189862660ce739b0734e5839b0e0e1cd83830
  | 9 => 0xffffffffffffffc88b2a2ca80b00842264450932224830c11320c67fffffffffffffe445951642444842113222849910005450800152bffffffffffffff222ca8b00000021089911424c800008200000211ffffffffffffff911054415917210840008a1000449130c22644c6
  | 10 => 0xffffffffffffffdd5c7571c5dcbad2b19962acccbc32c9358ccb29ffffffffffffffee0e3838f6efdd605844b016225b2d6cbacbb5b5fffffffffffffff7071c1c71772eb02c22580b112d04b24d6112ca7ffffffffffffff911654595917210844c88a1264449171c22645ce
  | 11 => 0xffffffffffffffddc07f01c01c02d60111678088bc3000058cc0007fffffffffffffee4fbd3ef6efdd625976b296bb5b2d7cfacbb5f7fffffffffffffff727de9f71772eb12cbb594b5dad04ba6d6112eb7ffffffffffffffb938f4e3dbbf75896112ca58896cb5b2eb2ed6d7
  | 12 => 0xffffffffffffffddcb7f2dec9f92d623756789babe78b8e59fe2e77fffffffffffffeee5bf96e24e496b11bab3c4dd5e185452c66152bffffffffffffff772dfcb000000b588dd59e26e820808200220211ffffffffffffffbb80fe03d03e05ac0222cf01117cf0208b3fc084
  | 13 => 0xffffffffffffffdddf7f7c000002d6b3fd67adfe082020800880847fffffffffffffeeefbfbee2ee5d6b59feb3d6ff5e1974dac665d6fffffffffffffff7771fdc7b77eeb5ac6659eb332f9eb65d67fadafffffffffffffffbbb8fee38bb975ad6332cf59997865926b199653
  | 14 => 0xffffffffffffffddd47f51e95f2ad6919967a4ccbe7a51559fe94affffffffffffffeeefbfbef6efdd6b59feb3d6ff5f3d7cfacff5f7fffffffffffffff777dfdf7b77eeb5acff59eb7faf9ebe7d67fafbfffffffffffffffbbbefefb8bb975ad67facf5bfd7865d36b19975b
  | 15 => 0xffffffffffffffe22088823622c5294c029c520143851e0a7214707fffffffffffffeeefbfbef6efdd6b59feb3d6ff5f3d7cfacff5f7fffffffffffffff777dfdf50550ab5acff59eb7fa70c98652332633ffffffffffffffbbbefef8000005ad67facf5bfc10404100110108
  | 16 => 0xffffffffffffffeaabaaae3622c5ad6e66dd5b3343853e8a7214f47ffffffffffffff555d5575f55ead6b7336ead99b1e6df75b99b7bbffffffffffffff888a2228d88b14a5390a714c850e14f829c853c1ffffffffffffffc44501046c418a529c8530a402870a7c14c02860
  | 17 => 0xffffffffffffffea28a0a296a8d5a96c02d85a0161858e2b6016317ffffffffffffff414505143546ac0b201642d00b002c515900b18bffffffffffffffaaaeaabafaaf56b5b99b756ccd8f36fbadccdbddffffffffffffffd557555d6d55ab5adccdbab666c70b7d56e42dea
  | 18 => 0xffffffffffffffea80aa02b82b05ac0802dd000163c8144b7320427ffffffffffffff455d5575755eac2b33366ad99b126dd75999b7bbffffffffffffffa2aeaaba1aa35615999b356ccd8016aaac805ad5ffffffffffffffd15155455d57ab0ac8059ab402c49b34d6666ce6
  | 19 => 0xffffffffffffffeaa8a0a2bea8d5ad6c02d85a0163cd9e6b6016317ffffffffffffff55400015f4002d6b600080000b1e6cf302000003ffffffffffffffaa2ea8baf2ae56b0a99b7424cd8f22f3adcc8b9dffffffffffffffd517545d70560b5854cdba1266c7906996e6418c
  | 20 => 0xffffffffffffffeaabaaaebeabd5ad6e66dd5b3363cdbeeb7336f77ffffffffffffff55455515f55ead6b6016ead00b1e6cf35b99b39bffffffffffffffaaa2aa8a1aa356b5b00b756805801628ac8058c5ffffffffffffffd55155457d57ab5ad805bab402c79b3cd6e66ce6
  | 21 => 0xffffffffffffffeaaba0a2bea8d5ad6e66d85a0163cdbeeb6016317ffffffffffffff55595175f45cad6b7322a8499b1e6df70a99173bffffffffffffffaaaca8bafa0016b5b9915424cd8f36fb81000211ffffffffffffffd55600057d000b5adcc8200002c79b7dc0800000
  | 22 => 0xffffffffffffffeaabaaaeb82b05ad6e66dd5b3363c834cb7320c67ffffffffffffff555d556000002d6b7336ead99000010400000423ffffffffffffffaaaeaabafaaf56b5b99b756ccd8f36fbadccdbddffffffffffffffd557555d7d51ab5adccdbab666c79b7dd6c02d6a
  | 23 => 0xffffffffffffffeaabaaaebeabd5ad6e66dd5b3363cdbeeb7336f77ffffffffffffff555d557091022d6b7336ead99a0c29345300a4a3ffffffffffffffaa82aa0ae8ad16b5300b7548058f34592dccd149ffffffffffffffd557555d7d57ab5adccdbab666c79b7dd6e66dee
  | 24 => 0xffffffffffffffffe2ff8bfe3fc7ff4f53ffd3a9fffd3e4ffff4f27ffffffffffffffff17841ff1e63ffa7a9fc2900fffe9f27f22a183fffffffffffffffaffebffffffffb7fbbff5fddfdf7fffffddffffffffffffffffffe66599966e65ce739f873ce7c39f0e7e1cfc39f0
  | 25 => 0xfffffffffffffffffffffe3622c7ffffffffffff4ba53e8a7a94f47ffffffffffffffffff8791b1063fffffffc3f22a5d29f45300a183fffffffffffffffffbffefffffffffff6fffffb7fffffdffffffeffffffffffffffffff9ffe7fffffffffb37fffd9bffffbefffffef7
  | 26 => 0xffffffffffffffffc0ff03f83f07fe0913ff8089fff8144fffe0427fffffffffffffffe07f815c1583ff0489ffc044b5f40a25bdd0213ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffdffffffffffffffff6fff7ffdbffb
  | 27 => 0xffffffffffffffffe8ffa3febfd7ff6d13ffda89fffd9e6ffff6737fffffffffffffffefffbffeffdfff5dffffd6fffffd7efffff5f7fffffffffffffffff7ffdfae0ac1ffaeffffeb7fdafa0d32dee8319ffffffffffffffff81fe07f07e0ffc1227ff0113fff0289fffc084
  | 28 => 0xfffffffffffffffffcfff3fffffffffd9bfffecdffffdf7fffff7bfffffffffffffffffe7ff95f55ebfffecdffff66b5f6cf35bddb39bffffffffffffffffaffebffaff5ffdbddfff6eeffff6fbbfffdbddffffffffffffffffd7ff5bd03e0ffedeefffb7757cf0618b3fc18c
  | 29 => 0xfffffffffffffffffffffc000007fffffffffffe082020800880847fffffffffffffffffbfbf5f4003fffffebbd6ffb5f6df702440423fffffffffffffffffffffafaaf5ffffffffffffdafb6fbadeedbddfffffffffffffffffffffd7d51affffffffffffed7db7dd6d12d6a
  | 30 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ff3fffffffffffffff0dfaefeb37ef7fffffffffffffffffffffd7d57affffffffffffed7db7dd6f76dee
  | 31 => 0xfffffffffffffff322cc8b3632c7394f439e53a1cf853e0e7e14f07ffffffffffffff91964659b997394e761ce39b0e3c39f873b0e7c3ffffffffffffffc8c3230cdccb9ca7320e71c9071e1c7c39d871e1ffffffffffffffe06181860e61ce03890710e483880e161c483870
  | 32 => 0xfffffffffffffff332c8cb3732e739cfc39c7361cf873f0e761cf87ffffffffffffff99960619b98739ce7e1cc3920e7c39f87320e1c3ffffffffffffffccc8000cdc001ce73f004000073e1cfc01000001ffffffffffffffe66199866e65ce739b073ce5839f0e3e1cfc38f0
  | 33 => 0xfffffffffffffff774ddd37776ef7bdd9bbef6cddfb75f1efedd78fffffffffffffff99966659b99739ce7e1cf39f0e7c39f873f0e7c3ffffffffffffffcccb332cdcc39ce73f0e79cf873e1cfc39b072e1ffffffffffffffe66599866e65ce739f873ce5839f0e7e1cfc38f0
  | 34 => 0xfffffffffffffffbbbeeefbfbbf7bdefe7df7bf3efcfbfef7f3eff7ffffffffffffffddd9517dfc5cbdef7f22a8499f7e7dff0a99173bffffffffffffffeeefbbbefeefdef7bf9f7defcfbf3effbdfcfbfdffffffffffffffeeedbbb6eeeddef7bfb77defdbbf6efe3dfdbbf1
  | 35 => 0xffffffffffffffffebffaf3632c7ff6f77ffdbbbcfa53e8e7e94f47fffffffffffffffdfff7ffffffffefff7ffbffbffefffffffbfffffffffffffffffffaffebffffffffb7fbbff5fddfdf7fffffddfffffffffffffffffffd7ff5fe6e65cfdbfddffafeef8f0e7f1cec39f8
  | 36 => 0xfffffffffffffffffcfff33732e7fffd9bfffecdcfa71f0e7e9c787ffffffffffffffffdfff7ffdffbfff7fbfffdfdffffdff7ffff7fbffffffffffffffffcbff2ffcff9fff3f4fffcfa7fffcfd3ffff3e9ffffffffffffffffd7ff5ffd7faffedeefffb777fffb7ddfffedee
  | 37 => 0xfffffffffffffffffefffbffffffffffdbffffedffffff7ffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcdccb9fffffffffffff3e9cfe39fa73f1fffffffffffffffff9ffe7fffffffffb37fffd9bffffbefffffef7
  | 38 => 0xfffffffffffffffffffffffffcffffffffffffffffffffffecdfbdffffffffffffffffffffff9b9873ffffffffffffe7d39fc7364e5e3fffffffffffffffffdfdfcdc001ffffff5deb7ff3e9cfe01220211fffffffffffffffffe00066e000ffffff82000039f4e7f00800000
  | 39 => 0xfffffffffffffffbbbeeefbfbbf7bdefe7df7bf3efcfbfef7f3eff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbfffffffffffffffedffefffb7ff7fffffffffffffffffffffe6e65cfffffffffffff9f4e7f1cfd39f8
  | 40 => 0xfffffffffffffffc3cf0f3c7fcffc1f48be87e45f417cb3fa45f39fffffffffffffffe1e7878000003e0fa45f43f22000000000000003fffffffffffffff003c00f00f01f00000fa00007d040003e910001fffffffffffffff777dddf7f77ef7bdfcfbef7e7df9f7fdefe7dfe
  | 41 => 0xfffffffffffffffe3cf0f3d7fcffe9fc8bf87e45f597cf3fe45f39fffffffffffffffebe7af9e3fe7fe9facdf57f66fe1be59fd66f9cffffffffffffffff0ffc3ff1ff3ff07dbbfa1fddfd05faefe917ef7fffffffffffffff879e1e7ffffff83e917d0fc8befbfbeffeefef7
  | 42 => 0xfffffffffffffffcbffafcac8b97c5f6efed7f762248b8e11322e77ffffffffffffffe5e7d79f7ffffe2fa45f6bf22fb2fedbfdbbfbdffffffffffffffff22fe8bfb2fe5f10899fb424cfd962e3bedd8b9dfffffffffffffffef9ebe7aff9fff7fb37f5fd9bfb6f9e7fd9be73
  | 43 => 0xfffffffffffffffdc0ff03c03c07d60113ef8089fc30000facc0007ffffffffffffffe5ffd7ff7ffffe2fb77f6bfbbfb2ffdffdbbfffffffffffffffffff2ffebffbfffff17dbbfb5fddfd97feffeddfffffffffffffffffff97ff5ff8ff9ff8beddfdafeefe82fd77f48bf7b
  | 44 => 0xfffffffffffffffdfcfff3efffffd7f59beffecdfe7fdb7fbfff7bfffffffffffffffefe7ff9e3fe7febfacdf7ff66fe1be59fd66f9cffffffffffffffff7affebfbaff5f5d9ddfbf6eeff9f6ebbeffdbddfffffffffffffffbd7ff5f8d79afaeceefdfb777f86b555f59ad6a
  | 45 => 0xfffffffffffffffdffffffc7fcffd7f7ffeffffffc37ebbfacdfbdfffffffffffffffefffffe000003ebfbfff7ffff041010400440423fffffffffffffff7ffffffbfffff5fdfffbffffff9ffeffefffffffffffffffffffffbffffff8ff9ffafefffdffffff86fd77f59bf7b
  | 46 => 0xfffffffffffffffebcf0f3fffcffedfc8bf87e45f7dfdf7fe45f39ffffffffffffffff4ffd3ffeffdff65d77fe96bbfbed7efffbb5f7ffffffffffffffff8fbe3efdffbffa7fb2ff1fd97de5ffcffd97fe7fffffffffffffffbffffffdfffffafefffdffffffcfff7ff7fffff
  | 47 => 0xfffffffffffffffebf7a7fffdfbfedfeed752d77f7dffff5d76befffffffffffffffff5fbd3fffe003f6ff76ba96bbfbeffff82000423fffffffffffffffaffebffffffffb7fbbff5fddfdf7fffffddfffffffffffffffffffd79f5e7ffffffdbf917fafc8befbfbeffeefef7
  | 48 => 0xfffffffffffffffebffaffffffffedfeeffd7f77f7dffffff77fffffffffffffffffff5ffd7fe3fe7ff6ff77febfbbfa0bf5dfd22fdeffffffffffffffffaffebfffff3ffb7fbbff5fddfdf7fffff917ef7fffffffffffffffd7fe1e7fff9ffdbfddff0fc8befbfffffc8be73
  | 49 => 0xfffffffffffffffffffffeb82b07ffffffffffff6be834cb7ba0c67ffffffffffffffffe7ff9fffffffffecdffff66ffffefbfffffbdffffffffffffffffff3ffcffffffffff66ffffb37ffff7dfffffdefffffffffffffffff81fe07f07e0ffc1227ff0113fff0289fffc084
  | 50 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3fe7ffffffffffffffe1bf5dfd66fdeffffffffffffffffffffffffff3ffffffffffffffffffffffb37ef7ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 51 => 0xffffffffffffffffc02a03f80b07fe0910550001fff814415320427fffffffffffffffe00001fc0003ff0488080000fffc0a202000003ffffffffffffffffffffffdffbfffffffffffffffedffefffb7ff7ffffffffffffffffffffffeff9ffffffffffffffff6fff7fd9bf7b
  | 52 => 0xffffffffffffffffc0ff03f83c07fe0913ff8089fff8144fecc0007fffffffffffffffe07801fc1e03ff0489fc0000fffc0a27f220003ffffffffffffffff01fc0fe07c1ff82445de0227ffe051177f8109ffffffffffffffff80fe07f0000ffc1222ef0113fff02880910000
  | 53 => 0xffffffffffffffffd4ff53f97f2ffe999bffa4cdfffa555fffe94affffffffffffffffea7fa8a0aa17ff4ccdffd2664e19208a4664847ffffffffffffffff03fc0fe0fc1ff8244ffe0227ffe0513fff8109ffffffffffffffff81fe0000000ffc1227ff011010400000110000
  | 54 => 0xffffffffffffffffcb2a2ffc8b97fe2b74550933fff8bce15322e77fffffffffffffffe47f91fe5fcbff1489ffc444fffc4e37fff131bffffffffffffffff83fe0fe8fd1ffd344fff4a27fff4593fffd149ffffffffffffffffc1ff0424408ffe9a27ffa512934a0c14d12820
  | 55 => 0xffffffffffffffffcbff2ffcbf97fe2b77ff89bbfff8bcefffe2e77fffffffffffffffe5ff97fc1f83ff15bbffc4ddfffc1a67fff0633ffffffffffffffff2ffcb2b22e5ff8addffe26e8a9a2e3846e8b9dffffffffffffffff97fe5800000ffc56efff137410404100110108
  | 56 => 0xffffffffffffffffdf7f7ff80007febbfd77adfffff834c04880847fffffffffffffffefbd3ffeefdfff5dfeba96bbfffd7efaebb5f7fffffffffffffffff71fdcff77efffae665deb337ffeb75d77fadafffffffffffffffff97fe5ff97f2ffc56efff1377fff179dfffc5ce
  | 57 => 0xffffffffffffffffdfff7ff83f07febbffffadfffff834cfffe0c67fffffffffffffffefffbfe2fe5fff5dffffd6fffe1974dfd665d6fffffffffffffffff7ffdf000001ffaeffffeb7f820808200220211ffffffffffffffffbefefffbb97ffd77faef5bfffff5fbeb99975b
  | 58 => 0xffffffffffffffffe2ff8bfe3fc7ff4f53ffd3a9fffd3e4ffff4f27ffffffffffffffff17fc51b1163ffa7a9ffe9d4a5d29f053d4a783ffffffffffffffff7ffdfff7fefffaeffffeb7ffffebf7ffffafbfffffffffffffffffbffefffbff7ffd77ffff5bfffff5fbffffd7df
  | 59 => 0xffffffffffffffffebffafc6bcd7ff6f77ffdbbbfc35aaafacd6b57ffffffffffffffff5ffd6000003ffb7bbffeddd041010400440423ffffffffffffffffaffebffaff5ffdbddfff6eeffff6fbbfffdbddffffffffffffffffd1ff47fd7faffeda27ffb513fffb3cdfffece6
  | 60 => 0xfffffffffffffffffc7f73ffc007fffd9977accdffffdf704880007ffffffffffffffffe0001ffe003fffecc080000ffffefb82000003ffffffffffffffffaffeb848811ffdbddfff6eed26949a29a25251ffffffffffffffffd7ff5ffd7faffedeefffb777fffb7ddfffedee
  | 61 => 0xfffffffffffffffffcfff3fffffffffd9bfffecdffffdf7fffff7bfffffffffffffffffe7ff9fffe7ffffecdffff66ffffefbff66f9cffffffffffffffffff3c3cffff3fffff66fe1f917ffff7dff917ce7fffffffffffffffff8fee7ffbf7ffffb32ef599bffffbeebbfd6d7
  | 62 => 0xfffffffffffffffffcfff3fffffffffd9bfffecdffffdf7fffff7bfffffffffffffffffe7ff9fc1f83fffecdffff66fffc0a27fff0213fffffffffffffffff3ffcf1ff3fffff66ffffb37f0df2cfeb37ce7fffffffffffffffff9ffe000000ffffb37fffd9810400000110000
  | 63 => 0xfffffffffffffffffffffffffcffffffffffffffffffffffecdfbdffffffffffffffffffbfbfffe003fffffebbd6fffffffff82440423ffffffffffffffffffebfffffffffffffff5fddfffffffffddfffffffffffffffffffffe545fff972ffffff8aa1267ffffffe2a645ce
  | 64 => 0xffffffffffffffffff0003ffc007fffffc100001fffffff04000007fffffffffffffffffffffe3fe7ffffffffffffffe1bf5dfd66fdefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ff9fffffffffffffff86fd77f59bf7b
  | 65 => 0xffffffffffffffffff2a03ffcb07fffffc550001fffffff15320427fffffffffffffffff9011ffe44bfffffe280400fffffff8a00110bfffffffffffffffffd554fff50bffffff4ca9337ffffffd3332423fffffffffffffffffe01ffff81fffffff820feefffffffe0803f7b
  | 66 => 0xffffffffffffffffff7f03ffdf07fffffd778089fffffff5dfe0427fffffffffffffffffbd3fffefdffffffeba96bbfffffffaebb5f7ffffffffffffffffffca8bfff2e5ffffff15424cfffffffc54c8b9dfffffffffffffffffe545fff800ffffff8aa1267ffffffe0800108
  | 67 => 0xffffffffffffffffff7f7fffdcbffffffd77adfffffffff5cccbadffffffffffffffffffbfbfffe003fffffebbd6fffffffff82440423fffffffffffffffffdfdcfff7efffffff5deb337ffffffd77fadaffffffffffffffffffefe5fffbf2ffffffaef1377ffffffebbfc5ce
  | 68 => 0xffffffffffffffffffaaafffebd7fffffedd5b33fffffffb7336f77fffffffffffffffffd557fff46bffffff6ead99fffffffdb00b5abfffffffffffffffffe828fffa35ffffffb616807ffffffed8058c5fffffffffffffffffefeffffbf7ffffffaef5bffffffffebbfd7df
  | 69 => 0xfffffffffffffffffffafffffffffffffffd7f77fffffffff77ffffffffffffffffffffff879fffe7ffffffffc3f22fffffffff22f9cfffffffffffffffffffc3cfff001fffffffe1f917ffffffc1000001ffffffffffffffffffe007fff80ffffffff00003ffffffffc88000
  | 70 => 0xfffffffffffffffffffffffffcffffffffffffffffffffffecdfbdfffffffffffffffffffff9ffffffffffffffff66ffffffffffffbdfffffffffffffffffffffcffff3fffffffffffb37ffffffffb37ce7fffffffffffffffffffe07fff80fffffffff0113ffffffffd98000
  | 71 => 0xfffffffffffffffffffffca80b07fffffffffffe2a6830c11ba0c67ffffffffffffffffffffe42444bffffffffffff14105450844152bfffffffffffffffffffff848811ffffffffffffd26949a29a25251fffffffffffffffffffff800000ffffffffffffc10404100110108
  | 72 => 0xfffffffffffffffffffffebeabd7ffffffffffff6bedbeeb7bb6f77fffffffffffffffffffff5c1583ffffffffffffb5f41a65bdd0633fffffffffffffffffffffa1aa35ffffffffffffda096aaaca25ad5fffffffffffffffffffff959172ffffffffffffc54d171c23745ce
  | 73 => 0xffffffffffffffffffffffd7fcfffffffffffffffdb7efbfecdfbdffffffffffffffffffffffe3fe7ffffffffffffffe1bf5dfd66fdefffffffffffffffffffffff00f01ffffffffffffff0c0823eb30211fffffffffffffffffffffd7d57affffffffffffed7db7dd6f76dee
  | 74 => 0x3ffffffffffffffffffffffe0fc1fffffffffffffffe0d33fff8319ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x8e40d52644853556e6147da08b83948e458c82e48e45d5c6446aa18e82e493458c82848e218de2e48e4595c644772f0803a493458843547c96c803a48e4255c6449340d5c6447ba2cb838481218a03a4
  | 4, 0 => 0x8e40df6ae32ac0daab7228b9606b74a1706ab0a6aa8cc2375943ed045c1d2c2daaa3228e15c6b7431706aaf35ba18b83559340daaab34abd53a5c1c0c1606d55711070b1c81bed5c6458f40daaae34ac0d4690368e961cfb5b91474aef51a08963a56aa189e37172c0d6e952e0d55aab34217070af25ba70b83557a2dd0c5c1aabc96e972e0d559cb34e97070afb5ba14b83558e459f669172b416e862e0d55a2b7431706ab1c782f0803a5873556e41172c7206a3320b95f6b74d17074b0e5ba00b8355
  | 4, 1 => 0x9340daaae342c7206d5571915aabc4117072b1c81a84c82857bacd0c5c1c2c721aa3210d564d163217074ad15ba18b82e593425aaae34ac8606d5571a564d164b1706ab037dadc8a3558b3e4b6411d2b556e852e0d5639035722ce6b1c81ab8c85c569add0c5c1aac59aaae208e1606d55b9845cafe5ba18b835581bed5c411c2c0daaae340e1639037daa4d2ac541170743757fadd0c5c1aab555c862c8e15eeef4317074ad55720cb83857ba18b837172b396e9c2e0d5612d55710470ace5ba5cb8355
  | 4, 2 => 0x8e45946421aac7212a3320a1639036aab4d2b1c81b81546959340d4664142c7206da571a5606d55b99c5cb0a6aadc822e5722cd0c5c1c2c722cfb571a5604f74317074b0f6aab88238586add005c1aac7206ae51991652f92e10074b1c81bb15c6956aadd0c58172c0daaae228e15a2a34597070b176aab8823850047206ae32249a06a3210d5612d55191470ae15ba18b83558e45986641d2bc14682368e9639097dab8d2b268b3555c69581b556e43172c0d468f368e964d037dab8d2b167d90470285
  | 4, 3 => 0x236fb5b91474b1c8bbed5c6958b3556e41172bdd0c5c1c0a162cb7401706ab037dadc822e57b2dd0c5c1aac396e942e0e962cfb208dc5cad157218b83858e4594664142bd56e862e0d55aab7429705cafb5ba6cb83a59040daaac34ac6daab7208b95eab34317070b1c4313c602e59345daaae34abd16e9c2e0e9636b7401706ab0362a18923a5934590c73142c7206ae320a1606d55b9146ab036aacc8a38593459f6421d2c0d6e932e0d564d167d9a450b1b5ba50b83a5
  | 5, 0 => 0x47206fb571a5400fb5ba14b83a590c0daaa3348a1a20d559a18b83868e445aaa3348a1a4cd557218b23a68db556e862e0d5a4cd55720cb83a681b55669d2e0e1a06fb5ba44b83a66aa8d14862e0e1a06d55c218b83668d35566862e0e1a50d55e208b83a68e40daaae208e1a391651990b83a68e40d468b398a1a07026aa8c8a3a681a8d0c752e0d5a390351990b828681b554667260e9a39096aab9466966aab90c5c2a0e1a39036aab0d22868e355a4a3348a19aab743204b82e693425aaae208e99c2a3431706e3568e40d4286398a1a1cfb5b970823a68735586b7208e9a390361a8cc83a6
  | 5, 1 => 0x8e3d15c862e0e9a39146aa8cd22869140daaa3348a1a38ce59a18b82e694c0dbaa3208e9a38fb57218b23a681a8d265c1b8d5a38fb5720cb83a681b156e862e0e9a06fb5ba78b83568b3150c5c1d0dda39036aa8cc82866aadd0c5c2a0d5a39166aab9466960047206a3210d5639097dab8823a68e43546942e0e9a06d55ba50b83a69340daaae348a1a06d55199c6e2e68535546411b8b99e6d55ba18b83a68e40df6ae519a5a06d55aa18b83866aaf1045c1d0dda39036aa8cc62e6003d16e862e0e964cfd6aa18b83a67dadd0c5c2b0e9a1aa3401706e35693425aaa3348a1a20d55ba18b8356
  | 5, 2 => 0x81b555c863d0e1a39036aa8cce2e68e429aaa3348b99f6b7431d8b83a681add0c5c258d58011c81a8cc828585bed6e862e0e9a390951a18e62868e40df6ae348a19e8b7431707437681b55467d2e0e5a4d1c81b555c6960040d6e942e0e9606d55ba30b83a67dadd0c5c2a8e99f6b742970743769340d4686398a1a06d5519a4500e681bed6e5c228e9a06d561adc8a3a6873556e862e0d59f6b743204b83567ab550c5c1c0a1a39036aa8cca2868e425f6a3348a1a4d166aa8cd22867db250c5c1d0dd9aac15ba18b83a681b5546451b8d5a4d037da8c843a69340df6a3348a1a18d55a218b83a6
  | 5, 3 => 0x87b555c862e0e1801036aadc822e581bbd469e258e9a06fb65a18923a681bed6e932e0e9a39086aa8cd22869333966862e0e1a38fb64a18b83a68e459f6a3210e99aace57218b83868e40d5c942e0e9a39167da8cd22868e40df4a3348a19f6c0431706e3560040d6e802e0d5620d551a44b838681bed6e5c208d5a3903702a8823a68e411aaa3348a1a1ed551904702868e3d50c5c180b9a390357218e62868bb555c862e0e1a04d151a18b83a68e40dd8a3348a1a39066aa8cd228681b5546451c0a1a06d55ba70b83567aa8d0c5c1b8d5a4cf759a18b83a68e40d46892e0d5a06d55ba5cb8356
  | 5, 4 => 0x8e45daaae519a5a06a335114743768dbed6e802e0e9a4d176aab8823a68e40d5c802e0d5a04d5409f0b83a68e40dbca3348a1a06b74a170743768e40d7486230c19e4b751a18b83568e40d466914035a06d55ba8c822e68e3d16e862e0e9a4d096aa8c8a3a681ba166862e0e1a14d55ba18b82e681b55466d218e9a12d551a78b83868e4594686398a1a2cd55e218b83968b35546411b8b9a38fb5ba14b83a681add46802e0d5a4d036aa8cd22e68e40db4a3348a1a39156aa8cd228681bedaab7228e9a20f051a18da3a68b28d005c1b8d5a06b743170a435681bed46411b8b9800f25ba18b8355
  | 5, 5 => 0x873c14686368e9a38db51a18b8356883ed6e9c2e0e9a06d55b9046e2e67928d2e5c1b8d59a2c35ba18b83a68e40df6a3348b99aaae43204b83868e40daaa33489da06b7401706e3568dbed6e9c2e0e99e0a34112c743768e40daaa33482da3f036aa8cd228681bed6e8b2e0e99a0a3431706e35668a8d0c5c1b8d5a1ed559a18b83860040df6b7228e9606a34792c743768e38946862e0c19f6cc5ba18b83a681a8d0c6a248e9a1cd5519046e2e68e3c95c862e0d5a2cf051a18da3a69340daaae228e9a41036aab0823a68728d005c1b8d5a4d036aa88d228681b555c9e2e0e19f6b74e260b83a6
  | 5, 6 => 0x81b556e8d2e0e99c8a343170703067dadd385c2a0e99aaa3411b4b83a66e33d46862e0e9a06d5571708238686bed6e862e0d5800ce5ba18b835581bc1469c368e9a06a34a9706e35668a8d0c5c1c0a1800ce59a18b83858e40df6ae228e9a06d55ba78b83568e40daab3208b9a1afb5ba18b83a69340daab3228e9a20d55ba18b82e681b55669e2e0e1a4b036aa8cd22868e45df6ae208e9a39035ba50b83a68c3ed6e862e0e9a36d55ba18b82e68e3f146862e0d59f6f65ba18b83a66aa8ccc5c1d0dd9e4b7431706e3567928d385c1b8d59e8a3431706e3568e425f6a3228e9a39166aa8cd22e6
  | 5, 7 => 0x8e40d5c86290d59f6f25ba70b83a67dbd16e862e0e99f6b74ca18b83a6923394686380e9a06d5519146e2e681b7d46863d0e9a38ce57218b835681a8d285c1b8d5a38d551998b83a671a8d0c5c1b8d5a46fb5da18b83a679a8d0c5c1b8d59aabe5ba18b83a68e40df6ae208d5a38f25ba18b835681b5546451c0c1a39036aadc822e67db416e862e0e99f6d15ba18b83a681bed6e451d0dda06fb5ba20b83a68e40d6e802e0d59aab743204b8356672dd46862e0d5a06fb5b970863a681b5586b7218e99ead5431706e2e6672cd46862e0e1a38d567a8cd22869340daaae208e1a1cfb5ba00b83a6
  | 5, 8 => 0x8e40daaa314079a4d036aab9167b681b555c8b2e0e1a20d551a2cb83868dbed6e862e0d5a38f96a970803a68e40d42642e0e99aabf5ba18b83a681b556e932e0e9a06af51a18a63a67aa8d0c5c1c0c1a06fb5ba54b83a6672dd0c5c1b8d599ca34e1706e35681add0c722e0e9a06b051a18963a681ba14686388e999ca34b9706e3568e35546692b8a1a06d55b97082356933455c862e0e9a1cd55ba18b82e684bed6e862e0e99f6b743170b03a66ab0d6e862c0e9a12d551a2cb83868e40d46952e0d5a06d559970823869340d4690258e9a06f051a18dc3a681bbdaaa3228e9800f54317070305
  | 5, 9 => 0x8e3396e862e0d5a06c451a18923a681b555ca3208e1a06d5519107028681b5546611b8b99fca3431706e35681a8d0c6d2e0d5a39037da8cc82868e40daaa9519a59f6b743170a835681bc1469e368e9a06fb5ba50b83a68e40d6286258a5a41036f28c823a67db8d6e862e0e99f6f35ba18b83a60040daaae208e163d036aa8cd22868e40dc0a33488da53036a28cd228681b5568922e0e9a4d036aab8d25c68e40daaae34889a39036aaad466968e38d46862e0d5a390d51a58b8356883ed6e862e0d5a06fb5b99cb83a681b5586b7338e9a39037dadc8a3a681b556e9c2e0b9a36fb5ba78b83a6
  | 5, 10 => 0x86b556e862e0d5a06fb5ba5cb83569340d46642e0e999ca34e9707030677b4546862e0e9a12d551904702867fbed6e862e0e9a39036aab8d246681b556e8e2e0b99a2a3431706e2e68e429aaa3308e9a06fb5ba5cb83a66ab396e862e0b9a20ef51a18963a6873ed6e9e2e0e99f6c95ba18b83a6893ed6e862e0e9a1cfb5ba18b83568e40df6ae349719aac35ba14b83a68dbed6e5c208e99ecd55ba18b83a68db5586b7208e9a4d0351a58b83568e40df6a3328a1a3f037028c823a69335566842e0e99f6ce5ba70b83a68cbed6e862e0e9a06fb519146e3568e40df6ae459eda06d55ba18b82c6
  | 5, 11 => 0x8e41daaa3348a1a06d55190c6e2e68e355785c200e9a06fb51904702867dadd38812e0e9a39037db555c6967db556e852e0e9a391651a58b835681b5546681c0a1a39037da84d228691b5576862e0e9a39036aab88235681b556e9e2e0b98012681b555c695883555c862e0e1a2cef51a18963a681b71aaa3348a19f6d35ba18b83a682bed6e862e0e9a16d551a78b83867f3ed6e862e0e9a06d557274b838651a08d45c1d0dda39176aa8cd228681b555c411c0a1a53167c970823a68e40d465c210d5a12d557218b83868e35546622e0e9a38fe51a18b835681bed6e9c2e0d5a39036aaa8d2286
  | 5, 12 => 0x206a34812c743769340daaae519a5a41036aa8cd225681b55466d228e9a2cd551904702867a3556e862e0e9a36fb5ba14b83a6
  | 6, 0 => 0x81bb56ea34317074f166aa8cce5c1d0dde06d55bab90c5c1d3c7206fb5ba00b83a77db556e864097074f0351a78d45c1d0dde06d5519a0b83a1c3c41f6a3431706e35781bed46672e0e86ef036ab0d46671d0dde06d55ba18b837173c0daaa34e1706e2e78e459aaa33197074f037dab90c5c1d0ddc00fb672dd0c5c1d347206fb5198cb83a78e40daac35198c74f037da8d2a5c1d0dde06a3431c8b83a1bbc0df6d55ba78b83a78e3ed6e862e15074f03782d94686258e9daaa343204b838143c0daaa32e1046e35781bc14686258e870f0e6aa8d0c5c1b8b9e37037dadd0c5c1d3c99aace57218b83a78e40daab84317068f0378b5546862e0e9e39037828c963a0bbc7206f051a18da3a7
  | 6, 1 => 0x8740df6b74317074f1c8b355785c208e9e39036aaa9165c1d3c0df6d55b970823a78e40df6a3208d450f036aa8d0c5c1b8b1e39036aae10c5c163c7206fb51a54b83a78e33946862e0dc6ae007dadd0c5c1d005a39037028d0c7b11bc0daab751a18a63a7933555c864097074f107828d0c4b1d0dde39037dab90c521d3c0dd0a343170703078e40dbad55190474efb51a18b8541b8d5e06d551a18b83a19380206fb5ba78b83a68e3ed9cae4317074f037dadd0c5c1d049e38ce61acd0c5c1d3c71f6f25ba18b83a78e40daaa3348a04af1c81b5566862e0b9c01037dadd0c5c1ab40daaa32e1047028781b556ea33397074f03622dd46862e0e9e4d036aab93c5c1d3c722efb57218b83a7
  | 6, 2 => 0x86b5546862e0dc6af037da8d2e5c1b8d5e4d037828d3c4b1d3c41aaa3431b4b83a78e40daaae519a4b8f036aa8d1c5c1b8b9e4d036aab8b8411d3c0de0b751a18963a78db556ea32e10474ed56728d0c5c1b8b9e06d551a18f43a133c7206fb51a18e62878b3c14686258e86ee009333966862e0e9a1ed551a18b838183c722cd55199cb83a781b71aaa34597074f1c81bed5c9e2e0e9e1cfb51a18b8371abc9a06d559a78b83a78e40daaae51a2cf6f1c81a8d0c521a8a1e06d55bacd0c5c1d3c7206fb57218b83578e40df6a33397074f1c81b5586a3338e9df6ce5ba18b83a1bbc7206d55ba18b82e794c7206d5519a450e007dadd0c812e0e98011c81b55466910b4719ca3431706a287
  | 6, 3 => 0x8e40daaaa431ec50e006728d0c5c1c0c1a46fb51a18b84e1d3c9a06d5519a4b82870047206a34b1706ad1c81b554641180b9e39036aa8cd228113c0df6a3431b4b83a781b55469e2e0e060f0e7828d0c4b1d0dde27037dadd0c5c1d3c0d468635970743878e40daaac4597074f036aab10c5c1d0e1e47036aa8cb83f1d3c0ddcd551970741778e40d62a34312c74f037dadd3c5c1d0ddc010377a8d0c4b1d347206d551a18501f788409aaa34317074f2681b55468b3d8a1c01037dadcb8411d3471f6ae43204b83a70040daac35b90474d037dadd0c5c1d0a1e06fb5ba18b8371abc0daaa3459707028781bed469c2e0dc6af1c81b55466914011e39036aa8cc85c1d3c7206e05190474237
  | 6, 4 => 0x81bed6e862e12474f036ab0d6e86248e9e39037da8d167b143b554686409706e2e781b554686388e870f0e7da8cb8411d0dde1cd561a8c823a1bbc7206d551a84d22870047206a3348a008c008e40d46642e0e9a39037dab8b8411d380206d557218b83868e40daaa3348a042e0081b55466914001a4d036aaccb8411d3c0db8d551a18f628781bc1469c258e86ee0081bed6e861d049a06fb5ba18b83a043c0df6b757a18b83a77dadd0c812e0e86ef0377b55469e2e0e9e070157a8d0c5c1d3c7212d5519a4b82870040daaa3208e050d036fa8d0c5c1d0e1e06d551a78b837173c59aaa3431b4b83a78e3ed9cb74317074e0081bed6e862e061a39036aa8cca5c1d3c8239036aa8cd2287
  | 6, 5 => 0x40daab34317070c008e40daaae519a5a20d561add0c5c1d38024d036aab8823a68e3ed6e864097074f036ab1d46862e0e9e39036aa8cd246143c0db8d551904742878db5586b74317074f1c8b35546692e0a1e06d551a70da5c1d3c0daaa32e104703078835546862e0dc6af036aadd0c5c1d0b9e12dc6aa8d0c5c1d3c7206fb51970843a78e40daaac431ec50f1c81bed46692e0a1e06fb5b970823a1bbc0daac35b904743778e40daaa3308e85cf0f6aa8cb8411d0e1e39036aaa8823a143c7206fb5ba78b83a7873556ea32e10474f2681b555c8b2e0e9e39036ab0d0c481d3c7212d555218b83a781b5546862e0e066eef6aa8d0c812e0e9e39037dadd0c5c1abc39aaa3431b4b83a7
  | 6, 6 => 0x8e40daaae431706af038135570862e0e9e06d551a18dc5c1d3c7206d55e218943a70047212d5519a450d1c81bed6e5c208e9e39036ab0d6e411d3c7206fb6aa8cd228781bed46863a97074f1c81b5546411a8a1e4d036aab90c7b1438024d036aa8cd22868e425aaae5190474f0362a8d0c5c1d0dde06d557218b838143c7206d556104742878835546862e0e050f037da8d3c5c1b8d5e06d551a48b83a18b80206fb43170740868e40df6a34397074f1c81bed5c8b2e0e9e39036aab90c521d3c7206d5519a4b428781b55469d2e0e050f1c84b5558862e0e9daaa343170a8371abc9a12d551a18f628784b5546862e0e050f1c81bedaaae208e9c01036aadd0c5c1ab47206d561acc823a7
  | 6, 7 => 0x81bed465c208dc6aefb6aadd0c5c2a0e9e06d561add385c1d3c9a20d557218b83a78e40dbca34597074e008e40df6a3210e9a39037dab90c7b143c41468635170743770047206fb519a450d1c81b555ca3348a1e06fb5ba18b83a1abc9a06d557104742878e40daaa3348a000f036aadd0c5c1b8d5e06d551a70b8371abc0df6cb5ba18b83a781b5546972e0dc6af2684b555c862e0e9e1cd561add0c5c1d3c0d46862e12c6e3578e425f6a3431ec50f037828d3c4b1d0dde06fb5ba18b83a183b5546862e15070287883edaab74317074f1c81b554686398a1e4d096aa8c823a143c0df6b759218b83a70047206fb5710474d0e6aa8d0c5c1b8d5df6a343204b8371abc6df6d55ba18b83a7
  | 6, 8 => 0x8e425f6ae4317074f0e7db556e862e0e9e39036ab514669143c0d6ea3431a8b83a781b5578a34317072f266aab90c5c2a0e9e07026aa8d3c5c1d3c29aaa3431706e2e781b5564862e0e870f036ab0d0c491d0dde06d565a8d0c491d3c0daac851a18b83a78b28d0c6a2e0e86ef1c86a8d005c1d0d5e39097da8c823a143c0daab4431707433781b55469e3697074f2881b55467d2e0e9e06a343170a4371ab801e4a3431706e35681b5560a34317074e00883ed6e862e0e98011c81a8d0c7314300206d5519046e2e681b5546862e0e86cf037dadd0c782e0e9e46d551a18b84e1d3c719ca3431c0b83a70040d46802e0dc6ac008dbed6e862e0e9a39036aa8cd24b14380239166aa8cd2286
  | 6, 9 => 0x883ed6e862e0e86ef036aa8cda5c208e9e39036aa8cd22807b8021cfb5ba18b83a66ab3986b74317074f036aa8d0c7a1c0a1c01037dadd005c1d346df6b7431707437794459aabc4317074f2681b556a862e0e9c011c81b55466917349a20f051a18963a79347206d5519a450e008e40daa691403da39036aae10c5c16bc7206de51a18f628781bedaab74e17074f026aa8d0c812e0e9e39037da8d125c1d3c7220fb57218b83a793441aab34317074f036aa8d0c78248e9e06fb5ba18b84b1d3801f6b743170a83a68e40daab7431706af1c8535546411d0b9e39037dab8823a143c9a34d559a18b83a70040de0a3431b474d1c81ae946862e0c1e4d1c81b555c411d3c0daaa32610474377
  | 6, 10 => 0x81b5586b74f17074f1c81b5546a2348a1df6b743170a83a1bbc7206fb51990b83a78e40df6ae4017074f036aa8d0c752e0e9e1afb51a18b8371abc722ed55728c823a781b5578b74317074f1c81b8154862e0e9e1ed551a18b838143c722cf96a970823a70033946862e0dc6ad1077b5546862e0e9e06f051a18da3a1bbc59aabc43170743776ab3946862e0e050f036aa8d3c5c1b8d5e39036f28c823a143c41aaa3431706e2e70040df6b74e17074d1c81b5546872e0e9e06d557218b83a1c3c7206d5519a4502378e425bca34317074e0081bed6e5c1d041a20d551a18b838183c0df6b743170a43a7003ede4b74317074d1c7dab90c5c2a0e9e39036ab0d0c491d3c0daaa34e97070307
  | 6, 11 => 0x7dbc96e862e0e86ef036aadd0c5c1d0d5e4d176aab90c5c1d3c71e4a3431706a28781b5546863c13074f036aacd0c5c1d0e1e06fb5ba810c5c1d3c0daaa34f1707028781bed6e9c4317074ed561add0c812e0e9e06fb5ba00b83a1bbc71e4a3431706e3578e441f6b74317074f1c6728d0c5c180b9e39037da8cca5c1d3c7206d5519046e2e78e40d46802e0d450f1c81b81aaa3348a1e18d551a18b83a18b80206b743170740268e459aabc3e97074f0373b5546672e0e9e390351a00b8371abc7236fb5ba18b83a76aa8d0c812e0dc6af2681b5546632e0e9e38fb792b90c5c1d3c8e06fb519707e3a781bed9ab74317074f037428d0c5c1d0bdc01036aadd0c5c173439f6a34017074377
  | 7, 0 => 0x47206d52e0e82e0f70047206fb51a18f628781b71aaa343170742880040d4686351707437781bc1aab651a18b83a88e40daaae51a18f62880047206d55328c823a70040de0a34312c7400781bed46863c1707437881bc1aaa343170743880049a06d551904742878e40de0d551970741788e40daaa343170741380047606a343170300478e40daaa3431707424881b5586b7431707437881b5596b751a18b83a88e40daac351904740480040daaa340170740078e40daaa343170741488e40daaa32d104742880049a06d551970301778e40daaaa43170742880047206fb51904741270049a06a32e104740470040daa863b970740f70000239036aa8cd22860040df6d55ba18b83a781bed46862e0e86e35881b556ea343170743088e40daad451970741788e40daaa34317074038
  | 7, 1 => 0x8e40daad451a18f62888e40daaa3431706a2880047206fb51970301770047206d52e104300f78e40daaac431707428881bed46862e12c743780047206c351904740478e40daaa3431706e35881b5546862e124743780040df6a32e104740070040daac351904740078e40dd6a32e12c823a89340daaa343170743380000206fb5ba18b83a60047206d53f970740f78e40daaa343148742880040daaa3430f0741278e40df6d557218b83a80040df6a343170741a70049a06a3430e82404781b9d46862e0e86e30881b556ea3431e0b83a88e40daac359a18b83a881b5546862e0e87019881b5546862e0e86e08891c0daaa343170a43a88e40df6a343168a43a80049a06d557218b83a781ba1aaa343170743880047206fb51a18301278e40df6d551904742880049a06a34317030047
  | 7, 2 => 0x8e40daaa3431708e3a80049a06f051a18963a781bed46862e148743788e40daad4519f8b83a80047206e951a18601270047206d543060240f70047206d5431ec500f78e40daaa343170740888e40daaa343170741b89440daabc51a18b83a88e40daaa343170740a80040dccd551a18b83a70040df6a3430e8240070040df6a340170743770040ddcd551a18b81870047206fb57218b83a781b5546862e0e86e2188e40daaa340170b43a80049a06d559a18b83a78e40daaa325904742880040df6a343170300070040dcad551a187412781b556ea343170963a88e40daaa343178b83a881b9daab751a18b83a80047206d5208e8240f70047206fb51904742878e40daaa343170a23a88e40daac35ba18b83a89340daaa32e1047430881bedaab743170743788e40daaae5190474288
  | 7, 3 => 0x40dded551a18b83a78e40daaa32e0e82e1288e40df6a32e104743588e40d46862e148743080047206d5208e8500f70040daaa3430dc301270040daaa3431706e2e78e40daabd51a18b83a88e40daaa3431ec502380047206d52e0602e0f78e40df2d551970823a88e40df6d55ba18b83a88e40df6a32e168823a800472065c208e81e04781b5578a343170743788e40df6a32e104743088e40daac3519047430881b55465c208e86e0480040daaa3431707030781bc1aab751a18b83a88e40daabc5c218b83a80040daa5c208e81e0070047206a551970823a70040daaa3208e86e1270040df6b743170743778e40daaa343170923a88e40d46862e12c7435800472068636170740f78e40daad451904742889340daaae43170742888e40daaa330170740480040daa862e0e8340f7
  | 7, 4 => 0x8e40daaa3431707406881b5546862e0e86e3580040d465c208e86e0478e40df6a3431ccb83a88e40df6ae43170742880047206861d0481e04781b95aac351a18b83a881b5546862e130743788e40df6a340170741280040daa861d0481e0070047206a551a18741278e40d46862e148743588e40daab551a18b83a80047206a330170740478e40daabc519f4b83a80047206d551904742e70040dd2a343170600070040daaa330170740070047206fb51970741178e40daaa343170740580047206862e0601e0470040d46862e0e86e02781b556ca343170741289340daaa32e12c823a80047606fb51a18b81878e40daaa343170742b80040daa862e0601e0070047206a551a18b818781b5546862e0e8701288e40daab151a18b83a88e40df6a32e1487e3a80047206a34017074357
  | 7, 5 => 0x81b5546863b970740488e40df6a340170742880040daaa334970740078e40daaa32e1047421881b5546862e0e8663188e40dd2a343170b43080047206f04312c740f70040daaa343170741978e40dc0d5519047428881b555ca343170743788e40df6a3401707437881b5546862e0e86e3380047606d543170300f70040daaa32e1047438781b5546862e0e8702880040d0c5c1d03c080070040d4aa343170740070040daaa333970743770040d46861d0dc240478e40daaa343168a43a88e40de0a34312c741888e40df6a32e12c823a88e40daaa343170742d88e40daac25c218b83a80040d46862e0dc300470047206d55198cb83a78e40daaa334970740488e40dd2c351a18b83088e40daaa3208e8502380047206d5519a4741270047206fb5ba18b83a78e40dc0d551a18f6288
  | 7, 6 => 0x47206fb51a00741270047206fb519707e3a781b556ca3431707404881bedaaa32e1047437881b5546862e0e8700488e40daaa32e0e82e0480040daaa451970823a70040daab651a18741270047206fb51a00b81878e40daaa3431ec5025881b554ca3431707437881b556ea343170741288e40df6f851970823a80040daaa3430e8701278e40da8a343170a43a80047206d5518e82e1270047206a32e0e82c0478e40daaa32d12c823a88e40df6a32e148823a88e40df6d551980b83a80040daaa32e0e82c0078e40daaa343170741c80040daaa3431707018781b5546862e0f47437881bed46862e0e86e1280049a06e951a18b83070049a06d551980b83a78e40df6d451970823a88e40daad461a8c823a80047206a334970740470040df6a3431706e3578e40dbca34317074288
  | 7, 7 => 0x49a06d5519a4b83a70040d6ca343170740478e40daaa343170740980040df6a32e104743778e40daaa343174b83a80040daac351904743770040d46862e0e87004781bed46862e0e86e2888e40daaa334970b43a881b5546862e0e8702f80047206a32e0e82e0478e40daaa3208e8502580040daaa32e0e82e0078e40daaa3431707a3a88e40daaa3431c0b83a80040daaa32e104741a70047206a32e104740278e40de0b851a18963a88e40db0d551a18b83a80047206fb51980b83a70040daaa451a18741270047206d551a18f62170047206d551904301270040daaa451a18b81870040d46863b9707404781b5546862e1487437881b5566a343170743780040de0a34312c743778e40daabc51970823a88e40daaa3431706e2e80047206d55199cb83a78e40df0a343170a43a8
  | 7, 8 => 0x91c0df6a343170a43a80047206a32e104300470040dcad543170740f781bb9aaa343170741880040daaa32e104300070047206d551904742178e40daaa340170741288e40daad451980b83a88e40daac351970741780040daaa3430e8341270040df6a3431706e1870040e04d551a18b83a70047206a3430e8240270049a06d551970741678e40daaa3431ec500480040daab751970823a78e40df6a343170741388e40df6d5519a4b83a881b556ea343170742888e40df6a343170742480040daaa33f970740070040daaa343170341878e40daaa32e1487e3a881b55465c25904743780040daaa343170742a70040df6a340170740070040daaa3431b4b83a78e40daaa32e104743580047206a3431703002781b9daaa32e104743788e40daaa343170743488e40daaba51a18b83a8
  | 7, 9 => 0x40daaa343060240078e40daaa3431ec502180040daaa3431ec500070047206fb519a4b83a70047206d561a8cd23a781bedaaa3431dcb83a881b556ea343170740488e40df6a3431706e3588e40daaae51970823a88e40daaa343170741588e40dbad551a18b83a88e40daaa33f170740480047206e943170600f70047206d530170740f70040ddcd543170740f70040daab751a18741270047206c651a18b83a781b556ea3431707408881b556eaf51a18b83a80047206d5518602e1270040daaa3431e4b83a70047206a3208e8240478e40df6a343148742888e40daaa851a18b83a80040daaa3208e82400793c0daaa751a18b83a80040daab751a18b81870040d48a343170740478e40daaa32e0e8422088e40daaa3431ccb83a80040df6a3430e86e1278e40daac251970823a8
  | 7, 10 => 0x47206fb51a58b83a79340daaa3431707421881b556ea32e104743788e40daaa34312c943a89340daaa32e104742888e40df6a340170b43a881c05aab751a18b83a88e40df6d551970741788e40daaa32e104740780040d468636170740070047206a3431ccb83a781b55468636970743788e40daaa343170742c881b5546862e0e86e2e80040d46862e0e8340478e40daaa343170903a80040e00d551a18b83a70049a06d551970741770047206fb51970741670047206d561a8c7416781b5546863c0e86e28881b556ea343170923a88e40daaa334970963a80040d46862e0e8040070040daa5c208e86e0f70047206d5519a4b82878e40daaa32e168741788e40df6a3431706a28881b5546862e0e8703080047206a343060240478e40daaa3208e8500480047206a3431ec50047
  | 7, 11 => 0x81b9daaa3431e0b83a80040d46861d048080070049a06d551904741270040d46862e0600800781bb9aab851a18b83a80040daac35ba18b83a78e40daaa32e148823a89340dd6d551970823a80047206a3208e8500470049a06d551970821878e40daab351970823a89340daaa3431709a3a88e40daaa3208e8502180040daaa3208e8500070047206d543170740c78e40dc0a343170742380040df6a3431dcb83a70040d6ea343170740470040daa861d0dc240f78e40daad4519a4b83a88e40dacd551a18b83a80047206a32e0602e0470047206a33f170740470040daaa3431706e3570040daaa32e0602e0078e40de0a34312c743780040daaa33f170740070049a06d5519fcb83a78e40daaa343170741d80040d465c208e8080078e40df6a343170741b80040daa862e0dc300f7
  | 7, 12 => 0x47206d55728c823a78e40df2d55c218b83a80040d0c5c1d0dc1e04781bed46862e0e86e3080040d4aa343170743778e40df6d551a18f628881b5546863d170743888e40daab751970823a88e40daaa343170763a881b556ca343170963a881b95aaa343170741288e40df6a343170742180049a06d551a18301270049a06d551a18f62870047206d52e0e82c0f781b5546862e12c743888e40dd4d551970823a881b5546862e0e8702688e40df6a32e104742888e40daaa32e12c741788e40daaa3431b4b83a80040daaa343170702870040daaa343170740870047206d551a00741270047606d551a18301278e40df6a32e104743788e40daac351904743780047206f051a18961878e40daaa343170602e80047206fb51970741779340daaa32e104740480047206d534970740f7
  | 7, 13 => 0x40daaca51a18b83a78e40dd2a343170601288e40dd6d561a8c823a80047206fb51970821870047206d561a8c821870049a06a3431b0b83a78e40df6a34fa00b83a8
  | 8, 0 => 0x206a343170743702380239037da8d0c7b2e0ea000008e40daaa32e0e82ce009340daaa343170963a80047206e96aa8d0c3a09447206d55c28d0c5c1d012639036aa8d0c5c1d0dc252000047206d5519a4b83a70047206fb51a18b83a1ac47206d551a18b85a258ea4011c81b5570a3430e82511c81b5586a343170741890047206f96aa8d0c5c1d400239037da8d0c5c2d0ea239036ab5186a343170752000047206862e0e81e0470047206fb51a18b83a18400206d551a18b83a1b8120000081b550c5c1d03c00e000047206a551a18b83a78e40df6d551a18f65c1d4c7206e06aa8d0c5c1d0a24000081b5546861d0dc24e0081bc1aaa343170740080049a06d551a18f65c1d400001036aa8d0c5c1b861c011c81a8d0c5c1d0600900081b5546862e0e8300088e40df6d551a18b85a1d480001036aa8cb8411d0ddc01036aa8d0c5c1d0dc510008e40daa862e0e81e048
  | 8, 1 => 0x47206fb51a18b83a0c400239036aa18f65c1d03e0011c81b5546862e0dc310008e40df6d451a18b83a80000239036aa8cfe5c1d3800011c81bed46802e0e9c011c81b554ea343170750008e40daaa343170742188e40dd2d561a8d0c5c1d480239036aa8d0c5f2e0620011c81b55465c208e8510000040daab651a18b83a70000206d551a18b83a1c380239036aa8cb8411d0de000008e40daaa32e0e82ef1c81b5546862e0e86e2898e40daad451a18f65c1d480239037da8d0c5c258ea001036ab0d46862e0e86f0008e40daa862e168740f88e40daaa34317074120248024d037835546862e0ea0010374b5546862e0e80111c81b5546862e0e8502590047206d543170743007c47206fb6aa8d0c5c1d0624011c81ae146862e0e8090000040daaa3431dcb83a70040daab851a18b83a0040024d036aa8d0c5c1d0620011c81b5546862e0602511c81b5546862e16874189
  | 8, 2 => 0x206d551a18b83a0d3800011c81a8d0c5c1d009c011c81b5546862e060090000047206d551a18301270000239036aa8d0c7b143c7206d56a28d0c5c1d0624012681ba5aaa3431707500081b5546863c170743780047206d543170963a07c47206e96aa8d0c5c2d0ea4011c81b5578a343170750008e40daaa32e104740488e40daaa343170742802480239036cb5546862e062239036aae146862e168752000047206d551904741270040df6d551a18b83a1bc00239036aa8d0c3a1404a239036aa8d0c5c1d0dc092000040daaa451a18b83a70047206fb7c28d0c5c1d4002390375b55465c208ea239036aa8d0c5c258e8312008e40daaa3430e86e1280000239036aa8cb8410c380239036aa8d0c5c268ea0011c81b5546861f0e8250008e40daaa343170501880047206fb51a18b8521d4002390351a18b83a09012001036aa8d0c5c1d0480100081b5546862e0e86e308
  | 8, 3 => 0x2390351a18741202380001036aa8d0c3a09001c011c81b5584a343170750000047206a343170300478e40daab851a18b84b1d480239036aa9d46862e0620000081b5546862e06000f1c81b5586a343170743798e40df6d551a18b83a094800011c81b5546411d0a1c011c81b5daaa3430e8250009340daaa343170741280000206d55ba8d0c5c1d38023903783550c5c1d03e000008e40daaa32e0602ee000047206d5519f8b83a70040daaa343170963a1bc00239036aa8d0c5c1d0d6000008e40d465c208e808e0081b9daaa343170743780047206a343170742802400001036aa8cb8411d001e39036aa8d0c5c1d0c02531c81b5546862e0e8502190040daaa343170742800400239036aa18b83a0c03e0000081bed46862e0e86ee008e40daad443170740f80047206a3431707437024000011c81a8d0c6c2e0e9c011c81b5546861d0480911c81bc1aaa34317074189
  | 8, 4 => 0x24d036aa8d0c5c0c380239036aacd46862e0ea0011c81b5546861d0c0250000047206f051a18963a70047206d551a18b85a0c400239036aa8d0c5c18062000008e40daaa34017074e000047606d551a18b81870047206fb6aa8cb8411d4002390374b550c5c1d03e239037db5546862e0e8512000040d46862e0e8080070047206d55328d0c5c1d4000012681b55465c208e9c01036aadd46862e0e86f0009340daaa343170742888e40df6d551a18b83a1bc80239036aa8cb85a208ea239036ab0d46862e0e80931c81bc1aab851a18b83a98e40daaa343170b43a14480239036aa8cb8411d0c2239036aa8d0c5c1d0c0512008e40df6a343170741280000206d543170743707bc7206d551a18b83a1b8c2639036ab5170a343170752008e40daac351a18b81880040de0d551a18b83a1bc00239036aab946862e0ea0011c81b5546862e0e86700081b5546862e0e808008
  | 8, 5 => 0x40daaa343170743709400239036ab51465c208ea239036ab5146862e0e85120081bedaaa343170740080000239037da8d0c3a093800012681a8d0c5c1d011c011c81b5546862e12c310008e40d46862e168740480000239037da8d0c5c0c380206d551a18b83a18002239036aa8d0c7b2e0e8092008e40daaa32e12c823a88e40daaa343170963a14480239036aadd46862e0ea000008e40df6a32e10474e000047206d561a8c823a78e40daaa343170963a1bc80239036aa18b83a0903e0011c81bed46862e0e85111c81b555ca343170742890047206fb51a18b83a1bc00239037db5546861d04a0012681b5546862e0e8090008e40d86a343170740480040daac351a18b83a00447206d551a18b85a1d012400009340daaa3430e824e008e40df6d551a18b81888e40daaa343170741809480239036aa8d0c5a1d04a239036ab5146862e0e8252008e40daaa343170a43a8
  | 8, 6 => 0x239036aa8d0c5c1d0a0472000047206d5430e8240f70049a06d551a18b83a184000011c81ba546862e0c1c00008e40daaa33017074e0081b5546862e12c740080000206ee6aa8d0c5c1d3c7206d551a18b85a1d0c2400008e40daa862e0601ef1c81b5546862e0e8300490000206fb51a18b83a00380239036aa8d0c5c250ea0011c81bc1aaa343170310008e40daaa3430e8301280047206d551a18b83a17400239036ab5146861d04a0000081b95aaa34317074f1c81ba5aaa343170741290000239036a970823a07b80239036aa18b83a1403e0011c81a8d0c7b2e0e8090008e40daad451a18b81880047206d55328d0c3a09447206d55c28d0c5c1d04a401036aa8d0c7b2e0e8010008e40daa862e0e86e0f88e40daac351a18b83a184c7206f06aa8d0c5c1d0de4011c81b554686258e8250008e40daab951970823a8
  | 9, 0 => 0x8e40daaa343170741288e40dd2d551a18b83a88e40daab851a18b83a80040daaa343170743770047206d543170740f78e40de0d551a18b83a88e40daaa343170741888e40daad451a18b83a88e40daaa343170963a80047206fb51a18b83a78e40daaa3431ecb83a88e40df6d551a18b83a80049a06d551a18b83a78e40daaa343170b43a88e40daaa343170743088e40daac351a18b83a80047206a343170740470040daaa343170740078e40daaa343170740480047206d551a18741270047206d551a18b81870047206d551970823a78e40daaa343170742888e40daaa34317074378
  | 10, 0 => 0x47206d551a18b83a7
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xf7d34e3fdcf96137c33a9dc1a8ca7266933e43f485220e2f60ab28b0528edccc5131ea094c58aa9a442b843c3b8687a93476b3442ed17f4421046265022a5d22
  | 4, 0 => 0x951b16738fea66138f583b688e00c9d18ad00eac895921de812124f580b5ae557f8641467b144f8a7361c75a72988069723de496720cb085713d392c708771a269d4eff3692bde5b6903819968cf6cca642aa30a6242af6f60420bb55bd382b15a4d344355d1fa795588dba85538958e5299301d4dc2b52e4c70a7964ba10eb9418667564049d90d3ceb38d93bef3b633b2e8ec83b27019e3aa0ac943a68577d3542e1a334c92fa333e7ffa8336bbf282babb30c2a98d669285ff168279912f826caa69e26a379121ddc07ea1a1dea9d1a0d861817fc442816c5404e158e099a11392fdc0f8e29e80f82fc9c0c81204d0b542e1e0b39c6a00892a73c065f0174
  | 4, 1 => 0xfeb715d8fbad016af99e702df779c1c5f4a94383f49d34dcf4872053f2b2a9d8f123bacef0431c83e57ae7afe355d84ee33f623ee3089bf7e2bb13b0e1ab528ee0c35a22df213948de4dd1f6dcd353b3dcb625e4d8c4ca22d485750ad3d84c32cf172754cc84a928ca770c69ca5e6f8fc919e626c909ce48c8fb433bc8bfb0eac8581f20c760f3e6c31a7ceac1dc008dbf88a022be7c254bbe0c18cab9a0a77fb838a9b1b61516a5b5072226b3a13e43b24bdac8b0b7a8d3b080b3dcafd7473bae16bac9ab383846a8af55a3a69ad876a4beabf3a3395ab49e3e9d2d9d8a08879ce570ba9c41780b9b8ab8b79924e6d497403cba96044c76
  | 5, 0 => 0x2b4aba372a2f02332a21e5f92a1a2f582a0662ac29d067c6295449bb293702db28b26b4b274c55872538f13d243363b9238467e12111370a2078aed5206f14e32028e7181fb567f11ee7da341e7e7a4e1d71ff771d3286951c0ffbb919d0b20c19b3d35716f1f296159ca4c014892b2f147b5d5713fcfc5213cf3eec11ccf03c111e1319111d28420f5d4d300f3a72100cf962ee0c7138520bf41d540bd7d3670b9de0a00a9aad920a2bb2980a16ee5108e32d5f074c2c6f06c5327c05f0e3f4058636d204df2ccd04dadb9104d06f4804792d6a04560045044487c8038eb1110378f649034505f9030fe56f022f34e001db162b010a102100c858e500adf167
  | 5, 1 => 0x51909324511bdbc750e2430350cddf4450a9f7bc5041ad5550379a374fab1a3d4f46cb684e8736924e286cf84de9a5254d37f9a84d32a5094c26af1d4bd2a6824b429f224aea980f4a71d4744a5e144b481e1ead47b2988c46b3b4c5454b02154500a67944f86740442044e1429b5580424bb27a416f4c85409b871d4079af0b3fb87e583e56bcb03d8774853d5d4c723d3bd1ad3cf853493ca4d1963c99fd443c4709a83be04ae53aa9c10139dacc2c387a57813864676937bc16793760ce6736f4c94436e64c3735ffbb1035be03d4359cf8e43593ad5534a81dab324e0be7312e6e60308a75b12fd2d7db2ecaf49d2e0d01802ce660a32b893a602b77dd1e
  | 5, 2 => 0x78a53504785326dc781416ec775f81ec76f21e547629d91c73a8841672d27427726c2f46726a5542723b440472035a40712b1c5f6fab04c26f28b5796e8404146e78d6c86e3df5116e279f116d9e388d6cd36b136c0f357f6b6178da6a4a084a6895512166ef7713667685146644b7d96554dba065238ccc648b1c5963b17a64631d90f563058c566301ae1161d7761f61d4c494614cd8615ecc28ea5ebdfda65ddc8fd75dd9244a5d27cc485c0dc4675bb88d475b5de9cc5b4f2fa359f7a1ca5975e9a9597281115955340958bda9f458944a59573910c9571897bd564954a25624fe3356042cbe5562af8154d52c5c539f1daf539efbed53930f0852e73baa
  | 5, 3 => 0xa174f565a06972caa0590e459fcd886d9f8289379f3fb3399ed5aaa89c3a1bb29be113059a97e00b999686c09992a0cc995e31a9993bc6679918989a9903243198b0af0a9737c44e95d9b21595ce84c9946b453692ec4c4a924297a492125440917deedb91409aba90fee37e8fc78c038eeb70af8d6119ca8ce75c1d8caa89a18c86a75a8a381eac89cb8e91899faf128888d26c888165f487c672ab868c063b85a391a08599533e848c1a2983f9880f83d5b48883cafc728377532b835591538323e70182ffa1f581387e4680b3d4677f36a5937e9640087db25b077d26cf0d7bb14f7d7ad2a8807abf9da9792ae1cf7913c4c97903604478bd194078a9bf67
  | 5, 4 => 0xcca7eec2cbc0dd9acb9b3295c830fd4ec7f95bc5c7c546f6c7b85a20c7b4bccec7b29b40c705c0f6c6d33892c336c106c2534764c1822fb2c0ec34c1c0b3dfaac0a949f5bff4b0b2bfee261dbeec2324be1ee71abb96ffa4bac158aaba12a0a2b96ec922b88f64fcb54e4951b53e8225b4fccae9b4438798b3ce0739b36aeaf6b3180292b29bf861b0d85da3b060ae69af757669aeeed6bdae76c616adc99d20ad289ea7ad1156bbacef6004acef013faccfac60acb88f5aabd6aa6eab269df5aaaa3611aa96e8e5a91004b2a7c1460da6e25a5ca6cfaa9da63c7beba63695dfa5f4dea3a5bfc25ba57195a0a52ec7e1a50c9425a3fde91ca22f5ec4a1fd7764
  | 5, 5 => 0xfc10903cfa8092e3f896c6d8f873a0b0f8597af0f8592389f85838b2f8318659f68bad15f66f8747f61147b7f5973f85f4fdae2bf3bee3a5f28d1023f0fe8184f06c56a3f0207820effd78fcefdad6bcef1af4f7eef07eb3ee703169ec74a5fbebd24084e90337b5e850cad4e7ec2415e7a6724fe79d8958e61cae95e6109d26e4451996e3fb0820e390792fe2f14630e29b340ce0b9a53ce098bc70e06b4415e05c5f21dfab8881df8e549adf8a26c8def9c864dee436cddd13c686dbcee64fda76b89cd91e51f9d8f62f18d8b38d05d7613491d7514f6bd71f7d55d5d11b94d5cf64fcd484ffabd47b45c3d40e3d5bd35b8e5fd18e5a95cffb27d5ce17b7d9
  | 5, 6 => 0xff122822feb0cc45fe6086c4fe3509fffd74dc01fcd7b530fc6b6f29
  | 6, 0 => 0x2f6c40c12f4e23c52ea05e6e2e0cce3a2d6196402d0d92052c32a6fa2bbd1dcd2b9dc8ee2aead11a2a17a3aa297bf6872971b200294e7e1527c07d92277b358526a95ea125fb9b2223c5808022db742f2285a3df20fdcb2f1f8e5a1f1f4eac5e1f3424251ef2cfaa1ee5ffa21cca639a1caf11b01bae7ec31b2a5a321ab222121a459a25193597a218c5a6be188e1fd1185ddc6d17b961741701a95a1444237d14345c5113f2a51512dafe6b12c3e16511a90fea104af15f0cd78e680ca7d4990c661d5d0be4db6b0acc849a0a16849f08b0c8250807b55b071b71cd06b720390608396505c584c905c365310526746b04fbd9ec04f1b8990493cc080488cb34
  | 6, 1 => 0x503a1ab350258df14fe498ee4fdffd4a4faef1f34fa3590d4f0a56504e03e24d4d6484284d1e86bd4cc9a9a44c722f8b4c1e72594ab49dc74a76db764a6c47344941ba2c491f1a54487bed1e47d154594794f5b546e4f60746d1bdca46d0e1744690068e459e14d94529a5c745215b49451288c144b1a28c44a95ffe4377ca46433af3c242f0e24c4146f64e40ead2e74066bea33f52394d3f20a3cd3ee242da3ed1c41c3defa2903bd505b33b8f09283b68c8cc3a98c5e83a69faf3390dda0438fc17eb388989a638142c2537d7bc1f376bb76035bdf30b357308ab34941519340c9eb333cae777331b348d32b340cd3299b4ac3122cbfd30c622cc30831958
  | 6, 2 => 0x78d22861788ea2a47873ccbc774887ce773eb4847665e0ef74b441bb73f5facc729af9d47240680f71b9382b715acdc370c2ca68705e2f1b700fde5d6e9c53016db82e9e6d3f2cbe6d1563ef6cd3acb36b9874fc6ad41090699a414f68f75cb6687a9fac67779b7c66e0c88d65b424e0656288a1652a8bb06501e82964badb8f649f4db9645d967d6444257b623ae0256192d9f35fffea4d5fbe33115de016d25d76921c5d6e4f8e5c7fd3415c24c6745bef195b5bce9d095bce05ba5a95d4305a1ce3595925af305829b71b578543875766722256e333e256ab4b4d5585314a54f2479b54a79de853f3885753051d9e52f376ef52db379e52c4082c5256f95f
  | 6, 3 => 0xaa38794ea9cff00ea9423200a92c4dfca75bea32a6c43702a6708735a5bb553ea56710bfa3b79933a2acd677a2717e5da1ea8590a1a84cb2a1912faca0bb806d9f6f89379e8b61ee9c43d5649c31abd99b57ebed9b4c8a4b9a2e7f02988d856e98187869980db0139758e31594ec8d0694a7b7429492d31094898781923fa5819112bc0490797e9990138fa78f77e3c38dad154b8ceda6518cabef158ca2212f8b2663be89e03d2b891157c18807e14b87dfa46e87a84577874dbd038718553a86d60dc986422fb38614a90985ea0282851fe7fb84d6caf0843f247d83f378b983397c59833238cb827a420d7df8bc797c3521bb7be2c7b27b64a68d78eb7df2
  | 6, 4 => 0xd7210e1ed6df28b8d50badf1d4ad70a1d46df32bd4017bfed272374ad1483b36d0b19afbd06fefe5d0272b01cf48ea18ce23c9d2ca19c551c8fca70bc8f5a677c8e6ddadc7da59b9c6e70f4ac68b7d70c5d9afe9c50c2d37c38759dac294df9ec1808f14c11118aebfd0add1bf826b38be6ce2adbdd80a65bd647055bc500f34bbea9162bbe88111bb8f1f19bb4f1a03bb2cfe2ebae3c5a1b99301ebb8ed7bf6b8912a7cb8618809b83e6ecfb7f74297b7d59ff5b79c1589b4b81289b38ae236b2e8df1db29db208b294d619b1dd15d6b1278ed4b0dd67f9b0d29fa3b011b5f3ae90f293ad893ed5ac633fd9ab777aa4ab1c8949ab049511aaf7f33aaa684c10
  | 6, 5 => 0xff7669fcff2b7d62fd52f29efcde4ec7fcc3ea1afc98ff36fa8ea272f8d419fff8c70a75f8b930c0f8b5dd6ff7f8fe5df6f95080f646353af6456141f62d9e7af61dc23af59a1569f36d9f0df2acb227f20d3dd4f1ad8684f13871d0f1207d98f1082e6cef48a525eee0d94eedf8348becc0dd74ecbe01d3ec975846eba063cdea71d8f2e9f34bcbe8d885c3e82ab913e8204cc1e7a50aa9e6bc4cd7e6a7351ee692bbf1e666148ee5d990cae5a633aae581e067e4e527ace4b088d2e31941e3e2d03438e2c0d69ee255cd13e1f57c21e1abcd3de19e8ee6dfeb9d49de9dcf5dde6fb0a4dc9c2fb0db6677f2d9ea841ad932c3d7d842f515d839ca6bd7c9e682
  | 7, 0 => 0x25b89ca6255bb9aa237ea96c22b8a83e2293d1b9227d340620eefd8e207669402013ced01f88bfb71f47087b1d1a2dcb1c01c67a1a751e4a1a4fee7c18882223184e3ab7175e443116e54e49162576bc15a6191614f9ce601466fa7113ad6adc139e38321362ceb812ee45b812c4044d12c3bc121059e512102bc5580fdaff2a0fcb44aa0f908e4c0f71774b0f530b8f0e08a63a0de116c00d70c2e10ca75c270c7f19010c092a440b9185740a94bce70a85081d0910556d08c0f8b9084f2932082c0ff8082a0dfe07a7e022079ca36f077d1ce2061f79f80515bdce04506b3e03d1855602e72ec401e5b7aa01b02eba01a2b0a3019f0e8d01409e7200489980
  | 7, 1 => 0x4e7cddfd4e1fe3e84dd792854db597db4da3697a4d00499b4b8d327249cb09b748c74cea48315dfe481587e447cc174147ad9b6745e3695c4588961d45593b10451783d4451229c344fe2e4344e333b944adab12443b744943e8eeaf40f6cfc740b8c46f3fec11323fd0c5103fb464903f18c3423decfadc3c015fe63b9802db396b284138e0a06938e05e4638a75a5837fa6f02350c99a4344342de33767a9433300dcc3320ef35330403b1325fe2ca31dcb11d3168117630fd0b48302333c12ff301122fccbbd22f71663a2e8197632b92398b2b8dea7b2af7e965297e16b12923d74229031fd028f0b4e8285e56ff28276b9427fa0b9c27f3d4df27413d5c
  | 7, 2 => 0x7d7f0bff7c694a677c44994e7c27e2f47b80a4257b579f2b7af2846f7a47bfb87923b99277bb80ea7783f9fd76075a7775b388a2756843e074349aef736faf3b7175348e70b3033c702b0ab96f6ceca36eeb66f16eb215e86d76ab4d6a57820569e0932769267b8465279ed164619bf462277386610c44d5609106d15fc392f65f70d72b5e21578e5dd719535c05056d5b4c2a5058375ac257f5176d57cb8bb357c900bd568f65af563ce0155633ef50553faee454c64f76547c920e53b0cf2a5332c37b531e5a63524d998c5225176251ece33051a28c535193cd3b5152e6745100d41050c5ceda5044ee1d4ff268834f9451454f42ab0b4f4213364ebba280
  | 7, 3 => 0xa87ddd90a69bfac8a60cb4a1a5c797f6a5c0f5b8a585e0baa49c7ed2a493ef05a46974fea3a6a5b5a3281175a2bdc84ea1801c62a08895d6a0501af69fc094b49dd76e359cfd31fb9cd6a2889cb6ce199ca9e46c9aefa05999352b7d965f6cda9643fb8f955f05319468e2d792e6346691bd77ff91a91af9908b459e901938148ff0e4be8fccad668dd70b388d02a8668bd78f428a6321e58a55f30689bbb13c89a66d2c895da1b28913fcfe886e5aba87bcdb4987bc354687a59e928647c7e9858879be856661e38515402883f1de8983e084ab836aaf168171bdb480b053747ff3a55b7f6c07bd7f579ea57f4941c77f078a8b7dec8e617ddbd9ce7dd14992
  | 7, 4 => 0xc6c1715cc61896e8c5f81a96c5dd0d04c59b55c8c56f8aa2c4b198b7c3f7c255c3f062ccc3db4fa5c224db20c1c9ddcbc17debc3c16982abc0caff9bc0963ebbbfe75632bf9a46a6bef5d312beade13dbe1c69cabc5fec9bbc097b38bbaef544bab7f788ba945977ba4bc729b98a2df8b8cc834db883ac58b81b895cb7674ef2b6e427cdb6157509b511673cb4c3e21db46d7ff6b44fc6f5b447a7a8b2dedc73b2aef4dbb214861ab1d111cab12cac06b02b5f9bb019c8edaedb2019ae424d55ae066132ad181d74ad0ea464ac4251ceac04c634abca0e88abc0ba21ab587a71ab3275ffab293937aa828938aa563970a9e0e809a984684ea975de2ea92090f2
  | 7, 5 => 0xe9f84334e9ec327ae6f13bcae3a1bae8e2d5ad27e20b830de193e713e1652c4ce1003645e0a6c438e09dc4b9e0522c32df78bd84df584132df575d0fdef346c5de347a32dd768847dcce3deedc051b5edbbb6b46db8e2ac9da8ecd5bda5a80b9d9e635b6d9021cedd8e6d848d83e0a76d7ddf75dd7984114d6b166e1d683c65cd5fa7a20d5ed6d15d485f37ad3dd1137d369a173d34e14e7d315eb19d253a088d17a60a2d1693c48d1489be8d0c62f5dd0acab3ccf540947cef4cfa6ce930f54cde4fc8dcdb960a4cd78f861cd374125cc4e9a7ccc0fdd44cb6def7fcb63b414ca7a4c88c9bdd3a9c9a4f812c8dd12bfc8c50518c869666fc83b46b5c7a00fa9
  | 7, 6 => 0xffee8b1fffd28b01fe82a484fe05f3acfdc43c70fda2808afcf42f50fc1846cdfb05baf7f9ae877af924592ef7b40ccdf6cb9ebcf4777843f45e35dcf4412351f41d5be6f366067af34c9c89f2fab59ef2315ed8f22bacf3f21ddff0f1d5c8f0f1a6f8f3f0c8d0e7f0a97293f09e71bff06dc41aed5a920dec6f8ba9ec300be1ebe3807deba1c941eb24901ceb1ed58ceb189018eb0c95c6ea8fc196
  | 8, 0 => 0x55702b0154b93f23546ba13c52eca247521be0d5514053d8502359954fcb43744faa22814f66692a4d4777d24b0b2056490ba4604862276847973703472e7e77462e98eb4255766841015d394003b0793f16798a3ee191483e7b4a083e3944cd3daf50223cab3b713b9177683ab3211d39e982553810fb8d34b0a7fc33fc92fb317a79d330068a9129f79f4c24f646f42342f58f22cc87d8228e34cd225bb3ef217af30520e1de621eb12ddc1d068fc41bb8e8641b50fbe71a83070a1986c9dc18fc9b9018b58a4317ded4c9178c4f2f17419b01149f3611149a304712a84d0612a75b1d0e4fb8b50d7fac5e0bd7b74b028c0c5702463ee1011295f000c1da4c
  | 8, 1 => 0x90034d1b8e5b58088b0aaf7289b8d5898912d886888972e98810e076871d45c08706f82d856f5bd38339980b826cb84981e5add580f3754e7ffd50577efdf2e97efbdaf17df999f07daf5bb57d27c8ce7c7bb2c47c0766a27c03ef607af43a037ad3bdb17a22df93796af876779f56d97796625a778056e9773e5d8b74ec57d07363f534717aceb570f3e5f96cd88bfd6c0f35376b98395b6ab48e4a68fdbfec67082afa66a025b86560d87f64ea6c2563b6c33463037797620e5e0560cf122960a608e65f9b69385ed172ca5df953865b603bc95b4302ab5b010d7c5ab618ce5a849a975a30029159ffe03c5950f1a658b8a0a857db691a5633740755a30019
  | 8, 2 => 0xdc724c46dbc7e8b2da943fc1da6730a7d7f3cbbed774e5d6d73a36a7d3607d44d1a9542ccf6427dacf511c5ecb30bcd3c9fd13e2c801965cc59fda58c55e231cc517c378c47e9c4fc46c3167c2bcb9dbbf86e0fdbf2edc2ebeaff646bc6a7a0dbac284faba9b8db4ba949c4ab8e4649cb8777ed1b68033b8b5f3f617b5374793b44a24b8b4412539b42bd361b2be76c8b035bc26ade15bcfadbefac3ad7f7afbacdaeac8acc67250aba741d7ab3ba194a8ec3f60a840aae4a82953faa70d01f3a6c1f16da42c4252a3a58a7da2fe22daa2f89961a1d7e1fba0a4390a9fcbe7bd9e1dad089bbee8a099aa0465993fb8ef98e725459793c34c95df9cd99276b204
  | 8, 3 => 0xfda2f005fca68050fb9d6c1cf949de1cf9357504f8bd02b2f896f1f4f789038af65c08bef4babccef32c2037f2a2f1a6f12580fbf09f62d2ef2c4ba9ee1bda18ecdd5995eb1b118eea528eeae91ee5f9e8160beee7d16286e79cd046e68949dbe66e16dbe439958fe0930053df030dccdd84ae39dccb5f93
  | 9, 0 => 0xfc4a8ea8e49264a9e0009cf6d5e99f61bdf5ef6ab8bf67a7b1eed1ecaf6b49329ed41d5399433ad88c85317c807e4b487be40b6477cfa2d2757b427b60d99f9b5152bc354faac722388dcca5347272a92e27fb17221e814320ead8521c0587e8
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 2, 0 => 0x20034bfd
  | 3, 0 => 0xe60159bae53a31d6e1c663b8df33e58cdbf9743bda3e8702d7ac08d6d31f3be5cbd87976c6724f41c2e71340ba6c5de1b71db39ead15a461a8af55a3a699bc719b11c5c16789568e676cfb305f4cef895bfe454654c7a00450cf16f73274816e0d81f7970b20067e
  | 4, 0 => 0x8ab308ab89be79be8639b73782711d667f43db2a7b3d58407a73548478ffe0d873f91ebf6eb036196e279f1168c90b4967c9897a671fa7e762d45cd061c9797f608a0f2f6021771c5c33ed255b4d918f571193a44cbdd76e4c0a2bee4a59151f4988b2e246184b1745bb8fac44300c02437e4be541f9444040bc3de43f1674ed3eac182f3cf853493b8760633934612e387a5781322d31732f5ac3672ce5449e2bf637bf2adcc79f2375c26621dced6c2078aed51e02faa51aab597b1647606516210130159ca4c013d3c5d4138e8304124e20a1111e1319111d28420cf07e700b66dddd0b1b85d1058f969d048fe8c0038083370337d99a02f6225e00be9f33
  | 4, 1 => 0xf737fd0ef44c0f84f4467071f3bee3a5f32cf63beec12678edd4debbedb1e641ec9f6d0eec646507e9109daae7842576e64f2146e62153c3e518149de3bca31ae28ef8cce09a18d5df86b79adc005257dbd27753daae5c9dd8890223d862634ed8431ecdd756f7a8d68adce9d4117778cfdbb8a6cee2a130ce5a16e4cd99bdc0cd19d4a2c8987029c6bd7f14c6b8f413bea122e3b97d5b62b93dd46db6b24804b30bba13b2e8a5bbb056278faff7e188af5f9801aca2a22eab5feb6ea78b7d2fa4d2e688a3d80eb89bdea4f9994cc9dd992ca12c95434f189298b214926d08f4922306ac8fefc57d8fcf3db88ef25c208e9eb2d98e4b46af8ca00c4d8c5fddf4
  | 4, 2 => 0xfe061480fbb5f8d6
  | 5, 0 => 0x3c07672c3b8207033b67bf8a3aa9538139ff2ef1398921e239342de838f276ac37fb01833736c05d3580b71535087d643027a29f2f1569d62e40d4702d9f48062d114ef92c7d831f2b1000f12b0ffa2e2838657a24e620ac22db742f225c8de620f1e9b520ae63f81fc361321f83f02e1f6849221c5381761c2bf51b1ac6e1bf1a82b4dd1a751e4a1a3323ff1a16b86418f3f7c618b8912117687113159ff51e153de44d137c0877136d27201341ea181290a35711de7fe711486fc010fe90d810e4dfcd0f3540920dd857d80db0d17d0ad81e110a52dd1007c05ee406c3be8f058f6357058e10e2058e0ccc0493fd5403b2e8c702c8b96901e5b7aa01a8869a
  | 5, 1 => 0x66f5656866c1fb30664eb71765e404da65a5d7486581dc8f6424b64c636e00ed6341ec556162d2485f299ad15f1325f35ed48a505e6134eb5d7f6b7d5d6e4f8e5d3db4415c24c6745b01f1b95acab8bb5a3eba9f588be3d657fbea9e572c5d9255f341a95495efd153655ccf533c4a9d52ea20895136e9e74fd0bfac4ee3f8564dfc22194d86d2134b95473a4b8e07724b1d5bf149b6ff4948f640684784799b4754b7b9470ef07646cd393a46b2c66b4679ffa2461b7fc84544fb724542cf1f447020ca4370e1e243387d3a43008b5642ff1bcd4184d2f8409a6859404b1d393f65b9c93f4bce4f3eac0c933ea0df473def954a3d960d2c3d2c80b13cc77896
  | 5, 2 => 0x9a5be0f397c980dd95079cd994e4e9ee94e2aa8794b7199a924f1226912fdcd790c271be90150ad08f7fd6148df635818da9322e8d1b27e18b6915f78aec11eb8920ac2c8775f3e1870a276087017a2186ebf4a0859a56d18412dda083dd22bd83ade68b82fa190382f0090f8129757980ad62ad8097736180679ad78015a7387d4a2a3f7c8af72f7c822d717b64a68d7a91f89e7a6a516978d22861788ea2a4780d7e3077fcb53a7785ba7a7516db5c74cf74e0744b2b5572eaf53b722a8b9c70494ffd6f9045306f813f1e6dc716ab6cd1ffc96c9aa9736bdbf8626b9ff54e6b34987f6af112c26aa8692569aaf7ec68da80f968cfb8a3683718ff67e59d46
  | 5, 3 => 0xcff72cbbcfed85f2cf953d97cd80ab68cc40beeccbff07b0cb6f03a3cafb3583ca735831ca2dc0ddc987e047c7804d56c6bf63a6c5b96eb6c4d4a768c4426012c3e633ecc38fbc49c2899b1fc20b66fcc1e49359c1ca36fcc0bf2a1ec0a35d37c037b09fbed71686be076cc1bc33999fbb828c00baed2c5aba436bbbb943bddeb7d35cd2b585c198b56d3ab2b36abd94b2fbfb3eb241bfecb0dd67f9b0d29fa3afe8a8fcada60bcaab5564f5ab35185aab049511aad1fa0aaa22985aa9d65ea6a6c43702a65ad3caa502f2a0a4cb091aa48480d7a43f85aaa3fbfa8aa3350fc1a2e719aba2742611a040896b9fe41f6c9e607a809c7acb719c6c895d9b096a3f
  | 5, 4 => 0xfd1208effcb788f0fc5acd85fbef0035fbebf6b7fb8f641efa44a6ecf81a8fa4f7ceb347f3d6993defe1162def1eb7a2ef0f6087eef17f1eede8364cedaa46c2ece5a01cec975846eb5a914aeadfdadceac9822de9a8e2d7e91fe4fde91341c3e61d43a0e559d361e19919bce14ad65be1498462e054ba27dfba88e6deebf1f1deb8582fde39b556dda3a52fdd3a0779dcf8503ddc9f91b0da6148bdd91c8452d91193fed841886bd7c86f08d7c4872dd6e318a2d6ae127fd5af0a3fd51a9060d4e2b29cd4ccfa03d39dd0fed325df68d2eef8ebd0e30827d0272b01d011494d
  | 6, 0 => 0xcc66e3b0cad6f940c9be5f60c98e55c0c0688d60bd08d8f0bceb8200b9c38190b84cecb0b7973020b78a62f0b6c8a150b55d7210b1af08f0b141fe50a9119b209d0ea9e0945a130094275910918728608df0c8b08c8c0f4086e648f0854e10407ef736207e192e507b118f6078a80050784f5e10766c6e60738f088071b4ceb06d5596306ac106a06933fe506612f65065dd1e50654dc90062110120608d66f05a6e9bc0532561705271c3004c4491e04b3d97d049da27d049054a2046621660432f49d03e4cac303dd18e8036f556d03397749031dc9f902df05770285665d0283718d025eb1d402463ee102447ab101f2fe6a01c034580153ca400007a8a9
  | 6, 1 => 0x1ceaf5cb1c7431631b5325061b2973cb1adb4d1f1ab756c71a78662c1a293ad61a18844b19094d7719048e3018e99cf518d4238e18d2c49018b5f49318a7e5b9189ababc181eb22e1792f463175cd73116e5838c16c936fe16ad6f3f169c38d21669dbec164fa70d16445307160ebf3315eed70715bfe85414f5422714dd9f7914b9ff4614502e3d139f07b9137f2f1c134b9b8f130e68e31304218d12fe32dc12a6115b126097c0125b6a7a11b8d05b11a87031119327e51167c2c011463cd811379a1810de19821054091d0fd1ee230f530b8f0f369dc60ef5c1ee0e68228d0e54d7dc0e230df80dea3fe60de7ffd20dad0b760da514730d7a700f0d44adf3
  | 6, 2 => 0x2b3699182b24ac382b1fb0c82b0c85c02afda6a42af4e1dc2aeb55932ace87a32accdac42a3815f729ff200a29d7e84229b3e830292de7942915a0b12862d89c27fa07ba27ee9c2327ec0a2427da330b27d654fe278bc9112786c70827775ff9274d282d26f38f4d26c8ae8a2695cb5e266508a9265e6e34265bbfe7263e3bff2634f715262c7a3d2620319c260932812600b94224ead63724c252e824ad39c7240c4e3723d7ca6523cb617d231fce4d22d8f7ba2297407e225bb3ef2251127021d3d658215a1e53213059c320ef6e4d20937b081ee2f6f51ec7482b1e93ff121e8dfe581e5a78431e15b1491dfe10121dead8461d8805341d53afbe1d1f91b5
  | 6, 3 => 0x37ec6eba37c38ac537a9738237609e61373762973722403a3706d8b036a179603641fce335e7df2335d8f2ce35a3ecab353d282c3535e15b3523bd8b349f1eaf34997678348f64dc348b91a83469bd3e343a43043408088533f193f733e71f8533d88cc833b14e77335a938d3350525a3329966533216b4a331f17c8330c4f3f32f9629332d010a1325948a63238da223215f6ac31400522312bb3ff311d823730aacb033085b972306d98572fd8e2532fcfbf8b2fb6fd8e2f6643202f3cf0ba2f2b4df12ee3601e2ecf59692e8b2b222e804d612e5f76522e526cad2e24d5112d2595362c54f1622c5431872c4b2a9f2c33079d2c133a262be20c8c2b406346
  | 6, 4 => 0x4539627f451eea4545103a894510101844fe2e4344d6afb344d68f6d44c12b4244aa9704444fad8d442d016043fb9e03435a7a1e4349e8e54300d9804275c74d4204dd9441e7482741c191ce4157390f40df4e1b40b8c46f4040b087403f5e8e3ff66ff23fc4d9c03f802c3c3eeadf3a3ee6273f3edf13843ed977c73eca126a3e9a726e3e8000f43e4afcd33d8378a83d28c0493c997f5b3c2fe1a53c2106a03c045e633c0221b93bee2a693bed2dcc3bb8c2df3bb8a9fa3bb1c3583bafab0f3b3ee8d93af8b1223ac638af3ab6f9e63ab3211d39f6b16739996d4e393133a83910c62638e39f8d38dcd09238ab06f2385397b2384f41cc3828d16e38076e2a
  | 6, 5 => 0x54ae051b5484b3795481cda65426a1fa53ee01d653b0cf2a52b37a4d52b2349d52a24a8c5286d58a52506a67521be0d551c3a66a5181ef2e516737f9514053d85106815a510071f6509d9ee45088c5d95083d14e503ee3824fbb1a694f9c2ee14f8e4e1c4f06f7e84ef353284e8a52f34e4a2c5c4e0875204de7594a4dc547fb4ced37c34cc0eb0a4cb6df814cb51bd14caf83f04c93a0b94c7f37a14c36f2d54bff36a54bbd7f694b8d32724b728bef4b291b4c4b0b20564ad25bab4a97e23e4a01284c494e392249251664490d907d490ba460490739cf4821368b4797456b479737034795ef5c475e81c7473e4a9e461f13ed46133f4846097fd3456f257d
  | 6, 6 => 0x66222d3266103e5765faa45f65e6aee7657e898465548795654767df653d3fe96539701264853d83644d463c6427efef6421aa5363f4e83e63c5309a632b69906315735a61ba67e6619dc2df615c0ba360a4a86e609904d46054d39c5fdbb60e5f5dac625f2891f25ebc824a5e8d10985e031d925dfd43055decfb025dab43c65d41092c5cfdac315c67ea155c4556b35c1ca3c15c039f775be73a5f5be3b2315bdf7c4f5bb50a825babdbf65b88eba25b7473a65b28e69459f17cfe59af406c594c6d5a5943f732587b005957af161e576e0887576ac58957277527571f15d056c4e1bb569e238856620ea9564f9fe1562e45f156261df0553c5dd754fbd09e
  | 6, 7 => 0x7303d726722e0b16720b3d1d71eb9bd571dd94fd71c10c1c71ba0ec371b6414871a8e275716655a2713ab9b970b3033c7086319970007c2a6ffe4a246ff46b046fd365526fcaac096f9197056f62adbe6edf3eab6ea654256ea18d4e6e5fa16a6e498bb16e1dea2e6e1c8de36dfcce586df6f5356d1a3a9a6cfd75826cf6c91f6c8d5e336c62c3cf6c0f35376c0d84d36bb5e5286ba55b8e6b4794336b3b57ac6ae7d0b9699087be6948b73c691caedd69151fe468a70dd468948e1a688a04516869ea9868466b7d6807178667cab3fe67bdc99267b0e59767965e88677f1e3d67611262672de18f6716af146703518e66c2cf05669efe30663c2b1e663a0dc9
  | 6, 8 => 0x7f9a34657f9675737efdf2e97eba8b6d7ea8dd3d7e7d0e867e39a2647e1a3b747ddbd9ce7dd8c53e7da586047da4c79e7d8d04cb7d6e20547d691bac7d6095e17cf0e0377cde8bb77cc500e17ca394ab7c0138c17bbf638b7ba2528a7b8d4ce47b77edfe7b4358b57b235a197af4d73f7ad97d7d7ab09bc57a94583479f92b7079f525bb79cb304e79bab67c796af87679685d3c795a7718795061a47928fe2b78aabba27827b53b77e9d1f2778056e97767bfd67752506e77015bc876ab1d86766790f3763bf50a76196abb7604bde175d921f875a5768c756843e0751961a774be5dd8749cc3e174883dc173efd3fe73a86cdf73601cce735aa150735a746c
  | 6, 9 => 0x8d47fc0e8d00ab6f8c5afd628c4e48188c404d6c8be19c1d8b5df8d68b5624a98b18f13e8afef44c8ae88b448ac10e898a2b446189d5e98a8945b4e888b07b62885ef4678796d76986d85f7c86b70e988660ca4786568f2d86543b868644feac86053bdb85a9a13a856f5bd3856daa2e85032dc984c9a499849ab2918489c7bf847e8a9a8454fbe9844a6149843da9f484395d4883c41101839f17b1838ea73c835548bc83475575833f3de782edb5bc82dd151f82b8a1de8285ef4282648e96823a706e81ea2aed81e5add581d8ce8d81c38a9e818747ef8180d9c78108238080c478fe80c09edc809b5f5b807e8d7e807cead0805dcbca804a08687fd82caf
  | 6, 10 => 0x9b6c96739b12a1099afea7df9ae0f9a09ae04dae9ab3f33e9a5d99b698f0588098a9076398748391985f7e14983769ca98306a43982a081497e850d8976ea82a97172cfe970857b79705aca096cf4446967f73229656d4ce963193329619b57095eb39b395dce3d095b2b7ed95579608953a9f7b94b81fad94a012e7945b2989940aca3994035bf093ef1d2f93eec162939b247e93973d20938f8e1293652fe79338516c92d5b5a89280907c919bc7ca9197c12a9100869690bf4c42907d9506904d8ed7902353cd900641758fd93a788fccad668f8ab31b8f8974188f3d0f9b8f193e378f11fcea8f0f9e398eb7810d8eaacbf78e63c5068e5a38b08e21ce13
  | 6, 11 => 0xaaecbd11aae45e11aa9950ebaa828938aa0578fea9d635a5a993e219a9495ea6a891584da87ddd90a8711f85a86fc4d5a840aae4a80e4c73a7ec1a94a7ebf026a7c105faa7bc51a3a7651f68a635b2e7a62514f0a604caa2a5c31366a5c241dea5a7f31da5a7d174a565a372a512b8fba5053cfca4e7ce1ca49adb33a4531f02a4380821a4156121a4119faaa38f1c24a37dc43ba36fe434a35d47e9a2c61fc6a21cd7b3a1fce53ea1f9cf23a1db1021a1a990bda19bbb09a1235ef2a0a4bd73a0273438a00f13d09f999fe29f9042859ee474669e23a8729e0132009dbf3b8f9cf21fbf9ce4f9569cafb2ad9c8c058d9c82df599c80b3579c4380ab9b9aabc2
  | 6, 12 => 0xb9ad47bab9a97dc5b83f7d22b81322b2b7fdc5e6b7fd9618b7f31a91b772cce3b748740fb63be07eb62237beb5e31a7ab5da4564b5c37c15b5a5e7ceb57d991eb53386deb4f9a744b4cdd79eb49b5201b47e1cf0b4439c11b41419dab3dac96eb3b146c8b369d3e3b2c50e6bb2be76c8b2adf80ab2730d60b2568c16b22f8641b1e6ca2cb1dc3436b1a4670db1705986b1547f0bb1386e03b12cac06b0f6b6c7b07ed9e8b066cff3b024e6c9af5eaae6af12de89aefab5cdae7f8001ae5fb60aae4f8d38ae424d55ae0af783adbefac3adab8a22ad715588ad5243b3ad478799acc240baacb93776abc8a73dabc2f47aab893513ab725d85ab5d73d4ab1ab162
  | 6, 13 => 0xc8383752c82e92dcc801d821c7d05b25c78da74cc78a0fb3c759237ac7445c28c72cf32bc682bfafc617dadbc5dd0d04c5d09c80c59fda58c581df2bc55e231cc55de00dc509685ec50558f0c4e33d8ec4434285c3ab0c06c39fc5c3c3824e56c265b447c263db19c237c681c1b347b7c1893496c182d260c13036ebc103e46ec0788db2c06dd447c06c4ee0c0476cabc01bd0c2bfe75632bfab1396bf58fe97bf58f7d4bf42d3e6beb48612be38afdcbe1e472bbdbedf54bdb006a5bd63d134bd1d444fbc799aeebc519841bc4d51b6bc4c34a6bc43a3dabc2043c7bc067f5cbb144d78bad80b7cbac21a22ba79ec30ba6b2ae2ba35dc18ba28b388b9eb3501
  | 6, 14 => 0xd5620565d5107510d4e88b76d4ddcc21d4d30201d4ca177dd450bfaad430cc0fd41e85b9d4071287d403ddccd3ec64c6d3cb517ed375c8c8d371f783d2f2bf4fd1e0cf67d1a2cb85d173494ed1489be8d110763cd096ea50cfde38c3cfdcd521cf968c2bcf6161afced238cece8dded5ce513c1cce4e33d9ce1e8fa5cdfb789dcde4fc8dcdb960a4cda37db2cd61c676cd0d8390cd04d884cd028b69ccd4f472ccc7f6e8ccbcf0d7cc7d1e26cc775614cc7311efcb822399cb7fbe03cb617775cb404db6cb030f73caca1986cac9d3cacaa07a94ca71ca9fca705e30c9aea63cc98ea216c98b5de6c94c1383c92be63fc8e61f75c8c82c79c8543843c84dac17
  | 6, 15 => 0xe493cef6e492aa40e49030fde48720e4e44880bce3ebf566e2a87935e250b4d7e24b6b7fe23c1d7be22e42eae20143aae1eff32fe1af3807e16334cfe13ee8c1e119597ce0fef537e01f4fa5e0035281df621f69df5848f4df1b1648df0b8164de3face7de331a42dd894b86dd7b0036dd72a42edd641feadd45c8eedd07b179dc921f3bdc40046bdc0d2b26dbe0283edb62e90fdae27730daa3994fda7fa41eda6b5b78da5a80b9d9ecc73fd9eaa5dcd9d4824fd9d2f8cbd9aef1cdd99da9d1d987d2cad9719bbad91fd04cd8b91e70d80f3868d79ebe86d79298c8d791278ed7737e2ad6a20e73d6994504d69503e5d689ba82d653d33ad64b5272d5e13bdf
  | 6, 16 => 0xf2b03a1df2869e1af250fb3df1fe3712f1e22676f16b33f1f148915af0cd0e22f0ccc7aef06dc41af025b703eff181f5efde97f9efb84beaefa863ceef403378ef346071ef0e8b87ee7ab6ebedf6a7adedf4555feddc08a7edbf44a1ed80c2a9ed1def97ed0d835decf5bb9fecdd5995ec4b5451ec43f5b2ec081b03ebc52467eb699180eb464413eb2e56d2eb189018ead23b1eea79094aea1918d9e9cf8f29e98d7482e8f07e92e8deed77e8904249e88edab0e87f8758e86be56be8428457e7f6499be7cf8da4e7ae5a75e78dd668e779e3eae72ee2abe6ca9e4ce6b608fce6b33072e6a97f81e69ad017e684bf6de62a6f4be523ec2fe522ea92e4e54b3d
  | 6, 17 => 0xfff79207ffee8b1fff8ec533ff32f14fff0e677bfe9b7e9efe7a2babfe62bf02fdf3f592fde29ca9fddd0e2afda53b68fc557979fc336390fc1846cdfbbf5b1bfb626389faf116c6fad74502fabf82bafa96b382fa5cdbd5fa419c0df9d878e3f9af9f06f970c6aaf949de1cf9357504f8f0aadaf8ea0863f896f1f4f88b8919f8330149f82af374f7f99cdff7eb3d5ef78940e6f76adb2af74ef671f73e36e6f732283ff72cc7b2f6ff7263f6db63d4f6d00e7ef69c9f51f62c159cf5c1e1c3f5a4f219f58ec959f57e4088f4e227e5f4b7062ef4b6bfeff493ba2ef473c20af44827c8f4129ed8f40fc6d8f3dc202ef3b76ce8f3acf3c6f334a8ebf31d87f6
  | 7, 0 => 0x41bc391040893270403c20103f36ee403e6e43703e2d02f03dda84803c5971103c4272c03b055c903ab1f6903a1d307039ebe8103970073038b07480387450d037ffd1d036691890362c3ff0340d5ac0332de92032d829d031e5cd7031578a203072efd02f1844502d3c16602b2cbb502b296f702b0633802a45beb029a79bf0283718d024fc3e5023cc06e0233cd500228c48d022465be0223ade1021df19a01c8359101a68f3401917743017aac9b017667c40165b19b0142a01c013b350e011cd7f901131bf5010bb3f800ffc1b100fd47d900f8c1d300f3460400e948ea00d861fc00b8bc6800b228d300b1157500a225d6008aaa9c00613ea1003633fd
  | 7, 1 => 0x8875bdc087a7b1b086bc53a083ccb45083c039408380c2c07e3186407c63ce407be11c907ab6905079b51ae07920bd2078a8005074a36db07486867073c13100738107f06fca06506d2860806d1bb8e06c4cbca06c2c24006b4487c06aa30e4068ac4d606820c34067d3a96067be7ec0650fcdf0630ca33061914da0608ea1905d9f95c05b2f438059437fd0587a367056bd0ae05499bc1053894890528bc8b052670a30524d05505201c8a05120f3f050cd6350509cb3b04d9a7cf04d71f5604b487c504b4461b04aea0c8049e404e048b48e004866b35046ce98c046c660a046ac17f04628468045a842d04593d44044e3202044551fa043b0a0c041ee061
  | 7, 2 => 0xd1c33200d0a2d790d09b6710ce18e0c0cbff8580ca2175a0c9a6f220c87000d0c8348860c7e17480c69e3850c5eecb20c481ddf0c45a8e90c3d61c50c2b17300c14031d0c11c4e90be939fa0bc548440bb3c1040b8b0e8c0b79c6a30b76769c0b692f3b0b479d780b32b5c60b30d15f0b1c5ce60b17fa610ae9bb470ade5cf50ab0fc820a77258a0a6948100a4144e70a213c220a1f5cea0a108b8e09f96c0a09f4c1de09d9cdea09cc3ee309bf90ec09ba5c6e09b959eb09ab27d4099de1000978ebd50954e9bc0951a68f09509f59094fd53509289d4c09222ad80913328009121498090ca4c40904d6f508e2319408ceebc608c5ca3a08a6820308a4af04
  | 7, 3 => 0x122ceb0d1208b9ed11ba68d811aa47d41185bfaa11805452117a63e1114c7e89114c6642113fb207113c406b1136b974112cd913112c36d5111e0717111d81401110679a10f0d51910b5b9a810af1ddd108f5785106b9ded104452cf1034c04f102e482f0ffdf9650ff78bcf0fec90f30fdb52700fd342250f88e7260f5c0a7a0f449fa70f30edfe0f1875da0f11656e0ef476040ecdfc290ec1723e0ec130cd0e80bd940e686caf0e5485120e48d0fe0e43a6a20e35e75f0e35a4b40e26a0940e1b58820e1627570e0a925e0de8a0980de36ce50dd917640dcc97c10db36c050dad1e840d9fd3b80d8099d30d6d44010d6d008b0d68ab310d35b0610d3231bc
  | 7, 4 => 0x165733581631be44161aee5e15ee945f15d2df0215c142a21574a7ef15690e2a15663c98156424a0155b2063152170c7151b47a9151b4583151966b91508d13514fa998f14f84d5114ececf514e9be4f14be240d1491c99d14796bb01461e39f14614921142dd08e141a1fba1417a564140f0ed41408644a13f56fbb13f42b6713f38f1313e77f8513d5492b13a619b6139ddeb31390127d1382cdbe13752dd4135d54c9135868bc13542e03133f2dfd133722b0133384051320ffba13104e3e12f9c49e12e846a912d44f9e12cfe49812c11a9612bbf1b112bb919d12b4132a12a986991296a11e127f635a1275249c126fb051126851ed124ee9a7124b19cf
  | 7, 5 => 0x1b47726d1b3aa5eb1b15b0e41b11f1f21b0f34f51b0db1021afde89b1ade5b3d1acca5451abd2d4a1abaf0251a6c4e421a6279c61a58e86f1a2755071a1de15619fd631b19e312b119c71ba119b9ac9d199a90091974617f196fc65c195cd0e01939f915191fc89619048ba118f37db318d92e5018d6b89b18d59c6418d501f818c24ac518b58a4318b4314918ac6f4b18a8fd8e18a321e6189ababc1898448218896b28187acf66184df784184315bd181885111806502417c043a317b9c13a179630f7178c4f2f178524cf177a2b39177646351758b7121753fd66173d6158171ac17917004fd616f9ed3916f75e2416cf3a7116a850e0168aed8b1669dbec
  | 7, 6 => 0x201bb0d92017e1022002eb4f200102a01ff2a5141fafd28b1fa311811fa0183d1f94ab5c1f8d84411f791b291f6ba9c91f64e9a81f63ae731f5323771f31e4ef1f2ef84e1f15ec6f1f02c0cf1eff91261eda98191ec56b851eb2179d1ea79a7d1e93f0761e7a41f41e792a251e75bc2b1e59f2fd1e4e94591e4d8a5f1e31169d1e2b9d371e0a6d9b1df2f9b81de00b151ddcd78a1dcd1f681db5eced1d7e66001d7d4de91d65a76c1d4ad4ef1d19fa711d0770471d0712211d00862c1cd9af0c1c8a01a21c5fd1ce1c5a0f6a1c32ab8c1c319aa71c2300fb1c0fb0121c0a6ed91c0587e81be6899a1bd7a5821b88eb291b83b6881b7991681b4f4f561b4b58f9
  | 7, 7 => 0x24b0c4c3249801f12489fb08247f5ff72472d4ab24664a1f245e6b93245ac7082453e1c7245062b9244d6ef42431ba06242af49b242727f6241f3e4923f6bd2923dce9f123c227cc23bfe88323bdaa1223b751cc2377a26e235f876f235b20ed233612432323137a230e3e0722f1550922b1cab422acc2ac22977b6d228b0e17227f4bfe226928532268faaf225d6d84225bb3ef224df2fe221e814321ed8cdc21ed1fc121ea7bbb21c9c685219a3980218ab9ca217ed196217af3052172f9212165efc42162f17521588244214878cf213065b0211be02821168d9e20ead85220da6ce020a921e320929279208d84d420788fb420452aae20211f38202064ec
  | 7, 8 => 0x28e0dbc828d5a61028a72e282893d7ba288cb9c0287fe4bd28548799281d11ab28104e8e28102e792807a18e280201ff27faf22627e8cde227e2773227dcb7d927d654fe27d0262327bef4a127928d5d278ed9b72780874f277e6f57274bd5ca2746e31d272d90a527246d082721cb3227208582271db43d271c84bb271b9c452719dca526db16e726bc5e3e267c2e56266b96ca265ae1162633b3122631f01b262d612d26195b4425ee115e25cf1d0925aa5d3425a67d9c259d18752595a8e6257429b9256706ea25478a22254372e92541d71c2540d544253a4563253321d4250fe317250db507250a987924fd666824f3917424f1dc5024c3a1b724b6c579
  | 7, 9 => 0x2dea47f82dce262a2dafac062da9671b2d8f1d272d886a662d785b7b2d6f35702d5c9cd92d1744492d15913b2cbcf1b62cae01982c9a07cd2c92dea22c8a7e982c859eb52c70f3cd2c650deb2c575b632c47e6882c15a4272c035dbc2bda3aec2b9e69762b94d4282b8a005e2b5c9d4b2b47ddfa2b3601172b30df8f2b24a47e2b23ff1f2b1a89b62aef4caf2aeb7d4e2ac276502aba38052aa0af7a2a9d5e432a9d36902a9b7af42a8c799d2a736bab2a68423b2a65ffec2a4e6bf32a3cd8902a26009c2a22249d2a056f2929fc7cac29e9720629e148ea299b4374298e82ca2983a4032977e7b5295508d029252888291b364b28fc424628ee7bac28e460d4
  | 7, 10 => 0x328fd0173281291f3279210b326696173249ebea32439e73323b69ef31fea99a31db6c7731d896dd31d5f23631d4871731cb7b3f31ac8c5c31a714dd319b8e583196582f316ef203314651d0314401663129be583125b6a33124a8a431121864310fdc7a30f54be330d45d4830c77cab30b79830309374dc3092a60c3055364d304b17333034778f30346edf3030a1ca3013429e2ff9a9f22fc331092fb394d22faa49432fa944772fa4cb242fa2384d2f702c282f6337f62f4f6ef42f3534182f0e69012eff9d632ee50d122ed020992ec2c9162e8c827c2e8c08872e6cc0122e3f130a2e39fce22e36469d2e27fb172e2172702e0816bd2dfc0cfb2df1f039
  | 7, 11 => 0x3777801c37601b25374782da3715a3ba36ddec6e36d1f13a36c3b1d9368eacd2368ddbe5368d485f36813e75367b195c366d1d6a3667b9e936576cdb3634316c361e2f11359b21283597e89f35966892358b069a357e5b7835688f283549db8934ea9cf634cc37d734b5e1db349aca3b3485f6b7347e131b3479248b347272a934618a1d345ab6b3344a6887340ebf0c33e63cff33e1246433de65a233b662cc33ad471233a34acd33a1e01b338d43d833848058337a1dd2337694823363cd57334a5f93332a70c63318b47733145fe53310e7fc330bca4a32fffb6932fd146932fa3be332d45f9432d2070032d166bf32cf30c032c83d9e32b35ab632972335
  | 7, 12 => 0x3b5889b53b32a6d33b2c4edc3b2ae3123b151c613b0fa0343add5d143ac497863ab69d9f3aac58353aa231613a948c013a940d5b3a7d97693a6d521c3a634eda3a620c8d3a57c02f3a50a88e3a351e7a3a32be2f3a2974f639fe99d339f9a72139e0cfb839dde1c439dba33c39bb85c739aedc5c39aad13939a7684f3960f5ee394de7f9394808be39443e613942f8b139342d483914cc8738dd9cc338dcd09238be50d238b8cac1388dcca53885e181387b6448386e6469386da15a386ce076384d475f38402baa382b2f2c3828a0b838289e0338230e6f381ed65a3816e78b3810fb8d3807c1193800f4be37e605ea37dc274637d822f037d2d37637cf2f7e
  | 7, 13 => 0x3fa9e7f03f7b53e33f6cedbe3f59d0b83f58754d3f54890f3f4960973f352b7e3f1279153f03fa9d3ea8f4933e919da93e7771103e62313f3e54bda83e353b343e29d6b13e129dfe3dff5e2d3dfe63583df485a33defe9833d91b2913d8aaa843d754ba23d6d90743d6552553d5c11793d4d6f4e3d2c64f33d28f46e3d0e296b3cf5d2973cea84683cdb24a43cc1bad43cb1f16e3caee4423cad51bc3cacf2c93c7616033c7575183c687e5a3c5a9c083c4a06d03c323a253c1e002c3c0eceac3bc883513bc36d1b3bc17d5c3bacb1473ba3f4a73b9af6f03b986b523b9209dc3b8f15443b87f9673b7f0f0b3b6e147e3b6ac0493b670af53b62dcd63b597134
  | 7, 14 => 0x44522a37444e348f444338b04441b637443496bf442f8ce0442744724418b2b6440cbf3b43eb415443decfbd43c9b25943be691143aa0fef43669373434334774342faa4431a8b9e43197702430ea26e42c9976b42af236b42a8875f42939bb44285c9b3427d6dca42676da74260e6af42416ab5422db39241fb78cd41f02ca341d70fd741bce28241b873c841a6560841a3eb43419f061d419c4bfc4169b9ab415b7dc441550551413bce02412ccfbe41234df34106e69940ec63bb40a1a76940916fff40915cd3408d48c0408164454077517240551eb9404c85cd4045230a401c3a23401657b2400bf2203fed5a7d3fd1144b3fd0566a3fb384a03fae72df
  | 7, 15 => 0x495edbab492706a14926c077491c5cc8491358d1490ba46048d7b8bd48d6afd048caeb5f489f5a1448834eae486f84c2486e3407486ce1b7484e7c23482827864805703747fcc34d47eba91147d29b1f47cce6ae47b87fda47b4fa3b47a8036447973703476be42b4747e72d4732009047070be346fcaf6a46f21f0746edda0446edb23e46b43844469bbe084656b542464ca9b3463d6e5c463d4b0b463289e44614153745fb4e4545d70f9f45ca811045c88f6145bb241c45b8323245a90a9e45a3a9cd459b9c314594a388457a9999455d9462455183d5454ce68c453c154244f9768944d6ab7244a801044489072544824a7c447e50f3447cae2c445e77c1
  | 7, 16 => 0x4dd47ec34dccae254dc3c8a94dc1f63a4da572c94d9a937d4d9739a24d84aa7e4d2827e64cfdd7984ce70ab54cdcc3f34caf83244caed6b84ca84fc04ca1defe4c9c18214c9272af4c90eebd4c77e1e94c6d98754c4d08e64c4c03a64c36f2d54c2f4baf4c0be7bc4bea35d44bdfe6ef4bc203f94baaad0f4b9f91424b804cbd4b42d7094b3c05114b28d3ed4b1100f74b0edb7a4b0b20564b039d2d4aff6f9f4ad89b894acd243e4abbcc4d4ab26e674aa96ee84aa64d304a8e5b084a76324c4a75c8774a5aaf924a5a76614a37f1dc4a24c7064a1d24db4a19bb7c4a09f4a749fc8ee249f7a34f49f20e1649bd4d0b49964a1c498b9cf64974628a4967b31e
  | 7, 17 => 0x52ad471452a2e894529cf7f9529562f8526871e1522d2616522a5e815223e930521bf6f451e87a2a51df15d151ad6dfb51a3bda1519e1d5c5171fa45516ed3c6516c6616516a31f05160ced05152bc35514053d8510c00b45107381c5103f66150ff2ee350fce5f950d5f10d50c33f4a50c2a58750adfb0b50abe86050a38721509fbdf550872fcb5082696e506af9be50606c38505bc3a45057ae635049154e504788ba50338f0850235995501a8ca150128a2a4fcb43744fb5a7314faac7224f9b74ba4f8f96594f7a7aaf4f677f1f4f6183b04f2cc3474ee75c214ecff5404ebea9404e875e694e60cd614e4c84dc4e37b8b44e23bffd4df54ef84de9b1ca
  | 7, 18 => 0x56196c985606a5fa5604bb8b56020f6155fc4ce755ef2aac55ece81a55e5f21255debc1755c62d1f55c206ff55abdda055a43007559f3c4f558f3efb557c2f0d5577f30155702b01556b7440556388f2555d7f2e555d455b55556c76552fd42c55183ff555151af4550ba41c55018ded54faac1c54fa724954e97a4654dfb98354ccf13054c45b4154b03f49549af0bf5491511c5481b85e546976595462412a54316cff5427cc66541ee54c541cc958541af3ee53ed68e853c02a7953be35fa53ac9a1b539545165394c4c8537b8d2f5371763b535b62e8533f66f153318247531f779c530fb0f153087904530297df52dc31de52d822cd52d56d0352c344ae
  | 7, 19 => 0x59ee1aa059e62d8259e128e0599eb14859847c9e598157305972d63b5961b75459565f8f594eb5f8592c1d5f590c6faa590aa0855903241b58ef7e2258ea3e4258dfecd458b8a0a858a48dba589ecdb3589c2317589a46975895521a58910d235889af7a587cffc1587a4dfa5877caf65876e96c586d77265855ff5f583b4885583ad9c0583199595811dc85580ce9d357f512fb57e894ee57e10a7457cb7dcd57cb02fc57c3489d57c27e4e57bce4a157b6c7f957af0aec57aac0ec57a8148757a44d245799db1157771bb957621180574cdc43572775275725804e571756cc5708ed1a56f2ed5056d1365356cbdfbf56a225f556642966564bf0cc56418f29
  | 7, 20 => 0x5eb6a3435ea254cc5e898d4a5e71a5555e69e00b5e6133595e5843565e49d7685e4157175e409e095e1ec7655e15f55f5e0955fe5dd680e65db9dbf95db7feea5db054655d5888435d5708e75d38728f5d16fe685d0992a95d0136d05ce27e015cccb91e5cc3b99f5caea0f85ca8900b5c8c952d5c864f945c8459515c6eff7f5c69e60c5c632a115c60e68d5c3001845c0824075bc66ccb5b99bfbe5b80d3265b8035575b7e9ad65b60300a5b52f82c5b4339b45b410b2e5b27fc735b1682165b106d935ad9102a5ad47b165ac70a6c5ac5c4bc5ac1cd435abe50655aab344b5a8966f45a8355f35a47afb85a34b43a5a3002915a2015875a09743d59ee72f7
  | 7, 21 => 0x63a9b3a9636d4a0663222b47631730b062ed893462b45d9e62965876629193a5626a392562652f996261a651625db8a0623a60b562314f5b6212e6a661ff31fd61f8080961f1641461ea125361e055d761bf121c61b8ce0961b606a861b0fd0261990682618ebc5461839bea61788c97614a4f2c6141a70d6136e9d461275095611ef68d60f6c74260d99f9b60d95c8c60ca5fc76079e9cb6068ee2e605c4f33605819e4605760096044be6e6043f0b660379a006032e1a56027b2cf60250df5601dd4386017a0f0600f6ce4600886425fb952135fb888355fabe3a65f9ad7135f941f8d5f8deb0a5f3afc1b5f29919f5f25b0875f0159565ee5039e5ec3219c
  | 7, 22 => 0x683b7b5c68265af368119ddb680beba16809756367f5321a67df3f5967d47e0c67d01c7f67ce3b7067c3e56d67a6a251677c544f6769241b67686232673a9d1367328aac6724af576718ca20670fc09d670b870a66d76d1166d1074866cfb79a66a7182d66922e11667ef706667916286678f127665fa96b6616a15c660acc4665dc17ac65d6dfb865c6655265a4a83e659d2d1565971971658ba7cd657c0a996562f1026560d87f6557099165545bfb6531d4f66517af4e6516ea3e64ea6c2564d9fbad6491a4b2647e610c647686a3646d9b0d6469f7f4644d32dc64270f85642329d1641b9caa63faed7c63e3b2ba63cb74e463c691ae63af0d1b63aeafcc
  | 7, 23 => 0x6d6f7c046d62b2fa6d5dfcb96d33f4bc6d2730ba6d07ac776cfd5b806ceec5cd6cc15eec6cacef1a6ca827be6c96ba4d6c9434096c8bf2bb6c882f616c59726f6c50adcc6c2469086c1dd8b46c1b8fff6c18682d6c099aac6c03ff156bf589946beed90a6be405a96bcd68946b9890556b82ef716b657c056b4ba4c96b3e30c86b326d106afa4d676acc0c626abcc9856ab65bef6aaa9e0d6a9e35bf6a9212456a91a4b76a8cb3736a3dd8f06a036fc769f341f669ebeaec699a4ffa698cf8b46976f51c697308a8693e9f43693cae1c691825b8690c5ecb68f474d468df7c3168dd42f568c6c4ca68ad254768a8303268a770b868906bd4688d377d688b67e1
  | 7, 24 => 0x7100dfad70df7a7e70ddb04470bc80a770b91f1770b630bb70ac777970a31d357084f16970842ac27074b88b705cc755705c0a0e703e0d2470250cb8702157b0701c859e7011cbd36fc7a1556fc1900c6fb74c856fae17066fa68c616f9869236f8e63f16f8de9936f8a38ec6f82c8786f7cf42d6f664e5b6f6002ed6f5099bd6f4f4a856f46cdfd6f431fe96ef633006ef53d666eeb1aa46ecb958a6ebf9e836ea8e4e26e705eac6e6f06566e6ea3746e69d6c06e5c156d6e42b25f6e3e1b486e2ad7456e226ebe6e226ce36e15295a6de0b7826ddd2f856ddb3d356ddadd286dce75cf6dcb0d2d6dc72e646dbf9bac6db9b5886d9754036d7ceff46d7ac1d1
  | 7, 25 => 0x75de5ed475d607e4758d4ec1757b427b7573808e7554426f754e754a753ee1e2753d9d23751dae50751c01a3751961a77514c8f274f7c9eb74e5882e74cf286774bb542a74a70139749d591974481df3743fdeb973bc41e373b351397384dc7d73811ae5737894247363f53473507e277333af547333a942733017587320e967731ae42f73193a717316620f730cc7a47309947672fabd5672f7b9fe72e5051772da95f572d58b9f72cbac7672c666ac72c02d92728fc2f8725fc075724c518872303261722c3e76720de97c71da7a6e71d59caf71d19824717c7d9f716415d171606307715e4b0f714ec67b7144c4f9714296e9713f4af3713d1004711f59ed
  | 7, 26 => 0x7ad7076c7ac1bb6f7aa4b3037a7350947a6ec2677a6bd4a37a6991aa7a5ee85d7a2c43267a2be8927a23b9c87a2144d67a06969d79fd0ceb79fbf4d479ebc25d79e388c579e1249a79c9158079c6617a79bf335479b60dd4797f6a027963b20379348c4b7918dfa578eed5bc78c51b4778c280a4785f86fa785052ac784b340578383f9e782e41c17811327f77f6886277ea602e77d2b36577d1cbf177cfa2d277b415867799c31a779527037788a7a5777c8f867767bfd67753b6997707bdd676d6b7e576d1773576b417e1769675a27671361e76669427764ead967640edbf76386188763416e576185059760cf65a75fb528b75f9760b75f835ad75f3086a
  | 7, 27 => 0x807e4b4880766024804cb8a880138d1280134784800b016c7ffd50577ff77a3c7ff6169a7fe6acce7fc968997fab6d9f7fa033db7f94a72a7f5a6e647f4be27d7f4aa3967f00d4547efc88f07ef08a267eed47b37ecb136b7ebe11e27eb4f5b57e99c12e7e5613177e44868a7e2afdd57e21fff87e0903ce7df999f07de496af7d7ee5d57d6d1f907d5fabb07d5cc7cc7d4e3ecd7d44d7647cfe8f737cbec3257cbbadb07cb256a97cac5cfc7c84e8077c7ff9157c7e325f7c5d058e7c4989ea7c1b45a77c0e86327c0843e67be40b647bca4b197bb8dd9e7ba20e8c7b7ad1117b7598db7b6a0b8f7b66a12b7b602fba7b4336137b1297617afc5ae47ae760b4
  | 7, 28 => 0x844a7d1883fb6c3383e7aa0683e778cd83e4c0ee83d9a80483cfb49583a313f383a0a94e839589d58394df32839416c7838639b0837dfbf7837139aa83535b79834cc0c38345a344833b05298329d6f48324d7e4830952e78303e50782db924682cfddd782c8a9f182c2bdc782bce2ea82aa9a9b82a79e02826cb8498265bd39823f576f8224fc008222b19d821a7a758215a87981ff9f9981f48fca81f0818581eb8bae81e5add581dc845d81d5b61781d14e5b81ccca8181c07c4781b4fce18194aac7818b134581623bfd8150cef9814d0f6a8135452381347c7b8122fce5810f011980fd060280e4f10a80cec41080bdc82680bad89980a5aaf8809785c5
  | 7, 29 => 0x88b0c05988ada20e889d603c8881eea2886e7c26884ded4788420cf7882fe4d7882f4a3488287c6887fd653387f609b987f2d76387eaf21387d4615b87bbadf787b5400387772c9e876e6eec876230d68738d035872b4f0e86ff08fe86d4acf686c83f9686bd8ff086afaf73869e05b0869dcd268698729f868ca2118682bb99865fefd58653a4488651588a8646a3a885e855fd85e46d0f85d2e6c185ac8e7f85949558858f0c66858e1eb385869fce856c0a86854e35c8854df3f9852c9e5d8527125b85160bc885127ea585013dca84f4e0ac84f3a3e484eb20e784e9894084c43f4984aeea2784a390ab84920d9a84907d8984706c2f845d7fe58453fff0
  | 7, 30 => 0x8e2e049c8e250e858e1f01a08de6b8618dd3e7ff8da34f8f8d9230c38d9036df8d8e83658d7371c78d4879dc8d4163d48d39a8808d363f1b8d2971ee8d2396ae8d115e478d0f28018cf798978cec3f428cd9f3918cc4526d8cada8398c9a3c978c85317c8c8381188c7d19728c57893e8c200d098c00c5668bf808b88bceac9a8b4995638b40623d8b32ab098b18e4fc8afbb3008af683778ad30e2e8a905dd88a81fa298a5b660e8a5a7bf28a59d3f38a4c03ba8a1a86648a11a2e789f6336a89ec182b89e650cd89e0ab4689be3abf89affa8289a6578889a02d4b899469e68968ca20894e087e893eb9fa892609d88920f99e890b3b5588e0429088d3984d
  | 7, 31 => 0x937e4a1c9371055793576521932e813a930ec9ff9305cb3592e76e2392bf6e4a92ada4be92953bc3927f66179272503e925b60a59252db5c92521103922e57db921f2b6e92168f8a9205b5cb91ddec80919dad11919c35449181c86e9160ec70912b4be8912708dd910665ce90fc2dde90f9bd0790cc71bb90b632b390b1900e90a9dcc790801d269077365b90769819907303279066f9b9905eb2aa905d0c8d903f32ba901cf6fc9018a6298ff8c4bd8fc00aa18f9dbeb38f8f8ee78f768e7b8f74b1fb8f73a5b98f5a41ad8f278ce78f2312a48eff3ba38ede7acf8eb9d38c8eb0256a8e9c27f88e82fd0e8e6cf17a8e621aed8e455dca8e3535a88e336ab8
  | 7, 32 => 0x979cb8a99793c34c977ee20a977adf9f9777580d9766b47697521451974c0cfd97436992972fcb7d97112dca9703a7f49701ea0696e9205996dcd04c96c3606a96c1aded96b964f196b1714b96ad804596aa9e9d96a0aec5968eb2709672dbdd96498d459633d323962ce49e9625db1596244abb960f5be595ef952595e50ea395e2937f95df9cd995d346d895cc8ee495c7b49395a988a49593bd8d955fedfb955a5f6c952a3e00951344fa950b814e94fd1ae994e7cbb794b8774194a747a394a744ee94a2e735947cb5e8946c27599465d04394435885943a5219942047dd941b830294092bc993d5768193d0659293c5c39b93bd061093893a0a93840c5f
  | 7, 33 => 0x9c8f7da99c7516dd9c4380ab9c184b099c122c259bde15109bb954fa9baeb49d9b7c224e9b50f2079b4eaf7e9b4be18b9b3b905a9b25860c9b11eefb9acc0ae99ac2b2fa9aa31b029a8bc4189a736beb9a6d42ff9a2e88599a27acad9a1add249a09516f99ff561e99dd61d399bc350299a79b59999bf73c996f7211996b88309967c4b39961ebb4994ef494994eac0299433ad8993a42ea9937254699364130991a65fc99098e9a9901408d98ec8b9398c5d09f98ae88909898faf998935b8898869346988419639873d0f4986bd4b79869a30098419896983750e59836e3ec98306a43982c609498274bf39806a05297fdb5f697c3145497c2bb1497aee00f
  | 7, 34 => 0xa1a92d84a1732588a17178f7a1699f70a16740f2a1553658a14d7b2aa14c44e5a146de32a13a7543a119865aa10d8785a0dd2b6ba0ba0d73a0b6b348a0a15205a0840758a078ffeba073a1bda066833ca0523db0a046c916a027d965a0216ae1a00bd1219ffa19319fe1eb199fcbe7bd9fb703149fa8f37d9f774fc09f75bedb9f60ec109f5f5ee89f3d5ae69f3d21139f341a509f3410e19f1fabbb9f1ec5319f0d04af9eff0a869ee614929ed7abdf9ed41d539ed10ad89ebe8e299e7bca129e606ef39e45f2be9e413e509e13beb09dfcf2fb9df68e149dc3fd0e9dae78d09d9f13d29d9e11b29d6c27709d2279779d1f203b9d0708709cfd4c629cc33239
  | 7, 35 => 0xa69f2917a686c104a68402eda678a189a64eca2ca6433eaea6359b34a6065364a5fe7109a5e7a40da5cdab9aa5cadef5a5c4a36da59bcbd0a58bf45ea541a39ca541990ea51d41dda51acb18a512d058a50905bba50842c6a5060388a501f599a501b807a4d83195a4c641a4a4c3cf8da4bdf210a4a94a55a49420eca47edaa3a45e5e51a440cab9a422b8d8a4200082a415ec56a40f88a4a40222dfa3f27273a3e59097a3dcf669a3d92f06a3bd2d70a3a8fb39a3a7f6f7a391962ba37b5655a372c676a3007260a2e24365a2a94d78a2672c1aa24b0cc7a247b094a2156d3fa21514a7a1edeadba1def19aa1db1205a1cc7282a1be13d7a1b85d25a1b8096a
  | 7, 36 => 0xabcb98b8abbf83d0abb301f8ab820f6aab71fa13ab4d6aa2ab2f573aab246901ab1f3c58ab1bee62ab0279f6ab01481baafd74f4aad0809aaac8d347aa6e5775aa660035aa2ca039aa26e978aa1ef578aa14397aa9d4e243a9ad95eaa9952a56a96d5471a965bc65a9325744a920a556a90fa4cca90f95a8a90a49bea9076dbca8f688d4a8ed29c3a8ec3f60a8ddfeaaa8dc15bda85cfe15a85b00e4a8355e8ba8323da2a82953faa81461dba7f53318a7da12c0a7cce589a7bca7b8a79d1ca6a799b7b1a7601d9ea7458041a7411f92a73e345ea7057f7ea6f45582a6f33247a6edb207a6e7ea9ea6e6484ea6d7c0ada6c39427a6b0facea6ac94d6a6a39557
  | 7, 37 => 0xb01f662ab00af791afff705dafef138bafe6703dafe261acafde958bafdadf79afbe0ddcafb1efebafadae1eaf9cde4faf94d2f8af8388beaf7357d8af6b4932af64e53faf3ae470af2ac6f2af1dd3f2af046afbaed6d24daecc4077aec957c9aeaeda29aea69c47ae935fd8ae7e64a8ae471e78ae4170ffae3a5d4fae2645f6ae1b7eb2ae163ffdadf498deadedab5aadea52d7ade8fb72ade5dee4add0c521adc5be76adba8d4aadb4b6feadad6e79adacbb47ad81ab2ead7f7afbad7c2670ad7688efad6bb73dad344cdaad076cc4acff41a9acf70c68ace9a0a9acbb2227ac9e583cac913115ac8d4a8cac77a699ac2b3636ac1f9ef0abcdda4aabcc20ee
  | 7, 38 => 0xb535d786b532a1ceb4fba6acb4dea427b4cb5abbb4c9829cb4a304a0b49bc1f1b4705d3eb4536302b4412539b4402750b43a392fb434513ab42ea602b42adff4b4236238b4169674b3ffde39b3eaecabb3d20b51b3c9f28db3a1f779b367d074b35e934bb34a86aab3181efbb2fb0f8db2f5121fb2cbb9f3b2a1b714b29fda94b299aad7b27fe1f7b24e1c9ab2405963b2213213b20216a9b1faa6f8b1eed1ecb1e9c5c4b1e9511bb1cb238cb1c05f6db1b94596b1ae7f6eb18beb73b17cafb6b1529545b1527e43b14ac45cb12e7799b1198946b119230db1126664b104faa5b1007491b1005f49b0bf87e4b09d8c37b08fa9dfb05cb178b03aff2db0272785
  | 7, 39 => 0xb96124ecb950fa22b949942ab933d3ddb9307575b92736f6b91f03a8b908bb7db8f275b1b8ecfab8b8c3fd9eb8bf8584b8bf67a7b8b65db4b8a1e20bb89ae7abb8831a24b8245b62b81535d1b802bc70b8024a76b7fffb06b7e54c89b7e33cb4b7dee2b4b7c92192b7c3e72db7c0933ab7bb2979b78edef5b774e828b7640c3db74a5d90b745408bb6d24d1bb6ceebc3b6cea185b6c6f427b6bf05bcb6a7f410b6a4f04ab69b3de7b691a753b689ed4eb6853cebb682e0ffb6799570b66f7a09b669ddbcb6694f07b63fa346b630e7cfb628b432b62358d5b622de2eb5ffdb4eb5e6fcf6b59386f9b58d5068b5894770b588f7a8b562652db553319db5374793
  | 7, 40 => 0xbd5063c5bd339eadbd25aef2bd1cc4adbd0b1536bd09cf86bcf31d31bce2d52ebcd6c0cfbcc0e22cbcb9f19bbcb07a9dbcaf334fbcabd642bca77b1ebca11df2bc91a937bc8076ecbc7e9138bc779e29bc74d6c8bc6fcd22bc5811b0bc36e358bc32fae8bbefa650bbda2e71bbd697afbbb15464bba768f7bb9477d8bb92ffdfbb892fe7bb72ee24bb70ef82bb63aa89bb602ddebb5e90a3bb4ae847bb29ef83bb24ccadbb083435baf833a1baf47ccfbad6ea41bad67110bad5567bbac71c71babe035aba88c375ba878c7cba81a8ebba782233ba6e1d14ba6c81d5ba65c114ba64067aba4c41cbba2fbfcaba1abf5bba148bbdba097ad7b9ffef0fb9ef58b8
  | 7, 41 => 0xc2234f29c204c978c1fff3ebc1e94f47c1def2d7c1d5b07cc1a68b30c18e2560c17f6927c17f2ff6c1721e02c1381ea9c137e648c11c5ce4c10976dcc0e01c93c0d54b97c0c30b01c0c2cc66c0acac2ac07a375cc0666635c05fe8fbc05bbf9cc039d04ac0285a94c00ee395c0034fdcbffe961dbfac1083bf99ed13bf6884e7bf53330fbf3a4179bf09e0edbed701adbed0a86bbecd91b6bec88d02beb48612beaff646be99a4b7be93dd3bbe7c1aa0be741068be732f0abe6ca345be34ad93be343795be177f63bdf5ef6abdf52dcbbdeda757bde0fb67bdd9aa67bdd97462bdd57527bdbaafa6bdae83cfbd9d9d78bd932cf1bd82eac4bd74973cbd5e3df5
  | 7, 42 => 0xc7e2c382c7daad2dc7d58360c7bf4985c7ae841cc79eed71c79ce800c76b8bd7c75097bbc720e6cbc7164c2bc6d0bfa4c6c40bf9c691a62cc68c38b4c66ed440c65ffd2dc65626b8c63b787fc61fa833c60f2ea9c6043ad9c5fda023c5f992c4c5a26260c587f044c573872cc5696e2dc55e231cc55d8a8dc543c4c5c4ea6ae6c4dc8913c4d9fa69c4c9d1e4c4bfd788c4ba2247c4a69317c4a3c9bcc47e2243c470282ec4552a46c44ce17bc43b7ccac4382de6c42d28aec4217c1ac40edde9c40bc44ac4079547c3d8a9b8c3d3904dc381f879c3813d9bc370bd3bc36e04b6c3342998c33053c8c2faf22fc2e4fa1dc275cfa1c26081d5c248a027c23c3c59
  | 7, 43 => 0xcd160848cd0b64bbcd060448ccf6ddbdccd2874ccccc03adccba1628cc833a01cc6fd463cc6f451dcc6c55e0cc5b6b4bcc46a444cc28873dcc1f3327cbe4f546cbbce83bcb705d7fcb6f4e46cb61ed55cb0a4f1acaf7d26bcaeed2eccae0a722cadf65f5cade4855cad153b0cac4810ecaab30c6ca9b35baca7b7543ca736efeca6294ddca563bdcca3d6e5fca2ed9aac9fd876bc9d755f4c9d6d60dc9c9ea35c99dfd20c99ab459c9952817c9951ed1c98a65aac96c247bc95caab0c9246b37c921a108c910ed04c908aa0ac8e178ebc8e13edec89f87a2c8880b0cc87e6bccc879f931c877a009c85a206fc84944e3c821f522c80da0edc809945fc7ed36e2
  | 7, 44 => 0xd2eddc9ad2ea96fbd2e2a991d2cd5481d2caaf44d2b678f4d293fa79d2909c11d28c2cbad27a33b2d279f976d267ff7ed2491cbdd244f253d24009e5d22edb02d21760a0d1f22779d1d94092d1d5418dd1c06c1fd1a23235d17670d6d1617615d14249fdd13aec74d125fd31d11b6accd0fd9214d0f9b490d0c36addd0c05694d0aa3c19d097a293d076ca1bd06c2824d067ec41d00ae15bcffdc9aacf61fa1fcf2dcfb1cf06ee13cf05ffa4ced4bc64ced2829ece845109ce7b1203ce79453cce72b3f3ce575219ce411fdace2a58d0ce1eb758cdfe7080cdd1288acdc741a8cd7b1a29cd78db5acd6a2705cd56652acd3d79f0cd286fc9cd18e165cd185292
  | 7, 45 => 0xd90ed573d90ecbe8d8ec6917d8e7f152d8bdc017d8b0761cd88f69e5d8891ef7d8264be5d7eea66fd7de099ed7c2a28cd7ba411dd79f52c8d769a6e8d768aa4bd7627d79d75a1d54d745db68d743b827d7342679d71c14c8d6c141add6b4b472d67f0cb9d667e2d5d662998bd6458336d6348eb0d61bbadfd6158d28d611292cd601f5cfd5e99f61d5e09d88d5d3d5ecd5cfc34ad5c789dbd5ba4eccd5ab314dd5a0f7b2d59b1c21d58667a8d56c3528d56592cad565579ed55da3f9d549daf7d548dee0d531e277d5114e46d508bacdd4f41935d4c7aae5d429a1e4d4032256d402a0e8d3c80de5d3bdac3cd3b65625d34c090fd3474a79d3462c6ad3448a1e
  | 7, 46 => 0xddd72f66dd934094dd901384dd838ff4dd7bb30add5a80e8dd43fc4edd2a6be1dd1a19d6dd08923fdd07576ddcd84a5adcb4ff08dc91ee6fdc8f9b14dc80c39fdc724c46dc5ef5d8dc56d39adbeefa6fdbd75c9fdbd0df3adbcf903ddbc61044dbbadb0ddbb303aadbb28bd5dbaddc7bdbaddb42dba68761db9b4441db92a115db9254a2db7224c3db62e90fdb40563fdb232aa9db1feb3ddb19df1adafaa517daf85211dadc5108dad67bcedac32d75da95363eda8b8788da51b089da2b003bda0faa11da0ea174da05e62fd9fd0e39d9dc1a7bd9c67952d9bfa474d9b36095d9a675f1d99a3b27d9780c05d9719bbad9636244d95d32a2d958914ed915d09a
  | 7, 47 => 0xe21f06fce1fc6072e1ce700fe1bdd91ee18ebbc7e182656ae1736a05e169bafbe157723de1430925e13ee8c1e11028aae10f2474e105e2abe1049cfbe0dc26d0e0b203cde0938ff3e091b6e1e05a21a3e050d014e040ab67e0389892e0311f7fe030bce1e025a2b6e013861de0009cf6dff39bb9dfec3936dfe5d65bdfdb3bbbdfcef419dfcd72d5dfcb211bdfc05cd6dfa87ddfdf950cf9df73ee0fdf567410df3fc9b3df307cfcdf24ecbddf1c5005df1b1648deef1d3ddede9856dedaca49deca7117deaf440fde88a418de72f7c5de5a86bcde53396cde4b716cde3de148de1bad11de047364ddff80b2ddfa0324ddf3e674ddf143ccdde76d57dde00cfd
  | 7, 48 => 0xe732a277e7273bc1e714bbfee7056d71e701529ce6f99355e6da0cf9e68ffb83e68ba344e687b4c3e667d97ee66496b9e63f8f0de63e134be6338d23e6321db9e62b225ae629e074e6251417e61aec95e60ea079e5dc7d3be5b6492ee58e9055e583d676e56d8618e55939d3e54fb9fde535ef37e51c0727e50561c4e4fb1607e4dd9b52e4dd90fae4d8a22be4d49ddce4b95241e4b93ecae4b4cb75e49f7b66e49264a9e482b64ee4717e4ee43b8234e41d7941e3e22f13e3dfc9bee3c55cade3afc181e3a45585e3743037e35b8220e351f34be335b583e310747ae2f15284e2d2e271e2d21752e2b4d9d9e29814c1e2977cfee2741023e262ea5de23c1d7b
  | 7, 49 => 0xeb90a3d5eb830220eb47528feb33ec68eb2e6691eb1b9a90eaf96212eae81e57ead80aceead77649eaa99612ea7537bcea73781cea6dc7a2ea6444f6ea5c8ed3ea596d47ea53d302ea4ee0faea32dc5eea3275d9ea228af9ea15b0c1ea0ecb6ae9d8d07ce9c5e798e9be0bc3e9b47c8de986e89ee983f19fe9763f82e973b0fae96f6d64e954ebf6e9211e8de9034601e8feffc1e8ecd4bce8dfdc3ce8df308ee8d2789de8be78dce8842a84e8697e8ee8604d6ee85701dfe84d5385e8242633e8218745e8154c81e80a603ae805f7eae803a391e7ea98a6e7d4cb94e7c1c451e7b2dfcbe7b151f4e7a89d87e79c04e9e7978be7e76774dae76425aee762c6b9
  | 7, 50 => 0xefc72ef2efbbeb09efb6f857efaea7f3ef96a41eef7b55b3ef66150eef5947aeef2c4ba9ef20ea57ef08f06eeed0b7eeeec59075eec4301eeeaac500eea87b32eea17971ee9fcb10ee9dc694ee99c617ee8c796bee878191ee6aa39bee4af655ee229389ee1cf646edffdc3aedfb717aedf6d207edf2707bedcf7893edcdaa5ded7ad4c9ed75cb66ed644c55ed4b8663ed3df32ded1a30c5ecfd6badece79a4dece5a0a4ecd633e7ec8cfd75ec871f92ec84fa14ec748963ec701df0ec4c4474ec4b5451ec475a7bec398287ec26dcdeec0c3a09ec0b49c8ebf7cb4bebf5ba48ebd874b0ebc895efebc2fb64ebba6001ebb2cc2aeba3410eeb97e522eb94121d
  | 7, 51 => 0xf4619d35f45c888cf45b3964f4181006f3f85accf3d0bb3cf3c7be5ef3a4b2aaf3a18b39f391a5a5f38db4bcf387b482f375060ef36d58b0f36ceb22f3522ba8f339f394f3380bdcf3301836f32b38ebf32ae1aaf31ff9f9f31ccdcff2f299d7f2e750e3f2e06977f2c61efcf2ae52d9f2a2f1a6f27ef54df2658af6f23987b5f220aebbf218615af2143535f1ee517cf1d6ed11f1cc7cfaf1c88578f1b911c9f1ab4c5af18e38c6f18de29af178de23f16c4873f14521bef12b65b4f116c1c7f0f010c3f0eef721f0e4bbcef0d45e45f0c1ff70f0a642c2f0a3dec3f0984c40f08ae5a5f08719abf081e8bcf06555eef0446a86f023c18ff01ebe1bf019cb69
  | 7, 52 => 0xf9e7775cf9c70de5f9c2e83ef9afb849f99abdc5f98e17f8f960152cf95fc1a6f9465d98f8f57948f8f00409f8e4e207f8d493e5f8d28ed0f8b128c6f8ae4ccdf8a77dc6f8a5edfbf871c8fff8523662f84dd7daf8431ae9f83de5e4f81952adf7f465b2f7eb04c8f7e316d2f7d692d8f7a9a1c1f79cf856f79ae4eef792a18ef77cceacf76ec1fdf739b7a1f7375bd8f72722b6f71c5d18f70e5295f6e01146f6b2548ef6accfe8f698521ef6971aeaf68f40d1f68e1bfff653d75af632c59df612201ef5ca0c38f5c1e1c3f5b58256f5b01334f59d39eaf581aa36f5673926f561eb22f55eaa0af544778af543af7af5412457f4b437e6f4a8aefff4a7a642
  | 7, 53 => 0xfddb7677fdd6aca8fdc2c16dfdbe9d66fdb19198fdb15ba6fdb0a701fda3859cfd8fec55fd8c2e70fd5bd256fd530c65fd2a9722fd10abf8fce31069fcda3283fcc37283fcb0a00ffc8b42a2fc76d98afc72ef5dfc4a8ea8fc43e1a5fc37383afc286f90fc140678fbf8d88afbf84281fbe0a602fbd8567afbc9222efbc09922fbaf6f80fba9219cfba409a6fb9e52a6fb92761cfb81e55cfb78b985fb770cf4fb758368fb6f36adfb52b5d4fb48f135fb39af90fb34881dfb2e1c65fb0c639bfb09478bfb0336dffae3e649fae03b01fadd7dcbfac841bafaac9a6ffaa24f5dfa9e753bfa7aeeb6fa5a84f5fa528f68fa3d2e5bfa3ba229fa2f9c49fa1da4be
  | 7, 54 => 0xfff79207ffd5cb2cffc47b98ffc14e35ffbe21e9ff832e9eff772842ff7064bdff66099bff54d03bff2a254dff1f9ed9ff136483ff12fdd6fee3c3c6fed698f6fed4bc76fec45bc0fec25ea3feb753a1fe9df4f2fe982e5afe5d9885fe3d00a0fe2837a8fe25947ffdf2bf67fde36150fddf28c7
  | 8, 0 => 0xa3be3dd0a2c15640a08a04309facd5b09fa9e2a09ebdb2b095c340109542e910939c912092fa0fc08f960ef08f86c7308c9408a08b603750872c606084ac7d9083e2abb079868f007710613076a49b506ecfe6006d4a10706a074e9069d9c630656bb360644431b05e0a7e504d3586904cbdecd04b0e48d049d6dc80477bdc8045af8b004237fd40414db550413f7c604131c0903eb217b03e47f3b03c4272c02f66af402b61992026d3d83024c528502432c68023a6123020de1b801b0605f01a337ca0192e5d8016dcc22014df15e0130edf901045c7a00de6d8100de250d00dcdf5d00b084d1008213cc007314780046e71f0037ac000018dd2c001054b4
  | 8, 1 => 0x13104e3e12f83c5b12db873b12d6d08112552850124c55131211f221120851fd11d1d88811d01b4311a2a76411448ad510ef042910b499f8107e85241050b23c10409b260fee6a6f0fbb5b380f6ebcfc0f3e57700e99d7590e92f28b0e80bd940e73140f0e67f8060e43a6a20e417f3f0e37ec810e24d1280de931140db4c1470da7baf50d5cb0470d2ca1b70d2c34290d1870810cfa1c960ce3a1940cd260b50cc041780cb92f6e0c7c5c2c0c5d3c760c5049be0c3e92340c11c4e90be38c2a0bd00dad0bb3c2ec0ba1486e0b7b83700b65a85a0b2a6ba20b2993850b1be5f90b172fa80afc23a40af0fb1a0ad60ace0ab9043a0aafb8ab0a64cf170a643ae4
  | 8, 2 => 0x1e049b011dfe10121dfdd6e11dc0855b1d9b03cf1d90ce5d1d7eef7d1d625d581d2354dc1cf87dfd1c8006ca1c59441b1bcc21c51bc10fb61bbb5a841bba68451b4f4f561b3864871b2a1b441b184ba21afb66c31adf64641ac888a61a9fcc221a68275a1a2beea61a0191af19ac1cc919617c191938040818d5444418a750cd1866b64a17f1950f17e28e5a17d470b81792595d1757bc7217542aa51722cc2d17004fd616e6f00316e694f71663104316358f38158359ff158010611567d7e41549b688154661ab151966b914f566e314b9c6cf148bf6d11480f161145042191420dcfa13b047101379cd9b137204e1135b70b11350c6a7134d487013459b12
  | 8, 3 => 0x275e4f8b274ffa9b26d4e2c726557cf82625bb48260a344226090c9525998c78255fe5c9252a731224fd12b724bd5bfd24b037eb2478b27c246bddcd24669fca244f8538242c3cd8241d945c24188f442403ccb823f3ea9723e0d58923d7257f23cfd49523c969c623b5eaaa237879ae23725f63235b4fbf23372a76230adf9f2300b10122ed7b2b22e9eb6b22d0bd69226b37b7225ac53f2239d34321d7fc3b21c9c502216ebe182163d27c213df3fd211dff0c20d7c70520cb886620b115b5209b60c6208ecb16208a6b352083192e20523738203da2e61fef64261f9990971f6564791f4f14e61f46ec6e1eeb40381ee4195c1e9935611e8d7e0b1e32c8bd
  | 8, 4 => 0x31e092cf31b3a4e731a832a4319a664031790a41316c405d31695f9d31608b22314651d03125f6f531068c8b30fcaa5f30fae6fb30270e302fc4d3552fc44b4a2fab84872f9ab8592f626d3d2f24a9ea2e9f1a022e7c70aa2e61ab732e2cc7742d4211c82d21dd342d17b1c32cfe8baa2ce940be2ce5cc8a2cb515d62c91b97a2c89ff622c7b3ab82c34a3f12c2107d92c2060412b8df1b82b4356032af6f96c2af03cc32a9d5e432a950ad32a6808182a2be57a29e8cdf029b4e674299fad67299086d829860cfb2971b80429512e37292a725a290dad422900dfae28ed15c028b524ff28aa56f728a72e28289e0c9c2813a7c1280a416127928d5d27738537
  | 8, 5 => 0x3c0c633c3bfdefc83bfafc1e3bcf312b3b871b053b6c5e193b66303d3b1fb4cf3af1b8743acd28b63a8cdfbe3a2fa8e23a2d2dad3a27b2b73a1bee393a08e3e339f6b438396050563953f463394808be39126c7e38e097ae388dcca5387b64483878c85f384527ab3827ee0d37d8cd5637befd2a37b3d72f37a253e1379886053763afe437526d9b3751041d372c3fc8368e50fc367185c235f247c435c19ef135976d0c358d72d33549db89353c67023507c5e234a4f2d0347c531833ff95e233fa85f133f2621c33e7513633bda9ef33b2cd64338d7836334f47523316b08e32f9421c32b3359b32a2a9f7329a61ca32943413328b6f77321f9e9d31e3fe89
  | 8, 6 => 0x4633237845d392e1452200974510a4ff44e8257944e5f76944d5a8ca4493f36c448907254454d5ce44406b3c4418190b440db4fa43e16da443df43f543b52c53437bd12c435d025843078f8a42e6806942dbd62342a55cae429b4c39429993804279d604420d374041c5cf3e41b954a341934a81418ae39e4179ed884179bcf24162fc2c411e225140f4228a40f323c340d1e0f140c863e540b0974a408cc3d1406c6b6f406280f64058195240233f1b3ff3b1183fc26b603f3bf0d53f1d96c23f15bd663ed8eb393ed789053eb2da7b3e9dade73e4dfe8d3e41963f3e3f71853e0b1cca3cd8c88e3cd7defb3c8c6c9d3c3cbf563c369c323c34df3a3c267686
  | 8, 7 => 0x52335a2e5200b96a51f39fd2519ed554516d1ac9516c82995147c3295111f1705022823a4fc6e7994f96a1804f82f0914f82b7604f7017184f55b1994f3b7a584f27b1564f0a01ab4ee2bc574ebd91194eac42e24e9b85bb4e5a13424e476e524da98e344da8f4434d5761904cbc5d704cb984ea4c8dec6b4c45d5dd4bdba01e4b9c8d104b90ba874b351fe64b20205c4b185ace4b11b40a4af599194a7a18654a76d9e44a7578f24a74d7b549f9e127496bcee6493d5a9349037f754900857748e733bc48bed9b248b8297248b258ef48b221a548a138c248938a1b48571b9b4804d5fc47f3ac874756b1b947561d34474cb6fe47283cfd46f3dea746d85e88
  | 8, 8 => 0x5b9baf7d5b99bfbe5b6a4c3e5b0e05c35a9be19e5a7166525a583a115a53c1d35a4409815a0e934059c099e659b9121a591d08e259122a2e58f1964858dd22bd58c8d45758c4358d58c343a458b5df255894d29f58808de4587d84c25844edd058111d07580f5fc25800e06557f7607057eddd9857e926fa578b0a86577513cf5760eeba5704611556f1b81f56661e475651ed8f55fee27c5594c6a3556eaaf455265a0254f06fea54d0b2f854c2df58549420bb54730c9d545e3919543b020354314da953f405c653cb4be353b6a80453a4418f537264d15351cf4e533f63ac533c0fb952ec2ba852df7c0652d27e4552cf270752caad67529923c852895896
  | 8, 9 => 0x65c7801a65a7f1b465a0d1c365814d006552dbfb65266fab652528ee65044cf06502caa064b99d7b648737326462b50a64622438645cca886454f08e644bc561641b04216419f8996410b2bd6409dedf640412ce63b8310f6332ef67630997f962d8b2b46203ae7862024a2361d1a33761c86f056190b62a617824c86177487f6141fc0d6131a82e612d47b36105122060fb2eb960df28fb6097cf7060873a12607c867160658b22602079f2601d7a36601d656c5fdd36f35fd269615fb9fdae5fab27c35f941f8d5f7d64a05edbf8195ebb67595eb2743b5dfabd505d918e7d5d88d69c5d619b3f5c51b5f85c40c0bc5c3ff5205bfd8f8c5bcd77f65ba0c5b3
  | 8, 10 => 0x708e54b06f8de9936f4ece2e6f3fc1816f2fff5a6f2c5a3f6f1918b96e467b826e390fc36e0f76f86e0c18906dcb0d2d6db70c7b6d6f7c046d6e766c6d6be3226d257f696d0b25336cfcf5106cacef1a6c9eb5a46c6a5c636c69311f6c51e9106c078e116bddf6566bdab1656b57cced6b4019296b122f7b6aeaedb26ae8ba686ae3be766ae257ff6ad32bfd6abd067b6a9e37a76a3212f06998abfb6941c9a7693ff58069371e0d6926c82668f6bca168a3ec48688bdf69685b9110680069e867ddb29967daac3967c29c5a678dbf05677f119867624c80670c5de266ee380766c6fe0366a25c4a6669df0d665874d56656f2b56622c6976615b0be65d390a7
  | 8, 11 => 0x7b8c35067b8a58867b7aea557b65c4107b55b4627b493b557b1cf2827b1107587afaae587ae6790d7aae34467a9692c779ceb5eb79c4b23d797bf145795cbf007908a88d78bf78cd78bca701788a64f77859d3ef783b872478166bf177ffe71077ea4f6177c6195877b94cd677874d4e777c8f86777a559477623a5776c3ecaf7668e6a575ee6d4775b8cdbf759e6f81751961a774ea299274c1bca87492c59d744c5cc7743f0c277415e35273dc2e147378942472e0bb6672b0652f72903af6728589767268cf16723fed657212fac571fa139a71c8d40d71a56517719fd7cf7199ee9471925a9871892d8971877820715c1a07714f526b7142745270d44f52
  | 8, 12 => 0x866edea0864bd7ce862ad06985f0f54b85b5c98c85af0ce385544cfb852f4bf38514c83384fd79cf84cf08ca84abef3184a2e5e68497328f8454fbe9844a614983bfafce83ae581183a7478f839a5b0b8381f60b835cdcbc82a0e46782913f79827d5e618206b93781ff527c81dd16ed81c9a6768193b2e7818c5bf281893f648150cef98119e96f80cf09a480a2a229805b32b88035f8b780349195801d00d080056adc7f99ef7f7f90ca977f256fea7eeda17b7ee7a19a7ec29cd87e6c33c77e584fb77e2ce4147e18e06b7e0960b57dfe730f7de198607dac4b4b7d458f287d20d78e7d10b4f17ce5377a7ccece6f7cbc0efb7ca5bef37c05a95d7ba95b5a
  | 8, 13 => 0x907b5f97906cd1d19035213a903509b79021f1b88ffb37228ff8c4bd8fc696028f9306d08f8f8ee78f84cd5a8f63c2f08f46e4898ed411f98e8444958e7d50858e3a1e4c8da4a0398da34f8f8d7205bb8d5304338d363f1b8d14f90f8cb9acb98cb225fd8c91e9898c7af5e38c59be348c28f02e8c1f5b428c02962a8be55dee8bdcf9e08ba5aaf68ba359878b4f7ecd8b31208a8aafdb068a6a54a78a5dfa538a225a3f8a05908d8a02fe1088e4a12d88e3b4d688d6024e88ad97d0889f072c8883315c888204a7887f30c088553b9e884897f5884555a288205e4a8813bdbe88137b138795a57987669892873a0ad886e8295986e1b17486bb7f7b86afaf73
  | 8, 14 => 0x9c21cc4c9b9120009b8041769b659e819b424df19a035dad99fc660d99fac0f599f9873899ded8ff99b818a899a79b59995c7e07990ccead98d8ebcf98472a3c983eef029810b0c797fa38e197aaf5c79778dd53975135ef97383e08972bf8fb972ac9ef97188d8f96e546a69619302195c6afa9956aae83951e0f4d94fcd59894ed0b5494eb876194ca98ed94c3cbe194882bcd944f7e299429c94c93c2b97093b96263932e2af59322a3da930dde6192e9030392b2d85792a7c90f9299023c9291b91792575625923cdc0f92168f8a920856149201b645918d9c9d916943e191368d7191341b44912dd936912708dd90f3fe1890c90f7290a9c77790a871e5
  | 8, 15 => 0xa720db70a71401f5a6efef84a6b9760fa6a32299a69e6a00a670b501a62f3f7da5def07ca55cca38a4f191e9a4cd230ea4b08e36a46a4ffca4517c53a451420aa41dea36a3c24f95a36c5929a332df2fa315ebbba25e27d1a25bdda7a227b189a227ae5ca219cce5a21581d9a1f99f92a1f94084a1cdb950a1b2aec7a1a990bda10d8785a0f68528a0d3306ca0ccfbc8a0bf54d2a0926301a05d76a8a0120929a002903a9fffde659fb5a3069fa6f5999f9478ea9f8a30819f161c089eff3b5c9e73fc739e62666b9e3bcc189e27089f9e1348f79e0f73929d34bf6a9d204e549d000b309cfae44c9ccc07609c8a990b9c849f5e9c76cc119c4f5c8e9c2d8d1f
  | 8, 16 => 0xb3e6f5b4b3ce74f9b326933db2d2d6a2b2c8d7a1b2c84d3db2bfb085b2acadb8b26dd197b249daa6b1f699ecb1eed1ecb16a5c4bb132484ab0ef1484b0dea830b0d076d1b0a205ccb0585f88b0354eefaffa341aaff0e88baf83ab41af74ec45af4fd2d7af49d023af2bedffaf1d0939af19a873aee2f3eeae78da55ae3896beadfadfd9ad88bb71ad4d1b5dace9a0a9acb235f3ac3eaf1eac103e19ac06c499abe0c65eaba5264aab887303ab66030cab5c56b6ab21d7c5ab1fcc83aab81ef7aa242e2ca9fa4a78a9f2c8c6a9e68176a9b8eda8a90f95a8a8cb6c2ca8839fd4a834aa9da7ed4b39a7cfcdd5a78fea8da78d8265a7412e11a740fcbaa73a7338
  | 8, 17 => 0xbfa8576fbf5be81cbf48148cbf100d5abee42264bed9bcd6bed74ce8bea81983be71a00ebe55b070be0d633fbdf73382bde201dfbdd4b347bd4469d2bd392e7ebd0f9ed7bcf890b6bce2d9c6bcd3fec3bc87d7f0bc873f25bc0a55cebc00cc2dbbe79520bb9df91bbb9477d8bb477f8abb3ae4b3bb354a2ebadf4a12bac8c868babe7ac0ba5527d1b9b91e99b99334c9b990c0b4b97fddbbb942eb94b92736f6b8f31f33b8e1d0fcb8c595c8b8c4cdf5b886caf2b8472d5db7dee2b4b7d19f17b7ca3328b7b85af0b7ae280bb7532201b73595dfb7080ddfb6032389b5d464eeb581cb06b5303672b4cd6360b47f8750b47e50d6b4694caab43b8b8cb3ede505
  | 8, 18 => 0xc90a99a6c9054ba2c8e7d80ac8b6410cc89c7f9fc888a0d0c85a2fcbc84c0f7fc81f031ec80e3117c7b25522c7a84479c710b930c7104ba2c6b17d96c65c454fc618f6e5c4f802ddc4f0e310c4eb4ad0c4da37fbc4ba2247c4abe8d1c4963d96c49044c6c4881c4ec425493cc4214646c404dde1c3fafb3ac3f62800c3e7cb06c3da6541c34a362ac343b155c32b6756c31187b3c2c75249c2bf3a08c29e5fdac29c82b9c2795133c26484bcc25cb579c2234f29c1e8a94dc1965639c149ce2ac125bd8cc11744f5c0efa638c0d480dec0a0eae3c089b454c0799467c02a8012c0285a94c01ad720c01a211ebffbfdb2bff50283bfe5cb00bfe0fc02bfd55b2d
  | 8, 19 => 0xd44210b9d413cdeed405a20ed3ca01fad3a829acd3833d98d32d3fffd2cd5481d279f976d2781cf6d2630d14d2582459d2491cbdd2461d6ed2244704d1e06120d1d2e95ad1b88831d1b141b7d186c1d0d17670d6d175a1a3d1706509d154f218d128a8add127b6c5d10c1cedd09d23cad07e75c4d004750ecffd0e34cf881a55cf7084efcf6d155acef61654ceecdc4fced11fdccea57d58ce9ded2ece6ba23ace2cc8fdcdc13dd4cd9f8b86cd9e00d8cd775941cc9ff8cacc936489cc8d94e3cc69bd2ccc464840cc0e228bcbecae11cb97c632cb4a3c75cb3e456ecb35c262cadabc58caa115a9ca3e4297c9f737dac96ef595c96d6cb8c95bff45c9351a77
  | 8, 20 => 0xdeeafdf8dee2234fde944f64de6312c3de545d02de4ff546de4b716cde2c994eddb3ec0eddab8c32dd778287dd5b2d26dd17c87bdcf5070fdce1acd9dcd90103dcbb1790dcb44a84dc9233fddc887696dc796054dc78aa70dc6a7cd2dc6412d0dc480f84dc0f25badbf056e6dbd8b98fdbaddc7bdb975fd1db617249db21a509daff5757daad98ddda6a469cda41b0e6d9cab7a8d9a671bad92b03e7d8c830d5d8929a8bd840fac4d8327811d81a0aa0d7fc9dc4d7e8b27ad7de6a8cd7a911f4d7852c68d6f4d4c7d6aa8f7dd6622fb0d64eeca0d647bc6bd63dda3fd61f7effd6011ce1d5b97e78d5aeef57d58cdd46d5624fd3d4b6e689d4a39d1dd477408f
  | 8, 21 => 0xe849cc8ce8439a10e815290be7d3c92fe7cae9a3e7bb05e4e7b2ef8fe7978be7e7752a62e77428f5e770f61de7497a36e72ff55ae7188e54e70ad7efe6fbc93ce6e7c04ee6ca4e6ce6992d4fe69177c2e6647b16e65f5231e63c48d1e61310d1e5e7710be5ccaf69e540b076e53efb9de51c0727e4de89a6e47c0c1ee45822c9e4435d46e4308936e3e85e36e37248aae35fc063e348632de342017ce33c36dbe311e9b8e30425c2e3016284e2ec0fa1e2e760aae2df2e6ae2d24b33e2bb72e3e2a2ceeee24bfa0be1ffb00fe1bfd48ce1adf2dee1a00835e110610be10b600ce0c0605de0afc56be0ad8df9e084ee8ce01f4634e0152f3adfc383e0df46d827
  | 8, 22 => 0xf3833b80f34cd559f3380bdcf32f362cf2f683f7f2e325eaf269c5e7f2373414f227466ef1eac91bf1c76d4bf191ebe5f1874119f181eb93f1686499f1578a1bf146191bf0b02ae4f08585f2f0764fc6f04f0c7df04a7ac4f0446a86eff21729efd60c0cef2b7e2fef10c195eeb29575eeacfec6eea9ec6cee5c936bee453c81edfdd747ed71a877ed508937ed4dda38ed28ea7aecfa7975ecf8ba8eec974d14ec5cb156ec43c939ec0f9158ec0e68d9ebf55d91ebb2ce38eb960920eb773a4ceb5d21baeb3a2fb7eb2631ebeb13f301eae0c1d8ea9e2ce3ea4bb160ea15b0c1e9a79f97e9763f82e97364a9e93c20a5e8bb30b8e8ac9d5be87f90a4e866f2db
  | 8, 23 => 0xfd5bd256fd02ae43fcf578c6fcd759f5fc8c8970fc4a8ea8fc42faeffc37445ffc37383afc1f0c10fbd1983afbb4247afb9e52a6fb931d6ffb8b5289fb7386a3fb40125cfb16699cfb0a1c8ffaeb5780face7c7bfabfe53bfab4de0bfa660d3ffa64f7c5fa577413fa379c3afa2d26f0f9d5509bf98a5095f9727d89f8e435c4f8e3b4b4f82d5b88f8154f0df7ca8876f7b9b46cf79cef54f76ff88df741e94af6efe800f6cffd84f6ae4aa9f699840ff63adbedf606c43af5c32c37f5c1e1c3f57eb712f5793a14f56b327ef566aea4f547d686f544778af541f297f53d9a00f5081cf4f5081779f49da91ff419416bf410ce99f40d7125f3b6c504f39b6382
  | 8, 24 => 0xffeb6acaffc21532ff8bf32eff823013ff53bb8dff29201cff10122afec75f9ffe6c91c6fe5d9885fe49a1c1fe3d5adbfe25f891fdfe216cfdf1cc73fdf1af4ffdc5851d
  | 9, 0 => 0xfe2837a8fd8c2e70f9034649f8a07337f7c0f4dcf5c1e1c3e82451e1e6e8fb92ddcf75e4d5db65ebcf043061c8e7d80ac1fff3ebc1d182e6b81f6c9eb7e8f329b1418643a85a4709a1649e549e4476299de1a317979e5bba95c6afa98c2a2b728aab6e5f805f7c747c18378268906bd4672e5f966151ff5460f664b351f7e0ff51bc40eb42e3220139d9d4113939be7b29120b7428166d1d2675dec5154374e00c6f8f7606716fb106379493
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 2, 0 => 0x3148520a
  | 3, 0 => 0x628853144120a6290a414c52148298a209053148520a6290a414c52148290a209053148520a62882414851048290a20905000c510a42882414c52148290a209053148520a42882414c52148298a429053144120a42882414c51048298a209053148520a
  | 4, 0 => 0x6290a414c52148290a209050008510a6290a414c521482800428853148520a6290a414003144298a429053144120a628824158420481d8a42905000c510a6290a414002144290a209053148520a62882414c521482a8086904800c510aa021a412c510482a80869048004110a62882414c521482800428853148520aa021a4120021442b0aa01030008510a6290a414c521482800428853148520a6290a414c52148298a429050004110a0010a214c52148298a429053148520a6290a414c52148298a429055010d20962882414851048298a429055010d209628824154d43480800428853148520a42882414c52148298a209052144120a
  | 4, 1 => 0x6290a414001044298a429053144120a62882415404348258a429055010d2096290a4148510482800628853144120a6290a414c510482800428855010d2096290a414c521482b1aa01032144120a00000014c51048290a209053148520a6290a414c51048298a209052144120a42882414c521482800628853148520a428824140021442800628853144120a628824154d4348090a209053144120a62882414c52148298a429052144120a0018a214001044280062885641412076290a414003144298a209052144120a0018a214002144298a209050008510aa021a412002144290a209053148520a42882414c521482a9a869023148520a
  | 4, 2 => 0x18a209050008510a
  | 5, 0 => 0xa02024060010442b1aa01035010d209c221a40ec52148298a429053144120ac210240cc51048280020885000c81090018a2158420481e8a42103510812096290a414c52148290a209053144120a6290a4140000002a80409018004110aa021a412001044298a429050000000a628824154030080c0042885635402050010a2140050040f1aa01032144120ac4a8040a0021442800208850004110a6290a414000000280000003e15402066290a4140021442b1aa01033148520a00000014000000298a429053144120aa021a412c52148298a429053148520a6290a414002144298a42905654c4203a021a41200000028000000563540206
  | 5, 1 => 0x6290a414002144298a20905415042040021a212002144280042885001401036290a4140021442a8886904b148520a42882415452108198a429050008510a628824154010080c00628850004110a6290a414003144298a429053148520a86982408851048290a209050008510a0018a2150d31480800428850008510a0021a20e00214428004288500000004c210240f8d5008198a42905000000060018a214c52148298a2090541084207000822140000002800428850004110a628824140010442a12649028008510a6290a414002144298a429055010d2090019220a004004240080084801001096290a4140021442800428852144120a
  | 5, 2 => 0x21a2120021442800428852144120ac4a8040b895008140062885635402066290a4158d5008168086904b144120a6290a414000000298a429050008510a0021a20e003144290a20905000000080010a2154030080d0a209050000000a428824158d50081a9a86901001401030010a214002144298a4290563540206628824140000001c0062885500c02036290a4140031442a80601018004110a00000014001044298a209050008510a42882414002144298a42905645402030010a2140021442b20a0903e35402060010a214c52148298a42905000c510aa021a4120010442800628853144120a6290a414002144298a20905434c5202
  | 5, 3 => 0x280206c52148280020885000c510a6290a414c510482b0aa01033148520aa221a4120043442400800848008510a000822140000002b1aa0103000000080010a214004344240020885635402066290a4140021442800428850000000a6290a41400400424002088562540205c4a8040a0031442800428853148520ac4a8040ac52148280000003434c12040010a214c521482a8080901800c91050018a214c52148290a2090561081206c8a80406002144298a429050000000a0010a2158420481a9a869015010d209a6a1a404002144298a429050008510a0010a214001044298a429053148520a00000014c52148298a429050004110a
  | 5, 4 => 0x18a214c51048280086884b148520a00000015855008198a42905001001090010a214002144280000005000c510a0021a208c521482800428850004110aa01024074010080c00628850008510ac6a8040a002144298a429053148520a0010a2158d5008198a429053148520ac4a8040ac521482800628850000000aa021a4120021442b1aa01033148520a62882414c521482800628855010d209a0080406c52148280000003b144120ac6a8040cc521482a808690480100109628824154043482400000050000000a0010a214c521482800208828010d109
  | 6, 0 => 0x18a214002104080042885000c91050000000c0031442800628853148520a0000000c005244171086901000c510a0010a214002144280020885000c9105c4a8040b8d50081800000028008510a0018a214000000240020882800c510a0021a20e0000001c006288500000007000000140000002800000050000000aa021a412000000180042885635402060028020a000000231aa0103000c510a000000154043480800000050000000a00280207880088100042082304c0203c221a40e00104414006288500140103000000060053040000000030000000500000014000000280000005000c91080010a2158d10081000000050008510a
  | 6, 1 => 0x110d304810004288500140105001822080000002000a0082e5105202c029a4040052441400a0081d00842030010a214000000280042885500842030021a208c910080000000020000000ac0908406005004170242102000c510a00000010000000280000000b14c4203c61084060031442800648828010010982a08408004344240020885000000000018a214005244000064882b148520a0000001400434410000000541084207000142000031442800000020000000a0010a2140021442800a4882800841060028020a000000280062885625402050000000e000000118a4210100000001c6a804040010442a806010180109108
  | 6, 2 => 0x10a2140043441c0000000000000080010821200104428004208380000006000000140042442000a4882d00c02030010a2140021442882201026344020400000004c130080c0000004e204120300000006004344240000005001491050028a20c0000002b108690100149100000000154030080c00000020008510a0010a2158c100802802010180140103002002124110080c00a68830000000700000015884348121a421020010d107c4082406005244140000004630412030021a21200324401082010260149200ca1824040032441400428856014d2020029220a00000008006488400000004a0108406003144298a4290562002202
  | 6, 3 => 0x1922100043441c00a0081d010d2090010a214000000158a4290500000005000000040053441800a00830008510a000000020000002a80869048000000a0010a2140021040c000000500149105000000154d2108098a4290500084107000822140031442800868810000000000212210003144280042885630842030021a2120000001f1aa81010000000682a084080000001000a00818008510a0010a2140000000000648800008510a00212210005344180042083650412030000000a0021442800868820008510a869084040000002800a68830008410600000014002144280042081801491050000000a00104428000000100084106
  | 6, 4 => 0xc4082406000000231a801020000000900200208003144280064882800000080018a2140050041800000050014910500000008005004080080084a1040204001922018d50080b1020901000841060029a20c0050040c0042885001401050019220a0032441700649000000000a0018a214000000000000005001401020019221140324801082010180000004c688040000500418004288562002203c418a408000000180020885000c91050000000c003244140086883801401050008220a0021442800628850004110a0000000ac52148280000004601492000000000e0021041000000018000000a0018a2158c21080c000000500140105
  | 6, 5 => 0x29a20c003144280064882800c510a0008221400000017100110180000008002002120050040c000000500000005a01084074021080e1a4210100000006000000158121080c0062885000c91080018a2140010442800000048000000a0021a2120000002a808690100084106a01084074021080c0042885434c12040010a210004344240064884001401000029220a0031442800628850000000ac09084078121080c00a0082c3484204869824080000001e804210160484204000000060000002b0860901800c510a000000094021080c0064882800c9108000000100032441400000053148520a0021a2120010442b182090180000007
  | 6, 6 => 0xa0000001c00a0081000000070029220b9430480000000038014910500108206002144280062885000000060018a2148410080c000000400000004000000159431480f282090180149105002802044110080c0020882800c9105000000080000002800628853148520a00000010003144298a429053144120ac6a8040d9110081000000010008510ac09904060010442b286290180140105c6a8040c0000002a80869048000000a001922100041041c0042885650c52030029220a002144280086883e2540205c6a804058c10480c000000500084103a01084064110080800628850008510a00000002000000280000001000c9105
  | 6, 7 => 0x29220b8520080312a01000000000200000014c1300800008488400100109000000080053441b10011018000000a0019220b9110081108201010008510ac4004408003144280086884c050020400000008003144280064882e04842030028020d8121080c00000040008510a0029220a000000280020882c150420200000000002144280000002800c510a0028020d8d50081b12a0102e014d202c090840540324800004288560484203000000020050040c000000510440204c6082406000000040000004800c510a0010820e002144298a4290500100109002122114043482680201018010d104ca0804019410480c00a488290440202
  | 6, 8 => 0x42080404c5210808000000280000001208804018132080c00000040008510a0028020c000000000000005000851000000000e000000271aa0103000841030020820e0021442b12a01028000000ac6a08404005344180000003000000010018a2140000002b02421020010d1040029220b4030080c000000421040203629884018c10480c0000005001401030019220a000000280000003801401060019220a0021442800a008280000005000000140031442800000053148520aca1824078800880c0000005000c510a002122100031442800420820000000400000000002144280064882801491050019221000314428000000500000005
  | 6, 9 => 0x10a2140031442800000008010d1090001c200c52148280042083800c9105002802060021040800820848000000ac4a8040a003144280042885601492000019221000000028006288565041203001922014030080c0064882e35402056290a414c52148280000002800c510a0010a214000000280042885000000040010a2100000000c00a48800000000a002802014030080c0000002000000070000000f8843480b28209010000000aa01804060000000c000000531484204420804068410081000000038008510a00000010001044280042885000000020029220b8831480c00a00800010d1090000000400524414004208243484202
  | 6, 10 => 0x120000002000a0080000c510a0018a2144110080c00a008350040203000000140010441400a0082800000060000000e002144280020885001491000000000e0051441800000050000000a000000040031442800428850010d109002802040000002082201018010d1090029220a002044180000005615002040018a2140000002680201018014d102c40044079430480800a0081000000000019221140210808002088500084106c029a4040031442800428850004110a00200213880088080042885000000020010820c00210418004288510440200001922100032442000000050000000400000002c5104828006288500000006
  | 6, 11 => 0x200212003144280000005001001090000001400324420008008480140106000000020031442b28209018000000a00292200005244140042885000c510a0000000c000000100000005000c510ac60824060021442800208850014910500200212003244140062885434c12040001c2010d304811082010180000008000822158d50080800000000014d1060d0804019410480c000b080000000090021a205404348240062885000c510a00192200004344240042885000c510a000000080021442908201018008510a0029a2020032441400a0082e01492000010a214004004240000005001091080021a20e001044140000002d010d202
  | 6, 12 => 0xc6a8040c002144200042885104402030008221400534404000000400140105001922018810481000428850004110a002802060000000800208850008510a0010a2140000001c00648801044020200000014004244210820101801401030018a214005004140062885000000050010820400434410008688380084102000000060000002000868820008510a00000000c52148280000003e25402050018a2140031442800420810010d107420804060000001400628850008510a000822140031442800848840000000642080408000000231aa010362540205000000140040042400628852144120a00200212005244140000004000c510a
  | 6, 13 => 0xca8044060043441c00000008008510a0010a2158831480b1086902000c9108000822140031442a1a609020008510a0029a20c003244032220102000000050019220a0010442800000050004110500000014002144280000001e5081200ca2024040050040c0042885635402060021a2138052480000800848000000a002802058d50081800648840014d106002122100000002400420830008510a0018a214005004140000005000c91080d080400000000071001102000c110400000014001044298a42905000c510a0000000a0000002400000050004110a0021a208004344260a821020010d10720880404000000180020885000c9108
  | 6, 14 => 0xe0000002b1aa0103320c0203c029a4040031442a0a82101000c91000021a20e003244000000005000c510a42080404002144280042885000c01030010a214003244210820101800c91050010a2140021442800200800000000700292200000000260280101000c9108c018a4060021442a8064900210402020000000e0042442000428850004110ac6a8040c00000014000000500000008000000140050041800420838000000a00000014005104000062885000000090010a214003144280062885000c510a0029a20d8d50080a9a4210100140100000000100041041c00428850000000a000822140031442b00629018008510a
  | 6, 15 => 0x18a2140031442800a0083000000080000000c00400424006288500000008a021a4040000000c0082083800000040028020cc51048298a6210180000008000000100000000c00a0081800c510ac0908408001044140000002801401060018a2140043441c00a4882800c9108c6a8040d4032080c0020882e210d2020021a20e001044280042082000c510a0000000f9430480c0000003000c510a0010220c005004180000004d00c8203208804088410080c0042885000000070010a214000000280020885000c510a000802000050040c00000038010d10900000008c521482b12a0100000000090020820e0000002800628850014d106
  | 6, 16 => 0x140031040000628850014d106a01924000000001c0086884d0040203a69084040010041000a00830010d10700108208002144280000005001401050010a2154010080c0020885000c510a002802050d2108131020901d00c0203a021a41200214428006488000000006000000100032441400000050008510a0000000f891008000000003000c91080018a214005244140020885610c12036290a4140043441c00428856014d202000000154030080c0000005000c91080010a2150d2108080042885314842020000000a0000000400000020000000900280206002104100042885635402060000000a0021442b1aa010100109108
  | 6, 17 => 0x60000001c00000050000000642882414000000080062885434c12040018a2158d5008140064882800c9105000822148410080c00208856110d2070010a2140043441c0062885524402000010a21589500800006288500000006000000120000002800000030000000500082214000000280000002d010d2090018a2140000000b286090180000001a00804060000001c0000003320c0203420804060051441b28629018008510aa0108406005244140000000800000000029220a0031442800648828008510a000000000021041c00000040000000a000000158d50081a80201018000000a6290a4140050041508201020008510a
  | 7, 0 => 0x180206004344129260100000000070019220a0053040c008688264484202000000140000840800000038590d2010019220000510408000000500000007ca21a402000000200000004018022020018a2140000001024421008008510a420044058d41080800208850000000ac22024054440080400000050008410700000014000000280000004800c91080000000a0031040c00868810000000a0000000c0000001c0000004000161030b108402005004140080081000c41030018a2140000001800000028000000aca18a40000000028008008480000006c221a4020052441400000050000000a0000000000000027286290180000008
  | 7, 1 => 0xe0188000042083000c1104002802074021480034869010000000800000014005344080086882000000090000000e0000000800000040014d10600000015400188042c0310003802201a6a00402000000280086883800000050000001400038408000000500016103000000120050040b1a0b10080000007c010a4000053441800000028000000a000000100000002400628850000000ac2182406000000280042081800c91000500c400003144280000004000000040000000e0000001a1a421020000000000280206000000258a421020000000800000014000000240007080800841060000c2080021041000420818014c100
  | 7, 2 => 0x700c4020021042414011000000000a001922000050040c000000500000004001822080000002800000048000000a0028020c0043440800a008280140100208804080000000c2407100800000060000000c00048408002008100149100002802060021041300a4900000000080000000e0050041800000030000000a001082060000000f02421018580e201002882020000002800000050000000a000000101632480034a0101000000090010820600000018000000400000004000000140021442908031010000000a0000000c0050040c00000048004110a0000000b944148040000005000c41030028020b4043480400000018000000a
  | 7, 3 => 0x10000000240064880000000060000000d8550080800a4882800000000021a20e0050040c0080082210402020028820600000028000000480140105000802000032442000000030008510800280206000000180000004000000090010a21400000018000000480140105a02004054043480800868820010d104ca18a4000032440000000028000000362988400000000280000003000c51030000000a0005840400868838000000a0000000a0030440c00a688080000002000000120004840800000050000000a001882079410480c00000015110d201c221a4020000000400000048008510a091084040000002800000050000000a
  | 7, 4 => 0x29a2020000002400a4882800c41030010820c0000001400200818000000300000015404108080c0110100000005000000138052480000000028010d1010000000c0600880400000028000000a000000144110080800000046010d2020000000e0021442800a0080048842020000001400000024000000500084109000000100000002310011020008410400190207915008080000005001091080000000c0021040c14031000014010300182206001044280000003800000070020021200000014006288500000009001922100000002800a608180000003000142000000001c0042884635402020b1084040000002400000050010d109
  | 7, 5 => 0x10a214004344040020081000c510200108206003144280000004d010d2020000000b8800880c0082882000000060b004402000000280000004800000060001c2078031480c0000003800000050d21a4020032040c00868820000000900000014c91008000000004000000080000000e0032040c0000002d340620200000002005004180000003800000080018a214005004180086882000000050001c200000000031aa0101000c9105ca18a4000000002800000050008410700000008000000272020902001001090000000c0043442400a00800000000a00000014000000140064882800000060000000e0021040f108690200000008
  | 7, 6 => 0x29a20c0000000f202090153412202c481c400000000000000005000000050010820e00000028000000500140105000000020050041800420818000000a0029a2040043441310629020000000a0000000e0000002800000030000000a0021a208000184082c0110100140102c420a4080000002400010800014010300208208000000280000004800c51040000c204004344240020081800c81030000000c001004100000003800000090029a2020000001e8003100500c020000192200000084100000004000000050028020600000020006288184802201000000081a5008080000005000000050d28040200000024000000280140103
  | 7, 7 => 0x28020c000184002c4210100040104000000140032040c0000002800411050000000e0043441c000000500000008000000121621080712a61000000000aa002440200314428000000280000006a21924000000001c0000003e34402020000000e0000002800a008180100109000042060031442800000040000000100108206000000100042885000000090000001400314428000000000140103070144000000001c000000500084103a021a4020000001c00000036354420200192210c93008000042081800000060029a20d4003880000000048000000500000010005004180000002800c81030000000616028800240110162416200
  | 7, 8 => 0x120032440000000028008410600182205880088082c071008000000a0010a20000000014000108200000009000000140000002000a6080500c92000000000600210418000000500000006000000140021040e80821010000000a000000158c10080000868838014010300000014000000140042081801001090028020c000484080086881000c01030900c404000000100000002848842020002c20780434804000308184884201c8a8040400000028000000500016103420804080050040f22a01008000000ac418a40600210410000000400016102a000c4020043441000868810000000a0000000a000000282c0310100000008
  | 7, 9 => 0x140000001e9a421008000000a000000140030441000000030000000aa4988400000000180000005000000070000000e0000002400848840000000500000010000000100086883800c9105c020a4040000001400a00830000000a0000001200434404000000280002103a000c4000000001400000048000000a00108212000000180003081800000050000000600210410000000500000006002802000041040800a4882800c510a002802060000840000420820010d102000000140000002b1aa01008480e201c4082409803248028842100801491050000001400000018006288560149200000000140001840c000000500041105
  | 7, 10 => 0xa0000002800000050000000986908402000000282401101510c920000000002120088040000005000000000000000e0000002000030818000000a000000100000001c00000050014d106000000120000002400000048000000ac421a40200000018006488400000009001082061600880800428840000000a000000140e0288000000003858022010000000600000020000000400100102000000120000001b10011018010410700000014004004268082901000000010000c20606008800000000500000000000000081602880000a20818000000a0000000e0000002400000050000000a00000010000000271a2010121040202
  | 7, 11 => 0x120000001c00000028000000a0b00c40400000024000108200084104000000080051040400000030580620100014200000000280000002c3406202000000140000002800428850000000a0d2804000000001800000030000000a002802060000001400000048000000aa001c4058d500804000000480000005000000100000001400428850000e104000000140032040c00a008300000009000000154043480834649000014410300080200003244140000002500c5201002802078d51080400000038010d1070019221149018800000000500084103001082094d10080800000048000000a0010a2100000000c004208200000003
  | 7, 12 => 0x20054040800000048000000a000802060000000800000028000000a0021a204000000280000004510842020000000a000000200000004000c0103000000040000002800000028000000a0018a2158831480c000000300000008a001c4000000002400000050000e1010001c20600000020000000500000006001902060005840c00010818000000aa0208404c531080000a008300000003000000118d5008080000003048062020000000c0021040c00000050008510a20880408000000280000005600c9200a021a4021201880400000050010510400004206000000280000005000000050018a21400210418000000500000009
  | 7, 13 => 0x140000002000420838000000a000000118d0188080086884904402030019220a005244169a4210163540202c029a40580414808000000380140102c68804000031442800000028014c103000000140000002400000028010d104a68804040000002800a0081b14c42000001c20800000018008688380006104000000120000002000420810000000a00180200000000180000002800000040000c2080010040000a00830000000a0000000c0000002b1aa01010000000500280206000000280080084800841060021a2120000002000a2081d00c92000000000e0043441c0064081e014d20100000014000000240000003000c4103
  | 7, 14 => 0xc6a004040021040800a0081800000040002c20600534408000000500040100c4a8040000000028000000180000008c80824080003840c00a48804348420200000010001004080000005600c920000000012000184040000004000000050000001400000028004288501802202000000081a1008040000002d00122010000000c000000240000005000841040b0244040050040c000000550105202000000100000002800000028000000a0019220a005004140000003500c920000024209803148000000005000000060018a21400000020000000400140100000000140010040c00428850000e10100000014000584031a2010080000006
  | 7, 15 => 0x14001004120a8210162540200000000140000001000000034000e20100000002000000280042885000000030000000c000000140003081d000e200000000140000002000648828008510a000000140052441400648800000000900000010000000169262900000841030000000e0043441c0000003000c51040000000c0021442a9a01100800000080029a203400388040000005500c42000000000c0000002800000048010910800200212000000200000003001401030000000e00000014004208180140106000000140000002800a0081800000070021a212000184080042081800000050000001400000018000000200000007
  | 7, 16 => 0x600000023108690200000009000000100000001400000050000000a00108212000000240000005000000010000000b442108080000005000c510a0000000e0000001800a0081800000090000c2060050040c00000028000000a000000080000001c006288503802200001082060050040f088690100084103000000140021040c000000500000009869084020000001c00800810000000700000010c5210805926210053402202c6a004058c10480c0020081800000050000001000210412004210105802200000000120042442000a0081801091080029220a0000002800000048000e102c400440800104410000000050085200
  | 7, 17 => 0x10a2140000001000000040000000a0029a202000000201c03100000841030000000a000000040000003a10402040000000c0000840f00a4900000061030029a2040041041c0000005000000060000000c0000001400a0082800000030010a2014d01880800a008180084103000000140000001c00a00818000000800108212000000002c0310032406200a69084038d0588040001081635402010001c2030d1008080000005000841030010820c1a10080000a008280000004000000100010040c00000048000000a000000154d10080400868838000000a0018a2140003840c00a00800000000a000000020050040f12a01000000000a
  | 7, 18 => 0x182208004344080003081654022020010820940434808004208380000008000000114010080000000038000000a000802060000002a92629006010d2010021a2080000840c0000004000000080010820600000020000000362041203a68244040000002800a00818000000a869084020000001400a008280149105ca18a400000000000000005000000090000000c0032040c000000380000006c4a80400000000180064884104402030000000a000000100084884058122020010820e0000002800800848010d1020000001416048807108690221006201a020a4058121081000a0083000000050000000a00000028000000541504204
  | 7, 19 => 0x1200000028000000500000008a01924018053480400000040000000a00024208000000140000000001041020019020600000024008488400140106c68804080000001800000028000000a0021a212005344050820101e35402020000001400324414008688480081100001882060000002a8007101000000050000000e1a1008000000005000000080029220a0001840c00000050000210300000014000000240060081d00c92000000000b4021480000000038000000a0000000e000000140000001800000070010820c000000280000004000000040000000a004104100000003000841060000c204000084100000002800c8103
  | 7, 20 => 0x21a2080000000a1a031008000000ac6a804050541081000648800000000ac80804054021080c00a6883000061030000001400214428006208180000006000000120000002b08869008000000a0029a20c0030440000868838010d102000042060030040c000308200000009c018a4040000002800208818000e103a68044020032441400000048014010586908404c521080800000028000000a000000140000000f0aa0100d30c92000000000b054108080062885000000060000000f4d2108061a20101000161030002c2020000002800a008280101104001922100001840000428840000000a0000000c00048408000000480012104
  | 7, 21 => 0x28020600000024000000100006103001082074d0188040000005000000080029a2040050040c00000038000000a000000100003840c240710162540200000000140050040c004208200000005000000140000002b10869008014010282108404004344080086884801401030000000a00500418004208480000004c21924000000001c0000001800000060000001400324400000000280000004001922100000001a800510000000005c4a804000000001000000040000000aa018a40000000014000000280000007c02924000000002b286090180006103000000158c10480c0c011008000000a000000140000001c006488400000008
  | 7, 22 => 0x28020c0000001e1a01101000c9105002802060051040000000028000000a001822060000001f28201005010d20100192210003244200000003000851080001c20600000024000000400000005001082060000001c00000050010d1090029a20d8d0188080020885001401020d080401890588000000004000c41000000000a0021442834a0100c34842040000001400000028240310100140100629084080000002400a00835000a2000000000e0000002400a00830000e10000000012005004080000004800000030018a214000000200000002e50c52000028020a000000161a01100858062020020821394324800004208480000005
  | 7, 23 => 0x101603880000a0082e35402010000000c000000140000000000401030000001200000028000000100000006002082090d100804000000500144103000000140050040c004288500000008609804060052440000000028000000a0029a2040000000680869008008410600280206000000140000005001491050000000e00000028002088500000006000000120021040800420818008510a00000012000000280000005001041090000000e00000028000000480000005000802040000002400000040000000a000000094032480000a6880800841030018a20800500414000000480006100000000120000000c006288500000002
  | 7, 24 => 0x8221400000014000000500000006002802000031442800000050000000a0000000c0050040c00420818000000a0000000c000000280000004635402010000001012210804000000483884201000000140000002800000050014d1060000000c0000001400a008300000005000000118432480000000038000000a0000000800100408004208180084107000042080000001c00868810000000900280200000000171a0b100800000090b1084030d0188080000005314c4200000000140021040c000000380000006001082074d04880800000028000000a000000140000001f1262100434842010021a2120000000d08201018000000a
  | 7, 25 => 0x10000000171a80102000000060019220000324414002008181802200c88804040a018800000000480000004a0108406003244158a621005340620100108209890588000020080635402010000001400000022084210100084103000000020000001400000038000000500000014000000280000004000161030018a214000000280000000000c510a000000100000001c008288100012102a000c4040000001834201008000000a0000001400210410000000500000006a810840400000017286490000016102000000140000001400000056154020000000010004004240000003a10062010010a21400000028000b08100000009
  | 7, 26 => 0xc202000000240000002858022010018a214000000100000003000000050000000c0000840c000000080140106a00244040032040c000000280000008000822061a3248021a011008000000a0021a20e0041041c00000028000000500280204000000280000005000401030000000c000000280000003620022040010820c000384080000004314842010000000c0040042400000050000000400292200000000180064880000000040000000e0000002a806490000084106000000100021041000010810000000aa48044000042442000648840000000a000000120000002800000048008510800000012000000240062885000c8103
  | 7, 27 => 0x60001840c0042081c34062010010820c0021440000000050000e1030018a20000000028008688161540200000000154d04880400000040000000900000014000000060a8210200000008ca18a4000000002800a008180000004000000058121080e8086900800000050000001000000014000000300000008000000158d510804000000500000009030044020000001400030810000000aa480c4000000002800a00818000000a000000140000840c00a68808008510a09004402000000240000002800000030d2804000000001c0003082610c120200000010004344100042081e014d2010000000a00000010000708200000008
  | 7, 28 => 0xa81084040000001400420848000000a001822081a500804000000380000007000000140053040f10869008000000a0300440000524414000000500000006000000080000002800000014344020100292200003144080000003800021000000000c0001840c00420820000000a0000000c0000002000030818480620100000010000000131a20101001401060021a20e0000002800000030690d2010000c2040050040c000000280000003a0192400002144280062885000000080000001400104428006288500000003000000140050040c00000000014010600082206000000140064081800000040b00c4020e2108080000005000c0103
  | 7, 29 => 0x140e00880400648828010d104002122100000002800000030000000a0000000c1a324800004208180000009001802060000002400000050008410300000014000084080000002d00c42000000000f0001880400a68808010d107000000140043441c0000002800000050000000e0000002800000050010d104c01924000000002400000010000000900000014c531080c00000010000000ac018a4040000001b1aa010000000005000000100021041c00420818000a100002802074010080c004208300000001a000c4040054040800000040000e1030018a21400000014000000380140105c421a402000000161a4210080084107
  | 7, 30 => 0x121221080400000040000000a001082060000001c004208180000008000000100010441400000050000e10000000014000000140000005000c510aa000c4000021040c000000300000000a00804040e0088080000003800000010000000a003144282c421008000000a00000004c53108000000002800c91080028020c000000180064880000000090000000e0000000e9203100000000070000001580434808002088200000006c4a804000043441c34a010063440201000000140031442a808690080084104002802060000002800000030590d202001922000043440800a008000006100c021a4020000002800000040000000a
  | 7, 31 => 0x1c205895108000042885000000060700c4040052440000428850000000a000802060000001c004208183884201c6a8040200000028000000343406201070044000000002a9a80101000841030029a20c0021040c004208180084104000000120000001c0000002000c91050000000c000000140000004800841040000000f400388042c0110000084104000000150d0088040000003001401020000000b4d01880a80649000000000500000008000000280000004000000090000001200000020000000280000004000000159441480800868838000000a0008020800018404000000500149105a021a4020000841000a008180000009
  | 7, 32 => 0x10820c0010040c00a00828000000a00000014005344080086883800000050000000c00000028006288500000005000000140000002b1aa01008000000a0b00c4000043441e1a03100e5041203a000c4040053440a8842100801091080000001400000018006288500000009000802060005840400000030000000a00080206000000140000004000c810300004208004004240000002e51012020028020b8121080c00648800000000500000014000000180000004600c9200000000140052441400a0080000401030029220a000000180000005000000090000000c000000231aa0100324022000019221000000024000000380085108
  | 7, 33 => 0xc000000140000002800000060000c2080003840c00000050001610300000014000000271a031008590d2010029220a0010040c0000004314c4203000000154d2108071aa0100801041090000000c120088040042083b240620000000008005104080001081800000090000000f490388029a20100800000030018a214005104080080084c0500204000000078810481000000046014d201a480c4000000002800000030008510a00108206000000280001082625402000b0044020021040c0000003800000050700c400002144280000002800161020000000e00000028000000400000007000000140000001c000308180040103
  | 7, 34 => 0xa0051040c0062885000000090018a214000000168062900000000030021a2080010440f2882901000000030019220a0000001800000028000000a0019220012018804000000003802200000000140000001000030818000000600000009891008000000005000061030000000c0003840c00000010000000600000014000000280042083000000060000000e002104100042885000c010300000014000000280000004650402020000000a160188042c01100038022010028020b8031480000000018014d102000000140021040800000050000e103001082121604880400a0080001491050010820800304410000000310440204
  | 7, 35 => 0x42000000001a800510000002103000000080000002800000028000e1000000000a000000280064884000000050000c206000000100042884000c510a000000140000001c00000038008510a0b00c4000004841000a00818000000a00280206000000281c03100800000070000000a0000001c0000004868402000002c200000084100000005000c0103000000100000002800a008280084107000000120000001400420838010d109a000c4000000001710011018000000700000014000000280000005000000050028020a00210410000000280084104000000140043441c00868820014c10380a004040050041712a210062041202
  | 7, 36 => 0x15404348040000005000841030028020400000018000000300000008002122100000002a8003101000c510a0000001000000026804210100084103000000140021040c00000028010d104000000060000001400000045004020200000014003144080000005001041040018a2140050040c00000050000000000000002003244200000002801401030000000a000000280064884001401006480c4000000001c00648828000000800280206005004080000004800c01030000000c0052441400428850000000a0018a2020050040c0000003000000050021a21200324420000000500104104000000000e0188029a0110080000009
  | 7, 37 => 0x140021040c00428850480e2020000001400000020004208180000006c421a40988314810000000200084103a018a4000050040e92201000000000486a00404000000280086884d001220200000014000000200000004001491050018a214000484128007100800000050b01c40589100800008688100084103000142000000001b1a0910100000009c020a4040000002800420810000000a000000140000002000a6883000841030000000c000000140000005434062020010820c0021040c008208380000008000000154d01880400000028010d10400000014002104130062900001091080029a204000000280000004000c9105
  | 7, 38 => 0x1822080000001400000028000000aa0014400000000280007081800c510a0010820c000000240000004800c510ac6a804020000001800208850000000a002802079431480000000048000000a00192210000184102c07100000000020000001000210418004208100016103000000140000002000800848000000a0018220800000028000000400000006c6aa04040032441400a00828000000a0b21a40340434804000000200000005a221a4040050040c004208300140103c480c4000000001400000026110d201001802060053441800a68830000e1000000000a0000002000a688300000008c4a804000000001800428850000000a
  | 7, 39 => 0x4000184131aa810110440203000000140000002400000050000000a000242080000001800000050000000a0000000b4d210804000308080000009050044000050041800000050014d102869084020000840c00090826010d2020000000c000000240000002b14842010000000e0000000000648840000000a0021a2040000002280011010008410786880402002144280000005000000080028020a0000002800868838000000a000822140001840992031000000000a0000c20200000024000000500000005000822068410081000a008180000009000822060000001400000020000000a00182204000000282c6490000000006
  | 7, 40 => 0x1000000014000000550006202000042060000002800000050008510a00000010000000168003100d2402200000000120010041312601000004110a000000104110081280421010000000a00192210000000280064081801401060000000a0021041c00a00818008510a0b0244020000002400000028000000800000014004344080000005000000080002c2074d41080a8020101000411036298840000018404000000280104109000000000000001400a008300149105ca18a400c531080c00a6081800c91050018a21400000014000000562002203c6a80402000000240001081801011020029220000524414004208380002102
  | 7, 41 => 0x2c2000000001400000018580e200000000040000002824071008000000a0021a2080030040c0003082500122020028020400000024000000500084109002002120041441082201000000000a0000c206004104080000005001441020000c204000000280007081e50c12030b01c402000000271203100635002018000c4020053040c0000002625402000010a2140a01880000000028000000a0001c2060010440c0000005001401030000000e00000028004208180000008002882020000001400000018000000a0000000c0000000800a00818000000500000015491008000000002e10c92000010821200214428008688480000008
  | 7, 42 => 0xa0024404005004000000002801001090000000a0032441400a008180012104000000140003840e9207100000000090000c2020003841000428850008510a001082080000001424421010000000a002802000021041c00628850000e10400000011014008131020902000841020000000a0031442800a0082800000050000000e0050040c000000353402201000000140000001800000050000000a0029a2040004840800000048014c10300000010000000280000003800c8103868044020021042400000048014410300000008000184028886900b14c4200000000120000001a92031000000000a0000000b8121081000a688080000005
  | 7, 43 => 0x21a2120000001c00000038000000a648804000000001c004208180144100609804060000002800820826204120300298206003244140000004610c9200ca18a4060005840400000038000000aa680c4034900880000000048000000a000000138121080800a00818000000a0029a20c005004180000005001401030018a2150d01880400a0082800c0100001802074d04880400648840000e1000028020d804348040000003800851080021a2040000002400420830000000a0000000c0003840400000018000000a001082060021040e8001101000c9108000000100031040c0000003d00402000002c200000000008220101d00c9200
  | 7, 44 => 0xa002440400000028000000280000008000000140000002908201018000000a000000141a21080800000048014910000000012120088098a621000380620200000010000000032862900000000060021a20e0005840400000028000000aa480c4000000002400000048000000a002a02040000001800000048000000a000242080052440000000050000000ac4a804000000000c00000050014010300000010003144280042083d0006201a000c404002104100000004000c510a00000014000000240000002800841090000000c00000028000000500000005000000120031040c004208180000008001882060021040c000000380000009
  | 7, 45 => 0x420804040053040c00000038000000a86a08404000000142403101000411030019220a0000001c00000050000000a0000000c0000002a8062901000c9105001902060000001c00000040000000a0021a2080000002a8003100000000070020020800000000000000500002103a0192400003244021a42100800c91050000001200000011082010231484201000000140050040c0000003800000070010a2140000001e800110050084203000000080050040c0086884d35052020000000a00324400002088100000005000000140021442800000028000000a000000140050040c00000040000000a0000000e000000240020881800c9108
  | 7, 46 => 0x28020a00000028000000480140105000000140003840c00000028000000a000242040000002800000030000000607108402002104080000005000000080028020a0050041800420810008510ac02924014001880000000008000000a0028020a00000018000b08180000006070144000000001400000038684020200004206000584080000003800c9105000802040051040d922010000000009001082060000002800428850000000a0029220a1640080400828810000210464804401444348042c0510050012202000000140010040c0000000e240e200a01804074004880400000030000000a0000001400000028000000100000007
  | 7, 47 => 0x868044020005840400000050014d101c018a4020053040c000000521040203609804078810480c000000400000002000000100050040c000000500000008000000100000840c00000013240620000000004005004080000003000c51040018a2140003840800000040000000300000015400388000007081d240e2000018a2140000002800000030000e103000000140000001300a6901000000070000000c002104240042082000c91080000000a004004240000004000c4103000000158950080000000050000000600000014000000140000005000161030018a2140000002800000050010d1070000000e00100410000000280140103
  | 7, 48 => 0x6005344040000005000000080029220a000000130086901600c92000000001400524414000000180000007002922008401880434201010000e1040000000a00324420000000500000009000000120021041c00628850590d20100108212000000280020882818022000000000c0000001400000050008510a0000001000434426800310000109108000000120000002000000038008510a0000000c0050040c0060081800841070000000c0000001c004288500000005000000140000002400000050000000a00000011941048080000004e00852000000000a000000200000004800000050000000c00000028006288180000003
  | 7, 49 => 0x100031040c00000018000000a00004208000000280000003000c510a00188206002144280000001800000090000000c00000024000b08080000008001082120021041c00000028010d1090000001140018808000000280140103000000000000001728829008010d104000000000050040c000000300000008000000135043480800a0082800000060000000a000000240042084800000050000000e0e00880400000054340620100004204c9008800000000400000005000802000000002400000030000000a0010a2154d04880400000028008510a0029220000000003108690162002204000000120000001800628818010d104
  | 7, 50 => 0x192200000000280000004000c110300000008000000280000005001091080000000b844348081c03100800000060000000e002144280003081001401056480c400000000240000003e04842040028020600000014000000500000008a481c40000000014008688480000009001922000030040000a0082800000050000000a0031442800000000000000a000000140031442800a00818000000a000000140000002800a0081800000080000001400000018000308000000009000000118910080000a008180000005000000120000002800a0081800c510a0010a214000000280086884c00c5201a002440400500418000000400100104
  | 7, 51 => 0xc682c4040000001c00a488000000009000000100000001c2c0910100002103a001c4000042442000a0081800c410000000014000000280042084800c510a000000140000001c0003080800c51010000001540018800006488460149200002882060000002800090810000000a0000001400000018000000500000008c420a408000184080000004000000040000000c0000001728869010010d101000000140050040c00a008100006104002802058843481300a69008000000a0021a20e000000168042101000061030000000c0050040800000050000000a0000000c000000140000005000000060000001000000020000000562002202
  | 7, 52 => 0x21a208005104040064081800000090029220a0000001710869008014010300000010003244021a42100800c91000000000e0053440a800710031484201000000080000840c0042885000000060d080404000000290820101801401020019220a1a1008040000002104402020029a2020003840c00000046008520000000010004344100000004a1006202000000080000001680869010000000a0000000e0000002800000040010d104000000100040042400420830000000a62908408841008080000000000000080029220a0000001b024210180000005002122100000840000050800000000a0028020a0050040c00000050000000a
  | 7, 53 => 0x29a2020000002800000050000000a001082060000001800000028000000a0010a2140000000c00000028000000a000000080000002800428850000000a00108206000000200000004800000080021a20e0000001400000048000000600000012000000140000004000c41030000000f944148071a82101524402000000000a0001840300a6900800000090b1924000000002400868838000000a0000000a0053040c244210140500204a018a40400000014000000280000009000000140000001c00a488280000006001082080e210804000000200000005c420a404000084080000004000000060000000e00000014000000400000007
  | 7, 54 => 0x30021a2080003840000a0081800000050000000a005004080020081e1540202000000140600880400000028000000700280204000000180042084800000080010820c0a0088000000005001011040000000e00000010004208200000000a02004040000840c004208180000009
  | 8, 0 => 0xa0021040c0000004800061020000000c0000001400000018000000400000008000000240000002800401030000000e00000018000000500000005002802020001840c00200808000000a000000100000000c00000018000000400000008000000280000003000c9100000242080001840000000030010d101000000060000001c00030818000000a000000080000001800000028000000a0000000c003144040000002000000080002c2020000000c0005080000000050000000c000000280005080000021030000000a0000001400628820000000300000002000184100003080000000030000000a00000018006008000000006
  | 8, 1 => 0xe0001840000000050000000700000014005344080000005000161010002c2000003840000620818000000200000014003044100000001000000080000001200000024000000500000004000000020000001c000000280000005000000120050040400000028000210000288204000000280001081800061000000000a000000240000005000000090000000e0001840000000000000e1000000c2020000001000628820000000a0000001400000028000000180100102000000060003840c00a60800000000600000012000584000000005000c91000001c2020000002400000030000000a0000000400324400000000480000009
  | 8, 2 => 0x80000001000800810014d101000000120004841000000050000000600000014000000280003081800000030000c20000000028000000300016100000000140000002800000018000000500000012000000280000003000000090000001200028400000000500144101000000140000000c00000048000e10000000014000000080000005000000040000000a0000002400000010000000a0000000a00000028008688100000006000042060000000000800820000000900000008000000180000002800c51000000000c000000140042080800000060000000c000000240007080000c51010000000c0000002800200808000000a
  | 8, 3 => 0xc0000001c0003080800000080000000a0000001400000010000610100108202003104000000004000021030000000e0003840c00a0080000000030018a2000010040400000028000000a0029a20200000024006488000000005002802060000002800000030000000a000000080000002800000018000000a0010a200000000280000002800161030000000e0000002400a6081800000050000000c0000002800000050000000500000014000000240000004800000060001c2060000002400010808010d104002882040000002800a208080000003000000060000002800a008080000002000000140000001400000048000000a
  | 8, 4 => 0x40000001800000050000000a0000000800038400000108080040101000000140000001c00000050000000700000014000084100000002800161000021a204000184040005080000000090000000a0053440400000050010d10100000002000000280000001800061040010a20000000018000000200000005000822080050040400000028010d1040000000c000000140000003800000060000000c00000018000708000144101000000120021040c0000004800000040000000c000284000062080000401000001c2020000000c000000180016100000802060000001800000028010d1010000000c00000028000000300000005
  | 8, 5 => 0xa0000000c000000180000009000000140000002400000018010d1010000000c000000140009082000000050028820200000018004288000000004002882000003840c00000038010d10400000006000000240000003000000060000000c000000280000005000000090000000a000184040060080000401000000000600000024000308080000000000042000000001400010818014c1000000000a0000001000000050010410200082204000000140000001800000030000001200000000000000280000009000000080000001800a2080000000060000000e005004000000002000000000010820200000014000000500140103
  | 8, 6 => 0x80054040800030800000000a0000c202004344100001080000000070000000c00000010000000500000003000000080000001000a2080000121010000000c00314400000000500000003000000060032440000000030000000700024202000584040000001801001040000000c0000001800000028000000a0021a202000000280007080000000050002c2020000002800000048000000600000014000184000007081800000060000000c0000001400000030000000a0018a200004104100000005000000070000420200000008000000180000006002922000001840000000050000000a0000c20600000028000000180000001
  | 8, 7 => 0x1200314404000108200040104000000140000001800000048014410000000014000000240000003000000090000000a000000100000002000000090020a2040000000c00000050000000a000000140000002800a008080000006000000140000002400000048000000300000008000000180000000000000060000000a00000028000000500006100000000060000001400a20818000000100208208000000000000002000000050000c20200038400000000480000006000000060000002800a008180000003000000140030040c00050800000000a000000140052440000820810000000a0000000e0000000c00000048000000a
  | 8, 8 => 0x20000002400648800000000400000012000084080000004800c41000000000a0000002800648800000e1000001c2060000000c000000380000005000000080041441000208820000000600000014000184000000004800061030002c20000038400008688080000007002a02040000001400000048001610300182206000000180000002000000040000000a0000002400600800008410100292200000000280000002800000030002420200000014000708100040101000000120001840000000050000000600000006000000100009082000000050018a202000584040007080800841040000000600000014000000500016101
  | 8, 9 => 0x140000000c0000004800000030000000c00018410000000180000004000000140001840400000050000000a0020a20800000004000000200000006000000060000001000000048000000600000006000000140000003800000050000000a0000001800070800000000500024202000000000001080800000030020a2040000002400420820000000100188200000000140064880000000040000420200000014000b0808000000a000000000000001000070808000000a0008220600000028000000500002104000000120000002000070820000000a00180206000000100000005000000060028020000524400000000300000003
  | 8, 10 => 0x1c20200000014000000300000008000000140005840000000028014d101000000000010040c0000005000000070000c200000000200000005000000070000000a0053440400000020000000a0000000a0000001800000018014010200000008000000240000002000000060000000c0041041000a60800000000a0000000c0000002400000038000000300000014005104040007082000000060010a20000000020000000500144101000000060000000c00648800000e10000000012000184000003080800000050000c202000000140000003000000050000000a00000024000000280016100000000060000000c00070808000000a
  | 8, 11 => 0x120000002400000030000000a0000001400000028000000480144101000000140031440000a20808000000500000008000000140000004800c9100000000000000001400000048000610000000012000000280062080001401030000c200000000280000000800851000000000e0040041000000050000000a0000001400000010000000200040100000000080000002800000028004110300000014003144000000005000000050000000a000000180000001000000050019220000000018000000500000002001882060000002400868808000000a0000000400530400004288000000001000802080031440400000048000e100
  | 8, 12 => 0x120000000c0000005000000090000000c00000018000000000000006000042060041441000000030000000a0002420200404410000000180149100000000060000000c000908080000003000000060000002400030800014c1030021a20800000018000b0808000000a000000060001840400000020000000200000006000000180000003801001010010a2000051040000000020000a100001822080051040c0000003000000030000000a0000002800a6880801401020000000a0000841000420818014010100000014003004000000005000c010300000014000000280020081800000090000001200000018000708000000004
  | 8, 13 => 0x20001840c000000500000001002802040000002400000028000000a0000000e0000002000a608000000005000000060050040c000000280144100000000120000001800000038000000a0000001000000014008088100040100000000140000000c00000050014d10100000012000000280000002800c51030000000a00434404000000500000004000000140000001400868808000000a00004206000284000000002800c91000000000e0000001400a60800000000500000006005004040000002000000050000000600510404000000500000006000000020000002800000048000000a0000c2000031040c000000100000007
  | 8, 14 => 0x21a202000000140000001801491000021a208000000100001081800000060000000c00048408000000500000007000000140000000800000028000000a000000060050040000000050000000900000008005104000005080000c91000000000c00000028000000080000008000000080000002400000038000000a001082060000002800070800000e1000000000c000000280062880800161000008020600000014000b08000000005000000080001840800000020000000a002922000000002800000030000000a000000140031440000628820000000a00000012000184040064880000000070021a20200000028000000480006100
  | 8, 15 => 0xc0000001400000048000000a000000080031040c0000004000000060000c20000000014004288000006102000000120000001400000028000000a000000120000002400000028000000a000000140000000c00a008000000004000000140000001400000048000000a00280200000000240000004800c9100000000060000840c0000002800c5103000000140000002400000018000000a0000c20000324400000000280006101000000140000001400000028000000a000000120000001000000030000610100000008000284000000005001401000000000c00000028000b0808000000a000000060000002800030820000000a
  | 8, 16 => 0xe0043440400000018010d1010000001400000010008688080000009002802040000002400000020000000a0000000800000018000000200000004002022080000001800070808000000200000004003244000062080000000050000000e0000002400000050000e1010000000e0001840400000030014d1010018a20200038400000000480006100000802040000000c00000050000000a0002c2000005840c0020080000000070001c206000000180000002000061040000000a000000240064880001051010021a2020050040c000000480000004000000060001841000000048000000600108202001004000003081800c4100
  | 8, 17 => 0x10005244000000002800061000001c200000000140000004800061010000c2000031040000000010000000700000014000000280000000000411040010a20000000000000708000000003000000140000002400000020010510100288200000000140000002801441000002c20000000010000b080800061000000000a00000028000000500000009000000120000001c00000050000000900000014000000140001080000c9100001082040000001800000038014c1000000c2000030440c000000280040102002982060000002000a00800000000a0000001200000028000000500000001000042000000001c00a008000002104
  | 8, 18 => 0x802020053440400000018000000300000014000184100003080001401010000000a0000000c000000180000004000000140000002400000028000a100000000120000002800a20808000000a0000001000000028000000500000006000042040050040800a00808000e1030000c200000000200064880000000080000000a0000001800000038000e100000000140000002800000048000000a000000120005840c000000500000006001082080000001800000028000000a0018a2000005840000200820000e101000000140031440c00010808000000100000014000000100000005001491000001c2080000002400000048000000a
  | 8, 19 => 0xa0000000000a2080001441030000000600100404000000500000008000000120000000400000050000000900000012002144000000004800000040000000a000000100000005000000030000000a000000240000005000000030000000a0000002800000048000000a0000000c000000280000002800000060000c2060031440000090810014c100000000140002840000a00808000e1010000420800000028000000300000008000000120030440c00868808000000a0010a2000000000400628808000000a0021a202000000080000000800000050000c204002104080042080800000060018a20000100408000308080105101
  | 8, 20 => 0x80000001000000038000000a0000000600500400000000500140100002802060000000c0005080000c9100000000140001840800000050000000300192200003244000003080800000030010a2000000000c00000050000000500000004000000180007080000000060000000c000000100000004800000060000000e00000018000000480000005000000140000002800a00808000000a00024208003144000000005001491000000000c0000001000000018000e10000000014000000180001081000000050000c202000084040000003800000090002c200000000280000002000061000000000e00210404000508000006104
  | 8, 21 => 0x1802060000001000a00800000000a00000006000484080000000000000090000000600524400000000480000004000000060053440400030808000000300000012000000280000003801011040021a20200500404000000480016102000000000000000800000038000000a0000000a000000240000004000061030000001400048410000000280000006002882000000002800000018000000700080200005104040000002000000090000000a0000002800000008000000400004208003104000060882000000090000000c000000180009081000000090000420200000024000000480000006000000080001841000000038000000a
  | 8, 22 => 0x120000000c000000380000009000000060053040000000048000000600000008000000240000002800000000002c2020000001c0000003800121040001c2020000002800000050000000a0000420000038404000000400006100000000140050040c0000005000000030000c202000384100042082000000070000000a0001840400a4880000000070008020800100400000000500140100000000140000001c0082880800c910000000012000000240000001800851000000000e00000004000000300000005002802020051040c0000001800000050000001400000018000000300144100000000140000000c00208818000000a
  | 8, 23 => 0xa0000000000090820000000600000012000000140000003800000050000000c005004000060080000000060000001400000014000000300000006000000140000001c006208000000009000000120000000c000708000002104000000120000001c00010800000000a000242040000001c000908080000004000000080005840800000050001610100000014000000140000002800c51020000000a0001840400000050000610000000002000000280062880800000000000000a0032440000000050000000a000000140021040c00000050000000300000010000000280000004800000040008020600038400000000280002104
  | 8, 24 => 0x400000014000184040000005000000050000000a0000002800000048000000700000008000000140000003801441000000000800000010000000500000004
  | 9, 0 => 0x1800000010000000200000010000000000000001000000020000000c00000000000000000000006000000100000000000000010000000000000000000000080000004000000040000000400000008000000400000004000000040000000000000000000000600000000000000000000001000000000000000c00000008000000000000000000000040000000800000040000000000000000000000000000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def NN : Nat → Nat
  | 3 => 16
  | 4 => 126
  | 5 => 391
  | 6 => 384
  | 7 => 423
  | 8 => 222
  | 9 => 24
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 2 => 1
  | 3 => 26
  | 4 => 130
  | 5 => 312
  | 6 => 1152
  | 7 => 3485
  | 8 => 1553
  | 9 => 43
  | _ => 0
def facts : List SliceFact := [(Restriction10.dom, Restriction10.roots, Restriction10.goal, 9), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 9), (Restriction33.dom, Restriction33.roots, Restriction33.goal, 9), (Restriction34.dom, Restriction34.roots, Restriction34.goal, 8), (Restriction36.dom, Restriction36.roots, Restriction36.goal, 8), (Restriction43.dom, Restriction43.roots, Restriction43.goal, 7), (Restriction45.dom, Restriction45.roots, Restriction45.goal, 7), (Restriction48.dom, Restriction48.roots, Restriction48.goal, 7), (Restriction51.dom, Restriction51.roots, Restriction51.goal, 6), (Restriction52.dom, Restriction52.roots, Restriction52.goal, 6), (Restriction50.dom, Restriction50.roots, Restriction50.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 298, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction33.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction34.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction36.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction43.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction45.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction48.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction51.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction52.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction50.lower⟩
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
private theorem tagChecked_288 : ∀ i, 288 ≤ i → i < 298 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 10 288 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 298 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split tagChecked_36 (range_split tagChecked_48 tagChecked_60))) (range_split (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)) (range_split tagChecked_108 (range_split tagChecked_120 tagChecked_132)))) (range_split (range_split (range_split tagChecked_144 (range_split tagChecked_156 tagChecked_168)) (range_split tagChecked_180 (range_split tagChecked_192 tagChecked_204))) (range_split (range_split tagChecked_216 (range_split tagChecked_228 tagChecked_240)) (range_split (range_split tagChecked_252 tagChecked_264) (range_split tagChecked_276 tagChecked_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 16 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 4 12 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 16 → dat.check 3 i = true := (range_split z3_0 z3_12)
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
private theorem z4_120 : ∀ i, 120 ≤ i → i < 126 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 6 120 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 126 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 (range_split z4_36 z4_48))) (range_split (range_split z4_60 (range_split z4_72 z4_84)) (range_split z4_96 (range_split z4_108 z4_120))))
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
private theorem z5_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_372 : ∀ i, 372 ≤ i → i < 384 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 391 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 7 384 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 391 → dat.check 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 z5_84))) (range_split (range_split (range_split z5_96 z5_108) (range_split z5_120 z5_132)) (range_split (range_split z5_144 z5_156) (range_split z5_168 z5_180)))) (range_split (range_split (range_split (range_split z5_192 z5_204) (range_split z5_216 z5_228)) (range_split (range_split z5_240 z5_252) (range_split z5_264 z5_276))) (range_split (range_split (range_split z5_288 z5_300) (range_split z5_312 z5_324)) (range_split (range_split z5_336 z5_348) (range_split z5_360 (range_split z5_372 z5_384))))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 384 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 z6_36)) (range_split (range_split z6_48 z6_60) (range_split z6_72 z6_84))) (range_split (range_split (range_split z6_96 z6_108) (range_split z6_120 z6_132)) (range_split (range_split z6_144 z6_156) (range_split z6_168 z6_180)))) (range_split (range_split (range_split (range_split z6_192 z6_204) (range_split z6_216 z6_228)) (range_split (range_split z6_240 z6_252) (range_split z6_264 z6_276))) (range_split (range_split (range_split z6_288 z6_300) (range_split z6_312 z6_324)) (range_split (range_split z6_336 z6_348) (range_split z6_360 z6_372)))))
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
private theorem z7_420 : ∀ i, 420 ≤ i → i < 423 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 3 420 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 423 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 z7_36)) (range_split (range_split z7_48 z7_60) (range_split z7_72 (range_split z7_84 z7_96)))) (range_split (range_split (range_split z7_108 z7_120) (range_split z7_132 z7_144)) (range_split (range_split z7_156 z7_168) (range_split z7_180 (range_split z7_192 z7_204))))) (range_split (range_split (range_split (range_split z7_216 z7_228) (range_split z7_240 z7_252)) (range_split (range_split z7_264 z7_276) (range_split z7_288 (range_split z7_300 z7_312)))) (range_split (range_split (range_split z7_324 z7_336) (range_split z7_348 z7_360)) (range_split (range_split z7_372 z7_384) (range_split z7_396 (range_split z7_408 z7_420))))))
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
private theorem z8_216 : ∀ i, 216 ≤ i → i < 222 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 6 216 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 222 → dat.check 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_12) (range_split z8_24 z8_36)) (range_split (range_split z8_48 z8_60) (range_split z8_72 (range_split z8_84 z8_96)))) (range_split (range_split (range_split z8_108 z8_120) (range_split z8_132 (range_split z8_144 z8_156))) (range_split (range_split z8_168 z8_180) (range_split z8_192 (range_split z8_204 z8_216)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 12 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 24 → dat.check 9 i = true := (range_split z9_0 z9_12)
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
def target (x : Fin 7 → Bool) : Bool := (312259105410070937602357552478067157504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [11, 1]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [13, 0]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115046

theorem PEqualNP.Outside.L_meta_115046 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312259105410070937602357552478067157504 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312259105410070937602357552478067157504 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312259105410070937602357552478067157504 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312259105410070937602357552478067157504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115046.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [11, 1]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [13, 0]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [15, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
