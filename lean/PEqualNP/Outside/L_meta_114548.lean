import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114548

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
         !(foundH S N htAt idxH s h cz) && !(cutHitH s h cz)))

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
         !(foundH S N htAt idxH s h cz) && !(cutHitH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, Bool.and_true, foundH]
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
            !(foundH S N htAt idxH s h cz) && !(cutHitH s h cz)))) = F := by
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

def scanSliceInputs (d : Nat) (maskedRoots : List Nat) : List Nat → Option Nat
  | [] => some 0
  | w :: ws =>
    if isConstB d w then (scanSliceInputs d maskedRoots ws).map Nat.succ
    else if maskedRoots.any (· == (w &&& d)) then scanSliceInputs d maskedRoots ws
    else none

theorem scanSliceInputs_eq (d : Nat) (roots ws : List Nat) :
    scanSliceInputs d (roots.map (· &&& d)) ws =
      if ws.all (availB d roots) then some (ws.countP (isConstB d)) else none := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hav : availB d roots w = (isConstB d w || roots.any (fun u => (u &&& d) == (w &&& d))) := rfl
    simp only [scanSliceInputs, List.any_map, Function.comp_def, List.all_cons, List.countP_cons, hav, ih]
    cases hc : isConstB d w <;>
      cases hm : roots.any (fun u => (u &&& d) == (w &&& d)) <;>
      cases hs : ws.all (availB d roots) <;> simp [hc, hm, hs, Nat.succ_eq_add_one, Nat.add_comm]

def checkZeroEntry (d : Nat) (roots : List Nat) (L s : Nat) (ws : List Nat) : Bool :=
  match scanSliceInputs d (roots.map (· &&& d)) ws with
  | none => false
  | some constants => decide (s < L + constants)

theorem checkZeroEntry_eq (d : Nat) (roots : List Nat) (L s : Nat) (ws : List Nat) :
    checkZeroEntry d roots L s ws = checkCutEntry d roots L s ws 0 := by
  unfold checkZeroEntry
  rw [scanSliceInputs_eq]
  change (match (if ws.all (availB d roots) then some (ws.countP (isConstB d)) else none) with
    | none => false
    | some n => decide (s < L + n)) = (decide (s + 0 < L + ws.countP (isConstB d)) && ws.all (availB d roots))
  cases h : ws.all (availB d roots) <;> simp [h]

def ExclusionData.zeroCut (c : ExclusionData) (s : Nat) (ws : List Nat) : Bool :=
  c.facts.any (fun e => checkZeroEntry e.1 e.2.1 e.2.2.2 s ws)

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
    exact checkCutEntry_sound hd hs ht hc lower 0 ((checkZeroEntry_eq _ _ _ _ _).symm.trans hcheck)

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
def dom : Nat := 0xf000f000
def goal : Nat := 0xe0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (13, 15), (13, 29), (14, 15), (14, 30), (28, 29), (28, 30), (12, 15), (12, 29), (12, 30), (13, 31), (14, 31), (28, 31),
  (12, 31)]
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
def dom : Nat := 0xf000f00000000000f000f000
def goal : Nat := 0xe000a00000000000e0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74277535725078705208798740480, 13, 77)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xf0f0f0f0
def goal : Nat := 0xe0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(4026593280, 7, 15)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xc0c0c0c000000000c0c0c0c0
def goal : Nat := 0xc080808000000000c0008000
def roots : List Nat := [226854911280625642308916404954512140970, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (7, 15), (7, 71), (14, 15), (14, 30), (22, 30), (23, 31), (23, 87), (70, 71), (78, 79), (78, 94), (86, 87), (86, 94),
  (6, 15), (6, 30), (6, 31), (6, 71), (6, 79), (6, 87), (6, 94), (7, 95), (14, 95), (22, 95), (23, 95), (70, 95),
  (78, 95), (86, 95), (6, 95)]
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
end Restriction3
namespace Restriction4
def dom : Nat := 0xf0f0000000000000f0f00000
def goal : Nat := 0xe0a0000000000000e0000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f00000f0f00000f0f00000f0f0, 12)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction4
namespace Restriction5
def dom : Nat := 0xf0f0f0f000000000f0f0f0f0
def goal : Nat := 0xe0a0a0a000000000e0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (5, 69), (7, 15), (7, 71), (13, 15), (13, 29), (13, 77), (14, 15), (14, 30), (21, 29), (21, 85), (22, 30), (23, 31),
  (23, 87), (28, 29), (28, 30), (68, 69), (70, 71), (76, 77), (78, 79), (78, 94), (84, 85), (86, 87), (86, 94), (92, 93),
  (92, 94), (4, 15), (4, 29), (4, 30), (4, 31), (4, 69), (4, 71), (4, 77), (4, 79), (4, 85), (4, 87), (4, 93),
  (4, 94), (5, 95), (7, 95), (13, 95), (14, 95), (21, 95), (22, 95), (23, 95), (28, 95), (68, 95), (70, 95), (76, 95),
  (78, 95), (84, 95), (86, 95), (92, 95), (4, 95)]
def dictW : Nat → Nat
  | 0 => 0xf0f0000000000000f0f00000f000f00000000000f000f000c0c0c0c000000000c0c0c0c0c0c0000000000000c0c00000a0a0a0a000000000a0a0a0a0a0a0000000000000a0a00000505050500000000050505050303030300000000030303030
  | 1 => 0xf0f0f0f00000000050505050f0f0f0f00000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x57000000d9f80280000006c03fea3fffffc981ab2bfff92e339
  | 1 => 0x70f0000f83f80264600063983e0a9a8000da398c40c0000601c00
  | 2 => 0x3fea3fffffc980fe00001ff8000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffff7fb5bddbfffffb852c0ec4000020129089000000aa492a331
  | 1 => 0xfffff0efc3fc87fffe67f39b7ebfffeab6dab99dffff419685c80
  | 2 => 0x3fffffd3ffad4bfffffe1ff9225
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x976535
  | 5, 0 => 0x87653260876515087630587653168765436
  | 6, 0 => 0x876535
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0x123e
  | 5, 0 => 0xf1b4c0c59ad589652e54
  | 6, 0 => 0x7bde
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xbf7496da7bde3bf5
  | 5, 0 => 0xe58dc2dbc053a597a3c4a07f9d1b96b094fc7bde78f276556a5e68c442031f51163c0e210dba00ac
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xb2
  | 5, 0 => 0x5c30404512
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
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 4), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 10, 4, 96, widthAt, 2, 16, 68719476736,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xcccc0000cccc0000cccc0000cccc, 14)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 10 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 10 0 = true)
theorem tagChecked : ∀ i, 0 ≤ i → i < 10 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 1 0 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 1 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 5 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 5 0 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 5 → dat.check 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 0 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true := z6_0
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
theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 4 = true)
theorem rootChecked : ∀ i, 4 ≤ i → i < 7 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction5
namespace Restriction6
def dom : Nat := 0xff00ff00
def goal : Nat := 0xe8008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(4026593280, 25, 29)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0xff0000000000000000000000
def goal : Nat := 0xe80000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (89, 91), (89, 93), (90, 91), (90, 94), (92, 93), (92, 94), (88, 91), (88, 93), (88, 94), (89, 95), (90, 95), (92, 95),
  (88, 95)]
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
end Restriction7
namespace Restriction8
def dom : Nat := 0xff00ff000000000000000000
def goal : Nat := 0xe800a8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(78918677504442992524819169280, 78, 94)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xff000000
def goal : Nat := 0xe8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4), (0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction9
namespace Restriction10
def dom : Nat := 0xff00ff0000000000ff00ff00
def goal : Nat := 0xe800a80000000000e8008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (9, 11), (10, 11), (13, 15), (13, 29), (13, 77), (14, 15), (14, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29),
  (28, 30), (73, 75), (73, 77), (74, 75), (76, 77), (78, 79), (78, 94), (89, 91), (89, 93), (90, 91), (90, 94), (92, 93),
  (92, 94), (8, 11), (8, 15), (8, 27), (8, 29), (8, 30), (8, 75), (8, 77), (8, 79), (8, 91), (8, 93), (8, 94),
  (9, 95), (10, 95), (13, 95), (14, 95), (25, 95), (26, 95), (28, 95), (73, 95), (74, 95), (76, 95), (78, 95), (89, 95),
  (90, 95), (92, 95), (8, 95)]
def dictW : Nat → Nat
  | 0 => 0xee00ee0000000000ee00ee00ee00000000000000ee000000e000e00000000000e000e000cc00cc0000000000cc00cc00aa00aa0000000000aa00aa00880088000000000088008800550055000000000055005500330033000000000033003300
  | 1 => 0xff00ff000000000000000000ff00000000000000ff000000f000f00000000000f000f000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x112a00030c33a0000000000003bb57fff3cf316ad5fff99799d
  | 1 => 0x3b7e000fdcffe60c0001e01e0020600003003e152a000668662
  | 2 => 0xfe00007ff8001c38000fc0fc0264c00187187c
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffefbd77d77ffffcd38aa8a9c000410a20a200000490914918
  | 1 => 0xfffffffffffffffff8e7f07f23fffedaebaebe7fffb6f6eb6e7
  | 2 => 0x1fffff07ff8043ffff1cfe0fe47fffdb5d75d7c
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xa9524
  | 4, 0 => 0xa95435a98725a86435
  | 5, 0 => 0xa987436a984326a9843160a98305a9843060a98415
  | 6, 0 => 0xa98435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x8a49
  | 4, 0 => 0xc566b2b2550e
  | 5, 0 => 0xedcfe29d93606e1758980efb
  | 6, 0 => 0xaed4
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xf06faed4585749e91ef215c70d20
  | 5, 0 => 0xffd8f046e4d2d88dd871d762d6bad6aec714c265b56aaed4aa3182557b4376836d8b4ec74a61493239372d7c2d2921760d520be60b700a45078105c2
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x2235
  | 5, 0 => 0x40403c305c95d4e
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
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 5), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 5), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 96, widthAt, 2, 16, 68719476736,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 11 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 0 = true)
theorem tagChecked : ∀ i, 0 ≤ i → i < 11 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 1 0 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 3 0 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 3 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 6 0 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 6 → dat.check 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 0 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true := z6_0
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
theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 4 = true)
theorem rootChecked : ∀ i, 4 ≤ i → i < 7 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction10
namespace Restriction11
def dom : Nat := 0xffff0000
def goal : Nat := 0xe8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f0, 12)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction11
namespace Restriction12
def dom : Nat := 0xffff00000000000000000000
def goal : Nat := 0xe8a800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction8.lower
end Restriction12
namespace Restriction13
def dom : Nat := 0xcccc000000000000cccc0000
def goal : Nat := 0xc888000000000000c8000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f0, 12)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction13
namespace Restriction14
def dom : Nat := 0xffff000000000000ffff0000
def goal : Nat := 0xe8a8000000000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (19, 27), (19, 83), (21, 29), (21, 85), (22, 30), (23, 31), (23, 87), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29),
  (28, 30), (81, 83), (81, 85), (82, 83), (84, 85), (86, 87), (86, 94), (89, 91), (89, 93), (90, 91), (90, 94), (92, 93),
  (92, 94), (16, 27), (16, 29), (16, 30), (16, 31), (16, 83), (16, 85), (16, 87), (16, 91), (16, 93), (16, 94), (19, 95),
  (21, 95), (22, 95), (23, 95), (25, 95), (26, 95), (28, 95), (81, 95), (82, 95), (84, 95), (86, 95), (89, 95), (90, 95),
  (92, 95), (16, 95)]
def dictW : Nat → Nat
  | 0 => 0xff00000000000000ff000000f0f0000000000000f0f00000cccc000000000000cccc0000c0c0000000000000c0c00000aaaa000000000000aaaa0000a0a0000000000000a0a00000555500000000000055550000333300000000000033330000
  | 1 => 0xffff00000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x11360006187bc00500000006ceec9fff9e78435697ff99798c
  | 1 => 0x70e0007e07e0132700187187c2a5a0019a19cc206000060070
  | 2 => 0x1fc0001ffe000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffefdaefafbffffad493496c000102510504000024491490c
  | 1 => 0xffffc7ff07ed7fffeddd75d7cffff6edbadbcffffc99461470
  | 2 => 0x3ffffe1ffe04a
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 5, 0 => 0x87654368765326087630587653160876515
  | 6, 0 => 0x876535
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 5, 0 => 0xf0e5b44580f067933150
  | 6, 0 => 0x3e6f
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x77bd6ad048983e6f1234
  | 5, 0 => 0xc166bd17b8c9b10a9b5f876385b16d4b5e6d520047413e6f39582a72213a1b5712600ade0a5e046b
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x2681
  | 5, 0 => 0x20011a500404900
  | _, _ => 0
def widthAt : Nat → Nat
  | 5 => 28
  | 6 => 24
  | _ => 0
def NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 5
  | 5 => 20
  | _ => 0
def facts : List SliceFact := [(Restriction11.dom, Restriction11.roots, Restriction11.goal, 5), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 5), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 4), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 4), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 9, 4, 96, widthAt, 3, 16, 68719476736,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 9 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 9 0 = true)
theorem tagChecked : ∀ i, 0 ≤ i → i < 9 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 5 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 5 0 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 5 → dat.check 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 0 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true := z6_0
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
theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 4 = true)
theorem rootChecked : ∀ i, 4 ≤ i → i < 7 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction14
namespace Restriction15
def dom : Nat := 0xffffffff
def goal : Nat := 0xe8008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(4042322160, 25, 29)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xffffffff0000000000000000
def goal : Nat := 0xe8a8a8a80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(78919881707896124284348661760, 86, 94)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0xaaaa000000000000aaaa
def goal : Nat := 0xa8a80000000000008800
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (3, 11), (3, 67), (5, 69), (7, 15), (7, 71), (9, 11), (13, 15), (13, 77), (65, 67), (65, 69), (73, 75), (73, 77),
  (1, 11), (1, 15), (1, 67), (1, 69), (1, 71), (1, 75), (1, 77), (3, 79), (5, 79), (7, 79), (9, 79), (13, 79),
  (65, 79), (73, 79), (1, 79)]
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
end Restriction17
namespace Restriction18
def dom : Nat := 0xaaaaaaaa00000000aaaaaaaa
def goal : Nat := 0xa8a8a8a800000000a8008800
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(52817969058963148645776097280, 13, 29)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xcccccccc00000000cccccccc
def goal : Nat := 0xc888888800000000c8008800
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(59654145879203835124050346176, 26, 30)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0xffff000000000000ffff
def goal : Nat := 0xa8a80000000000008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(805938248580370310146730, 10, 11)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xe8a8a8a800000000e8008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (3, 11), (3, 67), (5, 69), (7, 15), (7, 71), (9, 11), (10, 11), (13, 15), (13, 29), (13, 77), (14, 15), (14, 30),
  (19, 27), (19, 83), (21, 29), (21, 85), (22, 30), (23, 31), (23, 87), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29),
  (28, 30), (65, 67), (65, 69), (66, 67), (68, 69), (70, 71), (73, 75), (73, 77), (74, 75), (76, 77), (78, 79), (78, 94),
  (81, 83), (81, 85), (82, 83), (84, 85), (86, 87), (86, 94), (89, 91), (89, 93), (90, 91), (90, 94), (92, 93), (92, 94),
  (0, 11), (0, 15), (0, 27), (0, 29), (0, 30), (0, 31), (0, 67), (0, 69), (0, 71), (0, 75), (0, 77), (0, 79),
  (0, 83), (0, 85), (0, 87), (0, 91), (0, 93), (0, 94), (3, 95), (5, 95), (7, 95), (9, 95), (10, 95), (13, 95),
  (14, 95), (19, 95), (21, 95), (22, 95), (23, 95), (25, 95), (26, 95), (28, 95), (65, 95), (66, 95), (68, 95), (70, 95),
  (73, 95), (74, 95), (76, 95), (78, 95), (81, 95), (82, 95), (84, 95), (86, 95), (89, 95), (90, 95), (92, 95), (0, 95)]
def dictW : Nat → Nat
  | 0 => 0xaaaaaaaa00000000aaaaaaaaaaaaaaaa00000000000000008888888800000000888888887777777700000000777777777070707000000000707070705555555500000000555555553333333300000000333333330000000000000000ffffffff
  | 1 => 0xf0f0f0f000000000f0f0f0f0eeeeeeee00000000eeeeeeeeeeee000000000000eeee0000ee00ee0000000000ee00ee00ee00000000000000ee000000e0e0e0e000000000e0e0e0e0e0e0000000000000e0e00000cccccccc00000000cccccccc
  | 2 => 0xffffffff0000000055555555ffffffff0000000000000000ffff888800000000ffff8888ffff000000000000ffff0000ff00ff0000000000ff00ff00ff00880000000000ff008800ff00000000000000ff000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x4ccc8d880000c38e3181cf84eeeec943fffff3cf39e10c40d555a4abffffccb2d798c3a48000ffffffff000001ffffff
  | 1 => 0x111136bc00000c30c61ef3bf1111000000000c30c600000000001214000000000006301bffffedebfffffffffff9cfe4
  | 2 => 0x3000600000003c000078000008881d980000030c2007cf9c08001c00000003000007c0002aaa5b540000334d28673c5b
  | 3 => 0x4ccc9d980000c38e3187cf9c3bbb7ffc00003f7dee7fffff3b007e0000003f70007ff00030b061e000003c0dc0780fe0
  | 4 => 0x7f00fe000000fff001fff00070f0e1e00000fc0fc1f80fe07000e0000000fc0001f800007000e0000000fc0001f80000
  | 5 => 0xffffc943ffffffffffe10c407fff00000000fffffe0000007f00fe140000fff001fff01b
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x32498eaaa95d1cb04000000020010a2080141080000000001248848a29490c30400000000003f000001fb5de9
  | 1 => 0xfffffffdffef5df7febef7fffffffffdffc05df7fe04a216fffffffcdb6715556a2e34fb000000032498eaaa95d1cb04
  | 2 => 0xffffffff803cfe0801fb5900ffffffff6dbaebaeb5d7cf9cffffffff6038eba801d7c900fffffffedb77b75d6b6f3cfb
  | 3 => 0xffffffff6dbaebaeb5d7cf9cfffffffffffffffffffffffffffffffff03cfff801fff900ffffffff8e3ffe0fc1fb5fe9
  | 4 => 0xfffffffff03cfff801fff900ffffffff8e3ffe0fc1fb5fe9ffffffff8a3ffe0d41fb5de9ffffffff803cfe0801fb5900
  | 5 => 0xffffffffffd0ffffff45aa16ffffffffffc0fffffe04a216fffffffffb7ffffd6bfffdfb
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xac5454
  | 4, 0 => 0x564a4956b2828ab5a49455
  | 5, 0 => 0x56725156af62d076ac94941dab3920e36
  | 6, 0 => 0x27279cc16056727882c0ace4a41d81393ce1034e4f41cc1705a727a04c09c9e83098159c9ee2b02b27b50760566f620ec09c9e8101ab393d0723ce4f41cc57
  | 7, 0 => 0x4e4f41c0d59c9e8395c159c9e70b56727b907704e4f41ccd59c9e8389eb393d070b82b393d026
  | 8, 0 => 0x2b393d076
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x3de7
  | 4, 0 => 0xb42f8a94719d
  | 5, 0 => 0xd6f3a5fca57a1494
  | 6, 0 => 0xee2acb0ec83e9fbf9b7f98b4968f7411582c4c2148243b690322
  | 7, 0 => 0xf3638b45764d655c41ce23fc23a21eb2
  | 8, 0 => 0xc9f1
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xcbdb
  | 5, 0 => 0xdc787bdf53904d0d4caa2ba027b21aca0ebb
  | 6, 0 => 0xfe31fdbafa1cf8a9f56fe5f9d79dd743d42fd2e2d253cccbca4bc871c633c1bcc0e9a7afa704a22292f78d3d8c38819e7ea1781171dc6da36ac46a2164415e7855cc4e9b4a874a0844ff44db3ee63ed23df53b5c2e292c4f29ee25ef2410214d1f381ac318fd172c100d0a6e08ec037b0321
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x10440200
  | 5, 0 => 0x100102a408240241100800822010010440200a408240041100804008008010440202
  | 6, 0 => 0x210000080202004004040080080001001010020020000008404000308080100100000242000000840400800808004010200080202004004040003080801001010020020000048404000308100006100002002020040040800800800010010000200204001004000080081000401000000420200100400008008000006100000802000000840800800808010010200082200001004040009080800411000000420000400408008008080006101000802040040040000800800001210200080200001044040080080800121000020020000104404000108000006100
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 34
  | 6 => 39
  | 7 => 39
  | 8 => 34
  | _ => 0
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 4
  | 6 => 13
  | 7 => 8
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 57
  | _ => 0
def facts : List SliceFact := [(Restriction5.dom, Restriction5.roots, Restriction5.goal, 7), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 7), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 7), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 6), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 6), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 5), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 5), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 23, 5, 96, widthAt, 31, 16, 68719476736,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], true⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 23 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 12 = true)
theorem tagChecked : ∀ i, 0 ≤ i → i < 23 → dat.tagsOK i = true := (range_split tagChecked_0 tagChecked_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 1 0 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 3 0 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 3 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 4 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 4 0 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 4 → dat.check 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_12 : ∀ i, 12 ≤ i → i < 13 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 12 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 13 → dat.check 6 i = true := (range_split z6_0 z6_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_0 : ∀ i, 0 ≤ i → i < 8 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 8 0 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 8 → dat.check 7 i = true := z7_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 1 0 = true)
theorem z8 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true := z8_0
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
theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 9 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 4 5 = true)
theorem rootChecked : ∀ i, 5 ≤ i → i < 9 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 9 :=
  dat.lower 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction21
namespace Restriction22
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0a0a0a0e0a0a0a0e0a0a0a0e0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320265757027492047969465424854248325120, 5, 37)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction22
namespace Restriction23
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xea00aa00e800a800ea00aa00e8008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338958310939602478784803873775702507520, 9, 41)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction23
namespace Restriction24
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeaaa0000e8a80000eaaa0000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340277174624079928654192539534171832320, 17, 49)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction24
namespace Restriction25
def dom : Nat := 0xf0f0f0f0f0f0f0f0
def goal : Nat := 0xe0a0a0a0e0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction25
namespace Restriction26
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeaaaaaaae8008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17361641481138401520, 25, 29)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction25.lower)
end Restriction26
namespace Restriction27
def dom : Nat := 0xff000000ff0000000000000000000000
def goal : Nat := 0xea000000e80000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338953138925153547590470800371487866880, 89, 121)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction27
namespace Restriction28
def dom : Nat := 0xff00ff00ff00ff000000000000000000
def goal : Nat := 0xea00aa00e800a8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338953139004072225094913792896307036160, 78, 94)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction27.lower)
end Restriction28
namespace Restriction29
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeaaaaaaae8a8a8a80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338958311018522360474325031204914462720, 86, 94)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction28.lower)
end Restriction29
namespace Restriction30
def dom : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def goal : Nat := 0xaaaa0000a8a80000aaaa00008800
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3461478420248208909649582311342080, 1, 33)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Restriction30
namespace Restriction31
def dom : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaaaaaaaa8a8a8a8aaaaaaaaa8008800
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(226851449802204588161758175001890652160, 13, 29)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction30.lower)
end Restriction31
namespace Restriction32
def dom : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def goal : Nat := 0xc0808080c0808080c0808080c0008000
def roots : List Nat := [226854911280625642308916404954512140970, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(256212605621993638375572339883398660096, 7, 39)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction32
namespace Restriction33
def dom : Nat := 0xcccccccccccccccccccccccccccccccc
def goal : Nat := 0xc8888888c8888888c8888888c8008800
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(256212605681647784254776175007449006272, 26, 30)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction32.lower)
end Restriction33
namespace Restriction34
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xaaaa0000a8a80000aaaa00008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3461478421054147158229952621488810, 10, 11)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction30.lower)
end Restriction34
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaaaaaaae8a8a8a8eaaaaaaae8008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 33), (3, 11), (3, 35), (3, 67), (5, 37), (5, 69), (7, 15), (7, 39), (7, 71), (9, 11), (9, 41), (10, 11),
  (13, 15), (13, 29), (13, 45), (13, 77), (14, 15), (14, 30), (17, 49), (19, 27), (19, 51), (19, 83), (21, 29), (21, 53),
  (21, 85), (22, 30), (23, 31), (23, 55), (23, 87), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30), (28, 29), (28, 30),
  (32, 33), (34, 35), (36, 37), (38, 39), (40, 41), (42, 43), (44, 45), (46, 47), (46, 62), (48, 49), (50, 51), (52, 53),
  (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (65, 67), (65, 69), (65, 97), (66, 67), (68, 69),
  (70, 71), (73, 75), (73, 77), (73, 105), (74, 75), (76, 77), (78, 79), (78, 94), (81, 83), (81, 85), (81, 113), (82, 83),
  (84, 85), (86, 87), (86, 94), (89, 91), (89, 93), (89, 121), (90, 91), (90, 94), (92, 93), (92, 94), (96, 97), (98, 99),
  (100, 101), (102, 103), (104, 105), (106, 107), (108, 109), (110, 111), (110, 126), (112, 113), (114, 115), (116, 117), (118, 119), (118, 126),
  (120, 121), (122, 123), (122, 126), (124, 125), (124, 126), (0, 11), (0, 15), (0, 27), (0, 29), (0, 30), (0, 31), (0, 33),
  (0, 35), (0, 37), (0, 39), (0, 41), (0, 43), (0, 45), (0, 47), (0, 49), (0, 51), (0, 53), (0, 55), (0, 57),
  (0, 59), (0, 61), (0, 62), (0, 67), (0, 69), (0, 71), (0, 75), (0, 77), (0, 79), (0, 83), (0, 85), (0, 87),
  (0, 91), (0, 93), (0, 94), (0, 97), (0, 99), (0, 101), (0, 103), (0, 105), (0, 107), (0, 109), (0, 111), (0, 113),
  (0, 115), (0, 117), (0, 119), (0, 121), (0, 123), (0, 125), (0, 126), (1, 127), (3, 127), (5, 127), (7, 127), (9, 127),
  (10, 127), (13, 127), (14, 127), (17, 127), (19, 127), (21, 127), (22, 127), (23, 127), (25, 127), (26, 127), (28, 127), (32, 127),
  (34, 127), (36, 127), (38, 127), (40, 127), (42, 127), (44, 127), (46, 127), (48, 127), (50, 127), (52, 127), (54, 127), (56, 127),
  (58, 127), (60, 127), (65, 127), (66, 127), (68, 127), (70, 127), (73, 127), (74, 127), (76, 127), (78, 127), (81, 127), (82, 127),
  (84, 127), (86, 127), (89, 127), (90, 127), (92, 127), (96, 127), (98, 127), (100, 127), (102, 127), (104, 127), (106, 127), (108, 127),
  (110, 127), (112, 127), (114, 127), (116, 127), (118, 127), (120, 127), (122, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xffffffff00000000ffffffff00000000ffffffff00000000cc00cc0000000000ff00ff0000000000ff00ff000000000033ff33ff0000000033ff33ff0000000033ff33ff00000000000000000000000000000000ffffffffffffffff0000000000000000aaaaaaaaaaaaaaaa000000000000000000ffffff00ffffff
  | 1 => 0xff00ff00ff00ff00ff00ff00ff00ff00f0f0f000f0f0f000f0f0f000f0f0f000cccccc00cccccc00cccccc00cccccc00aaaaaa00aaaaaa00aaaaaa00aaaaaa005555550055555500ffffff00ffffff00555555005555550055555500555555003333330033333300333333003333330000ffff0000ffff0000ffff0000ffff
  | 2 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa050555550505555505055555050555550303333303033333030333330303333300ffffff00ffffff00ffffff00ffffff00ffffff00ffffff000000000000000000ff00ff00ff00ff55ff55ff55ff55ff00ff00ff00ff00ff33ff33ff33ff33ff
  | 3 => 0xfff0fff0fff0fff0fff0fff0fff0fff0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00ff000f00ff000f00ff000f00ff000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc
  | 4 => 0x22aa22aa22aa22aa22aa22aa22aa22aa2222aaaa2222aaaa2222aaaa2222aaaa222222222222222222222222222222221f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f11ff11ff11ff11ff11ff11ff11ff11ff1111ffff1111ffff1111ffff1111ffff111111111111111111111111111111110fffffff0fffffff0fffffff0fffffff
  | 5 => 0x33333333333333333333333333333333333300003333000033330000333300003300ff003300ff003300ff003300ff003300330033003300330033003300330030f030f030f030f030f030f030f030f03030f0f03030f0f03030f0f03030f0f0303030303030303030303030303030302a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
  | 6 => 0x3fff3fff3fff3fff3fff3fff3fff3fff3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f003f003f003f003f003f003f003f0033ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff000000000000000033ff33ff0000000033ff33ff000000003333ffff3333ffff3333ffff3333ffff33333333333333337777777777777777
  | 7 => 0x5500550055005500550055005500550050f050f050f050f050f050f050f050f05050f0f05050f0f05050f0f05050f0f0505050505050505050505050505050504c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c44cc44cc44cc44cc44cc44cc44cc44cc4444cccc4444cccc4444cccc4444cccc44444444444444444444444444444444
  | 8 => 0x5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f005f005f005f005f005f005f005f0055ff55ff55ff55ff55ff55ff55ff55ff5555ffff5555ffff5555ffff5555ffff5555555555555555777777777777777755555555555555555555555555555555555500005555000055550000555500005500ff005500ff005500ff005500ff00
  | 9 => 0x77777777777777777777777777777777777700007777000077770000777700007700770077007700770077007700770070f070f070f070f070f070f070f070f07070707070707070707070707070707070700000707000007070000070700000666666666666666666666666666666665fff5fff5fff5fff5fff5fff5fff5fff
  | 10 => 0x8888888888888888000000000000000088888888000000008888888800000000888800008888000088880000888800008800880088008800880088008800880080808080808080808080808080808080800080008000800080008000800080007f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f77ff77ff77ff77ff77ff77ff77ff77ff
  | 11 => 0xa888a888a888a888a888a888a888a888a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a08080808080808080a0a00000a0a00000a0a00000a0a00000a000a000a000a000a000a000a000a0008f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8888ffff8888ffff8888ffff8888ffff88888888888888888888888888888888
  | 12 => 0xaaaa0000aaaa0000aaaa0000aaaa0000aa888888aa888888aa888888aa888888aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa008800880088008800aa000000aa000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80000000000000000a8a88888a8a88888a8a88888a8a88888
  | 13 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0000000aaaaaaaaa0000000aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa88008800aaaaaaaa88008800aaaaaaaa88000000aaaaaaaa88000000aaaaaaaa80008000aaaaaaaa80008000aaaaaaaa00000000aaaaaaaa00000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 14 => 0xaaaaaaaaaaaaaaaaa0a00000a0a00000aaaaaaaaaaaaaaaaa0000000a0000000aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa8800880088008800aaaaaaaaaaaaaaaa8800000088000000aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8
  | 15 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aaaaaaaaaaaaaaaaaaaaaaaaaa008800aaaaaaaaaaaaaaaaaaaaaaaaaa000000aaaaaaaaaaaaaaaaaaaaaaaa88008800aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaaa000000aa000000
  | 16 => 0xc0c00000c0c00000c0c00000c0c00000c000c000c000c000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb3333bbbb3333bbbb3333bbbb3333bb33bb33bb33bb33bb33bb33bb33bb33bb00bb00bb00bb00bb00bb00bb00bb00b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
  | 17 => 0xcc008800cc008800cc008800cc008800cc000000cc000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c88888c8c88888c8c88888c8c88888c888c888c888c888c888c888c888c888c8888888c8888888c8888888c8888888c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c08080808080808080
  | 18 => 0xcc88cc88cc88cc88cc00cc00cc00cc00cc888888cc888888cc888888cc888888cc888888cc888888cc008800cc008800cc888888cc888888cc000000cc000000cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc008800880088008800cc00cc00cc00cc000000000000000000cc00cc0000000000cc00cc0000000000
  | 19 => 0xcccccccccccccccc8888888888888888cccccccccccccccc0000000000000000cccccccccc88cc88cccccccccc00cc00cccccccccc00cc00cccccccccc00cc00cccccccc44444444cccccccc44444444cccccccc00000000cccccccc00000000cccc8888cccc8888cccc8888cccc8888cccc0000cccc0000cccc0000cccc0000
  | 20 => 0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0cdcdddddcdcdddddcdcdddddcdcdddddccddddddccddddddccddddddccddddddcccccccccccccccccccccccccccccccccccccccccccccccccc00cc00cc00cc00cccccccccccccccccc000000cc000000ccccccccccccccccc0c0c0c0c0c0c0c0ccccccccccccccccc0c00000c0c00000
  | 21 => 0xe0a00000e0a00000e0a00000e0a00000e000e000e000e000e000e000e000e000e0000000e0000000e0000000e0000000dddddddddddddddddddddddddddddddddddd5555dddd5555dddd5555dddd5555dd55dd55dd55dd55dd55dd55dd55dd55dd00dd00dd00dd00dd00dd00dd00dd00d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5
  | 22 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e00000000000000000e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0e0e00000e0e00000e0e00000e0e00000e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0a0a0e0a0a0a0e0a0a0a0e0a0a0a0
  | 23 => 0xeaea0000eaea0000eaea0000eaea0000eac0eac0eac0eac0eac0eac0eac0eac0eaaaeaaaeaaaeaaac000c000c000c000ea00ea00ea00ea00ea00ea00ea00ea00ea00aa00ea00aa00ea00aa00ea00aa00ea000000ea000000ea000000ea000000e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e88888e8e88888e8e88888e8e88888
  | 24 => 0xec00ec00ec00ec00ec00ec00ec00ec00ec00cc00ec00cc00ec00cc00ec00cc00ec000000ec000000ec000000ec000000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae0e0e0e0eaeaeaeae0e0e0e0eaeaeaeac8c8c8c8eaeaeaeac8c8c8c8eaeac0c0eaeac0c0eaeac0c0eaeac0c0eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaa
  | 25 => 0xecececececececececececec00000000ececececececececcc00cc00cc00cc00ecececececececec0000000000000000ececccccececccccececccccececccccececa0a0ececa0a0ececa0a0ececa0a0ecec0000ecec0000ecec0000ecec0000eca8eca8eca8eca8cc00cc00cc00cc00eca0eca0eca0eca0eca0eca0eca0eca0
  | 26 => 0xeeaaaaaacc000000eeaaaaaacc000000eeaa0000eeaa0000eeaa0000eeaa0000ee00ee00ee00ee00ee00ee00ee00ee00ee00cc00ee00cc00ee00cc00ee00cc00ee00aa00ee00aa00ee00aa00ee00aa00ee008800ee008800ee008800ee008800ee000000ee000000ee000000ee000000ecececececececececececececececec
  | 27 => 0xeeaaeeaaeeaaeeaa0000000000000000eeaaeeaacc88cc88eeaaeeaacc00cc00eeaaeeaacc00cc00eeaaeeaacc00cc00eeaaeeaa00000000eeaaeeaa00000000eeaacc00eeaacc00eeaacc00eeaacc00eeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaee000000ee000000eeaaaaaaeeaaaaaacc000000cc000000
  | 28 => 0xeeee0000eeee0000eeee0000eeee0000eecceecceecceecceecceecceecceecceecccccceecccccceecccccceecccccceeccaa00eeccaa00eeccaa00eeccaa00eecc0000eecc0000eecc0000eecc0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee00cc00ee00cc00eeaaeeaaeeaaeeaacc00cc00cc00cc00
  | 29 => 0xeeeeeeeeeeeeeeee0000000000000000eeeeeeeee0e0e0e0eeeeeeeee0e0e0e0eeeeeeeecccccccceeeeeeeecccccccceeeeeeee00000000eeeeeeee00000000eeeecccceeeecccceeeecccceeeecccceeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaee000000ee000000eeee8888eeee8888eeee8888eeee8888
  | 30 => 0xf0303030f0303030f0303030f0303030f000f000f000f000f000f000f000f000f000f000f000f000c000c000c000c000f000f000f000f000a000a000a000a000f0000000f0000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee00000000eeeeeeeeeeeeeeeeee000000ee000000
  | 31 => 0xf0e0e0e0f0e0e0e0f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0f0808080f0808080f0a0a0a0f0a0a0a0f0008000f0008000f0a0a0a0f0a0a0a0f0000000f0000000f0a00000f0a00000f0a00000f0a00000f0808080f0808080f0808080f0808080
  | 32 => 0xf0f0f0f050505050f0f0f0f050505050f0f0f0f000000000f0f0f0f000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f08080f0f08080f0f0a0a0f0f0a0a0f0f08000f0f08000f0f08080f0f08080f0f08080f0f08080f0f00000f0f00000f0f00000f0f00000f0e0e0e0f0e0e0e0f0e0e0e0f0e0e0e0
  | 33 => 0xf0f0f0f0f0f0f0f0e0e00000e0e00000f0f0f0f0f0f0f0f0e000e000e000e000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0a0a0a0f0f0f0f0f0000000f0f0f0f0e0a0e0a0f0f0f0f0e0a0e0a0f0f0f0f0c000c000f0f0f0f0c000c000
  | 34 => 0xf5f55555f5f55555f5f55555f5f55555f555f555f555f555f555f555f555f555f3f33333f3f33333f3f33333f3f33333f333f333f333f333f333f333f333f333f1f11111f1f11111f1f11111f1f11111f0f5f5f5f0f5f5f5f0fffffff0fffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000f0000000
  | 35 => 0xf8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f08800f8f08800f8f08800f8f08800f8a8a8a8f8a8a8a8f8008800f8008800f8a8a8a8f8a8a8a8f8000000f8000000f8a8a8a8f8a8a8a8f0000000f0000000f888f888f888f888f888f888f888f888f8888888f8888888f8888888f8888888f8008800f8008800f8008800f8008800
  | 36 => 0xfa000000fa000000fa000000fa000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8008800f8008800f8f8f8f8f8f8f8f8f8000000f8000000f8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0f8f8f8f8f8f8f8f80000000000000000f8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f0f8f88888f8f88888f8f88888f8f88888
  | 37 => 0xfaaaaaaafaaaaaaaf0000000f0000000faaaaaaaf8008800faaaaaaaf8008800faaaaaaaf0a0a0a0faaaaaaaf0000000faaaaaaaf0000000faaaaaaaf0000000faaa0000faaa0000faaa0000faaa0000fa00fa00fa00fa00fa00fa00fa00fa00fa00aa00fa00aa00fa00aa00fa00aa00fa00aa00fa00aa00f8008800f8008800
  | 38 => 0xfafaaaaa00000000fafaaaaa00000000faf0aa00faf0aa00faf0aa00faf0aa00faaafaaafaaafaaafaaafaaafaaafaaafaaaf000faaaf000faaaf000faaaf000faaaaaaafaaaaaaafaaaaaaafaaaaaaafaaaaaaafaaaaaaafaaaaaaaf0000000faaaaaaafaaaaaaafa000000fa000000faaaaaaafaaaaaaaf8008800f8008800
  | 39 => 0xfafafafaf0f0f0f0fafafafaf0f0f0f0fafafafaf0f0f0f0faaaaaaaf0000000fafafafac800c800fafafafac800c800fafafafa00000000fafafafa00000000fafaaaaafafaaaaafafaaaaafafaaaaafafaaaaafafaaaaafa000000fa000000fafaaaaafafaaaaaf8f88888f8f88888fafaaaaafafaaaaa0000000000000000
  | 40 => 0xfca8a8a8fca8a8a8fc000000fc000000fc00fc00fc00fc00fc00fc00fc00fc00fc00cc00fc00cc00fc00cc00fc00cc00fc000000fc000000fc000000fc000000fafafafafafafafafafafafafafafafafafafafafafafafac800c800c800c800fafafafafafafafa0000000000000000fafafafaf8f0f8f0fafafafaf8f0f8f0
  | 41 => 0xfcfcccccfcfcccccfcfcccccfcfcccccfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0cc00cc00cc00cc00fcf0cc00fcf0cc00fcf0cc00fcf0cc00fcccfcccfcccfcccfcccfcccfcccfcccfcccf000fcccf000fcccf000fcccf000fcccccccfcccccccfcccccccfcccccccfccc0000fccc0000fccc0000fccc0000
  | 42 => 0xfe00ee00fe00ee00fe00ee00fe00ee00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc00000000fcfcfcfcfcfcfcfcfc000000fc000000fcfcfcfcfcfcfcfcf0000000f0000000fcfcfcfcfcfcfcfcccccccccccccccccfcfcfcfcfcfcfcfccc00cc00cc00cc00fcfcfcfcfcfcfcfc0000000000000000
  | 43 => 0xff000000f0000000ff000000f0000000ff000000ee000000ff000000ee000000ff000000cc000000ff000000cc000000ff00000000000000ff00000000000000fefefefefcfcfcfcaaaaaaaa00000000fefeeeeefefeeeeefefeeeeefefeeeeefeaaeeaafeaaeeaafc00cc00fc00cc00feaaeeaafc00cc00feaaeeaafc00cc00
  | 44 => 0xff00aa00ff00aa00ff008800ff008800ff00aa00ff008800ff00aa00ff008800ff008800ff008800ff008800ff008800ff000000ffff33ffff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000f0000000f0000000ff000000ff0000000000000000000000ff000000fc000000ff000000fc000000
  | 45 => 0xff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ee00ee00ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff0055005500ff00ff0055005500ff00cc00ff00cc00ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00ff00aa00
  | 46 => 0xff888888ff888888ff888888ff888888ff808080ff808080ff808080ff808080ff555555ff555555ff555555ff555555ff333333ff333333ff333333ff333333ff111111ff111111ff111111ff111111ff0f0f0fff0f0f0fff0f0f0fff0f0f0fff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f0000000f0000000
  | 47 => 0xffaaaaaaffaaaaaa0000000000000000ffaaaaaaff00aa00ffaaaaaaff00aa00ffaaaaaaff008800ffaaaaaaff008800ffaaaaaaff000000ffaaaaaaff000000ffaaaaaacc008800ffaaaaaacc008800ffaaaaaa00000000ffaaaaaa00000000ffaaaaaa00000000ff00000000000000ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0
  | 48 => 0xffaaaaaaffaaaaaaffaaaaaaff008800ffaaaaaaffaaaaaaffaaaaaaff000000ffaaaaaaffaaaaaaffaaaaaa00000000ffaaaaaaffaaaaaaff888888ff888888ffaaaaaaffaaaaaaff00aa00ff00aa00ffaaaaaaffaaaaaaff008800ff008800ffaaaaaaffaaaaaaff000000ff000000ffaaaaaaffaaaaaacc008800cc008800
  | 49 => 0xffeeeeeeffeeeeeeffccccccffccccccffccffccffccffccffccffccffccffccffccccccffccccccffccccccffccccccffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0ffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ffaaeeaaffaaeeaaff00cc00ff00cc00ffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 50 => 0xffff0000cc000000ffff0000cc000000ffff000055550000ffff000055550000ffff000000000000ffff000000000000fffafafafffafafafff0f0f0fff0f0f0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00fff0ff00fff0ff00fff0ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffeeeeeeffeeeeeeffeeeeeeffeeeeee
  | 51 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000f0000000f0000000ffff0000ffff0000ee000000ee000000ffff0000ffff0000e0e00000e0e00000ffff0000ffff0000cccc0000cccc0000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff00000000000000000000ffff0000eeaa0000ffff0000eeaa0000
  | 52 => 0xffffaaaaffffaaaaffff8888ffff8888ffffaaaaffffaaaaffff8800ffff8800ffffaaaaffff8800ffffaaaaffff8800ffffaaaaffff0000ffffaaaaffff0000ffff8888ffff8888ffff8888ffff8888ffff8800ffff8800ffff8800ffff8800ffff8080ffff8080ffff8080ffff8080ffff0fffffff0fffffff0fffffff0fff
  | 53 => 0xffffffff44444444ffffffff44444444ffffffff30303030ffffffff30303030ffffffff11111111ffffffff11111111ffffffff05055555ffffffff05055555ffffffff00555555ffffffff00555555ffffffff00000000ffffffff00000000ffffff00ffffff00ffffff00ffffff00ffffaaaaffffaaaaffffaaaaffffaaaa
  | 54 => 0xffffffff88888888ffffffff88888888ffffffff88888888ffffffff00000000ffffffff88008800ffffffff88008800ffffffff80008000ffffffff80008000ffffffff55555555ffffffff55555555ffffffff55550000ffffffff55550000ffffffff55005500ffffffff55005500ffffffff50505050ffffffff50505050
  | 55 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaa000000ffffffffaaaaaaaaffffffff88008800ffffffffaaaaaaaaffffffff00000000ffffffffaaaaaaaacc00cc0088008800ffffffffaa00aa00ffffffffaa00aa00ffffffffa8a8a8a8ffffffff00000000ffffffffa0a0a0a0ffffffffa0a0a0a0
  | 56 => 0xffffffffcc888888ffffffffcc000000ffffffffcc00cc00ffffffffcc00cc00ffffffffcc00cc00ffffffff88008800ffffffffcc00cc00aaaaaaaa88008800ffffffffcc00cc000000000000000000ffffffffcc008800ffffffffcc008800ffffffffcc000000ffffffffcc000000ffffffffc000c000ffffffffc000c000
  | 57 => 0xffffffffe0e0e0e0ffffffffe0e0e0e0ffffffffe0e0e0e0ffffffff00000000ffffffffddddddddffffffffddddddddffffffffdd55dd55ffffffffdd55dd55ffffffffdd00dd00ffffffffdd00dd00ffffffffccccccccffffffffccccccccffffffffccccccccffffffffcc000000ffffffffccccccccffffffff00000000
  | 58 => 0xfffffffff000f000ffffffffc000c000fffffffff0000000fffffffff0000000ffffffffeeeeeeeeffffffff00000000ffffffffeeaaeeaaffffffffeeaaeeaaffffffffeeaaeeaaffffffffcc00cc00ffffffffeeaaeeaa0000000000000000ffffffffee00ee00ffffffffee00ee00ffffffffececececffffffff00000000
  | 59 => 0xfffffffff5f5f5f5ffffffff55555555fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0000000fffffffff0f0f0f0ffffffffc0c0c0c0fffffffff0f0f0f0ffffffffa0a0a0a0fffffffff0f0f0f0ffffffff00000000fffffffff0f00000fffffffff0f00000fffffffff0a0a0a0fffffffff0000000
  | 60 => 0xfffffffffcfcfcfcffffffff00000000fffffffffcfcccccfffffffffcfcccccfffffffffcf0fcf0fffffffffcf0fcf0fffffffffcf0fcf0ffffffffcc00cc00fffffffffc00cc00fffffffffc00cc00fffffffff8f8f8f8ffffffff00000000fffffffff8008800fffffffff8008800fffffffff5f5f5f5fffffffff5f5f5f5
  | 61 => 0xffffffffff00ff00ffffffffcc00cc00ffffffffff00ff00ffffffffaa00aa00ffffffffff00cc00ffffffffff00cc00ffffffffff000000ffffffffff000000fffffffffcfcfcfcfffffffffcfcfcfcfffffffffcfcfcfcfffffffffc000000fffffffffcfcfcfcfffffffff0000000fffffffffcfcfcfcffffffffcc00cc00
  | 62 => 0xffffffffffffffff5050505050505050ffffffffffffffff4444444444444444ffffffffffffffff3333333333333333ffffffffffffffff0000000000000000ffffffffffccccccffffffffffccccccffffffffffaaffaaffffffffff00ff00ffffffffffaaaaaaffffffffff000000ffffffffff00ff00ffffffffff00ff00
  | 63 => 0xffffffffffffffffaa000000aa000000ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffff8888888888888888ffffffffffffffff8888888800000000ffffffffffffffff8800880088008800ffffffffffffffff5555555555555555ffffffffffffffff5555000055550000ffffffffffffffff5500550055005500
  | 64 => 0xffffffffffffffffcc000000cc000000ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffc000c000c000c000ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa88008800ffffffffffffffffaaaaaaaa00000000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffaa00aa00aa00aa00
  | 65 => 0xffffffffffffffffee00cc00ee00cc00ffffffffffffffffee000000ee000000ffffffffffffffffe0e0e0e0e0e0e0e0ffffffffffffffffccccccccccccccccffffffffffffffffcccccccc44444444ffffffffffffffffcccc0000cccc0000ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffcc008800cc008800
  | 66 => 0xfffffffffffffffff0f0f0f050505050fffffffffffffffff0f00000f0f00000fffffffffffffffff000f000f000f000fffffffffffffffff0000000f0000000ffffffffffffffffeeeeeeee00000000ffffffffffffffffeeee0000eeee0000ffffffffffffffffeeaaeeaacc00cc00ffffffffffffffffee00ee00ee00ee00
  | 67 => 0xffffffffffffffffff008800ff008800ffffffffffffffffff000000ff000000ffffffffffffffffff000000cc000000fffffffffffffffffc00cc00fc00cc00fffffffffffffffffa000000fa000000fffffffffffffffff8008800f8008800fffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0c000c000
  | 68 => 0xffffffffffffffffffffffff44444444ffffffffffffffffffffffff11111111ffffffffffffffffffffffff00000000ffffffffffffffffffff0000cc000000ffffffffffffffffffff000055550000ffffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff0055005500ffffffffffffffffff00cc00ff00cc00
  | 69 => 0xffffffffffffffffffffffffcc00cc00ffffffffffffffffffffffffcc000000ffffffffffffffffffffffffc000c000ffffffffffffffffffffffff88008800ffffffffffffffffffffffff55555555ffffffffffffffffffffffff55550000ffffffffffffffffffffffff55005500ffffffffffffffffffffffff50505050
  | 70 => 0xffffffffffffffffffffffffff00cc00ffffffffffffffffffffffffff000000fffffffffffffffffffffffff0000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xbebe00000000000000000000000019ff97fc000000000000040000000ffffffffffffffffffff800000000001fffffffffffffc00000000000375f000000000000000000000000000001fbf9efff000000007ff8fffffffffffffffe0000000000003fff01fffffff
  | 1 => 0x8000fffe0003ffffffffffffffff00001ffffffc00007ffffffff80007fff0000814000000000000000000ffffffe00000c000c200000038780000e0f0000000000000000007f01fc000001fc007fc0100017d7c0005fafffffffffffffe000033ff2ff80000cfffcf7ff
  | 2 => 0x8fff1ddc3ffc7fffffffffffffff07ffe03c78e01fff80fffffffc7ff8eee1ffe1141ffffffffffff83fff01e3c700fffc0080c200215542aa85550555ffffffffffffc052a802e5d7014aa00389ec6301fe03fc07f807fffffffffffffe007fc000fff801ff00003ffff
  | 3 => 0x8f0f1e1e3c3c7c3fffffffffffff07c1e03f80fc1f0780ffe00ff86660ccc19983998000000000000039cc01c38600e73007f0fc7c02aa85550aaa1aaa00000000000001ad500d1a2806b5403c76139c000004440000baf8000000000000000000070e38000001dfcf7ff
  | 4 => 0x8fff1ffe3ffc7fffffffffffffff07ffe03ffffc1fff80fffffff87ff8fff0000000000000000000003fff01ffffe000000000000023c3c787ffffdfafffffffffffffc1f0780fe03ffffffe3ffe13ff1e1e3c3efafdfafffffffffffffe0f83c07f01fe7e5fcfffcf7ff
  | 5 => 0x22220000dc7c000000000000000001c3871c000007efe03ff80001111000046be000000000000000000e1c38e00000380f3dffecffd17733ff40a0ffffffffffffce3ff9811e3838ffe60006100122aa45548aa90aaffffffffffffe109543872eb842550e004f631
  | 6 => 0xb3336666cccd8ccfffffffffffff38c667c78f3ce3199f01e0707987830f061e0c1e00000000000001c1f03e03f80707c0f800ff800a8a95152a2a5a2a0000000000000da1518d02283685463c70139c45548aa915521550000000000000616a8c08d14185aa3003b09ce
  | 7 => 0xbf3f7e7efcfdfcffffffffffffff3fc7e7ff8ffcff1f9fffe07ffd9ffb3ff67fec7ffffffffffffff9c7ff3e3fffe71ffcf80fffffecccd999ffffebb3ffffffffffffce3199f1e3cfffffffc47e1c1f6666cccfbbbf3bbffffffffffffe718ccf8f1e7fce77fe1fcfe3f
  | 8 => 0xdf5f9e9f7d7e7c3fffffffffffffcfcbf83f90ff3f2fe0ffe00ffeaffc4ffabff01ffffffffffffffe4bffc043fff92fff0000fffff555622255558000fffffffffffff252ae020410c94ab8000000017ffefffdfffbfffffffffffffffe7fffcffffff9ffff3ffffffff
  | 9 => 0x22220000dd7c000000000000000001c3871c000007efe7bff8000111100004abe000000000000000000e1c38e0000038713dffc00008888000255500000000000000000070e1c7000001c389ec63eeefdddfbbbf199ffffffffffffff39dff9f3effce77fe03c0e0f
  | 10 => 0x4c4c989931327130000000000000c709983810c31c2660fe078f8226644cc89990998000000000000609ccc043861827330070fc7c1111222244448444000000000000304226020410c108980381e0600000444400013ab8000000000000000003870e3800000e1fcf63f
  | 11 => 0xd555aaab55569557ffffffffffffc94ab9cb975f252ae70e27b18aa805500aa014a0000000000000064a00ce5c0019280338710000143c287850f0a0f0000000000000320f86701fc0c83e19c007fc00a0a1414282850280000000000001901433802e064050ce000f600
  | 12 => 0x5f5fbebe00000000000000000000cfcbf9ff97fc00000000000002faf8000bebe000000000000000067e5f00000019f97c00000000357feaffd5ffa5fffffffffffffff25ffe72ffffc97ff9c38fffffaaab5557ffff6fafffffffffffff929573972ebffffffe3c7fe31
  | 13 => 0xff7ffefffdfffdffffffffffffffffcfffff9fffff3fffffe7ffffbbbf777eeefceeffffffffffffffce77fe7cfbff39dff87f3f8fdc1c38387070e0700000000000003e0387f007c0f80e1fc001fc01bebf7d7efafdfaffffffffffffff9f97f3ff2ffe7e5fcfffcf7ff
  | 14 => 0x2aaa5554aaa92a8800000000000036b5463468a0dad51811d840715552aaa5554b5540000000000001b5aa31a34506d6a8c78ec2738aaa95552aaa48aa0000000000000dad518d1a2836b5460406139c5554aaa9555245000000000000006d6a8c68d141b5aa302030800
  | 15 => 0x70f0c1c1c3c30280000000000000f83e1e007803e0f878001840026664ccc99993918000000000000639ccc1c38618e73307f0c07c133326664ccc88cc00000000000031ce660e1c30c739980407e3e099993332666444000000000000018e733070e18639ccc02030000
  | 16 => 0xffffddddffffb7d7fffffffffffffffffe3c78e3ffffff1e3ff18ffffeeeeffff9141ffffffffffffffffff1e3c71fffffc080c2001fc037007f00c8000000000000003ff0078f0000ffc01e04000000e1e183c387860780000000000001f07c3c00fe07c1f0f0003fe00
  | 17 => 0xffffffffffffaecfffffffffffffffffffffffffffffff11f8707b87870f0e1e1c1600000000000007c1f0fe03f81f07c3f800c3803ffff7f7ffffdfafffffffffffffffffff8ffe3ffffffe3ffe13ffffffbbfffffe47fffffffffffffffffffc78fffffffff0203ffff
  | 18 => 0x4ccc999933323310000000000000c739983870c31ce6601e1f81826004c009801180000000000000063800c1c00018e00300f000000aaa9dddaaaa6df50000000000000dad51fdfbef36b547c78ffc63fffffffffffffdfffffffffffffffffffffffffffffffffff0fff
  | 19 => 0xffffffffffffb7d7ffffffffffffffffffffffffffffff1e3ff18bf807f00fe01da000000000000007fe00fffc001ff803f8f100001c3c387870f0e0f00000000000003e0f87f01fc0f83e1fc007fc00999933326664e6600000000000018e733070e18639ccc1fc3f1f0
  | 20 => 0x4020000000000000000000000000000000e0000e0000000000000000000000000000000000000000000000000000003fffffffffffeff7ffffffffffffffffffffffffffffffc7fffc7ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 21 => 0x12000000000000000000000000000000003870000000000000000000000000000000000000000000000000000000000
  | 22 => 0x10000000000000000000000000000000000078005999b3336666e677ffffffffffff9c6333e3c79e718ccff0f03f3e03fc07f80ff12ffffffffffffffc00ff8001fff003fe03877fffe0000000000009050000000000000000000000000000001c3801ce
  | 23 => 0x4928000000000000000000000000000000e1c78e700000000000028980000000000000000000000000000007703c7c000000000000100800000000000000000000000000000038000380000000000000a000000000000000000000000000000001dc00000
  | 24 => 0x200000008000000000000000000001c0000000000700000000000000000002c9c00000000000000000000000000000077e3c7f800000000000000000000000000000000000000000000000000000000000000000b050000000000000000000000000000001df801ce
  | 25 => 0x22000000dc00000000000000000001c38000000007efe00000000100000006414000000000000000000e00000000003f0e007380000808000020500000000000000000007001c0000001c001ec000000404000000000000000000000000003800e000000000000000
  | 26 => 0x44400001ba80000000000000000003870e0000000fdfcf600
  | 27 => 0x5130000000000000000000000000000000ee078f800000000000000000000000000000000000000000000000000000000000000000120a0000000000000000000000000000003870039c00000000000000000000000000000000000000000000000000000
  | 28 => 0x222200000000000000000000000001c3871c00000000000000000111100000000000000000000000000e1c38e000000000000000000808000020500000000000000000007001c0000001c001ec00000000000000b270000000000000000000000000000001df8f1fe
  | 29 => 0x222200005000000000000000000001c3871c000000ee000000000111100000000000000000000000000e1c38e0000000000000000008888000120a00000000000000000070e1c70000003870039c0000444400000000000000000000000003870e380000000000000
  | 30 => 0x222200000000000000000000000001c3871c00000000000000000111100000000000000000000000000e1c38e0000000000000000008888000205000000000000000000070e1c7000001c001ec000000444400010000000000000000000003870e3800000e0000000
  | 31 => 0x22220000dd7c000000000000000001c3871c000007efe7bff80001111000040a0000000000000000000e1c38e0000038003d80000008888000200000000000000000000070e1c7000001c00000000000444400010000000000000000000003870e3800000e0000000
  | 32 => 0xd555aaab55569557ffffffffffffc94ab9cb975f252ae70e27b18a8285050a0a140a000000000000064050ce00b819014338003d8035556aaad555b55dfffffffffffff252ae72e5d7c94ab9fb89efe2888911122224a2600000000000018211301020860844c1dc0f1f0
  | 33 => 0x800100020006000000000000000060000300000180000f0000000040008001000100000000000000001800003000006000000c00035556aaad555b75ffffffffffffff252ae72e5d7c94ab9fbf9efffaaab5556aaadbaafffffffffffff929573972ebe4a55cfdfcf631
  | 34 => 0x80010002004a2800000000000000300000600000c000e1d80e7000000000000241400000000000000000000000000000070e00738222044408881888000000000000018c400c18200631003c06038011102220000080400000000000000c620060c100000001c0001c0
  | 35 => 0x2000400080010000000000000000300006000000c000180000000100020004000800000000000000018000300000060000c00000000222044408881a8a000000000000018c400c18200631003c76039c100020004000d0500000000000000c0000600000300001e3801ce
  | 36 => 0x20a0414082810280000000000000303406006800c0d0180018400105020a000000000000000000000181a03003400000000000000008281050000000000000000000000c0d01801a0000000000000000414000010500000000000000000060680000000181a0000000000
  | 37 => 0x20a0414082810280000000000000303406006800c0d0180018400100020004000a41400000000000018000300000060000c70e007388001000200040000000000000000c000180000030000600000000400080010002000000000000000060000c0000018000300000000
  | 38 => 0x2aaa5554aaa9228000000000000036b5463468a0dad518101840015550000555400000000000000001b5aa00000006d6a8000000000a8015002a005a0a0000000000000da0018d00003680063c70039c5400a8015002d0000000000000006d000c680001b40031e380000
  | 39 => 0x2aaa55540000482800000000000036b5463468a0000000e1c00e715552aaa000000000000000000001b5aa31a345000000000000000aaa90502aaa40a00000000000000dad51801a0036b5460006100055548281555205000000000000006d6a8c00d001b5aa300030800
  | 40 => 0x2aaa55548281028000000000000036b5463468a0c0d018001840015552aaa400080000000000000001b5aa31a345060000c00000000aaa9555088818880000000000000dad518d1a280631003c0603805554aaa84000c0000000000000006d6a8c68d140300001e000000
  | 41 => 0x4ccc999933326220000000000000c739983870c31ce660f0180e05dffaaee77feb555ffffffffffff9f7ff31a3c707dffcc78ec273abffd7772fff5aaaffffffffffffcdfff98f1e3837ffe63c76139c5554aaa95552d5500000000000006d6a8c68d141b5aa31e3b09ce
  | 42 => 0xffffddddffff6a83fffffffffffffffffe3c78e3fffff8f1d84007fffeeeeffff9141ffffffffffffffffff1e3c71fffffc080c2001c3c307070f0c0a00000000000003e0f87801e00f83e1e00061001ffffbbbbfffec547fffffffffffffffffc78f1c7fffff1e0309c0
  | 43 => 0x5000000000000000000000000000000000ee000000040008001000180000000000000001800003000006000000fc00000000000000000000000000000000000000000000000000000001ffffbbbbfffed557fffffffffffffffffc78f1c7fffff1e3b09ce
  | 44 => 0x800100020007000000000000000060000300000180000fe0000004440888111031900000000000000318801830400c6200780fc7000200040008014cc000000000000000c000018000030003b87e3e0000000000000a260000000000000000000000000000001dc0f1f0
  | 45 => 0x88811102220733000000000000006310030608018c400fe1f8f8044408880000000000000000000003188018304000000000000000222044408881c88000000000000018c400c18200631003f860380100020004000e2600000000000000c0000600000300001fc0f1f0
  | 46 => 0x202000008140000000000000000001c007000000070007b000000100000004000000000000000000000e0000000000380000000222044408881ece000000000000018c400c18200631003ff7e3fc100020004000f0500000000000000c0000600000300001ff801ce
  | 47 => 0x80032002000fc00000000000000060001f38000180007ffe000004441898111071b0000000000000031880f833c00c6203f80fdf0002008c880800080000000000000000c0070f9c700300000060000010042400401068000000000000000600380ce0001800e003f600
  | 48 => 0x88811102220733000000000000006310030608018c400fe1f8f804440888111035140000000000000318801830400c620078ec07382220cc408883f88000000000000018c407cf820063101fffe0380100064444001faf80000000000000c0003e70e3830000fffcf7ff
  | 49 => 0x20a0414082810380000000000000303406006800c0d018001fc00105020a041408140000000000000181a0300340060680c000c20008001000200040000000000000000c000180000030000600000000111066644441fef80000000000000c6203e7cf3831880fffff7ff
  | 50 => 0x2a005400a8017930000000000000368006340000da0018ffc78f815002a005400bc000000000000001b40031a00006d000c7fe00000828105020a040a00000000000000c0d01801a0030340600061000414082810502a76000000000000060680c00d00181a031dc3f9f0
  | 51 => 0x2aaa5554aaa8000000000000000036b5463468a0dad500000000015552aaa414081400000000000001b5aa31a345060680c000c2000aaa9555000000000000000000000dad518d1a28000000000000005554aaa95552f5500000000000006d6a8c68d141b5aa31ffb09ce
  | 52 => 0x2000602080018140000000000000300007c00700c0001f0007b00100030004000c000000000000000180003e0000060000f800000008001800200060000000000000000c0001f00000300007c00000005554aaa95552f7700000000000006d6a8c68d141b5aa31ffbf9fe
  | 53 => 0x2000400080010000000000000000300006000000c000180000000100031004000ee00000000000000180003e1c00060000ff7f00000828185820a060f00000000000000c0d01f01bc0303407c007fc004140c2810503050000000000000060680f80d00181a03e0030800
  | 54 => 0x20a063408281de80000000000000303407c3e800c0d01feff8400100031114000eebe000000000000180003e1c38e60000ff7f3dffc8001888a00060000000000000000c0001f0e1c7300007c00000004000c4450002000000000000000060000f870e398000300000000
  | 55 => 0x20a0636200000000000000000000303407c3ef1c0000000000000105020a041408140000000000000181a0300340060680c000c2000828105020a040a00000000000000c0d01801a0030340600061000414000010500000000000000000060680000000181a0000000000
  | 56 => 0x2a007400a801e800000000000000368007f40000da001ff1c0000105031b14140effe000000000000181a03e1f78e60680ff7fffffc82818d8a0a060a00000000000000c0d01f0fbc7303407c00610004140c6c50502050000000000000060680f87de3981a0300030800
  | 57 => 0x2a007600a801fc00000000000000368007f78000da001fffe000015553aba5554f5f40000000000001b5aa3fa37d06d6a8ff8efff38aaa9d552aaa7aaa0000000000000dad51fd1a2836b547fc76139c5400e8415003d2800000000000006d000fe80e01b4003fe38f600
  | 58 => 0x2aaa7754aaa9fea800000000000036b547f7e8a0dad51ffff84e715003b115400febe0000000000001b4003fbc38e6d000ffff3dffca801d88a00060000000000000000da001fde1c7300007c00000005400ec015003f8500000000000006d000fef0001b4003fffc01ce
  | 59 => 0x2aaa77760000000000000000000036b547f7efbc000000000000015550888555439980000000000001b5aa01830406d6a807f0fc7c0aaa95552aaa5aaa0000000000000dad518d1a2836b5463c76139c55540001555000000000000000006d6a80000001b5aa000000000
  | 60 => 0x4000800100020000000000000000c00018000003000060000000015553bbb5554fffe0000000000001b5aa3fbf7de6d6a8ffffffffcaaa9dddaaaa00000000000000000dad51fdfbef36b540000000005554eeed000300000000000000006d6a8fefdf7980003e0000000
  | 61 => 0x4444888911121110000000000000c108980810430422600e07818206040c081810180000000000000601c0c003801807030000fc001030206000800080000000000000300e06001c0000300000060000818103000000020000000000000180703000e000000000000f000
  | 62 => 0x4000800100020000000000000000c000180000030000600000000200040008001000000000000000060000c00000180003000000001000200040009400000000000000300006000000c000183b80000080010002000480400000000000018000300000060000c1c0001c0
  | 63 => 0x4888911122226220000000000000c6311830608318c460f0180e0244448889111311000000000000063188c1830418c6230780c070100020004000944c000000000000300006000000c000183b81e3e080010002000480400000000000018000300000060000c1c0001c0
  | 64 => 0x4c00980130027000000000000000c700183800031c0060fe0000026004c009801381000000000000063800c1c00018e00307f00070130026004c009c0000000000000031c0060e0000c700183f800000911122224444e6600000000000018c623060c1063188c1fc3f1f0
  | 65 => 0x4ccc999933322200000000000000c739983870c31ce66010180002666000099980000000000000000639cc00000018e73000000000130026004c009c4c00000000000031c0060e0000c700183f81e3e0980130026004e0400000000000018e00307000063800c1fc001c0
  | 66 => 0x4ccc999800000000000000000000c739983870c000000000000002666400099990000000000000000639ccc0000018e73300000000133300404ccc14cc00000000000031ce60001800c739803b87e3e099980202666004000000000000018e730000c00639cc000030000
  | 67 => 0x4ccc999820007000000000000000c739983870c0180000fe0000026664ccc01000180000000000000639ccc1c3860006000000fc00133326660888188800000000000031ce660e1c300631003c060380999933300000a2600000000000018e733070e180000001dc0f1f0
  | 68 => 0xdd55988975567003ffffffffffffcf4ab83810433d2ae0fe0000067ffceee9fff3fffffffffffffffe3fffc1e3c718ffff07ffffffd33326664ccc9ccc00000000000031ce660e1c30c739983f87e3e099993332000400000000000000018e733070e1860000c00000000
  | 69 => 0xffffddddffff7283fffffffffffffffffe3c78e3fffff8fe184007fffeeeeffff91c1ffffffffffffffffff1e3c71fffffc080fe0037556eaadd55bd55fffffffffffff3d2ae7ee5d7cf4ab9ff89ec63abab5756aead2eafffffffffffff92f57397eebe4bd5ce1c7f631
  | 70 => 0x4000800100020000000000000000c000180000030000600000000206040c081812594000000000000601c0c00380180703070efc73900020004000920a000000000000300006000000c000183870039c80010002000400000000000000018000300000060000c00000000
  | 71 => 0x4ccc999933327330000000000000c739983870c31ce660fe1f8f826004c009801380000000000000063800c1c00018e00307f000001000200040008000000000000000300006000000c000180000000080010002000400000000000000018000300000060000c00000000
  | 72 => 0x4ccc999933327330000000000000c739983870c31ce660fe1f8f826664ccc00000000000000000000639ccc1c38600000000000000133326664ccc9ccc00000000000031ce660e1c30c739983f87e3e0980130026004f0500000000000018e00307000063800c1ff801ce
  | 73 => 0x4000a00100028000000000000000c00019c00003000067000000026664ccc99993d9c000000000000639ccc1c38618e73307fefc7f933326664000800000000000000031ce660e1c30c000180000000099993332000400000000000000018e733070e1860000c00000000
  | 74 => 0x4000a2010002dc00000000000000c00019c38003000067efe0000206050d0818141a0000000000000601c0ce03b81807033800fd80100028084000a0500000000000003000067001c0c00019c001ec008001404200040000000000000001800033800e060000c00000000
  | 75 => 0x4000a22300020000000000000000c00019c3871f0000600000000200040008001000000000000000060000c00000180003000000001000200040008000000000000000300006000000c000180000000080010002000400000000000000018000300000060000c00000000
  | 76 => 0x4000a2230002dd7c000000000000c00019c3871f000067efe7bffa00051118001000000000000000060000ce1c38f800030000000010002888c000a00000000000000030000670e1c7c00019c00000008001444600040000000000000001800033870e3e0000c00000000
  | 77 => 0x4c00000130000000000000000000c700000000031c0000000000026005c10980178a000000000000063800cfc03818e0033ff03d80103028e8c0c0b7df000000000000300e0670fdc7c03819fbffeffe818147020605be0000000000000180703387e00601c0cfdfff000
  | 78 => 0x4c00ba233002fd7c000000000000c70019fb871f1c0067ffe7bffa6005d118001400000000000000063800cfdc38f800033800000013002e88cc009e0a00000000000031c0067ee1c7c700183ff0039c98017444000000000000000000018e0033f70e380000000000000
  | 79 => 0x4ccc999933327330000000000000c739983870c31ce660fe1f8f826664ccc80010000000000000000639ccc1c38618000300000000133300404ccc008000000000000031ce60001800c739800006000099980002666000000000000000018e730000000639cc000000000
  | 80 => 0x4cccbbbb3332ff7c000000000000c73999fbf7df1ce667ffffbffa6665ddd01000100000000000000639cccfdfbee006000000c00013332eee8000000000000000000031ce667efdf700000000000000999933326664e6600000000000018e733070e18639ccc1fc3f1f0
  | 81 => 0x6000c00180030000000000000000f0001e000003c000780000000307060e0c1c181c0000000000000781e0f003c01e0783c000fe001828305060a0c0a00000000000003c0d07801a00f0341e00061000c001800300060000000000000001e0003c0000078000f00000000
  | 82 => 0x6aead5d5abab6ba8000000000000f6bd5e3478a3daf578f1dfce735606ac0d581b5800000000000007b5c0f1a3801ed703c78efc001aaab5556aaadaaa0000000000003dad578d1a28f6b55e3c76139cd401a8035006d000000000000001ed003c680007b400f1e380000
  | 83 => 0x6eaadd55baab7aa8000000000000f7b55e3c68a3ded578ffd84e736766cecd9d9b9d80000000000007b9ecf1c3c61ee7b3c7f0fe7c1b3b367620a040a00000000000003dcf678e1e3030340600061000d941b2836506e500000000000001ee683c70d007b9a0f1fc30800
  | 84 => 0x6eeedddd00020000000000000000f7bdde3c78e3000060000000037776eee5554b5540000000000007bdeef1e3c706d6a8c78ec2739bbbb77720a040a00000000000003def778f1e3830340600061000ddddbbb800000000000000000001ef7bbc78f1c00000000000000
  | 85 => 0x60a0e161828383c0000000000000f0341fc06f03c0d07f001ff0037776eeeddddbddc0000000000007bdeef1e3c71ef7bbc7fefe7f9bbbb7776eee00000000000000003def778f1e38f7bdc000000000ddddbbbb00060000000000000001ef7bbc78f1c78000f00000000
  | 86 => 0x6eeedddc00000000000000000000f7bdde3c78e0000000000000037557fbbdd55fffe0000000000007bdaaffff7dfef6abffffffffd82838d8e0a0c0a00000000000003c0d07f0fbc7f0341e00061000c141828305060500000000000001e0683c00d00781a0f00030800
  | 87 => 0x70008001c0020000000000000000f80018000003e00060000000038003000e000c0000000000000007c0003e00001f0000f80000001c001000700040000000000000003e0001800000f8000600000000e000000380000000000000000001f00000000007c000000000000
  | 88 => 0x7000e001c0038000000000000000f8001fc00003e0007f000000038007000800100000000000000007c000fe0000180003000000001c003800000000000000000000003e0007f0000000000000000000e001800380060000000000000001f0003c000007c000f00000000
  | 89 => 0x7000e021c0038000000000000000f8001fc00703e0007f000000038007000e001c0000000000000007c000fe00001f0003f80000001c0038007000e0000000000000003e0007f00000f8001fc0000000e001fd7f80070000000000000001f0003fff2fffc000fe0000000
  | 90 => 0x70f02021c3c08140000000000000f83e01c00703e0f8070007b00387860e0e1e181400000000000007c1f0f003c01f07c3c000c2001c28385070a0e0a00000000000003e0d07f01a00f8341fc0061000e001c04380070280000000000001f0003f800e07c000fe000f600
  | 91 => 0x70f0e1e082810280000000000000f83e1fc07f00c0d0180018400387870f0000040a00000000000007c1f0fe03f800000038003d801c3c185870f060f00000000000003e0f81f01bc0f83e07c007fc00e1e0828387820500000000000001f07c0c00d007c1f0300030800
  | 92 => 0xf555e889d5578003fffffffffffff94abfc81043e52aff00000007999f333e667c667fffffffffffffc633fe3c79ff18cff80f0383dc3c387870f0e0f00000000000003e0f87f01fc0f83e1fc007fc00e1e1c3c200040000000000000001f07c3f80fe060000c00000000
  | 93 => 0x7000e001c003c828000000000000f8001fc00003e0007fe1c00e738007000e001e0100000000000007c000fe00001f0003ff0000703fffff777fffe8a0ffffffffffffffffffff1e38ffffffc4061001eaabd557aaaf2aaffffffffffffff2957f972ebfca55fe1c4f631
  | 94 => 0x70004001c0010000000000000000f80006000003e00018000000038000000e00000000000000000007c0000000001f0000000000001c000000700000000000000000003e0000000000f8000000000000e001c0038007a260000000000001f0003f800007c000ffdc0f1f0
  | 95 => 0x7000e22200000000000000000000f8001fc3871c000000000000038007010e001c0a00000000000007c000fe00381f0003f8003d801c0038007000e0000000000000003e0007f00000f8001fc0000000e001c00380070000000000000001f0003f800007c000fe0000000
  | 96 => 0x7000e223c0038140000000000000f8001fc3871fe0007f0007b0038007111e001c0000000000000007c000fe1c38ff0003f80000001c003888f000e0000000000000003e0007f0e1c7f8001fc0000000e001c44500020000000000000001f0003f870e398000300000000
  | 97 => 0x7000e223c0038000000000000000f8001fc3871fe0007f000000038007111e001c0000000000000007c000fe1c38ff0003f80000001c003888f00000000000000000003e0007f0e1c7f8000000000000e001c44780079050000000000001f0003f870e3fc000ffc3801ce
  | 98 => 0x70f0e3e3c3c383c0000000000000f83e1fc3ff1fe0f87f001ff00387870f0e1e1c1e00000000000007c1f0fe03f81f07c3f800ff801c2838d8f0a0e0a00000000000003e0d07f0fbc7f8341fc0061000e001c4478007baf8000000000001f0003f870e3fc000ffdfcf7ff
  | 99 => 0x7aaaf777eaabeaa8000000000000feb55ff7efbffad57ff1d84e73d7d7afaf5f5f5f40000000000007f5faffa3fd1fd7ebff8efff39eaabd557aaafaaa0000000000003fad57fd1a28feb55ffc76139cf111e223c447c440000000000001fc623fe0c107f188ffe0301c0
  | 100 => 0x7cfcf9f9f3f3f3f0000000000000ff3f9ff87fc3fcfe7ffe1fff83e787cf0f9e1f9e00000000000007f9f0ffc3f81fe7c3fff0ff801f333e667cccfccc0000000000003fce67fe1c30ff399fff87e3e0f555eeefd557fff8000000000001fd6abfefdf7ff5aafffffffff
  | 101 => 0x7f004001fc010000000000000000ffc006000003ff001800000003f806e00fe0190000000000000007fe00f1e0001ff803c08000001fc000007f0000000000000000003ff000000000ffc00000000000f999f777e667e660000000000001fe733ff7efbff9ccfffc3f1f0
  | 102 => 0x7f00fe00a8016800000000000000ffc01fff8000da0018f1c00003f807f0000006e000000000000007fe00fffc000000003f7f00001fc03f80000000000000000000003ff007ffe00000000000000000fe00c403f803b800000000000001ff800f870007fe003fdfc0000
  | 103 => 0x7f00fe01fc03fc00000000000000ffc01fff8003ff007fffe00003f807f00800100000000000000007fe00fffc00180003000000001fc03f80200060000000000000003ff007ffe000300007c0000000fe01fc004000e000000000000001ff803fff0000300001fc00000
  | 104 => 0x7f00fe01fc03fc28000000000000ffc01fff8003ff007fffe00e73f807f00fe01fe000000000000007fe00fffc001ff803ffff00001fc03f807f00ff080000000000003ff007ffe000ffc01ffff80381fe7ffcfff9fff9ffffffffffffffff8fffff1ffffe3fffffc0fff
  | 105 => 0x7f00fe23fc03fc28000000000000ffc01fff871fff007fffe00e73f807f11fe01fe000000000000007fe00fffc38fff803ffff00001fc03f807f00ff000000000000003ff007ffe000ffc01ffff80000fe01fc03f807f800000000000001ff803fff0007fe00ffffc0000
  | 106 => 0xffff1dddfffc2283ffffffffffffffffe03c78e3ffff8010184003fff8000fffe00000000000000007ffff0000001ffffc000000001ffc3ff87ff0fff00000000000003fff87ffffc0fffe1ffffffc00fe01fc47f807faf8000000000001ff803fff0e3ffe00ffffcf7ff
  | 107 => 0x7fff5555fffd2280000000000000ffffe63468a3ffff9810184003fffc444ffff08880000000000007ffffc040821fffff00703c0c3fffe2227fff8000fffffffffffffffffe020410fffff800000001fffe8bbbfffa0507ffffffffffffffffcc08f1c7ffff300030800
  | 108 => 0xffffddddffff2283fffffffffffffffffe3c78e3fffff810184003fffee00ffff90000000000000007fffff1e0001fffffc08000001ffff0707fffc0a00000000000003fffff801e00fffffe00061000ffff3333fffc4400000000000001fffff070e187ffffc02030000
  | 109 => 0x7fff0001fffc4828000000000000ffffe0000003ffff80e1c00e73fff8000fffe00000000000000007ffff0000001ffffc000000001fffc0007fff00000000000000003ffff8000000ffffe000000000fffe0003fff80000000000000001ffffc0000007ffff000000000
  | 110 => 0x7fff222282800000000000000000ffffe1c3871cc0d00000000003fff9010fffe40a00000000000007ffff0e00381ffffc38003d801fffc0007fff00000000000000003ffff8000000ffffe000000000fffe0003fff8a260000000000001ffffc0000007ffff01dc0f1f0
  | 111 => 0x7fff2223fffcdd7c000000000000ffffe1c3871fffff87efe7bffbfff9111fffe40000000000000007ffff0e1c38fffffc380000001fffc888ffff00000000000000003ffff870e1c7ffffe000000000fffe4447fff80000000000000001ffffc3870e3fffff000000000
  | 112 => 0x7fff414000000000000000000000ffffe600680000000000000003fffa000fffe80000000000000007ffff3000001ffffcc00000001fffd0007fff40000000000000003ffff9800000ffffe600000000fffe0203fff80400000000000001ffffc000c007ffff000030000
  | 113 => 0x7fff4001fffd0000000000000000ffffe6000003ffff9800000003fffa0a0fffe81400000000000007ffff3003401ffffcc000c2001fffd0507fff00000000000000003ffff9801a00ffffe000000000fffe828000000000000000000001ffffcc00d0000000000000000
  | 114 => 0x7fffc1c1ffff0280000000000000fffffe007803fffff800184003fffaaaafffeb5540000000000007ffff31a3451ffffcc78ec2739fffd5557fff40000000000000003ffff98d1a28ffffe600000000fffeaaabfff80000000000000001ffffcc68d147ffff000000000
  | 115 => 0x7fff1111fffc7330000000000000ffffe0306083ffff80fe1f8f83fff8888fffe00000000000000007ffff0183041ffffc000000003ffff7777fffdaaaffffffffffffffffff8f1e38fffffe3c76139dffffbbbbfffe4507fffffffffffffffffc78f1c7fffff02030800
  | 116 => 0x7fff6363fffd0280000000000000ffffe7c3ef1fffff9800184003fffb1b1000000000000000000007ffff3e1f78e00000000000001fffd8587fff60f00000000000003ffff9f01bc0ffffe7c007fc00fffeaaabfff80000000000000001ffffcc68d147ffff000000000
  | 117 => 0x7fff8181fffc0200000000000000fffff8007003ffff8000180003fffc000ffff00000000000000007ffffc000001fffff000000001fffddddffff00000000000000003ffff9fdfbefffffe000000000fffec6c7fffbbff8000000000001ffffcf87de3fffff3fdffffff
  | 118 => 0x7fff9999fffc5130000000000000fffff83870c3ffff80ee078f83fffccccfffe00000000000000007ffffc1c3861ffffc000000001fffe6007fff9c000000000000003ffffe0e0000fffff83f800000ffff0003fffc0000000000000001fffff0000007ffffc00000000
  | 119 => 0xffffddddffff2283fffffffffffffffffe3c78e3fffff810184003fffccccffff39980000000000007ffffc1c3861fffff07f0fc7c1fffe6667fff80000000000000003ffffe0e1c30fffff800000000ffff3333fff8c440000000000001fffff070e187ffff01e0301c0
  | 120 => 0x7fffc141ffff0280000000000000fffffe006803fffff800184003fffccccfffe00000000000000007ffffc1c3861ffffc000000001fffe0007fff80000000000000003ffffe000000fffff800000001ffffbbbbfffee767fffffffffffffffffc78f1c7fffff1fc3f9f0
  | 121 => 0x7fffddddfffc0000000000000000fffffe3c78e3ffff8000000003fffeeaaffffbd540000000000007fffff1e3451fffffc7fec2739ffff6767fffdcec0000000000003fffff8e1e30fffffe3f87f3e0ffffb3b3fffa0500000000000001fffffc70f187ffff300030800
  | 122 => 0x7fffddddffff7bb8000000000000fffffe3c78e3fffff8ffdfcff3fffeeeeffff80000000000000007fffff1e3c71fffffc00000001ffff7777fff80000000000000003fffff8f1e38fffff800000000ffffbbbbfffa0500000000000001fffffc78f1c7ffff300030800
  | 123 => 0x7fffe1e1fffd0280000000000000ffffffc07f03ffff9800184003ffff0f0fffe40a00000000000007fffffe03f81ffffc38003d801ffff8507fffe0a00000000000003ffffff01a00ffffffc0061000ffffc003ffff0000000000000001ffffff800007fffffe0000000
  | 124 => 0x7ffff555ffffeaa8000000000000fffffff468a3fffffff1d84e73ffff1f1ffffc1e00000000000007fffffe1ff8fffffff800ff801ffff888ffffe0000000000000003ffffff0e1c7ffffffc0000000ffffc3c3ffff0780000000000001ffffff80fe07fffffe003fe00
  | 125 => 0x7fffffff33322200000000000000ffffffffffff1ce66010180003fffffff555491400000000000007ffffffffffe6d6a8c080c2003fffffffd555a555ffffffffffffffffffffffffc94ab9c389ec62fffffffc00000000000000000001fffffffffff80000000000000
  | 126 => 0x7ffffffe00000000000000000000fffffffffffc00000000000007fffffffffff9141fffffffffffffffffffffffffffffc080c2001fffffffff00c8000000000000003fffffffffffffc01e04000000ffffffff87860500000000000001ffffffffffffc1f0f00030800
  | 127 => 0x7ffffffe00008000000000000000fffffffffffc00000700000003fffffff000028980000000000007ffffffffffe0000007703c7c1fffffff8000120a0000000000003fffffffffff0000003870039cfffffffc00000000000000000001fffffffffff80000000000000
  | 128 => 0x7ffffffe00000000000000000000fffffffffffc00000000000003fffffff000000000000000000007ffffffffffe00000000000001fffffff800037000000000000003fffffffffff000001fbf80000fffffffc00010280000000000001fffffffffff800000e000f600
  | 129 => 0x7ffffffe80010000000000000000fffffffffffcc0001800000003fffffff111031100000000000007ffffffffffe0c6200780c0701fffffff808000800000000000003fffffffffff00300000060000fffffffc0001baf8000000000001fffffffffff800000fdfcf7ff
  | 130 => 0x7ffffffeaaa92280000000000000fffffffffffcdad51810184003fffffff5400b4000000000000007ffffffffffe6d000c78e00001fffffffa0a040a00000000000003fffffffffff30340600061000fffffffd00020000000000000001fffffffffff98000300000000
  | 131 => 0x7ffffffe82818280000000000000fffffffffffcc0d01f00184003fffffff4000c0000000000000007ffffffffffe60000f80000001fffffff88881ccc0000000000003fffffffffff0631003f87e3e0fffffffd5552d550000000000001fffffffffff9b5aa31e3b09ce
  | 132 => 0x7ffffffeaaa80000000000000000fffffffffffcdad50000000003fffffff5400fe000000000000007ffffffffffe6d000ffff00001fffffffa0a040a00000000000003fffffffffff30340600061000fffffffd05030780000000000001fffffffffff981a03e003fe00
  | 133 => 0x7fffffff33322200000000000000ffffffffffff1ce66010180003fffffff980138000000000000007fffffffffff8e00307f000001fffffffc0c080c00000000000003fffffffffffc038180007e000fffffffe00040000000000000001fffffffffffe0000c00000000
  | 134 => 0x7fffffff00028000000000000000ffffffffffff00006700000003fffffff800100000000000000007fffffffffff80003000000001fffffffcccc9ccc0000000000003fffffffffffc739983f87e3e0fffffffe66600400000000000001fffffffffffe39cc000030000
  | 135 => 0x7fffffffc0038000000000000000ffffffffffffe0007f00000003fffffffe001c0000000000000007ffffffffffff0003f80000001ffffffff00040000000000000003ffffffffffff8000600000000ffffffff05060500000000000001ffffffffffff81a0f00030800
  | 136 => 0x7ffffffffc032000000000000000ffffffffffffff007810000003fffffffe1e1c1e00000000000007ffffffffffff07c3f800ff801ffffffff0f0c0a00000000000003ffffffffffff83e1e00061000ffffffff85070500000000000001ffffffffffffc1a0fe0030800
  | 137 => 0x7ffffffffffd2280000000000000ffffffffffffffff9810184007fffffffffff0001fffffffffffffffffffffffffffff000000001fffffffffff00000000000000003fffffffffffffffe000000000fffffffff8020000000000000001fffffffffffffe00300000000
  | 138 => 0xffffffffffff2283fffffffffffffffffffffffffffff810184003fffffffffff90000000000000007ffffffffffffffffc08000001fffffffffffc0a00000000000003ffffffffffffffffe00061000fffffffffffc4400000000000001ffffffffffffffffc02030000
  | 139 => 0x7ffffffffffd0280000000000000ffffffffffffffff9800184003ffffffffffe80000000000000007fffffffffffffffcc00000001fffffffffff00800000000000003fffffffffffffffe000060000fffffffffff80000000000000001ffffffffffffffff000000000
  | 140 => 0x3fffffffffffc1400000000000007fffffffffffffffff800c2001fffffffffffe0000000000000003fffffffffffffffffc0000000fffffffffffc0000000000000001ffffffffffffffffc00000000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x175c000000000089d92ec000000890409400000000000000000000001fffff800000000001ffffffbb7dfb5c00000000000000000000007fffbc000000000005bdfebd9bafdae000000000000000000000007ff860000000000001eff008955ed7
  | 1 => 0x3ffc0003f00001efdfbec00007bbb5ddb500000000000000000001ffe0001b80000f7efdf600002cdcae6da80000000000000000000e380000fc00007b81ec000001ecc97748400000000000000000002eb8000100000113b25d8000045160a128
  | 2 => 0x3ffc30000000000000f7f8044aaf6b8000000000000000000000000000000000000000000000000000000000000000000000555092055500052a802c596014aa003098862000000000000000007f81f807f86003fc0007ff800ff00001dfff
  | 3 => 0x3c3c71c3c3c003c1e01f80fc0f0780cda00de8000000000000000199836c19981018cc00c9964063300660747c00000000000000000aaa16d0aaa0c0a550052a690295403062379c00000000000000007ff8ff87ff8607bfc03f7ff81eff019b5dfff
  | 4 => 0x3ffc7fc3ffc303dfe01fbffc0f7f80cdaefff80000000000000001ffe3fe0000001eff00fdffe000000448204a00000000000000000f0f1c78f0f400f07807e03fa7e1f4376c037a00000000000000007878e3afaf900783c03f01fa5e5f4d9f465bd
  | 5 => 0xfcfcf3cfcfc51bc7e35f8dfc6f1f8dcde07df800000000000000067fe4fe67fe38c6ff1a35ffe31bfc680f77ffc0000000000000000000000000000000000000000000000000000000000000000000008aa80908aa80109542042cb0425508004c431
  | 6 => 0xcccc924cccc518c663468d3463198d01e0707800000000000000061e047061e038c0f01a01f80303c06802779080000000000000002a2a34d2a2a144a1509522691285427070171c000000000000000115513691550e212a8489534884aa120391bce
  | 7 => 0xfcfcf3cfcfc51bc7e35f8dfc6f1f8dcde07df800000000000000067fe4fe67fe38c6ff1a35ffe31bfc680f77ffc0000000000000003333249b3335463198d1a34dbce677447c1c1e0000000000000001999924bbbb9a318cc68d1a6ace775e0fc6e1f
  | 8 => 0x3c3c71c3c3c003c1e01f80fc0f0780cda00de800000000000000001fe07e01fe1800ff0001ffe003fc000077ffc000000000000000000000000000000000000000000000000000000000000000000001fff9ff9fff8e37bfc6bf7ff8deff1b9bddfff
  | 9 => 0x17d7d75d7d7c84bcbe99f96fd2f2fa6cfa72de8000000000000000abfe97eabfe5a4aff4c59ffe92bfd30717fffc0000000000000005555492555521252aa62c596494aa98389c862000000000000000199992499998a318cc68d1a68c6331a03c0e0f
  | 10 => 0x13131659313084309889912c90c2622ce070d80000000000000000899896c89985208cc44499648233110707c7c00000000000000004444492444421042222244924108888381c0600000000000000003bbbb6dbbbb9ab39dd79f3eface775e1fcee3f
  | 11 => 0x1555524955548494aa98b1659252aa60e272188000000000000000aa00900aa00424a004c580009280130710800000000000000000050f043850f02d20782600fc0481e098083fc840000000000000002828208282810901413002c0240504c040e400
  | 12 => 0x17d7d75c000004bcbe99f96fc00000089040940000000000000000bebe000bebe025e5f08102089797c22251125400000000000000055ff4bf55ff2d257fa62cfff495fe9838bfffe0000000000000002aaaa496aaab0929553162cb76b55ec3c6e431
  | 13 => 0x1fdfdf7dfdfcd5bcfebdf9ffd6f3fafcfe77df8000000000000000eeeedb6eeee6ace775e7cfbeb39dd787f3b8fc000000000000000707061870703560382f007c0580e0bc091dc040000000000000002fafaebafaf909797d33f2dfa5e5f4d9f4e5bd
  | 14 => 0x2888a92688895b4a45664c926d2915911d05070000000000000001141528b141485350aa1a60534d42a868c8063000000000000000080aa82d80aa4e90d55081a69a435540406379c00000000000000040004004000214840284080052100a02020000
  | 15 => 0x2000200200010a4201420400290805010100000000000000000001181930d181885390ca1ca0654e43286e0806c000000000000000080cc83680cc4a90e65081cb2a439940407a3e000000000000000040004004000214840284080052100a02020000
  | 16 => 0x2000200355558a42014204003b5aaf61633208800000000000000100010010000852100a10200148402808080000000000000000000800080080004290805081000a4201404040000000000000000000407841c407827487c2840fe0521f0a0203de42
  | 17 => 0x2ccce926cccd5bce67766cd36f399dd11f0707800000000000000160614116060ade130bb02681784c2e882838080000000000000008f0f9c78f0f429f87d0ff03fa7e1f4376c037a000000000000000407fc1fc07fa7487fe840fffd21ffa0203dfff
  | 18 => 0x3111324b11118e5289ca9524b94a2721e17018000000000000000188019018800c72900e54a001ca40390f088000000000000000000d555c92d55563b5aaf6ad596ed6abd878dc8620000000000000005f9fde7df9fab7fcfeeff9bfdff3fbbbbe0fbf
  | 19 => 0x3555724b55558ed6abdab565bb5aaf61e372188000000000000001aa01901aa00c76b00ed5a001dac03b0f188000000000000000000d050c10d05063b0a87681580ec2a1d8485c80000000000000000066266cb662631ce533972a597394ce5bc2e1b0
  | 20 => 0xfffffffffffffffc222049022222021100102080084400e0088e07ffffffffffffffe01000400101100080000100000200010044100000000000000000f777edbf77777f7bbffbf7dffdeeffc7fddc7e0000000000000006fafeebefafb1dfd7fb7fadff7f5fedbf6e5bd
  | 21 => 0xfffffffffffffffcaaa8db40000012954254a9a400000081000847ffffffffffffffe555400055540094aa0000000252a8020400213fffffffffffffff2a003402a00904a00095200012800278700001fffffffffffffff905011410504e20280480520080a0124091a42
  | 22 => 0xfffffffffffffffd03010c10302a401808803201006022220f8207ffffffffffffffe77766da777738d6bb1ab56da35aec6f0f47f3ffffffffffffffff2aff37f2aff9c4a7f8952fff129fe27873bffffffffffffffffff95551b695554e252a84a9534894aa13c391bce
  | 23 => 0xfffffffffffffffdaba9df5abaaf529d4ad4bba54a752be3cfde77ffffffffffffffe9998b6c99995218cc44c99648633117707c7c3fffffffffffffff4ccc5b60888890c662264cb20211003a0323c1fffffffffffffffa6002c0260050860011320002180045dc02000
  | 24 => 0xfffffffffffffffdc001801c002c58000bc0000160002f22410007ffffffffffffffedddcffedddd7a9cee56eddf6a73b95f7e7effbfffffffffffffff6eee7ff0000014e772b76efb00000022410251fffffffffffffffb7553f6b7555ea72a95bb534a9caa57df93bce
  | 25 => 0xfffffffffffffffdfc01f01fc02c5bc00bdf80016f002fefe10007ffffffffffffffef554edaf5557ad4aa5ea54d2b52a97f1e4ef3bfffffffffffffff70f063870f0bd60782f00fc0581e0bc893fc85fffffffffffffffb87831c10504eb03c17807e0080a0124099a42
  | 26 => 0xfffffffffffffffdfffc801fffe45bdfe34204116f7f8d64e224afffffffffffffffefffe040ffff12deff0811208b7bfc232555357fffffffffffffff7fff0007fff016f7f84081045bdfe11128892bfffffffffffffffbff83fc3ff85eb7bc17bf7e02def05fdfdfe42
  | 27 => 0xfffffffffffffffdfffd6d9fffea5bdfe99b36d96f7fa6eeafafafffffffffffffffefffe800ffff42deff4c10208b7bfd333519257fffffffffffffff7fff36d7fff9d6f7f8d5ab6d5bdfe3797abfbffffffffffffffffbfff9143fffceb7bfc6845a22deff1ac9d5ed7
  | 28 => 0xfffffffffffffffdfffdffc800245bdfebdfbffc400009a9440947ffffffffffffffefffeffe000002deff5efdffe000000448204a3fffffffffffffff7fff6387fffbd6f7faf08fc45bdfebd9bbfdaffffffffffffffffbfffbffbfffdeb7bfd7bf7ffadeff5fdfdffff
  | 29 => 0xfffffffffffffffdfffdffd300285bdfebdfbffd0c0022ef050947ffffffffffffffefffeffe800142deff5efdffe800011558284a3fffffffffffffff7fff7ff2aaa9d6f7faf7efff1295427a7337ddfffffffffffffffbfffbff90504eb7bfd7bf7ff880a0135299b6a
  | 30 => 0xfffffffffffffffdfffdffdfffe75bdfebdfbffd6f7f8dedeeffffffffffffffffffefffeffefffe02deff5efdffeb7bfc266d316f7fffffffffffffff7fff7ff70f0bd6f7faf7efff581e0bead3fed5fffffffffffffffbfffbffb80058b7bfd7bf7ffac0005f568a128
  | 31 => 0xfffffffffffffffdfffdffdfffef5bdfebdfbffd6f7fafefefffffffffffffffffffefffeffeffff7adeff5efdffeb7bfd7f7f7fffffffffffffffffff7fff7ff7fffbd6f7faf7efff5bdfebfbfbfffffffffffffffffffbfffbffbfffd8b7bfd7bf7ffadeff5fdfce5bd
  | 32 => 0xfffffffffffffffdd7d5ae9d7d6f595eabcb3f59657aaf2e6ff39fffffffffffffffee1e0c70e1e17ac0f05e01f80b03c179127f90bfffffffffffffff5ddd5b65ddda92d6ea66cdb64b5ba9bb8bebe3fffffffffffffffa6662db26665486331132659218cc45dc1f1f0
  | 33 => 0xfffffffffffffffe200240220030a62014304002988050f0100007fffffffffffffff01010410101952180a103001486028180c4103fffffffffffffff7fff7ff7fffbd6f7faf7efff5bdfebfbfbfffffffffffffffffffbfaabe93faad8b79557bf2cb2de555fdfce431
  | 34 => 0xfffffffffffffffeaaaadb6aaab7b6b55674e9a6dad559f1d8de77fffffffffffffff55556db5555bdb5aab3a74d36d6aacf8ec6f3bfffffffffffffff88889248888ca98c450c1820a631143c062381fffffffffffffffc4444920444454c622860c100108801c0111c0
  | 35 => 0xfffffffffffffffe82828a282837b43416606902d0d0593058d217fffffffffffffff40014014001a5a100b30200168402c98280003fffffffffffffffaaaab6daaaadedad559d3a69b6b5567c76379dfffffffffffffffd5555b6d5556f6d6aace9d34db5aab3e3b1bce
  | 36 => 0xfffffffffffffffe82828a282837b43416606902d0d0593058d217fffffffffffffff414145041413da1a0b3034802028049024690bfffffffffffffffa0a0a28000002d0d05981a4000000000000001fffffffffffffffd050000505001686800000005a1a0000000000
  | 37 => 0xfffffffffffffffeaaaadb682837b6b55674e9a6d0d059b158da57fffffffffffffff55556db5555bdb5aab3a74d36d6aacf8ec6f3bfffffffffffffffaaaab6da0a0dedad559d3a69b434166c563695fffffffffffffffd5555b6d000696d6aace9d34da100b362a0108
  | 38 => 0xfffffffffffffffeaaaa002aaa90b6b554204002dad55050900427fffffffffffffff5554001555405b5aa00000016d6a8020400213fffffffffffffffaaaab6daaaadedad559d3a69b6b5567c76379dfffffffffffffffd5005a05500696d402ce98005b500b3e3a0000
  | 39 => 0xfffffffffffffffeaaaadb4aaaa7b6b55674e9a44a5509e1c8de77fffffffffffffff55556da000005b5aab3a74d200000040800423fffffffffffffffaaaab6daaaadedad559d3a69b6b5567c76379dfffffffffffffffd55551455556f6d6aacc0d205b5aab2e1b1ac6
  | 40 => 0xfffffffffffffffeaaaadb682837b6b55674e9a6d0d059b158da57fffffffffffffff55556db4001a5b5aab3a74d368402cd8a80423fffffffffffffffaaaab6d8888cadad559d3a69a631143c462391fffffffffffffffd5555b6c400616d6aace9d34d3100a1e220108
  | 41 => 0xfffffffffffffffe222249222232a6311430608298c450f0188e07fffffffffffffff55556db5555bdb5aab3a74d36d6aacf8ec6f3bfffffffffffffffaaaab6daaaadedad559d3a69b6b5567c76379dfffffffffffffffd5555b6d5556f6d6aace9d34db5aab3e3b1bce
  | 42 => 0xfffffffffffffffea802d02a8034b6a01674c002da8059f1d00007fffffffffffffff41414514141bda1a0b30348168682c982c690bfffffffffffffffa0a0a28a0a0ded0d05981a40b434164c163485fffffffffffffffc4444924444654c622860c1053188a1e0311c0
  | 43 => 0xffffffffffffffff300360330038e7201cb940039c8072fe110007fffffffffffffff81818618181d721c0e503901c87039190fc103fffffffffffffffc000c00c000e390807281000e4201c8c844001fffffffffffffffd5555b6d5556f6d6aace9d34db5aab3e3b1bce
  | 44 => 0xffffffffffffffff300360330038e7201cb940039c8072fe110007fffffffffffffff9191a699191d731c8e583941cc7239790fc703fffffffffffffffccccdb6cccceb9ce672e5cb2e7399cbf87e3e1fffffffffffffffe6666db666675ce733972e59739cce5fc3f1f0
  | 45 => 0xffffffffffffffff33336db3333ae7399cb972cb9ce672fe1f8f87fffffffffffffff9999b6c00000739cce5cb96400000044020483fffffffffffffffcc88da4cc88eb9cc472e5820e7311cbf866381fffffffffffffffe6666db666675ce733972e59739cce5fc3f1f0
  | 46 => 0xffffffffffffffffc3c38e3c3c3ffc3e1fe07f03f0f87f325ff217fffffffffffffffe001c01e001e7e100ff02001f8403f99288003fffffffffffffffeeeefffeeeeffdef77bf7efbf7bddefff7f7fdffffffffffffffff7557f6f7557fef6abdfbd34fbdaaf7ffb3bce
  | 47 => 0xfffffffffffffffffc03f03fc03cffe01fffc003ff807ffff10007ffffffffffffffff1f1e79f1f1fff1f8ff83fc1fc7e3ff92fff0bffffffffffffffffffffff8080cbfffffffffffa430142e4722d1ffffffffffffffff87871c78787ff87c3fc0fe07e1f0fe64bfe42
  | 48 => 0xffffffffffffffffffff6dbffffafffffdbb76dbfffff6febfafaffffffffffffffffffff6dbffffbfffffbbb76dbffffeefafd7f7ffffffffffffffffff88fe4ff88fbffc47fff820fff11ffffe6381fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 49 => 0xffffffffffffffff83838e38383ff43c1ee07b03d0f07b325fd217fffffffffffffffc141c51c141ffa1a0f703481e8683d992ce90bfffffffffffffffe000e00e000f3d0807b81000f4201ecc944001fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 50 => 0xffffffffffffffffbb33fdbbb33ef7b99efdf2cbdee67bffdf8f87fffffffffffffffdc01f81dc01e7bd00f7ee001ef403dffe88003fffffffffffffffeeeefffa0a0dfdef77bf7efbb434166e5736d5ffffffffffffffff6767df76767fee7b3df2f797b9ecf7fcbfbf2
  | 51 => 0xffffffffffffffffbbbbfffbbb80f7bddefdfbefdef700cd860de7fffffffffffffffddddfff4141bfbdeef7efdf768682cdcae6dabfffffffffffffffeeeefff000003def77bf7efb00000022410251ffffffffffffffff7557f6f7557fef6abdfbd34fbdaaf7ffb3bce
  | 52 => 0xffffffffffffffffc3c38e3c3c3ffc3e1fe07f03f0f87f325ff217fffffffffffffffe141c51e141ffe1a0ff03481f8683f992ce90bffffffffffffffff000e00f000f3f0807f81000fc201fcc944001ffffffffffffffff7777fff7777fef7bbdfbf7dfbdeef7ffbfbfe
  | 53 => 0xfffffffffffffffffffe803ffff4fffff7624413ffffdd74f224afffffffffffffffffe01f81fe01e7ff00fffe001ffc03ffff88003ffffffffffffffff0f0e38f0f0fff0f87f81fc0fc3e1fcc97fc85ffffffffffffffff85071478507ff8683fc0d207e1a0fe64b3a42
  | 54 => 0xfffffffffffffffffe83fa3fe83ffff41fffe903ffd07ffff9d217ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000f3ffffffffffffc201feed54251ffffffffffffffffffffffd00069fffffffffffda100b372a8128
  | 55 => 0xffffffffffffffffffffffc00000fffffffffffc00000089040947fffffffffffffffffff6dbffffbfffffbbb76dbffffeefafd7f7ffffffffffffffffffffa28ffffdfffffdd89b44fffff75d3ebdaffffffffffffffffffff8007fff81ffffc2040827ffff088944495
  | 56 => 0xffffffffffffffffe803d03e803cfea01ff4c003fa807ff3d10007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0a0ffffffffffffffc341feed776d5ffffffffffffffffffffffd0506ffffffffffffda1a0b372b9b6a
  | 57 => 0xfffffffffffffffffc03f03fc03cffe01fffc003ff807ffff10007ffffffffffffffff5f5efbf5f5fff5faffa7fd3fd7ebff9efff3bffffffffffffffffaaaf6dfaaafffad57fd3a69feb55ffcf6779dffffffffffffffffd787bc7d787ffd7c3fe9fe07f5f0ffe7bfe42
  | 58 => 0xfffffffffffffffffeabfb7feabffff55fffe9a7ffd57ffff9de77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000f3ffffffffffffc201feed54251fffffffffffffffffd57f6ffd57fffeabfffd34fffaafffff3bce
  | 59 => 0xffffffffffffffffffffffc00000fffffffffffc00000089040947fffffffffffffffffffb6dffffd7ffffeddbb6dfffffb7f5fd7d7fffffffffffffffffffb6dffffdfffffdddbb6dfffff77d7ebfbffffffffffffffffffff8007fff81ffffc2040827ffff088944495
  | 60 => 0xffffffffffffffff000300300038e4201ca0400390807232110007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff03fffffffffffffffe133698b7bfffffffffffffffffffffff80079ffffffffffffe100ff76aa128
  | 61 => 0xffffffffffffffff111324b11138e5289ca9524b94a2723e170187fffffffffffffff81818618181d721c0e503901c87039190fc103fffffffffffffffc0c0c308080cb90e07281c80a430140c072081fffffffffffffffe060618206055c8703940e40200c044441f040
  | 62 => 0xffffffffffffffff33336db0203ae7399cb972cb90c072ba1d8b07fffffffffffffff9999b6d8001c739cce5cb965c840395d0a8483fffffffffffffffcc00d80cc00e39c8072e5000e7201cbf844001fffffffffffffffe444692644475cc623960c1073188e5e4331c0
  | 63 => 0xffffffffffffffff33336db2223ae7399cb972cb98c472fa1d8f07fffffffffffffff9111a499111d73188e583041cc6239790cc703fffffffffffffffccccdb6cccceb9ce672e5cb2e7399cbf87e3e1fffffffffffffffe6666db644475ce733972e5973188e5f43b1e0
  | 64 => 0xffffffffffffffff33336db3203ae7399cb972cb9cc072fe1d8b07fffffffffffffff9911b499911d73988e5cb041ce62397f0cc703fffffffffffffffcc00d80cc00e39c8072e5000e7201cbf844001fffffffffffffffe6666db666675ce733972e59739cce5fc3f1f0
  | 65 => 0xffffffffffffffff333200333310e739942040039ce65054120487fffffffffffffff999800199980739cc0000001ce730022010243fffffffffffffffccccdb6cccceb9ce672e5cb2e7399cbf87e3e1fffffffffffffffe6666db664475ce733972e5973988e5fc3b1e0
  | 66 => 0xffffffffffffffff33336d800000e7399cb972c800000088040907fffffffffffffff9999b6d9999c739cce5cb965ce73397f0b86c3fffffffffffffffccccdb6cccceb9ce672e5cb2e7399cbf87e3e1fffffffffffffffe666410666665ce732840c00739cca0e8350d0
  | 67 => 0xffffffffffffffff33336db30038e7399cb972cb9c8072fe150907fffffffffffffff9999b6d8181d739cce5cb965c870395d0fc583fffffffffffffffccccdb68888cb9ce672e5cb2a631143e0723c1fffffffffffffffe6666db266655ce733972e59218cc45dc1f1f0
  | 68 => 0xffffffffffffffff300360330038e7201cb940039c8072fe110007fffffffffffffff9999b6d9fffdf39cce5cb965cffff97f5fffdffffffffffffffffccccdb6cccceb9ce672e5cb2e7399cbf87e3e1fffffffffffffffe6666db600071ce733972e5972100e5742a120
  | 69 => 0xffffffffffffffff300360330038e7201cb940039c8072fe110007fffffffffffffff81818618181d721c0e503901c87039190fc103fffffffffffffffdd55d92dd55e3bdaaf6ed596ef6abdbf8dc863fffffffffffffffeaeae596aeaf5daf57b56ecb76bd5ec7c7f471
  | 70 => 0xffffffffffffffffbbbbfff00038f7bddefdfbef908072bb150947fffffffffffffffd5d5efbd5d5ffb5eaf7a7dd3ed7abdf9efef3bfffffffffffffffeaaaf6deaaaffdad57bd3a69f6b55efcf6779dffffffffffffffff05071470507fe8683dc0d207a1a0f664b3a42
  | 71 => 0xffffffffffffffffb3b3efbb3b3ff73d9ef97bcbdcf67bfe5fdf97fffffffffffffffd941f51d941ffb9a0f7cb481ee683dff2ce90bfffffffffffffffeeeefffe0a0ffdef77bf7efbf4341eeed776d5ffffffffffffffff7777fff00079ef7bbdfbf7dfa100f776aa128
  | 72 => 0xffffffffffffffffbbbbfff3333af7bddefdfbef9ce672ff1f8fc7fffffffffffffffddddffe000007bdeef7efdf6000000448204a3fffffffffffffffeeeedb6eeeeebdef772e5cb2f7bddcbfa7e3e9ffffffffffffffff7557f6f7557fef6abdfbd34fbdaaf7ffb3bce
  | 73 => 0xffffffffffffffffc003803c003cfc201fe04003f0807f32510007fffffffffffffffddddfffddddffbdeef7efdf7ef7bbdffefeffbfffffffffffffffeeeefffe0a0ffdef77bf7efbf4341eeed776d5ffffffffffffffff7777fff00079ef7bbdfbf7dfa100f776aa128
  | 74 => 0xfffffffffffffffffc03f03fc03cffe01fffc003ff807ffff10007fffffffffffffffe1e1c71e1e1ffe1f0ff03f81f87c3f992ff90bffffffffffffffff0f0e38f0f0fff0f87f81fc0fc3e1fcc97fc85ffffffffffffffff87871c70507ff87c3fc0fe07a1a0f664bba42
  | 75 => 0xfffffffffffffffffffffff00038ffffffffffff908072bb150947fffffffffffffffffffc51ffffffffffff13689ffffffbb7dfb5ffffffffffffffffffffdb6ffffe3fffff6eddb6fffffdbfadcb6bfffffffffffffffffffe007ffff1fffffb448827ffffeced66495
  | 76 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc7ffffffffffffffffb7fdb96f7fffffffffffffffffffffff000f3ffffffffffffc201feed54251fffffffffffffffffffffff0507fffffffffffffa1a0f776bbb6a
  | 77 => 0xfffffffffffffffffffc003fffc0ffffe1020413ffff8444a224afffffffffffffffff9e1f71f9e1fff9f0ffcbf81fe7c3fff2ff90bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe07f87fe07dfff03fffe407ffc0ffffff040
  | 78 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe001e7ffffffffffff8403fddaa84a3ffffffffffffffffffffffeeaaffffffffffffff7b55efff777ddffffffffffffffffffffff800001fffffffffff80000011208128
  | 79 => 0xffffffffffffffffffff6dbffffafffffdbb76dbfffff6febfafaffffffffffffffffffffb6dffffc7ffffeddbb6dfffffb7f5b96d7fffffffffffffffffffa28ffffdfffffdd89b44fffff75d3ebdaffffffffffffffffffff8007fff81ffffc2040827ffff088944495
  | 80 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4141bffffffffffff68682cdcae6dabffffffffffffffffffffff000003fffffffffff00000022410251ffffffffffffffffffffdf7ffffffffffff6ffb7fffffffdffff7
  | 81 => 0xffffffffffffffffbbbbfff8003cf7bddefdfbefd0807bbb550947fffffffffffffffc1c1c71c1c1ffa1e0f703d81e8783d992fe90bfffffffffffffffe0a0e28e0a0ffd0d07b81a40f4341ecc967485ffffffffffffffff000700700079e8403dc08007a100f664a2000
  | 82 => 0xffffffffffffffffababdf7ababff6bd5ef4fba7daf57bf3dfde77fffffffffffffffd581ee1d581f7b5c0f7a7901ed703df9efc103fffffffffffffffeaaaf6deaaaffdad57bd3a69f6b55efcf6779dffffffffffffffff5007a0750079ed403de98007b500f7e7a2000
  | 83 => 0xffffffffffffffffbaabfb7baabff7b55efde9a7ded57bffd9de77fffffffffffffffd9d9f7dd9d9ffb9ecf7cbde5ee7b3dff2fefcbfffffffffffffffececfbea0a0dfdcf67be5ef2b434166e1736c5ffffffffffffffff6507d476507fee683df2d207b9a0f7fcb3a42
  | 84 => 0xffffffffffffffffbbbbfff00038f7bddefdfbef908072bb150947fffffffffffffffddddfff5555bfbdeef7efdf76d6aacfcee6fbbfffffffffffffffeeeefffa0a0dfdef77bf7efbb434166e5736d5ffffffffffffffff7777ff800001ef7bbdfbf7d80000011208128
  | 85 => 0xffffffffffffffffc3c38e3c3c3ffc3e1fe07f03f0f87f325ff217fffffffffffffffddddfffddddffbdeef7efdf7ef7bbdffefeffbfffffffffffffffeeeefffeeee03def77bf7efbf7bdc033618379ffffffffffffffff7777fff00079ef7bbdfbf7dfa100f776aa128
  | 86 => 0xffffffffffffffffffffffdfffc0fffffffffffd6f7f84cda62deffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0a0ffffffffffffff4341eeed776d5ffffffffffffffffffff147fffffffffffc4da27fffffeedf7ed7
  | 87 => 0xffffffffffffffffc003003c0038fc201da04003f0807632110007fffffffffffffffe001c01e001e7e100ff02001f8403f99288003ffffffffffffffff000a00f000d3f0805d81000fc20174c140001ffffffffffffffff800000780001f84002000007e100080000000
  | 88 => 0xffffffffffffffffc003803c003cfc201fe04003f0807f32510007fffffffffffffffe001c018001c7e100ff02001c8403919088003ffffffffffffffff000e00000003f0807f8100000000000000001ffffffffffffffff800700780079f8403fc08007e100fe64a2000
  | 89 => 0xffffffffffffffffc3c38e3c283ffc3e1fe07f03f0d07f325dd217fffffffffffffffe1e1c51e1e1ffe1f0ff03681f87c3f992df90bffffffffffffffff0a0e28f0a0fff0d07f81a40fc341fcc967485ffffffffffffffff8007ebf80079f8403ffba5dfe100ff76aa128
  | 90 => 0xffffffffffffffffc3c18e3c3c2ffc3e0bc03f03f0f82f224ff217fffffffffffffffe1e1001e1e087e1f0a902201f87c2a08091003ffffffffffffffff0a0e28f0a0fff0d07f81a40fc341fcc967485ffffffffffffffff87871c78787ff87c3fc0fe07e1f0fe64bfe42
  | 91 => 0xffffffffffffffffc3c38e282837fc3e1fe07f02d0d059305cd217fffffffffffffffe1e1c70e1e17fe1f0ff03f80b03c179127f90bffffffffffffffff0f0e38f0f0fff0f87f81fc0fc3e1fcc97fc85ffffffffffffffff87851478786ff87c2ec0da07e1f0ba60b5e42
  | 92 => 0xffffffffffffffffc003803c003cfc201fe04003f0807f32510007fffffffffffffffe667c93e667efe733ff3669bf9ccff99f8b83fffffffffffffffff0f0e38f0f0fff0f87f81fc0fc3e1fcc97fc85ffffffffffffffff87871c600071f87c3fc0fe072100e4642a000
  | 93 => 0xffffffffffffffffeaabdb7eaabffeb55ff4e9a7fad57ff3d9de77ffffffffffffffff111e49f111f7f188ff83041fc623ff92cc703ffffffffffffffff000e00f000f3f0807f81000fc201fcc944001ffffffffffffffffaaaf497aaaf9fad57fd6acb7eb55fe7cee431
  | 94 => 0xfffffffffffffffffffe8a3ffff7fffff7626d13ffffdd74faf6bfffffffffffffffffffe001fffe07ffff0810209ffffc222511257fffffffffffffffffff000f00003ffff8408104fc200100000001ffffffffffffffffe667db7e667dfe733ff2e597f9ccfffcbf1f0
  | 95 => 0xffffffffffffffffffffffc00000fffffffffffc00000089040947fffffffffffffffffffc71ffffffffffff13f89ffffffbb7ffb5ffffffffffffffffffffe28ffffffffffff89b44ffffffddbefdafffffffffffffffffffff007ffff9ffffffc48827fffffeede6495
  | 96 => 0xfffffffffffffffffffffffc3c3ffffffffffffff0f87fbb5ffb57ffffffffffffffffffffffe141ffffffffffffff8683fddaeedabfffffffffffffffffffffff000f3ffffffffffffc201feed54251ffffffffffffffffffffffd0506ffffffffffffda1a0b372b9b6a
  | 97 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7ffffffffffffffffffffb96f7ffffffffffffffffffffffffff03fffffffffffffffe133698b7bfffffffffffffffffffffffd557ffffffffffffff5aafff7bbbee
  | 98 => 0xfffffffffffffffffffffffc3c3ffffffffffffff0f87fbb5ffb57fffffffffffffffffffc71ffffffffffff13f89ffffffbb7ffb5ffffffffffffffffffffffff0a0ffffffffffffffc341feed776d5fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 99 => 0xfffffffffffffffffffffffeaabffffffffffffffad57ffbdddf77ffffffffffffffff5f5efbf5f5fff5faffa7fd3fd7ebff9efff3bffffffffffffffffaaaf6dfaaafffad57fd3a69feb55ffcf6779dffffffffffffffffc447927c447dfc623fe0c107f188ffe4b31c0
  | 100 => 0xfffffffffffffffff3f3efbf3f3fff3f9ff97fcbfcfe7ffe5fff97ffffffffffffffff9e1f71f9e1fff9f0ffcbf81fe7c3fff2ff90bffffffffffffffffcccfb6fcccfbfce67fe5cb2ff399fff97e3e1fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 101 => 0xfffffffffffffffffc02803fc034ffe017624003ff805d74f00007ffffffffffffffffe01001fe0087ff00a912001ffc02a2a580003fffffffffffffffff00000ff0003ff800408000ffe00111280001fffffffffffffffffffffffe667dfffffffffffff9ccfffebf1f8
  | 102 => 0xfffffffffffffffffc03f02a8034ffe01fffc002da8059f9d00007ffffffffffffffffe01f80fe0167ff00fffe000b78017f7f08003fffffffffffffffff00fc0000003ff807fff00000000022400001fffffffffffffffff807e07f8079ffc03fff8007ff00ffffe2000
  | 103 => 0xfffffffffffffffffc03f03fc03cffe01fffc003ff807ffff10007ffffffffffffffffe01f818001c7ff00fffe001c840395d888003fffffffffffffffff00fc0f000f3ff807fff000fc201feed44001fffffffffffffffff807e0660071ffc03fff80073900e5fe22000
  | 104 => 0xfffffffffffffffffeabfb7feabffff55fffe9a7ffd57ffff9de77fffffffffffffffff41fd1ff41ffffa0ffff481ffe83ffffce90bfffffffffffffffff88fe4ff88fbffc47fff820fff11ffffe6381fffffffffffffffff9ffe7ff9ffbffcfffff9bffff3fffffe2fbf
  | 105 => 0xffffffffffffffffffffffffeabfffffffffffffffd57ffffddf77ffffffffffffffffffffffff41fffffffffffffffe83ffffeedabffffffffffffffffffffe8ffffffffffffffb44fffffffffefdafffffffffffffffffffffe07ffff9ffffffff8827ffffffffe6495
  | 106 => 0xfffffffffffffffffffc003fffc0ffffe1020413ffff8444a224afffffffffffffffffffe001fffe07ffff0810209ffffc222511257ffffffffffffffffff0ff8fff0fffff87ffffc0fffe1ffffffc85fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 107 => 0xfffffffffffffffffffe003fffd0fffff5224413ffffd454b224afffffffffffffffffffe925fffe47ffff4c58b2dffffd3275392d7fffffffffffffffffff000ffff03ffff8408104ffffe11128892bfffffffffffffffffff8007fff81ffffc2040827ffff088944495
  | 108 => 0xfffffffffffffffffffe003fffd0fffff5224413ffffd454b224affffffffffffffffffff001fffe87ffffa912209ffffea2a591257fffffffffffffffffff800ffff43ffffd489104fffff5152c892bfffffffffffffffffffc007fffa1ffffea448827ffffa8a964495
  | 109 => 0xfffffffffffffffffffcdb7fffe7ffffe356adb7ffff8de5eafeffffffffffffffffffffe6dbfffe07ffff1ab56dbffffc262d11677fffffffffffffffffff228ffff9fffff8d08b44ffffe3593abdaffffffffffffffffffff8107fffc5ffffc2044827ffff08c9554d5
  | 110 => 0xfffffffffffffffffffdffe82827ffffebdfbffed0d009a94cdb57ffffffffffffffffffec71ffff7fffff5e11f89ffffd7b377fb5ffffffffffffffffffff7ffffff03ffffaf7efffffffe133698b7bfffffffffffffffffffadb7fffd5ffffd3366db7ffff4ddd5f5f5
  | 111 => 0xfffffffffffffffffffdffffffefffffebdfbfffffffafefefffffffffffffffffffffffefffffff67ffff5efdfffffffd7f7f396f7fffffffffffffffffff7ffffff9fffffaf7efffffffe37b7bbffffffffffffffffffffffbffffff81ffffd7bf7fffffff099b4c5bd
  | 112 => 0xfffffffffffffffffffe8a000000fffff7626d1000000000000007fffffffffffffffffff451ffffbfffffbb13689ffffeeba7d7b5ffffffffffffffffffffa00ffffd3ffffdd89104fffff75d3c892bfffffffffffffffffffc107fffe5ffffea44c827ffffa8e9754d5
  | 113 => 0xfffffffffffffffffffedb7ffff4fffff776edb7ffffddf5f22ceffffffffffffffffffff451ffffbfffffbb13689ffffeeba7d7b5ffffffffffffffffffffa28ffff9fffffdd89b44ffffe3593abdaffffffffffffffffffffd143fffcfffffeec4da22deff1ac9d5ed7
  | 114 => 0xfffffffffffffffffffe8a3ffff7fffff7626d13ffffdd74faf6bffffffffffffffffffff6dbffffbfffffbbb76dbffffeefafd7f7ffffffffffffffffffffb6dffffd3ffffdddbb6dfffff77d7c8b3bfffffffffffffffffffdb6ffff81ffffeeeddb6fffff098b4459d
  | 115 => 0xffffffffffffffffffff6dbffffafffffdbb76dbfffff6febfafaffffffffffffffffffffb6dfffe07ffffeddbb6dffffc2665316d7fffffffffffffffffffb6dffffdfffffdddbb6dfffff77d7ebfbffffffffffffffffffffd147fffefffffeec4da27ffffbae9f5ed7
  | 116 => 0xfffffffffffffffffffffffffff7ffffffffffffffffddfdfefffffffffffffffffffffffffe000007ffffffffffe000000448204a3fffffffffffffffffffe38ffffffffffff89fc4ffffffddbffdafffffffffffffffffffffffffff81ffffffffffffffff099b4c5bd
  | 117 => 0xffffffffffffffffffff0c3ffff2fffffda27613ffffd474bea6affffffffffffffffffff801ffffc7ffffed12209fffffb3b599257ffffffffffffffffffffffffff03fffffffffffffffe133698b7bfffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 118 => 0xffffffffffffffffffff6dbfffeafffffdbb76dbffffa6eeafafaffffffffffffffffffffb6dfffe07ffffeddbb6dffffc2665316d7fffffffffffffffffffd80ffffe3fffff6ed104fffffdbfacc92bfffffffffffffffffffedb7ffff1fffffb76edb7ffffedfd6e5b5
  | 119 => 0xffffffffffffffffffff6dbfffd0fffffdbb76dbffffd4dcb62daffffffffffffffffffffb6dffffd7ffffeddbb6dfffffb7f5fd7d7fffffffffffffffffffdb6ffffe3fffff6eddb6fffffdbfadcb6bfffffffffffffffffffedb7fffe5fffffb76edb7ffffa9f97d5f5
  | 120 => 0xffffffffffffffffffff8a3fffffffffffe26d13ffffff76fbf6bffffffffffffffffffffffffffe07fffffffffffffffc266d316f7fffffffffffffffffffe28ffffffffffff89b44ffffffddbefdaffffffffffffffffffffedb7ffff5fffffb76edb7ffffedfd7f5f5
  | 121 => 0xffffffffffffffffffffffffffc0ffffffffffffffff84cda62defffffffffffffffffffffdbffffffffffffff6dbfffffffffdff7fffffffffffffffffffffbeffffffffffffedff6ffffffffbfffefffffffffffffffffffffdf7fffeffffffff6ffb7ffffbbf9fdff7
  | 122 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7ffffffffffffffffffffb96f7ffffffffffffffffffffffffffe3ffffffffffffffffdbfedcb7bffffffffffffffffffffffffffefffffffffffffffffbbfbfdfff
  | 123 => 0xffffffffffffffffffff8e3ffff7ffffffe27f13ffffdd74fef6bffffffffffffffffffffc71ffff7fffffff13f89ffffd7b377fb5ffffffffffffffffffffe28ffffffffffff89b44ffffffddbefdafffffffffffffffffffff007ffff9ffffffc48827fffffeede6495
  | 124 => 0xffffffffffffffffffffdb7ffffffffffff6edb7fffffff7fbfeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffdcb7bffffffffffffffffffff1c7fffffffffffc4fe27fffffeedffed7
  | 125 => 0xffffffffffffffffffffffe00010fffffffffffe90805099140947ffffffffffffffffffffff000087fffffffffff4840284c8a04a3ffffffffffffffffffffff555523fffffffffff494aa9a3c9ca73ffffffffffffffffffffff800001fffffffffff80000011208128
  | 126 => 0xffffffffffffffffffffffc82827fffffffffffc405009a94cdb57ffffffffffffffffffffff000087fffffffffff4840284c8a04a3ffffffffffffffffffffff800043fffffffffffa4201426450251ffffffffffffffffffffffc00021fffffffffffd2100a13228128
  | 127 => 0xffffffffffffffffffffffdc002cfffffffffffd60002fab450947fffffffffffffffffffffe999957ffffffffffe8633117787c7e3ffffffffffffffffffffff2aaa9ffffffffffff1295427a7337ddffffffffffffffffffffff955501fffffffffff894aa0193081ac
  | 128 => 0xffffffffffffffffffffffdfffe7fffffffffffd6f7f8dedeefffffffffffffffffffffffffefffe07ffffffffffeb7bfc266d316f7ffffffffffffffffffffff7f00b3fffffffffff5bc00bfbf94251ffffffffffffffffffffffb8785ffffffffffffac0f05f569ff6a
  | 129 => 0xffffffffffffffffffffffe80034fffffffffffed08059b9540947ffffffffffffffffffffff111197fffffffffff4c62287c8e47a3ffffffffffffffffffffff8080cbfffffffffffa430142e4722d1ffffffffffffffffffffffbfffdffffffffffffadeff5fdfdffff
  | 130 => 0xffffffffffffffffffffffeaaa90fffffffffffedad550d9940d67ffffffffffffffffffffff5401a7fffffffffff6d402cfcea04a3ffffffffffffffffffffffa0a0dffffffffffffb434166e5736d5ffffffffffffffffffffffd0506ffffffffffffda1a0b372b9b6a
  | 131 => 0xfffffffffffffffffffffffc283ffffffffffffff0d07fbb5ddb57ffffffffffffffffffffffe001e7ffffffffffff8403fddaa84a3ffffffffffffffffffffffccccebfffffffffffe7399cbfc7e3f1ffffffffffffffffffffffd5556ffffffffffffdb5aab3f3b9bee
  | 132 => 0xffffffffffffffffffffffffffc0ffffffffffffffff84cda62deffffffffffffffffffffffffe01e7fffffffffffffc03ffffa84a3ffffffffffffffffffffffffffdfffffffffffffffff77f7fbffffffffffffffffffffffffff8787fffffffffffffe1f0ff76bff6a
  | 133 => 0xfffffffffffffffffffffff33310ffffffffffff9ce650dd160dc7ffffffffffffffffffffff9801c7fffffffffffce40397f8a84a3ffffffffffffffffffffffc0c0ebfffffffffffe4381caec7e2d1ffffffffffffffffffffffe00071ffffffffffff2100e5762a128
  | 134 => 0xfffffffffffffffffffffffc003cfffffffffffff0807fbb550947ffffffffffffffffffffffc141fffffffffffffe8683dddaeedabffffffffffffffffffffffccccebfffffffffffe7399cbfc7e3f1ffffffffffffffffffffffe66665ffffffffffff39cca1fa3d1f8
  | 135 => 0xfffffffffffffffffffffffc283ffffffffffffff0d07fbb5ddb57ffffffffffffffffffffffe001e7ffffffffffff8403fddaa84a3fffffffffffffffffffffff000d3ffffffffffffc20176e550251fffffffffffffffffffffff0507fffffffffffffa1a0f776bbb6a
  | 136 => 0xffffffffffffffffffffffffc010ffffffffffffff8054ddb40947ffffffffffffffffffffffe1e1ffffffffffffff87c3fddaffdabfffffffffffffffffffffff0f043ffffffffffffc3e1526458a51fffffffffffffffffffffff8507fffffffffffffe1a0ff76bbb6a
  | 137 => 0xffffffffffffffffffffffffffd0ffffffffffffffffd4ddb62deffffffffffffffffffffffffffe07fffffffffffffffc266d316f7ffffffffffffffffffffffffff03fffffffffffffffe133698b7bffffffffffffffffffffffff8069ffffffffffffff00bbfbe8128
  | 138 => 0xffffffffffffffffffffffffffd0ffffffffffffffffd4ddb62deffffffffffffffffffffffffffe87fffffffffffffffea6edb16f7ffffffffffffffffffffffffff43ffffffffffffffff5376d8b7bffffffffffffffffffffffffffa1ffffffffffffffffa9bb6c5bd
  | 139 => 0xfffffffffffffffffffffffffff7ffffffffffffffffddfdfeffffffffffffffffffffffffffffffa7fffffffffffffffeefefb16f7ffffffffffffffffffffffffffcbffffffffffffffff53f6fabfbffffffffffffffffffffffffffcfffffffffffffffff1bdbddfff
  | 140 => 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffdcb7bfffffffffffffffffffffffffff1ffffffffffffffffedff6e5bd
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x6a925368d2d25c7f33e8de1fcd2d290793
  | 3, 0 => 0x79cf324c7f462d2d2907f43e8a41e46946e4f324c7f46a8fa2747f46a92523c7f46a8fa2547f46a8fa2907e458d3e2907947a0f32907f45412c24c7f456cf324c7f46193f2906547a0f324c7f43e8971fc694605113b47146a91d2907f47d0f3374624779322906546a8fa25c7f4894f324c7046a91c24c7f47a90124c7f46a91b24c7f47a50124c7f4619113b46546a8f33247f4760fa25c7f46a8fc28c7f4774f328c7f47d12c24c624740f324c7f4
  | 3, 1 => 0x718fa2507f46a8fa28c7f4789182907f479d182907f47a8f324c7f4768f328c7f46052d2906547a4f324c7f458d3e28c7f45ed112907846a8f33387f4540f33747f471cfa24c7f487daa498da44b4a41c86546a9102547f4
  | 4, 0 => 0x7d1c63ccd01fd5c6591112907f5801da3cca41fd5f4769182907f56a947444931fd5f0605113b47f58bde53cca41fd5f4718fa2907f558d3f2907a19561e709112587f58bdde3cca41fd62258d3e2907f587daa444961fd52f444a41a46557d1aa595263895aa6191129065572563440931fd5865c5113b47f56053f290691955c658d112907d56a982444f21615d862cfa2907f56a8fb2907f1d15c64bd112907f57d1653b0b71615c842cf324c7f589571404ee1615c661d112907f5879c63f4a41fd6095f13f2907f58959f5c4c31615aa534f32787f5
  | 4, 1 => 0x889dd3cca41fd61e5ed112907f572163440931fd5f46a965498da58959f5c4b11b5571444961e0695778f32907a1955aa58d263807f5718fa2907f1c96255c5632dc6d56a965494a41fd5aa54d0124c7f57c9aa3e8a41fd5aa544f32907f571963440a21fd6255c4b72cc6d57d17d444ed1fd62567d7122c6f5881aa444961fd5f46a9183407f587daa444da1615aa5c51c2907f56a9513cc931fd5f45592c24c7f57d0f324c691896255c5012306f561911290691955bc67d712dc6d56a9553cc931fd563444ed1c87157a963444931fd5f45f5402907f5
  | 4, 2 => 0x6a982498a41fd6206a8fd2907f56a963490931fd5ea67d1124c7f57d1e43cca41fd5f458d263747f54b1112907219561f6a92623c7f5719813e8a41fd5f47c19f2c46d5895eb3cc931fd60267d7130c58589571404b71b5568444a41e06956a9563cce01fd57c444ed1c8655895de460a41fd5aa3cccd24c7f56a92f444a41c55f47c1632dc6d560511290691a15f467d8a2dc6d560511290711a560358d113b47f57d1652dc691616226a8fc2907f5619714fca41fd4fa290721a46558959f5c48c1bd60358d402907f56f19f444d51b558b3e8a41fc695
  | 4, 3 => 0x719503cca41fd5f46a9652e47f571d81444931fd61158d113b47f5719503cc931fd5aa4c1112907f58bd63444ed1fd5d6540f324c7f56a9833e8a41fd616769712307f56a932444a41955f46a9263487f560511290791a56096a8f33407f58bd63500a41fd5b767d712dc7a57d1563ccdd1fd571444991e069578965498a41fd5815e91129065589571480a41bd5da5c53b290775859da4a4a41fd5aa6052624c7f56f171444e71b55ca605112707f5825da3cca41fd5813e8a41a46556a9543cc931fd5c6621112907858959f5c4c21795aa624fa2907f5
  | 4, 4 => 0x6a989444941fd5ca605112907156dd71444e71e95c6605112507f578965444a41fd5c6609112907f558d113b47a1955aa5c5112587c5605714b4a41fd61e719112587f56a9813e8a41c55815ad11290695605113b4691955aa5f9112907856a954404931fd5c75c4fa2907f57a163444a41fd62567d712d06d5889aa440961fd5aa489182907f56e981444a41a55aa541182907f58252c444a41fd5e858d1124c7f55f13f290721956095f1113b47f57d177444dd1fd5aa6211125c7856a99f490931fd5b767d113547a56a8fa250931fd5503cc931fc695
  | 4, 5 => 0x17a5a1112907856a9533cc931fd563444a41e06c56a8f324c7f18560267d712dc6d5605112906919561e6a9112547f5845634fca41fd581444a41fc6c57d12e444a41fd5da3cc9e24c7f58bd634fca41fd61e6a8fd28c7f56a9564bc931fd5c6605112907f575950404931fd5b5605112907f562981444ed1fd57a5c5112587857299f444e01c5581444dd2907f5609112907f1a55d642cf328c7f5
  | 5, 0 => 0x6a9865c5112907f66a9714bca41fc5e67d1c642cf32907f6879c6444a42387f6879714b1112907f66a971404cf2907f6879aa58d2624c7f66a99f5511124c7f66217a5c511290786895ca58d113547f67d1f07299f2c47f66a99f52d113807f66a967444a41fc7467d1c6538f32907f6605714fca41fc696879713f4a41fc6967d1aa5c53b3305e65b963444a41c8696895ca5c5012dc7f66a98558d1129065687971444d72907f6825634f1112907f67d1f0729113447f667d11374a41c8656825aa5dd112907f66a963440a224c7f687988444a41a46567d1f0729632dc7f6895de5c53b290676879f06a9112587f66a981444a41fc546825ec571112907f6
  | 5, 1 => 0x7d1c658cb72907f67d12c444a424c7f67d1634f5112907f6895de3cca41fc656851aa4a5112907f6895de5c5013307f6825d658d112907f67257158d102907f6881aa635112387f67d1aa444d21fc5867d1aa595212907f67d12c444a41fc6568959f5c4b71a45867d1da4a5012907f6879aa444d32907f67d1aa594b71fc5868c5ca58d1124c7f67d1aa5c5203c85e67d1aa444f234858682563444dd2907f66a99f444e12907f66edaa58d112907f68c5aa5c4fd2907f67d1aa594f22dc5866a981444a41fc0567d1aa68d71498e265c52f444a41fc6967d1c6605112907f66a9885c5102907867199f639113807f68c5aa621112906566a981519112907f6
  | 5, 2 => 0x7d1c667cf63407f682563444a41fc6c6895ca5c5112fc7f6895ca444f324c7f67d1c6639113587f67d1e558d082907f67d19f639113886c67d1d1729113447f67d1d64cd11290656825aa58d3f2907f66a9814a9112907f67d1da5c4b32907f6879aa4a5112907f67d165498a41fc6967d1714cd112906e67d1b558d113987f6895de404d52907f6851aa558f324c7f66a9815c5113c8586851aa5c5332905e66a9a9604fa2907f6895de5c4bf2907f66cd815c5112907f6895de3cca424c7f674daa58d112907f6825b558d112907f6729bc5c51139c7f68bde567cf62907f66a9714e9112907f67d1c6444d12907f67d1aa4610b2907f66a99f444d51e8586
  | 5, 3 => 0x87daa595262907f66a9813e8a424c7f6895ca67d112f07f6825aa58d1f2907f66a9815c5112587f67199f605112907f67d1da5c5012307f66a9634409e24c7f6825de58d062907f66a9813e8a41fc656879aa5a1112587f6761815c4fa2907f66a97151d112907f66a965498a41fc72661971444a41fc696729aa6051124c7f67d1dd5c4f32907f67d1d65c4fd2907f6825aa621112906367d1e3511112907f67d19f52d113747f6889d642cf32907f6895de67cbc2907f6895de5c53b2905c67d1d662111290656879aa558f324c7f6895ca445013547f66a9713e8a41fc7866a9714cd112907666a9a962111290786879aa5c5332905e6879c658d102907f6
  | 5, 4 => 0x8b1b558d112907f67c181444a41fc6967fdaa5c5112587f6851c6444f32907f67d19f5c4b71b46967d1b767d712dc6967d1aa5c54f3005e6825aa635112387f667d81444a41a46567d1713b0b72cc5867d1c6589112907f68c9c658d112907f67d1aa499182907f67d1c65c9112907f6879aa5c5112307f6879f06a8fd2907f67d1c649d112907f6821aa58d112587f67d1aa5c4fc2907f66a988444a424c7867d1c658cfd2907f67d1aa5dd2624c7f6895aa595262907f66a9713f4a41fc78671981444a41fc72688a1e6a8fd2907f66a988444a41e06567d18d58d113747f6879c6575112907f671963505112907f6851aa5c5112307f674dc658d112907f6
  | 5, 5 => 0x7d1c6644f32907f66a9113cce02907f6879aa5c5112287f6879aa67d2624c7f6895b7595112907f6895ca5c5113a8676879aa5c53b2905e67d1aa6211124c6667d1aa4651124c7f66a98d6051124c7f66a99f5c4b71c86d67d17158cec2dc5867d1aa4a1112907f6879aa5c4fd2587f6879c6444f32907f67d171480a41a45e66a971444e71e85866a9815c4b72907f6879aa621112586566a99f5c4f12dc58660511290721a46567d1c658d562247f6851aa5c5112287f67d1aa67d263507f6851aa5c53b2905e67c1aa4bd112907f6879aa5c4b02907f6825aa58cb12907f67d1da515012907f6825634fca41fc6967d1c658d113947f66a911364d52907f6
  | 5, 6 => 0x7d1b558d262907f66a9714cd112907867d1c658d102907f67d1aa5dd71498f267d1714b0a41fc5e6825aa58d113c85867c5aa5c4fa2907f6825b358d112907f67d17d444a41fc6c67d19f444e63747f6895de4a5012907f6879aa5c4f72907f67edaa58d262907f6815c658d112907f67d1aa67d712d06d67d1c258d112587f6825c658d112787f6879c958d1124c7f67d1e1461112907f6879aa5dd1124c7f683daa444d12907f67d19f5c4ec2e4586895ae5c5012907f6825de6a8f32907f67d1aa594a41fc4b6825aa58d113885867d1aa595263c85867d1c658d2624c7f66a963444a41f06566fd815c5112906966a959445012907f67d1c65f5112907f6
  | 5, 7 => 0x6a981444d52907f6825aa511112907f66a963498931fc7266a97c444a41c86566a99f444f13545866a9815c4fd2907f68797a5c5112587f6895de5c4b32907f67d165444f23b05867d1c658d402907f67d1b5595112907f67d1ed575112907f65fd7a58d112906567d1aa515112307f67d1aa5c4b82dc7f67d1d64a5112907f66a988605112906566a99f558f63807f6879aa5a0fd2907f66a965499222907f6879aa444da290656895ca67d712d07f67edaa595112907f67d1c667d8e2c47f66a98f5c5112507f66a9885c511290786895b767d712dc7f66a9113cca41fc7467d163498931fc6967d1c658d262907f67d1a35c4b71a4586871aa511112907f6
  | 5, 8 => 0x7fdaa62111290656605713e8a41fc696895aa58d2624c7f66a9815c5562247f67d1aa5c5202dc7f6895de5c5012307f6729815c5112687f67d1c6558f324c7f67d1113ccdd2907f6825aa538f32907f65e963444a41c8656851c658d112907f68bde55c5012907f6851aa5590124c7f6895ca5c5112cc7f67d163500a41fc6c67d1aa461112307f687963444dd2907f67d1aa5c519444f266a99f444d51c86d6879aa5c5102587f67d1d6558f324c7f6825aa58d112587f6779aa5c52f2907f6825aa57d112907f67d1d65c5332905e67d1e467cf62907f6705815c5112907f66a9945c4fa2907f67d171404ec2dc58671963444df2907f65c52c444a41fc726
  | 5, 9 => 0x7d1c658d432905e680d63444a41fc6c67d163444ed1fc6c67d1d65c5112307f671963444a41fc12662171444a41e0696879aa620fd290656895de67d292907f66a9815ad112907f6879c6585112907f6891c658d112907f6895de67d7122c7f67d1b5444f32907f66a9714ed0b2907768bde558d112907f67d1563cc931fc6967d1c6558f32907f6859aa4a50b2907f67d19f635113747f67d1c65c5013407f67d1aa5951f2907f67d1c658d112347f67fdaa5c4fd2907f680dc658d112907f6879b558d112907f6895ca67d1134c7f6879aa5590124c7f66e9aa605112907f66a99f565112907f66a9714c5112907f67d1aa5153b2905e67d1da5c54f21c7f6
  | 5, 10 => 0x6a99f5c5263807f6825bf58d1129069682563444dc2907f67d1c458d112907f67d1aa461112907f67d17b58d112907f67d1aa559182907f67d1c958d1124c7f6895ca67d113886566a9815c5262907f6895b758d1124c7f6879c658d112887f671963444a41fc036895de515012907f65f111290721a46568bdc6444f32907f6719bc58d112907f66a9563cc931fc7267d1c658d113407f6825c058d112907f68099f5c4b71a4586879aa6a5112587f67d1113cca41fc6c66057a5c5112907f6825aa444d12907f6895ca444d53447f66a963444e2290746825aa58cb72907f67d1da5c5202907f68797a5a1112907f687963444a41fc6c6895b767d113547f6
  | 5, 11 => 0x7d1aa59511388586879885e9112906567d1c8444f324c7f67d166444a41fc6c6895d94a5112907f67d1d458d112906c682563444a41fc3267d1712dcb31a45867d1aa5c5203407f67d1c63cca41fc5e66a971444e71c86d67d1aa634fd24c7f6879aa4449624c7f6895de67d712307f680d9f5c5402907f66a971444f139c5866f163444a41a46567d1aa481113547f67d1aa59511310586859aa5c50b2307f66a965444f23bc58671963444e02907f6879aa444961fc656895aa558f324c7f67d1c558d112907f67d1d65c5112287f67d1aa5dd1123c7f67d1aa5c5263a07f6825aa67cf63407f66a9815c4ff2907f67d1d65c53b2905e68ade05c5012907f6
  | 5, 12 => 0x7d1b55dd112907f6719113cca41fc7267d17158cb71a45866a9113cca41e86566a9815c5112347f6825c158d112907f6825aa5c9112907f6749c658d112907f6839aa444d32907f66a9815c5113b47f66a9815c5122907f6825aa49d112907f67edaa5dd112907f681dc658d112907f6825aa58cfd2907f671963444a41fc7467d1c658d562187f68c5c658d112907f66f5aa58d112907f6879aa621102906566a9814449424c7f67d1aa5c5102587f67d1da5c5013c85866a982444a424c7f68797a5c4fd2907f6879aa4449623c7f67d1c65dd1124c7f66a9815b1112907f658d11380a41fc69671963444ef2907f660571444ec2907f67d1aa548f324c7f6
  | 5, 13 => 0x6a977444931fc7266a971444d92907f67c1aa621112907867d1b6595112907f67d1aa47d182907f67d1c6581112907f67d19f5c4b91a45866a98b621112907866a971444e92907f6811c658d112907268799f444dd2907f6761815c5112907f6825aa58d562247f658d113b4721a46567d1cb58d112907f6895b75c51139c7f66a9815c5432905e6825ca58d112687f658d112907f1d06967d118444a41fc6966a9924bd112907f67d1aa68d712e47f67d163444e22906c66e963444a41c86967d1aa595262247f67c1aa604fa2907f67d177444931fc6967d1aa460a41fc5e67d1e3444f32907f67d1c65dd112907f67f1aa595112907f67d1714dd012305e6
  | 5, 14 => 0x8bdc358d112907f6895aa5dd1124c7f68257a58d112907f68bd63444a41fc6c67c1ca605112907f67d1df5c5012907f6895ca5c5113587f67edc658d112907f6879aa5c5112587f67d1e45c5012907f6879aa6a4fd2907f67d1c658d112887f67edb558d112907f6825aa58d2624c7f66a9713e8a42507f686daa4a5112907f67d1d65590124c7f6895de5c54f21c7f6719aa605112907f6895cf5c4b32907f6825aa5f1112907f6825aa644f32907f66a971559013807f67d19f5c4c31a45866a918444a41fc726895d95c5112307f6444f3290721a465671d815c5112907f67d1aa68d263547f6851aa5c5112587f66a965489112907f6895c6444f32907f6
  | 5, 15 => 0x6a965444f21c85867197f58d112907f6879aa3f4a41fc6567d1a45c4b71a458658d11374a41fc72671981444a424c7f671963444a41fc7867d1aa5c54f2d07f67d1e458d112907f68797158d3e2907f6895ca67d713105e66a981444a41a4656831c658d112787f6879aa5c5113a8586895de5c5202907f67d1aa5c4cc2d07f6825aa58d262907f671963444a41fc7b67d171404b71a4586895d95c53b2905e68959f5c4ec2dc586865c658d0b2907f660571444ed1fc6966a963559113807f6895aa461112907f66a9934bcf62907f687daa5dd112907f67d165444f21a45867c1ca67d113807f66a581444a41fc6967d1c6579112907f66a9885c511258786
  | 5, 16 => 0x825aa558f324c7f67d1f0729113587f67d1e358d112907f682563444ec2907f67d158445012907f67d1aa5951136858658d11290781a46566a92f444a424c7f68c5ca5c5112387f66a963444a41fc066605714f1112907f68257c444a41fc6966a97140ca41fc7466d563444a41fc7266a171444a41e06968bd9f5c5402907f660511290931fc6967d1aa621102906566a963444e01fc5867d1c658d1f2907f66a92f444a41fc6566a98058d112907f66a9635511124c7f67d1b558d1f2907f687daa595113c85867d1aa5c511300606605112907f1a4656879aa3f4a424c7f67d1c6621112906367edaa58d1f2907f6895e65c51121c7f6861c658d112907f6
  | 5, 17 => 0x6a982444a41fc746851aa4cd112906568c5aa5c5112587f6895cf5c5012907f6825aa558f32907f6895de5c5013c8586895b558d112907f6825aa5c5013407f67d1aa53d112ec7f67d1da3cca41fc6567d1c6635112387f6825aa58d112347f6879aa5c5113685867d1da5c5013307f67d1aa5dd113c8546825aa58d113b47f67d1aa53d1134c7f658d112907f1c86c67d1aa5c5113a86067d1aa461113c85866a971444da2907867d1aa5c4b72cc6d687971444961fc6967d18d5c51135c7f684d9f5c4ec2dc5866a9885a111290786729bc67d712dc7f65fd63444a41a46566a963444e12907f6895aa595113c85868c1de5c4f32907f67d1aa595262347f6
  | 5, 18 => 0x6a9815c53f2907f6879aa5c4fd2907f6825d6444f32907f6895ca5c5632dc7f67d1aa595232907f67d1c658d092907f671963444a41fc336779bc5c4f32907f66a9815c50a2907f67c5795c5112907f67d1ce5c4b32907f67d1da5c53b2905c66a963509112907f6825aa58d113407f67d1c658d112847f6879aa4cd112906567d1aa67d712c46d6851aa5c4fd2907f67d171404d01a45866a90b3cc9e24c7f6825aa58d432905e67d1aa5c5632dc6d67d1aa4a5113307f6759815c5112907f6851aa621112906567d1da404d52907f6895ca5c4b72cc7f67d1c658cb12907f67d1cc58d112907f67d1da3cca424c7f6895de5c52b2907f667d11380a41a4656
  | 5, 19 => 0x779815c5062907f67d1c658d113c8586001c6605112907f56a982444a41fc5867d1b558d113c85867d1aa3ccd024c7f660571444a41a46567d19f561112907f67d17158d3e2907f67d1aa5c520444e26729bc67d113547f66a9715592f2907f6851dd5c4f32907f6825c6444f32907f66a9815591124c7f66f1b85c5012907f67edaa58d113c8586895de67d713105867d1aa595263c87f66a9885c4fd290786895ca67d712c47f6869aa461112907f67d1aa5c5112e07f67198158d112907f67d19f628b71a45867d1de718f32907f67d1c658d113885867d163444dd1fc586895ca5c5113447f658d112907a1a465687daa4448f1fc5867d1aa534f32907f6
  | 5, 20 => 0x879aa5c4b42907f6759714bd112907f671963541112907f66a981444931fc586825aa58d562187f67e9c658d112907f67fdc658d112907f67d1aa5c5012dc6d6895b85c4f32907f6825aa5dd1124c7f67d1de6a9182907f662981444a41fc6966a9885c5112907c660563444a41a46566a99f5c4b71e8586729bc58d1124c7f6825113cca41fc6967d1aa5952624c7f6879dd5c4f32907f6881c658d112907f6879c6621112907f6879f0729112387f67d1e5718f32907f6825aa3cca41fc5e6729aa58d113807f6895de67d35290656719635411124c7f66a99f5c5562f47f67d1714048c1a45e67d1d65c5112587f658d3f290721a465682563444ed1fc696
  | 5, 21 => 0x7d1c658d112587f6875c658d112907f6851714b1112907f66a971444961fc7867d1a35c4ec2dc58688a1e6a9112587f68c5de5c4f32907f600181444a41a46557d1c6511112907f67d1aa5952623c7f6
  | 6, 0 => 0x6a963444ef354a41fddf46cd71404a41fc5e7895aa5c51139c7f161df46a971445013a85877d1aa5c53b414a4171daa60571444a41fc78787971444a42387f1a5e256a971481112907f767d71444a41fc721b1df45c50d404a41fc6976a9815c5112907f179daa5c5013bcb72907f7879aa67d712dca41fddf46a9712907f12c4a77d1aa4ed29444a4171df45c53b4dd112905c77d1b76a99f444d51fddf47199f5b5112907f7879f46a9713f4a41fde256a97158d113c85876a9815c5112907f01de1e6a971444fd2907f7729aa58d1124c7f1c9e256a971444f239c5877d1aa67d0e354a41fde056a971444f32907f7871aa51511404a41fddf46a963444f2160547825aa58d112907f04ddf46a97158d113685877d1c667d4b444931fde1e7d1aa62111290657
  | 6, 1 => 0x7d1d65c533444a41fde097b1aa58d112907f7879aa5d171444a41fde316a971444a42387f77d1aa58d33444a4195df47199f5c4b12907f77d1ca6a99f444e2195df468d71498a41fc697815aa58d11290931fddf16a99f5c5112907f77d1cc67d71444a41fddf46ddaa58d1124c7f77d1aa58d102907f195df47198d58d1124c7f76a97158d11360a41fddf46a971481112607f77d19f52d1124c7f1a5df45c511404f21a45877d1aa5c50b2cca41fdc007d1c658d112904267d1aa67d712907f131df46a911354b32907f7825aa67d11388a4195df46a971404f21785876a9714bd11404a41fdc00825aa444a41fc136879aa67d8d444931fddf45c4b72cca41fc6977d1c658d112907f18ddf4729aa444d53447f76a97158d112587f1c9dc667d63444a41fc727
  | 6, 2 => 0x825aa58d56444931fddaa68d71498a41fc7276a97f5a163444a41fddf463563444931fc6977d1aa63511404931fddf46a97142d012307f77d1aa595112247f161df47198d58d112907f77d171444e32907f1a5daa67d4b444931fc727825aa67d71444d01fddf45c511344a41fc6977e971445012907f1a5e096a99f444f32907f77d1b568971444a41fddaa5c511404f21c858767d63444a41c869195e167d1aa5c5112307f77d1d662171444a41fddb35c511404a41fc7277d17158cb72907f1a5e256a97158d112587f77d1b15c511404a41fddfa6a971404a41fc5e77d1aa58d112907f191dbc6a99f5c4b72907f77d1aa67d713c85812ddaa60571444a41fc1b76a9712dcb32907f1c9dfb6a9a25c5112907f77d1aa58d10290931fdc006a971444a41fc0b6
  | 6, 3 => 0x7d1aa5bd113cca41fddf46a9a3444d51fc5876a99f5c5113c0a41fde1e5c563440a41fc6976a971444e32907f1c9e096a963445012907f77d1aa444bc2e8a41fddf47b1aa621112906577edaa67d71444f2161daa5c511344a41fc7277d1aa5c520444f2161e256a9712dcb32907f77d1aa5c4b42cca41fddaa5c5632dca41fc7277d19f5c51134069161df46a929444f32907f77d1c667d71444e2161df46a9714ed112305c77d1d96a929444a41fddf46a9a3444f23545877d1aa5c5113cc8b1fddf46a965499112907f77d1c658d11290891fdc00825c658d112907f67d1aa5153b444a41fde096a963444a42607f77d1c658d112907f0d1df47199f5c5092907f78c1aa5c5113cca41fddf46a9885a1112906377d1aa67d1a444931fddf467d71340891fc697
  | 6, 4 => 0x729aa67d71444e01fddf46a9a25c51f2907f78c1d65c5113cca41fddfa6cd7158d112907f70020958d112907f1a59f47196350d112907f7729aa5c51139c7f1c9e1c6a99f515112907f7851aa58d11290931fddaa445013bcd52907f7879aa67d11354a41fde256a9714ad112907f7895aa68d71498a41fddf47199f5c5113c85877d1aa58d11350a41fde167d1aa5c53b2905e7729aa60571444a41fddf47757158d102907f77d1aa58d112a8a41fde1e6a99f5c4fd2907f77d1b567d71444f2161df46a9714ccf32905e77d1ec6a9713f4a41fddaa67d71340891fc727895aa67d4b444931fddf47198858d112907f7825aa58d56444a41fde256a971445013c85876a9885c5112907f1e1e1e6a99f621112906576a98d58d1124c7f1c9e146a963444a41fc657
  | 6, 5 => 0x7d18858d1129069195df46a988445012906577d1aa58d113987f151e096fdaa58d112907f7002096a9632907f06da107d1aa444d12907f7895aa67d71340891fde256a99f5c4b12907f77e9c667d71444a41fddf46a971404d024c7f77d1c667d11398931fddf46a929444a41fc5c7895aa63563444931fddf471963444a41fc2f7825aa58d112907f151e256a9885c511290677895aa5c51138ca41fddf46a945444a421c7f7895aa5c511344a41fddf46a93344501290657825c65c511404a41fddaa67d714bd112907f7895aa5c5632dca41fddf46a97158cb42907f7755aa5c51139ca41fddf46a965498a41fc5877d1aa5150b404a41fde256a97139cb72907f7825aa65563444a41fdd9f60571444a41fc6977d1f36a9714448e1fde096a963444931fc587
  | 6, 6 => 0x895aa67d71444c4161df4765aa5c5112307f76f1aa58d112907f195daa5c5112908e1fc7877c5aa60571444a41fdc006a9815c51129042682571445012907f1a5e096a963444a41fc4277d1c66a9113cca41fde146a9713cca41fc5e77d1aa621713f4a418ddf46a929415012907f77d1714dd05404a41fddf4759714ed112907f77d163444d52907f1a5daa60571444a41fc637879aa5c5113a8a41fddf44dd29445012907f7825aa5c5012907f179daa5fd7158cfd2907f77d17158cfd2907f1a5df46a971404fd2907f77d1aa5dd71498a41fddbc6a99f444d52907f77d171404b72907f1a5e1e719aa58d112907f7825aa58d112907f161e1e6a9885c5112587f77d1b05c563444a41fddaa6217f58d112906577d1b76a971444e71fddbc6a971444f32907f7
  | 6, 7 => 0x7d1ca6a971444d61fddaa5c5113cca41fc7677d1aa68d712907f12ddf46a9a35c5263c85876a963444d52907f1c9e1e6a9713cca41fc5e7825aa58d112907f01ddaa5c5633f4a41fc7277d171444ec2cca41fddaa60571445062907f7879aa58d11288931fddaa5c5012dca41fc7277d1aa5c4b72cc7f161df4759113cca41fc6577d171404a41a45e161dbc6a963444a424c7f77d1cf6a9712cca41fddf46a963444d024c7f76a98858d1129072195e1e6a9714448e1fc5875c563444ef3b0a41fde096a971444d62907f76a99f444f6380a41fddf46a9775c5112387f785171444f32907f1a5e097d1c658d112907f77d19f444e624c7f1a5df46a9713c8b72cc5877d1c658d112908e1fddf45c5113cca41fc6e78b9c15c563444a41fddf46a971444f32307f7
  | 6, 8 => 0x879aa444a4260931fddf46a971444f23445877d1c6444f3290931fddaa651815c5112907f77d1aa525113cc931fde1e6a9885c511290787899ad67d71444a41fddf46a971479112907f77e9b35c511404a41fddf46a977595112907f77d1aa5c5633c8b7161df46a9885c511290667851aa44501290931fddf47597142d012907f77d1aa5c519444a41fde197d1c658d112907f76a99f444e624c7f1c9df46a911404d42907f76a98d60571444a41fde1e71963444a424c7f787971444f32907f1a5df471963444a42447f7879dd5c563444a41fddf4759113cca424c7f77d1aa58d1134ca41fddc15c563444a41fc7277d1aa61171444a41fde276bd9f5c5112907f7895aa67d35444a4195df4795c658d112907f7895aa67d71444e2161e096a963444a41fc5e7
  | 6, 9 => 0x895aa58d11354a41fddf45c511404cc1fc6977d1aa5c51138c7f161df45c511328a41fc697895aa444e7354a41fde316a971444f32907f7895aa5c5633f4a41fddf4729aa67d713105e77d1aa5c5113447f161df46a971444961fc6377d1aa5c5113cc8a1fddf47197142d012907f7895aa5c5012dca41fddf46a971404b42907f77d1aa3cca41fc65179df46a9712dcad2907f76a9815c511290891fddf45c54f444981fc697811f471963444a41fddf46a97158cb71fc5876a99f444f62907f1d1df46a971404cc1fc5e76a963444e0290931fddf46a9714448e1fc66787963444a41fc69195df46a9714448c1fc5c77d1aa5c53b3cca4179e256a98858d112906577d171404a41fc690a5df4765aa5c53b2905e77d1aa67d713b0b7161c0060571444a41fc076
  | 6, 10 => 0x7d1113cca424c7f1a5d7f5e97158d112907f7895aa67d11398931fddf4799aa5c51121c7f77d1aa404d52907f179df46a99f5c4f22e458774daa67d71444a41fddf47199958d112907f77d1aa58d11290831fde096d59f5c5112907f77d1aa5c5054048c1fddaa621815c5112907f77d1c667d8d444931fddaa67d71444d82907f7879c95c563444a41fde256a9714ed11290677879aa5dd71444a41fddf46a8f3290931fc5e7879aa5c511368a41fddf46a9634a5112907f76a9815c5633e8a41fddfb6a9a35c5112907f77d1aa4a5114048c1fddf45c537445012307f787963444a424c7f1a5e1e6a911404a424c7f76e9aa58d112907f1c9df4444f32907f1a4657825aa58d112907f06ddf47199f5c4b72907f7879aa62168444a41fddf46a945444f32907f7
  | 6, 11 => 0x6a9885c563444a41e1daa444f32907f1c8657895aa67d71444961fde206a98d58d112907f77d1aa5c50c3cca41fddaa5c511404cc1fc7277d1c658d1142ca41fde316a963444a424c7f7825ca6a963444931fddaa5c511328a41fc7277d17158d102907f1a5df4751c658d112907f77d18d5c5112607f1a5df46a99f5c4b91fc5877d1aa67511354a41fddaa5c54f444981fc727001aa605713e8a41fd9f46a99f5c4d02187f781daa58d112907f195daa6057150d112907f77d1aa5c5262907f139df444501354a41fc6977d1aa5c5634cca4179df46217a5c5112906377d1113b0d5344a41fddaa5c5012907f1c82977d1b567d71444e61fddaa5c563440a41fc7877d1c658d4e444a41fddf468d71444f23b05878c5aa58d112907f195df46d5a35c5112907f7
  | 6, 12 => 0x7d1aa5c563400a41fddaa63571444981fc7277d1aa4ed29404a4179df45c53b4dd012905e76a911404d52907f1c9df46a99f498d51fc5877d1aa5dd11290931fddf46a97153d0b21c7f7001aa62171444a41e1a096a9113d8f32907f77d1aa5b9113cca41fddf45c53b444a41a45c76a9113cca424c7f1c9e0b6cd9f5c5112907f76a9815c5112907f0bddf467d8d444931fc6977d1aa67d263c8d5161df46a9713f4f92907f77d1aa595112907f13ddf46a98d5c5112587f75c511404ef3b0a41fde097199f58d112907f77d1aa5dd112907f195df46a9714eca41785c78259f5c5112907f1b1df46a96858d112587f781daa58d11290931fddf45c501340a41fc6977d1d767d71444a41fddaa58d11290931fc7478c1d65c563444a41fdc007d1c658d111fc2f6
  | 6, 13 => 0x7d1cf6a971404a41fddf46a963498931fc5876a9714ed1129072171df46a963444f23545877d1c666171444a41fddf46d5aa58d112907f76a9815c5112908e1fddf46a965444f21fc5877019f5c5112907f1c9dd37199f5c5112907f76a99f6351124c7f1c9df47b9aa58d112907f7895aa444f32907f195df471963444e22907f77d1aa5c5013c8b7161df46ad7158d112907f78259f58d112907f1a5e256a971445013307f7895aa5c511328a41fddde6a9815c5112907f76a971404d02907f1c9df46a911404bb2907f7895aa67d71444ea161df471963575112907f7895aa5c54f444981fddf471963444a41fc0477d1c658d112907f19ddff6a9885c5112907f76f1aa5c51139ca41fde256a971404a41fc297825ca6a963444a41fddf46a911404d32907f7
  | 6, 14 => 0x825aa58d112907f18ddf46a971344b72907f77d1c667d11354a41fddfb6a963444a41fc6577d1aa58d262907f151df475963444a41fc6578bdaa58d11290931fde256a98d5c5112607f77d1aa5c501290801fddaa5c5113bcb32907f77d1c658d113c8a41fde256a911404d52907f77d1aa444d52b4a41fddf46a9113cc9e24c7f77d1aa58d1131ca41fddf46a963444d51fc5877d1ca6a9712dcb31fddf46a971444f82907f77d1aa44501318a41fddf46a9714810b2907f7879aa621713f4a41fde145c563444a41fc697895aa5c5112fca41fde096a99f52d1124c7f7895aa444f3290931fde1e729aa5c5112387f77d1ad5c563444a41fddf45c563444a41fc6e77d1aa5c5634448c1fddf46a971404b71fc5877d1d16a911344a41fddf46d59f444f62907f7
  | 6, 15 => 0x7d1aa5c5633f4961fddf471963444f32907f77d1c665d63444a41fde096a98d58d1124c7f7895aa67d112f0a41fddaa5c52f444f62907f76a971444f32907f1e1e256a9714ed112905c78b1b567d71444a41fddf46a98858d11258657879aa58d56444931fddf46a911404e22906577d1aa5c533404a4179c00825aa58d112904267edaa58d11290931fde2f7199f444f62907f7895aa67d8d444931fddf46d563444a41fc6577d1aa5c5012905e059df46a963444a224c7f77d1aa5951124c7f161df475963444a424c7f77d19f5c5113307f1a5df46a9714ed112906077d1f36a963444931fddf46a971444871fc6076a9815c5113e8a41fddf45bd63444a41fc6977d19f444f62907f1b1e256a971404d02907f76a97158d112907f1d9df46a97158cb02907f7
  | 6, 16 => 0x825aa63563444a41fdc006a963444e02907f67d1aa58d45444a41fde2e7059f5c5112907f77d1aa5c518444a41fddaa67d71444cc1fc7277d1ca6a99f5c4b11fdc007d1c6444f32907f67d1aa5c5634448a1fddf46a9885c5112907877d1aa5c511404a61fddf46a971330b72cc7f76a963444a41fc78195df471963445082907f7825aa58d11418a41fddf46a97158d3b2905e77d1ca6a971444d11fddaa60571444a41fc0b77d1aa5c53b4048c179df46a9654448f1fc5877d1aa595112907f14ddf47b5c658d112907f77d1aa595113c8a4161df471963444a42187f77d1ca6a97158cb71fddf46a9635251124c7f78c1d65c511404a41fdc00879c658d112907f67d1aa595112907f151e096a99f5c4b12907f77d1b558d11290931fddf47757158d112907f7
  | 6, 17 => 0x7d1aa445013c8d5161df46cd7142d012907f77d1c670d63444a41fddf46a9712c4af2907f7825aa58d11290891fdc006a9815c5111fc2f67d1aa5c5633dca41fddf47199f3d8a41fc5e77059f5c5112907f1c9df46a94b444f324c7f77d1aa621112909318ddf47257158d112907f77d1af5c563444a41fddf471963444a41fc6c7879aa58d1124c7f161c0082563444a41fc0767d1aa5c4fd2907f18de096a963444a41fc3477d1d65c4f32907f179df46a8d52dcb32907f77d1aa5dd63444931fddf46a98d6211124c7f77d1aa58d112a4a41fddf46a971444ca1fc5878bdc658d11290931fddaa444ef354d12907f77d1aa68d71444c4161daa68d71444f23bc5877d1aa621112906518ddaa58d11290931fc7877d163444a424c7f1b1daa60571571112907f7
  | 6, 18 => 0x7d1aa5c52639c7f161e096a98858d112907f77edaa67d71498a41fddf46a971404d01fc537815c667d71444a41fdc007d1aa461112907f67d1b86a9713cca41fde296c59f5c5112907f77d1ac5c511404a41fddf46a94c444f32907f77d1aa4a5012907f179df46a911404d51fc5877d1aa5c5632907f12de145c511404a41fc697895aa67d71444cc1fddf46a97158d263c8587879aa58d112907f151df46a9a35c5113885876a99f444e02907f195df46a971498f239c5877d19f444d42907f1a5c007d1aa5dd1124c7f67d1ad5c511404a41fde1e6217a5c5112907f77d171445012907f1b9daa69971444a41fc7477d1aa444f324c7f161df46a97142d013c8587879c667d11290931fde096a99f5c511388587895aa67d714d4a4179e146a971404a41fc5e7
  | 6, 19 => 0x1f458d112907f0119f46a963444931fc6677d1aa5a1633f4a41fddc66a963444a41fc7277d1aa444d5344a41fddf475911404a424c7f775971444f32907f1c9e096a96350d112907f77d19f5c5263c8ec161df46a963444da2906576f9aa5c563444a41fde256a99f5c4fd2907f77d1b567d71498a41fddf46a98d621112906576a971445012907f1d9df46a963354b72907f7879aa5c5012907f179daa60571444a41fc6777d1aa5c5013407f161e096a99f5c5113c85877d1aa5e1713cca41fddaa5c511404e02907f77d1aa5c50f39ca41fddf46a9113cca41fc5477d129445012907f1a5e256a99f62111290657825b367d71444a41fddf46a99f3d8c82907f7001aa58d112907f1d18007d19f5c4ec2dc58687971444a42607f1a5e1e6a9885c5102907f7
  | 6, 20 => 0x7d1c664563444a41fddaa60571444f22907f76a9815c511290941fddf4729aa58d113547f7825aa67d11398931fddf46a9712cca41fc5e77d1aa6351124c8e1fddaa4a511404a41fc727825aa58d112907f0bde2d7019f5c5112907f77d1aa58d1127c931fddf46a967444a41fc7577d1ca6a971404b71fddf46a9494450124c7f767d71444a41fc330c9e1e7d1c658d112907f77d1c6445013cca41fddf45e97158d112587f7001c658d112907f0099f46a971595113c85877d1713cca41fc69179df45c548444a41fc6977d1aa635112387f195daa67d11350a41fc7277199f444f62907f1c9daa67d815c4fa2907f77d1aa635713f4a41fde1e5c511404a41fc6978799f444a424c7f1a5df46a97158cc42905e7895aa5c5113a8a419de1e6a971444a42587f7
  | 6, 21 => 0x7d1aa5d971444a41fdc007d1aa595113c8586879aa5c5102908e1fde096a963444a42387f771963444a424c7f1c9df467d71500a41fc6c77d1aa4d9113cca41fdd71444f32907f1c869767d113d8a41c869195df46a911350d12907f78a1b067d71444a41fde256a99f444d42907f7825de6a963444a41fddaa58d11290721a46577d1aa58d1136ca41fddaa5c4f32907f1c85e76a971521112907f1c9e1e6a968444a41fc65781d7158d112907f1a5df46a9632c4a424c7f77d1aa58d1129065031dbc6a971404a41fc5e76a971445012907f1d1e307599f5c5112907f77d17158d113c8ec161daa67d885c5112907877d1c65c51139ca41fddf47196958d112907f77d1aa5c5042907f1d5df4595112907f1a45877d171444b32907f1a5df46a971445012287f7
  | 6, 22 => 0x7d1aa5c54f404b71fddf471963585112907f76a98158d112907f195df46a971444f33c85877d19f5c5113b0b7161df46a971404a41fc4b76a9815e571444a41fddaa5c53b4e1112905c77d1b35c5113cca41fdd63444a41fc721a46577d171445012307f1a5e256a99f5c4b42907f77d1aa404c72907f179df45c5113ac981fc6977d1aa5c4a41fc4e12ddf471963444a41fc1376a965444a41fc72161daa5c5112cca41fc727879aa5c563444f2161e256a929445012907f77d1aa67d712dc69161df46a918445012907f77d1aa5c5012307f179e1e6cd7158d112907f77d1aa5c50d3cca41fddf46bd71445012907f77d1aa5c50132ca41fddf46a965444a41fc5777d1aa5c5012907f175daa60571444f32907f77d1775c5112907f1a5df46a935444f3290657
  | 6, 23 => 0x7d1c658d112907f009daa5c5113ac981fc727825aa444f3290931fddf46a9714811121c7f7891c667d71444a41fddf4444d5344a41fc6977d1c658d11278931fddf46a963444f2194587001aa605112907f195a2f7959f5c5112907f77d1a35c5113c869161df45e96858d112907f77d1b358d112907f195df46a901354b72907f76a98158d11290931fddf46d19f5c5112907f77d1aa58d1138893161daa5dd71444a41fc7277d19f5c5112907f1b9df47199f444e22906577d16e58d112907f1a5e1e6a9785c5112907f758d11290931fc721a5e037199f5c5112907f77d1aa621633f4a4195c007d1c6444a41fc136895aa5c4f32907f179e256a971521112907f7831f471963444a41fde1f6a965444a41fc587001f46d563444a41fd9f46a963444931fc0d7
  | 6, 24 => 0x83daa67d11350a41fddf4729aa445013547f77d1713b0b72cca41fddf45c53b404a41a45e7879aa67d56444931fddaa67d71444e2290747825aa67d712dca41fddf46a918444a41fc587839aa67d11354a41fddaa60571444a42687f77d1d667d11290931fddf4729aa5c5112fc7f70022f71963444a41fda1e6a97158d112587f77d1ca6a9113cc931fde1e7199f58d112907f77d17158d112907f1addf46a99f444931fc5f7879aa621112907f195df46a963444f224c587001aa60511290931fd9fa6a971444f32907f76a9815c5112907f1a5c007d163444a41fc6c680d9f5c5112907f1b1df46a977444931fc5877d1b358d11290931fddf46a963444e2290547895aa595112907f161e256a971444b32907f76a971445012307f1c9e1e729aa58d1124c7f7
  | 6, 25 => 0x895aa5c5113ac981fddaa67d71498f23bc5877d1c658d56444931fddf46a971481112307f77d1aa444d3344a41fde256a99f444d32907f7825aa58d4e444a41fddf451511404a41fc6976a99f58d11380a41fdc00879aa5c5112587f67d171445013c8ec161e096a963571112907f77d1aa635694448e1fddf46d571445012907f76a911354d12907f1c9dfa6a963444a41fc6577fdaa58d112907f195df46a963531112907f7895aa5dd71444a41fddf46a9714ed113307f77d1c658d112909e1fddf47199f5c5113407f76a9a35c5113c872161e097019f5c5112907f77d1aa5c5113cc961fddf47199f444f32907f7825aa67d8d444931fddf469571444a41fc6c7881aa58d11290931fde1e6a988444a424c7f77d1aa5dd112907f151df46a945404a41fc5e7
  | 6, 26 => 0x7d17158cec2dca41fdd7158d112907f1e06976a971445012907f1e1df45c511404a41fc6c77d171444a41fc69139daa67d11290931fc78785db367d71444a41fddf46a97158cd02247f77d1aa55d11404a41fddaa5c53b404a41c85e7879aa5c5112607f161dd56a99f5c5113c8587002096a9634447f0bd9f46a94f4a5112907f77d1ca6a99f444bc1fde256a99f5c4f22dc5877d1ef6a963444a41fddd65c563444a41fc7278adb35c563444a41fddf46a9775c5112607f77d1aa62171440a41fddf47119f5c5112907f77d1aa58d112587f195dfa6a963444a424c7f77fdaa58d11290931fddf467d712dca41a45877d1aa444c7314a41fddf471963444a42607f7895aa5c5114048c1fddaa5c563444a41fc7377d1aa67d113507f161daa5c511290981fc787
  | 6, 27 => 0x8adcd67d71444a41fddf46a97142d013307f77d1aa53d113cc931fddaa6217f5c5112906377d1aa67d18444a41fddf46217a58d112906577d1aa67d713dca41fddf462171444a41a4637895aa67d714448b1fde256a911354d12907f77f5f46a965444a41fde1e6a99f444931fc5877d1aa5c539444a41fddaa645815c5112907f77199f5c511380a41fddf46a963444e42907f7895aa68d71444f2161df471963559112907f77d1aa67d77444931fddf46a99f5c5263885877d1aa5c5012907f0addaa51511404a41fc7277d171431012907f1a5df45c5113b0d12907f77d1c567d71444a41fddf46a971481113c87f78bdc65c511404a41fddaa5c52f444f32907f77d1c658d11404a41fddf46a9634449624c7f7895aa67d712dc7f161df46a94f5151121c7f7
  | 6, 28 => 0x7d1b558d112907f151df46a90b404d52907f77d1aa5c5112cc7f161e1e6a98d58d1124c7f77d1aa595112907f159df46a971444981fc667895aa5c53b404a4179e256a99f444e22906577d1aa58d112b0931fddf46a90b3cca424c7f7879aa444a424c8e1fddf47519f5c5112906c76a971444a41fc72139df467d1131ca41fc697825aa58d11388a41fde2b7819f5c5112907f77d1aa67d712907f12de1e6a97158cb72907f77edaa58d112907f151df46a971444f22cc5877d1c658d1124c7f161df46a971404c02905e77d17a5c5633f4a41fddf46a9634449623c7f77d1aa53d11404d51fddaa67d63444a41fc7477d1aa5c563444c4161e096a963444a41fc6777d1aa42cf32907f195e1e6a9112908e1fc6576a97158d113c8ef161e256a99f4a5112907f7
  | 6, 29 => 0x7d163444931fc69161df471963444a41fc58781dc667d71444a41fddc667d71444a41fc7477c5aa5c563444a41fddf46a971440a42387f77d1b558d112907f161e146a971440f32907f7001c658d112907f1c99f46a99f444931fc667851aa62171444a41fde096a963444f22907f7001f4719632907f06d9f46a9775c5113c85877d1c05c5113cca41fddf46a98d444f324c7f76f5aa67d71444a41fddbe6a99f5c5112907f76a9885c5112907218de256a945445012907f77d1aa671712dca41fddaa60571444a41fc1378bdf471963444a41fddf471963444a41fc5477d1d65c5012907f179dfb6a963444a41fc58767d71444e02907f1a5df46a9714811124c7f76a9635591124c7f1c9e146a9714cd112907f77d1aa58d36444a41fddf46a9713ccb72907f7
  | 6, 30 => 0x825aa58d113cca41fddf46a911344a424c7f77d19f5c511388a41b1df46ddaa595112907f77d1aa5e171404a41fddf4729aa5c5113a86777d1e351511404a41fddf458d112907f1a45477d1aa58cb7290931fddf46a99f5c5111604976a98f60571444a41fddf46a945511112907f77d1aa5c511404f2181df4635714448e1fc697895aa5c5112907f139df46a97153d112307f77d1c658d112907f109e1e6a9714cd112907f76a9714e105404a41fddf46a911344a41fc6577d1aa5c5112607f181df46a9714ed0b2905c7879f46a971444961fde097059f5c5112907f76a99f444c72907f1c9df46a920461112907f77d1c65c5012907f179df46a9632dca41fc6576a9384a511404a41fdd714e137445012907f7825aa67d11354a41fddaa67d71444bd2907f7
  | 6, 31 => 0x7d1aa68d71498f21fddaa5c4ef2dcb32907f77d163444ec354a41fde1e6a963440a41fc657729aa67d712dc7f1c9df46a9775c5112587f7825c66a963444a41fddf46b9aa5c5012907f7825aa58d11290901fddf471963444a41fc5e7002096a9113cca41fda216cd9f5c5112907f77d1aa58d1f2907f151e256a99f5c5112307f700163444a41c8691959f45c5013b0b72907f77d1cb67d71444a41fddf46a9113c8d5344587895aa67d113c8d5161daa58d1124c7f1c85877b1aa60571444a41fddf46a971404b12907f767d71444a41fc741a5e256a9885c511290637825aa58d11290861fddf467d45444a41fc6977d1aa5c501320a41fddf470163444a424c7f775971445012907f1c9e2b6cd71445012907f77d1c65c511358a41fde1e6a971440f32907f7
  | 6, 32 => 0x88db367d71444a41fddf46a97153d3b2905e77d1aa5c54f21c7f179df46a9712d8b32907f76a99f515112907f1c9df46a933444f3290657879aa62163444a4195daa5c563444f02907f7755aa67d712dca41fde1e6a963440a424c7f77d1aa4a527444a41fddf476daa5c5012907f77d1aa67cf6340931fddaa5c511404f23bc587879aa67d71444f2161c007d19f5c4b71a45867d1b567d63444a41fddf46a9714d4f32905e78a9b267d71444a41fddf478d71445012907f7879b367d71444a41fddf46a99f5c5263a85876a963444a41fc72151df46a9713cca41fc297825c667d113d8a41fddaa635714448e1fc7277d1aa5c511408f2161df46a97158d112947f77d1aa444d53447f161e256a99f444c72907f771971445012907f1c9e256a99f444d51fc587
  | 6, 33 => 0x7d1ca6a99f5c4b41fddaa60571445012907f76a9714e1114048c1fddaa5c5633bcb72907f76a99f60511290931fddf46a971445013885877d19f58d112907f1b1e096a963444a42687f77d1aa5c4fd3cca41fddf471963444a41fc1b77d1aa68d71498931fddf46a97153d113007f78259f444f62907f1a5dfb7199f5c5112907f70021e6a988444a41959f4771aa5c5012907f7879ca6a971444981fddfb6d59f5c5112907f77d1b76a99f5c4b71fde096a963444a41fc697895aa58d1124c7f161df46a963444a42087f77d1aa621113cca4195df45c54f444871fc697879aa58d11354a41fde096a99f3d8a41fc5e76a99f605112907f195e1e6a97158cfd2907f7839aa444d5344a41fddf467d712907f1a44b77d19f5c5263c869161daa60571444a42607f7
  | 6, 34 => 0x7d1ec6a971444961fdc0060571444a41fc696895aa67d45444a41fddf46a9633f4a41fc6577d1aa5c5202907f179daa67d712907f1c84b76a99f5c556444e01fddf46a9713ccd02907f76a99f5c5263c872161e146a9714ed112907f76f1aa67d71444f2161df46a971444f21604e76a97158d2f444a41fde0971963444a424c7f7879ca6a99f444931fddf467d71444a41fc6a77d1aa5c4b72cca41fde256a963444a41fc547895aa67d714eca4179daa60571559112907f77d1aa5c563444ea161daa5c5113bcd12907f75c511404a41c869195d9f444a424c721a4657895aa635714448e1fde2f7199f58d112907f70021e6a9713f4a41fda057019f5c5112907f77d1c658d112907f1c9e2f67d71444a41fc6c77d1aa444f3354a41fdd815c563444a41fc697
  | 6, 35 => 0x7d1e367d45444a41fde187199f5c5112907f77d1c6444f63cca41fde256a971444d62907f77d1aa58d11290921fddf46e9aa444f32907f782563444a424c7f1a5e1e6a9714ed112907f77d1aa5c54f444ea1fddf470563444a424c7f77d1aa5c565498a41fddf4729aa5c5112cc7f7851aa444f32907f195df46a911404cc3187f7825aa445013cca41fde1e62171444a41fc697879dd5c563440a41fddf46a9633f4a424c7f77d1aa5c513444a41fde1e6e9aa58d112907f76a99560571444a41fddf47359f5c51126c7f7001aa5c52f444a41fd9f45c520444a41fc6977d1c158d112907f195df4745aa58d112907f77d1aa58d4f444931fde1e6a99f5c5112587f77199f5c5112907f1eddaa5c54f444871fc7277d19f5c5112907f1addf45c563444f21a4587
  | 6, 36 => 0x879aa444f32907f195df46a971444f23a0587729aa67d113547f1c9e316a9885c5112907f7895aa5c54f444871fddf46d59f5c51f2907f77d19f5c5112dc69161daa5c520444a41fc727825aa5c51139ca41fddf46a971445013005877d1c667d0b3d8a41fddd667d71444a41fc7277d111404ec354a41fde256a99f5c4a41fc4b7825aa5a563444a41fddf46a963444e524c7f76e1aa5c5012907f1c9daa60571444a41fc587895aa67d71498f2161df46a99f444c71fc5877e97158d112907f1a5dff5c563444a41fc6976a97158d113c872161e096a99158d112907f76a9714ed38404a4179df46a911404e624c7f7851aa444f3290931fddf47597142cf32907f77edaa67d7147ca41fddbf6a9815c5112907f7001aa605712907f06d9b35c563444a41fc727
  | 6, 37 => 0x7d1aa595262907f67d1aa68d712dc7f161df478d9f5c5112907f7895aa67d71310a4179d71404a41fc721a45e77d1aa621714449618ddf46a9735c5112907f7879aa444f3290931fddaa5c563440a42887f7755aa67d11354a41fddf46a971444e81fc5877d1aa354d12dca41fde256a99f354b72907f76d59f5c5112907f1c9df46a92942d012907f77d19f5c4891a45e161df46a9a35c4f22dc5876a97f5c563444961fddf45c563444961fc6977d1aa5c511404961fddf46a9714ed112907776a9815c5112907f109d9f5c5112907f1e06977d1ca6a99f444d31fddaa67d71444e01fc587859f46a929444a41fddf46a963444bc2907f7
  | 7, 0 => 0x1f46c99f5c5112904277d1aa67d11354a41fc238001f46a9712907f1781e7001aa67ca41fc1b03c0277d1aa4ed29445012907f87e9aa5c563444a41fc428001f46a99f444d51fc2f77d1aa5c51139cd52907f87d1aa67d714449f2607f8001f46cd71444a4108087001f46a963444a41fc3477d1aa67d712dca424c7f87d1aa5c5112dcb32907f87d1aa68d71444891fc588001f46a971444f31fc2f76a99f6057158d112907f86a99f5c5112907f1c85b8879f46a971444a42387f87d1aa5c511404cc2907f8001f46a99f5c5111602177d1c667d71444a41fc428879aa67d8d5c5112907f87d1aa5c511404981fc5887d1aa67d11290931fc6380021e6a97158d102907f7001f46a99f5c5113105877d1aa5c53b444a41fc5c87d1aa5c563444a41fc758811f46a963444a424c7f8001aa67d71444f23bc5877d1aa67d71444ea290588001aa67d71444721082f7
  | 7, 1 => 0x1f46a963444931fc2f77d1aa67d11354a41fc678001f46a97158ca41081b76a99f5c5112907f1c85487d1aa67d71444a41fc508001aa67d714447f0bc017879aa67d885c5112907f87d1aa67d6f444f62907f87d1aa5c570445012907f8831f46cd9f5c5112907f8001f46a99f444420bc0f77d1aa67d71444e71fc5886a97158d112907f1c86387d1aa67d71481112907f87d1c667d71444a41fc5e87d1aa67d7147ca41fc548001f46a9634447f1942f77d1aa67d71444f622c7f87d1aa67d7158d113c8588001aa67d815c5112907f76a99f5c51124c7f1c8588001f46a99f4d5112906577d1aa67d71444f239c588001f46a99f5c5113885877d1b367d7158d112907f8825aa67d71444a42187f87d1aa5c53b415012907f8879aa67d71444a42247f8851aa67d71444f62907f87d1c067d71444a424c7f87d1c067d71444a42187f800000825aa58d112907f6
  | 7, 2 => 0x2096a971445012907f7001f47057158d112907f77d1aa67d71444a42087f8001f46a963444d52907f77d1aa67d71444b12907f87d1aa5c511404a41fc3487d1aa5c563290891fc5e87e9aa67d7158d112907f8001f46a91139cd52907f78adf46cd9f5c5112907f8001f46a97158cfd2907f77d1aa58d112907f19c658001aa5c5112907f1c81e77d1aa67d71444c82907f87d1aa67d71444a41fc1c87d1aa67d71469112907f8879aa5c563444f22907f8001f46a971404b72907f77d1aa67d71444a41fc3b87d1aa63571445012907f87d1aa67d785c5112907f8001f46a98858d11290657825aa67d63444a424c7f8001fa6a971444a41080877d1aa5c563444b72907f86a99f5c54b444a41fc7286a99f5c5112907f1c85387d1aa5c51139cb72907f86a99f5c5113c8a41c8588001aa5c563444a41c84277d1aa5c563444a42147f87d1aa5c511404a41fc458
  | 7, 3 => 0x1f46a99f5c5112587f77d1aa5c53b445012307f8001aa67d712dca41fc0277d1aa5c511404a41fc7587d1aa5c5012907f1781e87d1aa67d11350a41fc678001aa5c563444a41fc0177d1aa58d113c8a41fc6586a9885fd7158d112907f8001f46a99f5c4a41fc5a77d1aa62171445012907f8879aa5c563445102907f86a99f5c5012907f1c85e8825c667d71444a424c7f87d1aa5c563444a41fc2586a98d5c563444a41fc728001aa5c5634447f0bc0277d1aa58d11388a424c7f87d1aa67d7158d112587f87d1aa5c533445012907f8002146a971444f32907f7001f46a99f444e624c7f7879aa67d71444a41fc2f87d1aa67d71444f21604f87d1aa5c511404a41fc1687d1aa68d71498a41fc5887d1b35c511404a41fc428001f46a9714ed112906777d1aa58d11290931fc6787d1aa5c563444fe2907f8001f46a971444a41fc2077d1aa5c5113ccf22907f8
  | 7, 4 => 0x7d1aa67d71445013c85887d1aa67d71444a42487f86a9885c563444a41fc728001aa67d713bcb72907f77d1aa58d113cca41fc6587d1b367d71445012907f87d1aa68971444a41fc5487d1aa5c563444a41fc2987d1c167d71444a424c7f8001f46cd9f5c5111082f78adb367d71444a41fc428001f46bd9f5c5112904277d1aa5c511404d52907f87d1aa67d712dcb32907f87d1aa67d11354a424c7f87e9aa5c511404a41fc4287d1aa67d71435012907f87d1aa68571444a41fc5387d1aa5c5113cca42187f87d1aa67d71444f2260588001f76a99f5c5112904270021e6a971444f32907f77d1aa58d113c8a424c7f87d1aa5c5113cca41fc1f87d1aa5c54f404a41fc5e86a97158d11290891fc7287d1b367d71444a42607f8001f46a971404a41784277d1aa67d7153d1124c7f87d1aa67d11354a41fc658001f46a9112907f0780f77d1aa5c5634ed112907f8
  | 7, 5 => 0x7d1aa67d7158cb72907f8001f46a9113cca424c7f77d1aa67d71340891fc5e87d1aa67d7139cb72907f87d1aa67d71444ae2907f87d1aa5c563444fd2907f86a97153d11404a41fc7287d1aa67d71498a41fc5587d1aa67d71444a41fc2787d1aa5c563444a41fc0987d1aa67d112908e1fc658001aa5c511404a41c84277d1aa67d71444bc2907f87d1aa58d11290932187f87d1aa5c511404a42147f80021e6a963444a424c7f77e9aa67d71444a42607f8001f46a9113cca41fc657001aa5c5111fc720bc0876a971445012907f1c81e8001f46a971445013307f7001f46a9711fc2f06c0877d1aa58d113cca424c7f8001f46a971444ca2907f77d1aa67d71444a41fc2d8001f46a99f5c5113a8587001f46a97153d112607f76a99f5c5112b0a41fc7280021e6a963444a41fc6577d1aa67d71444a41fc108835f46a99f5c4b72907f8001f46a971404a41fc297
  | 7, 6 => 0x6a99f5c5113bcd52907f8001aa67d712904206c0277d1aa5c563444a41fc218001f46a9111fc2f03c087001aa67d71444f21c85877d1b367d71444a41fc588001f46a971404d02907f7001f46a99f5c4f21601b77d1aa5c563444c42907f8879aa5c563444a42887f86a97158d113c8ef2907f8001b367d71444a41fc7277d1aa67d71444f2160538001f46cd9f5c4a41fc1b7851f46a971444f32907f87d1aa67cf62907f1945e8001f46c59f5c5112907f77d1aa5c563444d02907f8855f46a971444f32907f87d1aa67d71444f2160548001f46cd7158d11290427001f46a97158d102907f7001f46a98d5c5112607f77d1aa67d8d58d1124c7f8001f46a911404d52907f77d1c667d113d8a424c7f86a97158d112907f1c82f8001f46a9714447f0bc1377e9aa67d71445012907f8001f46a971444e71fc2f7001fa6a99f5c5111082f7001f46a971444bf2907f7
  | 7, 7 => 0x7d1aa5c563444eb2907f87d1aa67d71434a41fc5e8815aa67d71444a424c7f8001fa6a97158d11290427815aa67d71444a42187f87d1aa5c549444f32907f8001f96a99f5c5112904277d1aa67d71444a41fc288001aa67d11354a41fc027879f46a971444f32907f8879aa67d7158d102907f87d1aa5c511404a41fc778001aa5c5113cca41fc0276a99f5c511398a41fc728001f47199f5c5112904277d1aa67d71444a41fc1686a97158d112908e1fc7287d1aa5d17158d112907f8001f46a99f444bc2907f76a99f5c5112907f1c83687d1aa67d71444ea260588001aa5c511404a41fc0177d1aa67d71444ac2607f8001f46a9714ed112905c77d1aa67d71430a42247f8001f46a911404a41080f77d1aa67cf6290931fc5e87d1aa5c511404a41fc258001f47019f5c5112907f77d1aa5c5113c8b32907f8001f46a99f6351124c7f7001aa5c5114047f0bc027
  | 7, 8 => 0x879f46a963444a424c7f87d1aa445013cca424c7f87d1aa67d712dca42607f8002146a97158d112907f7001aa58d11290931fc0277d1aa67d6e444f62907f8001aa67d113bcd52907f76a99f444f6290931fc7287d1aa44501290931fc6587d1aa67d71444f2178588001aa67d112904203c027001aa67ca41fc7206c0f77d1aa68d71444a41fc4f87d1aa67d712dca41fc2487d1b367d71444a41fc5e8879f46a963444a41fc6587d1aa67d71444a41fc6487d1aa445013cca41fc658001f46a99f444f21600f77d1aa67d71310a42245e8001aa58d112907f1940277e9aa67d71444a41fc5887d1aa5c5012907f1782f86a99f5c5113bcb72907f8002096a99f58d112907f7001f46cd9f444a41fc0f77d1aa67d71444c12907f86a99f444f62907f1c86587d1aa67d71444a42107f87d1aa67d71430f62907f80021e6a99f5c5111fc2f7001fa6a99f5c4a41fc1b7
  | 7, 9 => 0x7d1aa67d63444d52907f87d1aa68d71444f21fc5886a971445012907f1c82f80021e6a971444a41fc1376a99f5c5112907f1c84487d1aa5c51139ca424c7f87d1aa67d1139cd52907f87d1aa5c563445102907f87d1aa67d7158cfd2907f87d1aa5a563444a424c7f86a99f5c5112907f1c81e8001f46a99f5c5113307f7001fa6a99f444a41fc0f77d1c667d71444a42247f87d1aa67d71404b72907f8001f46a96f58d112907f7002097199f5c5112907f76a99f5c5112907f1c86387d1aa444f2354d12907f86a99f5c5112607f1c85887d1aa67d71444a41fc1d87d1b367d71444ac2907f87d1aa5c563444a41fc0a8825aa67d71444a42607f87d1aa67d8858d11290658001f46a99f5c5352905e77d1c667d71444a41fc3487d1aa5c51139ca41fc6587d1aa67d714d5112905b87d1aa5c563444891fc5887d1aa67d71444a41fc4387d1aa67d71444a41fc378
  | 7, 10 => 0x7d1aa5c511404a42307f8825aa67d71444931fc588001f46a97158c7f0bc1b7831f46a963444a41fc6587d1aa67d6f444a41fc6587d1aa58d11290931fc1387d1aa6417158d112907f87e9aa67d71444ac2907f87d1aa5c53b404a41fc5e87d1aa67d71444fe2907f87d1aa67d71451112907f8001f47059f5c5112907f7001f46a971444ea2906777d1aa67d71444d42907f87d1aa5c511404a41fc2187d1aa67d71444aa2907f8001aa5c5112907f04c127001f46a99f5c4fd2907f77d1aa58d112907f1941387d1aa5c563444a41fc3886a971445013c8ef2907f8001f46a971444a41fc1a7879aa67d71444f22907f8831f46a971444f32907f87d1aa5c511404a41fc2c8825aa67d71445012907f8001f46a971444a41081e7001f46a99f621112906576a99f5c54f444a41fc728001f46cd71445012904277d1d667d71444f62907f87e9aa67d71444a41fc5e8
  | 7, 11 => 0x1f475971444f32907f77d1aa67d71444e61fc5487d1aa68d71444f2290588002096a99f5c4a41fc1b77d1aa5c511328a41fc5e87d1aa68d71444a41fc5486a99f5c5112907f1c83487d1aa67d11388a424c6587d1aa5c55a445012907f87d1aa67d712dca41fc5887d1c667d71444a41fc2f8825aa67d71444a41fc5487d1aa5c563498a41fc5887d1aa5c563444ea2907f87d1aa5c511404eb2907f80022b6cd9f5c511290427001f46a911290931fc137001aa67d712dca41fc727831f46a963444a424c7f8001b367d71444a41080277d1aa5c56f445012907f8001fa6a97144501290427811f46a971404a41fc5e87d1aa6217158d112587f86a99f63571444a41fc7287d1aa5c511404e22907f87d1aa67d71444f52907f87d1aa68d71444931fc5887d1aa5c529445012907f8001aa5c5634447f1c82f7001f46a9112907f1941376a99f5c5112907f1c8458
  | 7, 12 => 0x825f47199f5c5112907f87d1aa67d11290861fc6587d1aa5c501290871fc5e87d1aa5c5633cca41fc5e87d1c667d71444a42387f8001f46a929445012907f77d1aa62171444a41fc6387d1aa5c563444a42887f87d1aa5c565444a41fc5887d1aa67d11354a42607f80021e6a971444a42607f77d1aa5d57158d112907f8879aa67d63444a424c7f87d1aa67d113cca41fc658001f471971444a41fc087825aa67d71444a41fc428001fa6cd9f5c5112907f77d1aa67d71444e61fc5887d1aa5c5634448e1fc588002146a971445012907f76a9714ed11404a41fc7287d1aa5c515445012907f8859f46a971404a41fc5e8001f46a99f444d42907f7001f47199f444f62907f7879aa67d63444a41fc658001aa5c4a41fc1b020027825aa67d71444a41fc5887d1aa67d71444a422c7f86a97158d112907f1c86787d1aa67d71404a41fc2987d1aa68d71444a41fc538
  | 7, 13 => 0x7d1aa67d71444fd2907f87d1aa67d113d8931fc5887d1aa5c511404a41fc3f86a99f5c511354a41fc7287d1aa67d71444f42907f87d1aa5c52b444f62907f87d1aa67d7158d102907f8001f46a9713cca41fc5e7001f46a971521112907f77d1aa5c511404c02907f8001f46a971404a41fc4777d1aa5c5113cca41fc5b87d1aa67d11404d52907f80021e6a971445012907f77d1aa5c563525112907f80021e6a99f444a424c7f77d1aa5c501340a41fc5e87d1aa67d4b444f624c7f86a97158d113c8a41fc7287d1aa58d11290981fc6587d1aa67d712dca41fc5e87d1aa5c511404a41fc1a87d1aa67d71444d024c7f87d1aa5c563444a41fc4787d1aa67d714449f2247f87d1aa67d113cca424c7f8001f46a9714047f1782f7001aa5c5112907f04c027001f46a99f5c4b42907f7001f46a99f2dca41fc0f7001f46a971444420bc087001aa5c51139ca41fc027
  | 7, 14 => 0x879aa5c563444a41fc5886a99f5c511380a424c7f8002076a97158d112907f7001aa5c5114047f1c82f77d1aa5dd7158d112907f8001aa67d71290721081b77d1aa5c563444da2907f87d1aa635885c5112907f80021e6a97158ca41fc1b77d1aa58d11404a424c7f87d1aa6216858d112907f86a97144501290871fc728001f46a965444a41fc5876a97158d113cca41fc728001f46a971444b32907f77d1b367d715a9112907f87d1aa67d113d8a41fc5487d1aa58d112907f1945b87d1aa67d71444a41fc2387d1aa5c5012907f19c5e87d1aa5c563444a41fc3c8001aa5c5113bce72907f77d1aa58d11404a41fc658001f471963444a424c7f77d1aa67d71404d02907f87d1aa5c511404a41fc388001f46c19f5c5112907f77d1aa58d112909824c7f87d1aa67d71444d32907f8001aa444a41fc0f0200277d1aa67d71444a41fc4d8825aa67d71444a41fc5e8
  | 7, 15 => 0x7d1aa69d71444a41fc7587d1aa67d71444a420c7f87d1aa67d71498a41fc4f8841f46a99f444d52907f87d1aa58d112907f194548001f46a99f444d32907f77d1aa67d11354a41fc5887d1aa67d714a5112907f87d1aa5c5013c8a41fc5e8001aa67d11354a41fc727001f46a9775c5112907f77d1c667d11290931fc6586a99f5c4a42247f1c85e8879aa5c563444a41fc4287d1aa5c5113cca41fc5886a99f5c5112908e1fc7287d1aa67d71444a42307f8001f46a99f354a41fc1b77d1aa67d712d0a42607f87d1aa67d745c5112907f87d1aa5c511354d12907f87d1aa5c511404ea2907f8001aa5c5113cca41fc7276a971444a42607f1c86787d1aa5c563444a41fc0e87d1aa5c54b444f32907f86a99f5c5112907f0d03387d1aa67d71444c42245887d1aa67d71444a41fc4886a99f5c5112dca41fc7287d1aa67d71444a41fc2a8811f47199f5c5112907f8
  | 7, 16 => 0x7d1aa5c563444a41fc668879aa5c563444a41fc5e87d1aa67d71444b42907f8001f46a963290931fc1b7001aa67d712907f06c0176a99f5c4f62907f1c85e87d1aa67d71444cc1fc5e87d1aa5c5012907f1945e8001aa67d11290721080f76a99f5c5112907f1c82587d1aa5c563444a41fc0c8001f46a9114047f0bc0f77d1d47199f5c5112907f8001f46a99f2904206c0f7001f46a99f5c4f22dc587001f66a99f5c5112904277d1aa67d71444a72907f87d1aa58d112907f1945887d1aa58d11290931fc548001aa67d711fc2f06c0277d1aa5c517445012907f8001aa58d112907f1c86577e9f46cd9f5c5112907f8001f46a99f444a41fc2377d1c65c511404a424c7f8001f46a971445012307f7001f46a9632907f1941b77f5f46a99f5c5113c85887d1aa5c5113cca41fc4286a971445012907f1c8678001f46a971444eb2607f7001f46a971444a41fc0e7
  | 7, 17 => 0x7d1aa67d71444a41fc3e8001f46a99f4a5112907f77d1aa67d11354a41fc5e87d1aa58d11290931fc4287d1aa5c563444a41fc4f87d1aa5c563444a427c7f87d1aa5c549445012907f8001f46a99f5c51122c7f76a971445013c8a41fc7287d1aa67d71434f62907f87d1aa67d71498f21fc588001f46a911354d12907f77d1aa67d71444a41fc398001f46a9a35c5113c85877d1aa5c535444f32907f87d1aa67d35444f62906587d1aa67d6f58d112907f87d1aa5c501290931fc5e87d1aa67d71444f22245887d1aa67d71455112907f87d1aa58d11290931fc58881daa67d71444a424c7f87d1aa58d112907f1944286a99f5c511290931fc748879aa5c563444a41fc7887d1aa5c545445012907f8001f46a99f5c4b71fc587001f47199f5c5111fc2f7001f46a96e58d112907f77d1aa5c5013cca41fc5e87d1b367d71444a42247f8001aa58d11290931fc727
  | 7, 18 => 0x1f46a945445012907f77d1aa67d71444f23545887d1aa58d11290931fc5e87d1aa67d71444a41fc1986a971445013cca41fc7287d1c667d71444e22907f8001aa67d112907f03c0177e9aa67d71444a42247f87d1aa6217158cfd2907f8001aa5c5632907f06c0276a971445012907f1c8658001f46a9714ed012905e76a99f444a424c7f1c86587d1aa67d1134ca42607f8001f46a99f444e22906577d1aa58d112907f1945e8001aa67d111fc2f03c0277d1aa67d71444a41fc468001f47597158d112907f77d1c667d71444a41fc0487d1c667d71444a41fc6787d1aa67d71444f63c85887d1aa5c511358a424c7f87d1aa67d71444a42207f87d1aa67d71444a41fc1a87d1b367d71444f62907f86a99f5c5112907f1c82987d1aa67d71444a42047f87d1aa5c54f4ed112907f86a9a35c5112907f1c85887d1aa67d71290871fc5e87d1aa63571444a42387f8
  | 7, 19 => 0x6a99f5c511340a41fc728001aa5c563444a41fc7877d1aa5c5634450c2907f8001f46a971444a41fc4e7001f46a9714447f0bc1e7001b367d71444a41c8427001f46a99f5c4b72904277edaa67d71444a41fc658001f46cd9f5c4a41081b77d1aa67d71498f2290588001f46c59f5c5112904277d1b367d71445072907f8801f46a963444a41fc6587d1aa67d71498a41fc5487e9aa67d71444f62907f87d1c667d71444f22907f87d1aa67d71444b22907f87d1aa67d71444a41fc518851aa5c5113d8f32907f86a99f5c511290871fc7287d1aa67d71444c72907f8001f46a97158d111082f77d1aa67d71444d51fc5887d1b367d71444a41fc2f8825aa67d113d8a424c7f87d1aa5c5012907f1785c87d1aa5c56e445012907f87d1aa5c563444f21fc5887d1aa67d6e444a424c7f86a97144501290931fc7287d1aa67d71444a41fc3a87d1aa67d71498931fc588
  | 7, 20 => 0x7d1b567d71444a424c7f86a97158d112907f1c81387d1aa67d29445012907f8000007d1c658d112907f66a971445012907f1c85c8001aa5c5012907f178027001f46a99f444f23545877d1aa6317158d112907f87d1aa67d712dcae2907f87e9aa67d71444a41fc2f87d1c667d975c5112907f86a9714ed38445012907f8001aa5c511290420200276a99f5c5112907f1c85587d1aa67d71444a41fc2687d1aa67d71444b71fc588001aa5c4a41fc7206c087001f46a9885c511290637001f46c99f5c5112907f77d1aa67d71444ac2247f8001f46a971444f21600877d1aa5c505404a41fc5e8002096a99f5c5112904277edaa67d71444a424c7f87d1b567d71444a41fc658001f46cd71444a41fc0877d1aa5c511404871fc588001f46a971431012907f77d1aa67d71444f22dc5887d1aa5c563444a41fc0d87d1aa5c54f444a421c7f86a99f5c5112907f1c82c8
  | 7, 21 => 0x7d1aa67d713cca41fc5e8001aa5c5112907f1c81376a99f5c5113aca41fc7287d1aa5c511404a41fc4f8001aa5c51139ca41fc727001f46cd9f444a41080f77d1aa5c511404a427c7f8001f46a9712907f06c1377d1aa67d755c5112907f87d1aa5c5112fca42247f87d1aa67d71444a41fc178001f46a97139ca41fc1b77d1c667d71445082907f87d1aa5c563444a41fc5387d1aa67d71444a41fc5f87d1aa5c563444f2290588001fa6a99f5c4a41081b7001f46a99f444c72907f7001f46a99f444d51fc5877d1aa5dd71444a41fc5887d1aa67d71444b52907f87d1aa67d71444a42007f87d1aa5c5112907f13c4e87d1aa67d712247f1785887d1aa67d714448e1fc5887d1aa67d7145d112907f8001f46b59f5c5112907f77d1c667d71444a42187f8001f46a99f5c5112307f77d1aa5c511404a41fc1487d1aa5c5112607f19c5887d1aa5c5012907f178478
  | 7, 22 => 0x7d1aa5c511404f21fc588001f46a971444a41fc5977d1aa67d112f0a42247f8001f471971445012907f76a99f5c5112247f1c8588825aa67d71444a42247f87d1aa67d71459112907f87d1c067d71444a42247f87d1c667d71444a41fc6c87d1aa444f63cca424c7f8825aa67d71444a41fc348001f46a963444931fc587001aa444a41fc7203c087001f46a8a41fc1b03c0877d1aa67d71444a92907f88bdc667d71444a424c7f87d1aa67d712dca42247f8001f475971445012907f76a99f5c5113bce72907f87d1c667d63444a424c7f87f5f46a9a35c5112907f87d1aa5c511404a41fc608001f86a99f5c5112904277d1aa5c4f22dcb32907f87d1aa58d11398a41fc6587d19f5c511290931fc6c87d1aa444f63cca41fc6587d1aa67d71290861fc5e8001fa6a971444a41fc087001aa67d71444e02907f77d1aa67d71515112907f87d1aa5c51139ca41fc588
  | 7, 23 => 0x7d1aa5c5113c8d12907f87d1aa67d1124c7f194588001f46a971444f3290427879aa67d71444a41fc588831f46a971404a41fc5e87d1aa67d11290931fc5b87d1c067d71444f62907f87d1aa5c563444a41fc7886a99f5c511290861fc7287d1aa5c5633c8b72907f8001aa67d71444a41fc7477d1aa68171444a41fc1f87d1aa67d775c5112907f8001f46a99f515112907f76a99f5c5112907f1c81f80021e6a99f5c4a41fc1b77d1aa5c51139ca41fc5e87d1aa5c511408a41fc5887d1aa5c563444a42587f8001f46a971444a41fc2276a99f5c5113cca41fc728001f46a99f5c4a41fc247001f46a971445011082f70021e6a97158d112904277d1aa67d71444a41fc3587d1aa67d713d8b72907f8001f46a91139ca41fc0f7001f46a963444a41fc5477d1aa5c563404a41fc5e8001f46a99f5c53b2905e7001fa6a99f444a41080f7001f46a98d5c5112387f7
  | 7, 24 => 0x7d1aa5c51138ca41fc658001aa67d71444420bc027001aa67d711fc720bc1b7879aa6357158d112907f87d1aa67d6e58d112907f87d1aa58d11290931fc6387d1aa67d71444ab2907f86a97158d11404a41fc7286a99f58d11290931fc7287d1aa5c54c445012907f8001f46a971444d62907f7001f46a963444a41944277d1aa5c563444ac2907f86a99f5c5112907f1c8318001c667d71444a41fc027001f46cd9f5c5111fc2f7001f46bd9f5c5112907f77d1aa5c511404931fc5886a99f5c5112907f1c82e8879aa67d71444a41fc4287d1aa58d112907f194638001f467d71444a41fc0477d1aa67d71444a41fc4086a99f58d112907f1c86587d1aa5c511404a42807f87d1aa67d71445012307f8001aa445012907f03c0276a97158d11290981fc728001f46a99f444d52904277d1aa67d71444a41fc0e87d1aa67d71354b72907f87d1aa5c54f444f32907f8
  | 7, 25 => 0x7d1aa67d712c4a424c7f87d1aa67d71444f21605587d1b367d71444a41fc678002096a99f444f62907f7879aa5c563444a42247f87d1aa67d71444a41fc3d87d1aa5c511404a41fc188001f46a9712dca41fc087001aa5c563444a41fc0076a99f5c5262907f1c85887d1aa67d71444a41fc668879aa67d71444a41fc5e86a99f5c5112907f1c85c87d1aa67d71444d01fc5887d1aa63571444f32907f87d1aa5c5112907f1604e8001f46a97153d1121c7f77d1aa67d11354d12907f87d1aa5c511404f22905887d1aa67d71444a41fc0c8001f46a963444a424c427001aa67d71444a41080177d1aa5c511404a41fc5487d1aa67d71444a41fc118001f46a99f5c4a41fc4b7001f46a99f5c5263c85877d1aa67d71444d01fc538825aa67d71444a41fc2f87d1aa5a163444a41fc6587d1aa67d11354ae2907f87d1aa67d714449f24c7f87d1aa67d71444871fc588
  | 7, 26 => 0x7d1aa67d71444a41fc6087d1aa67d45445012907f8859f46a9714ed112907f8001f46a97158d113c8587001aa67d111fc720bc0f7000006a9815c5112907f67d1aa67d71444a41fc308001f46a971444f239c587001f46a99f1fc2f06c0f77d1aa5c533444f32907f8001f46cd7158d112907f7879aa6217158d112907f87d1aa67d11354a42247f87d1aa67d712907f13c4b87d1aa67d71529112907f87d1aa67d71444a41fc528825aa67d71444a42387f87199f5c511290931fc7287d1aa5c501290981fc5e87d1aa67d714ed012905e87d1aa63563444a41fc658001fa6cd9f5c511290427001f46a99f5c4c42905e77d1aa67d714d4f62905e8002096a971444a41fc087001fa6a99f5c5111fc2f77d1aa67d713d8a41fc2987d1aa58d112907f1944587d1aa67d71444db2907f87d1aa67d71444f219c588001f46a99f354b72907f7001aa6057158d112907f7
  | 7, 27 => 0x7d1aa67d71444e224c588001f46c19f5c5112904277d1aa5c536445012907f87d1aa67d71444c42905386a97158d112907f1c84287d1aa58d11290932247f87d1aa5c5013c8b72907f8002096a963444a424c7f77d1aa67d113d8d52907f8831f47199f5c5112907f8001f46d59f5c5112907f77f9f46a971404a41fc5e8001aa5c5112907f0780277d1aa5c5012907f1785b86a99f5c5112907f1c84787d1aa58d11290931fc3480021e6a9885c5112907f77e9aa67d71444a41fc6787d1aa5c563444a41fc3686a97158d112907f1c85887d1aa67d71444eb1fc5887d1b367d965c5112907f87d1aa58d11290891fc658001f46a971444e71fc5877d1aa62171444f32907f87d1aa67d71444a41fc248001f46a971481112907f7001aa5c563444a4108027001aa5c5632907f1c81b77d1aa5e17158d112907f8001f47599f5c5112907f77d1aa63563444a424c7f8
  | 7, 28 => 0x22f7199f5c5112907f77d1aa67d7152d112187f87d1aa67d71444a41fc4b8001f46a97158d112587f77d1aa67d71444a41fc0d8001f47199f58d112907f77d1aa67d71444f224c5887d1aa5c511404ac2907f8001aa67d71444a41fc787001f467d71444a41fc6c77d1aa58d112907f1605487d1b367d71444a424c7f87d1aa67d71444e22905487d1aa67d1131ca41fc5e87d1aa5c5113cca41fc2f87d1aa62163444a424c7f87d1aa67d71444f21945887d1aa67d71431012907f87d1aa67d71444cb2907f87d1aa67d71444a41fc5d87d1aa67d713d8d02907f87d1aa67d71444c42905886a97144501290981fc728001fa6a97158d112907f7001ff6a97158d112907f77d1aa67d71498981fc5887d1b367d71444a41fc658879aa5c563444a41fc2f8001f46a9714047f0bc2977d1aa58d113c8d52907f87d1aa62163444a41fc6586a99f5c563444a41fc788
  | 7, 29 => 0x1f46a971435012907f77f5f46a99f5c5262907f87d1aa58d11290931fc2f87d1aa5c5012907f178428001f46a971444e7290427001f46a99f5c4b71fc2f7001f46a911354a41fc087825aa5c511404a424c7f87d1aa5c5634450d2907f87d1aa5c563444981fc5887d1aa67d11354b72907f86a99f5c5112907f1c81387e9aa67d71444a41fc6587fdaa67d71444a41fc6587d1aa67d71531112907f86a99f5c51139ca41fc7287d1aa67d11398931fc6587d1aa67d8c5c5112907f87d1aa5c5012907f1785887d1aa58d112907f1942f8001aa5c5012907f1c85e77d1aa67d71444861fc5887d1aa67d71444e22905887d1d65c5113d8f32907f8001aa5c511290721080877d1aa67d71444be2907f8825aa67d11290931fc6587d1cd6cd9f5c5112907f8001f46a9712904206c087859f46a971444a421c7f87d1aa5c5012907f1785386a97158d112907f1c85e8
  | 7, 30 => 0x7d1aa67d63444a41fc5487d1aa67d712dca41fc678001f46a9714ad112907f7001f46a9a35c5262907f7879f46a9885c5112907f8001aa5c5112907f020017001aa5c511404a4108027001f46a9012907f1780f77d1aa5c4f63cca41fc5e87d1aa5c548444f62907f87d1c667d71445012907f87d1aa67d714d1112907f8001f46a9112904203c087001f46a99f52d1124c7f7001aa5c5111fc2f0200277d1aa67d712907f1604b8001f46a971445013c85877d1aa58d112908e1fc658849f46a971444e72907f8001f46cd71445012907f7002096a99f5c5111fc2f77d1aa67d71444a41fc1887d1aa67d63444931fc588001f46a9712dcb32907f77d1aa5c520445012907f87d1aa5c56353d112907f8815aa67d71444a42247f87e9aa67d71444a424c7f87d1c667d71444a42607f87d1aa5c511404a41fc1580021e6a971444a42387f7001f46a971444a4108137
  | 7, 31 => 0x1f46a98d58d1124c7f70022b6cd9f5c5112907f7001f46a9885c511290677001f46a971444e32907f77d1aa67d71444a82907f87d1aa67d71444a42587f8001b367d71444a41fc0277d1aa67d71444ac24c7f8001f46a971444d12907f7001fa6a971445012907f7825aa67d71444e22907f80021e6a99f5c511290427811f46a971444f32907f87edaa67d71444a41fc5487d1aa445013c8d52907f87d1c667d71444931fc588001f46a97158cb72907f7001f46a97139cb72907f76a971445012907f1c84286a99f5c5112907f1c84f8825aa67d71444a41fc6787d1aa5c563444e52907f87d1aa6356958d112907f8825f46a963444a424c7f87d1aa5c54f445013c87f87d1aa5c511404e62907f87d1aa5c53b444f32907f87d1aa58d11290932387f8815aa67d71444f62907f8001f46a99f5c5113c84f77d1aa67d71444e42907f86a971445012907f1c8588
  | 7, 32 => 0x7d1aa5c5113d8e72907f80021e6a97158d111fc2f77d1aa67d712dca41fc6587d1b367d71444a426c7f8001f46a99f5c4420bc1b7001f46a963444a41fc4577d1c667d71444a41fc5887d1b567d71444a41fc588001c667d71444a41fc727859f46a971444f32907f8825aa67d71444f22907f8001f47199f5c4a41fc1b77d1aa5c54f4450124c7f8811f46a963444a41fc6587d1aa53d45445012907f87d1aa5c5634cd112907f87d1aa67971444f62907f88bdf47199f5c5112907f8001aa445012907f1c80f76a971444f63cca41fc7287d1aa67d71444a41fc2b87d1c667d71444a41fc5487d1b35c563444a41fc4287edaa67d71444a41fc5887d1aa5c520444a41fc5887d1aa67d714d9112907f8001f46a99f5c4d02247f77d1b567d71444a41fc548001f46a99f5c4b12907f77d1aa5c51139ca42247f8001aa67d71444f2160027
  | 8, 0 => 0x6a99f5c51129042009df46a99f5c5112907f160539001f46a99f5c5112907f106000001aa67d712907f1c81b77d1aa67d71444f6290861fe5f46a99f5c5112907f1605497d1aa67d71444f62907f07e400001f46a99f5c5113c8587001f46a99f445012907f03e000001f46cd9f5c5112907f77d1aa67d71444f63cca41fe4007d1aa67d714447f0bc2587d1aa67d71444f2354a41fe5f46a99f5c511290981fc5e9001f46a97158d112907f0be1f46a99f5c511290932247f97d1aa67d71444a4224861fe4007d1aa67d11290981fc0f8002096a99f5c511290931fe1f46a99f5c511404a41fc429001f46a97153d11404a41fe1f46a99f5c511290931fc349000007d1aa5c511404a4109df46a99f5c5113d8f22907f97d1aa67d71444a42247f1965f46a99f5c5112907f19c2f9000007d1aa5c5111fc2f021c007d1aa5c511404a41fc1e87d1aa67d71445012907f1624006a99f5c511404a41fc7287d1aa67d71444a42607f10a4007d1aa67d71444ac2907f8
  | 8, 1 => 0x855f46a99f5c5113d8a41fe4007d1aa5c511290931fc0887d1aa67d71444a41fc5e1624006a99f5c5112907f1c85e8805f46a99f5c5112907f19e4007d1aa67d112907f1600f8001f46a99f444f6290931fe2047d1aa67d71444a41fc6797d1aa67d71444a41fc5e14e400001aa67d112907f1c80f7001f46a971444a41fc65022000001f46a99f2907f06c0f7001f46a99f444f62907f196000001fa6a99f5c5112907f77d1aa67d71444a424c7f0be4007d1aa67d71444a41083c8001f46a99f444f2354a41fe1f46a99f5c5112907f160429001aa67d71444a41fc7210a0007d1aa67d714447f0bc298001f46a971444f22907f0220007d1aa67d712907f1081b8002047d1aa67d714447f0be1f46a99f5c5112907f1942f9001f46a99f5c511398a41fe1f46a99f5c5113c8b72907f9001f46a97158d112908e1fe0007d1aa67d71444a41fc368001aa67d71444a41fc721621fe7d1aa67d71444a41fc5e9001f46a99f5c4a41fc5806e1f46a99f5c5112907f1785b9
  | 8, 2 => 0x1f46a99f5c5112907f0d20007d1aa67d71444f21fc2f8000007d1aa67d712dca41fddf46a99f5c563444a42247f9001f46a99f63571444a41fe0006a99f5c5112907f0bc028811f46a99f5c511290931fe400001f46a97158d111fc2f7001f46a99f5c5112907f1162047d1aa67d71444a41fc6597d1aa67d8d5c563444a41fe5f46a99f5c5112b0a41fc429829f46a99f5c511290981fe4007d1aa67d112907f1780f8001f46a99f5c5111fc670be0006a99f5c5113d8a41fc028001f46a99f5c54f444a41fe0007d1aa5c511404a41fc2f8001f46a99f5c5112907f112000831f46a99f5c511290428001f46a99f5c5112907f07a0007d1aa67d714447f0bc2c8001f46a99f5c511434a41fe0007d1aa67d71444a41fc638001f46a99f5c5112607f1621f46a99f5c5112907f178429002047d1aa5c563444a41fe2097d1aa67d71444a424c7f97d1aa67d71444a424c8e1fe4007d1aa67d112907f1080f8001aa67d71444a42247f00a0007d1aa67d7158d11290428
  | 8, 3 => 0x1f46a97144501290871fe0007d1aa5c563444f32907f87d1aa67d71444e2290931fe5f46a99f5c511290982247f97d1aa67d71444a424c7f19e400859f46a971445012907f8819f46a99f5c511290891fe4007d1aa67d714447f0bc2e8001f46a99f5c511354a41fe0007e9aa67d71444a41fc4287d1aa67d71444a41fc671965f46a99f5c563444a41fc2f9001f46a97158d113c8a41fe0007d1aa5c5113c8e72907f8002047d1aa5c511404a41fe0007d1aa67d71444a41fc7587d1aa67d7153d11404a41fe4007d1aa67d71444931fc2f8831f46a99f5c5113d8a41fe4007d1aa67d7144501290428001f46a99f62171444a41fe1f46a99f5c5113c8a41fc679001f46a99f5c5111fc650be0007d1aa5c53b445012907f8000006a971444a41fc08009c007d1b367d71444a41fc428001f46a97158d112907f19e0007d1aa67d71444a42604287d1aa67d885c563444a41fe5f46a99f5c5113aca41fc67900000825aa67d71444a41fde0c7d1aa67d71444a42247f9
  | 8, 4 => 0x1f46a99f5c53b444a41fe1f46a99f5c511290891fc539811f46a99f5c563444a41fe5f46a99f5c511290932187f9001f46a99f5c5112905e10a000001f46a963444a424c7f7000006a99f5c5112907f005df46a99f5c511290981fc2f9001f46a99f5c4f62907f17a1fd7d1aa67d71444a41fc589000007d1aa67d112904203dc007d1aa67d71444a41fc2587d1aa67d71444f62907f16e400001aa67d714447f0bc027000007d1aa58d112907f195c007d1aa5c511404a41fc678000007d1aa67d11354a41fdc007d1aa67d71290891fc5e8001f46a99f5c5112908e1fe1f46a99f5c5113d8a42607f97d1aa67d71444f2290931fe400001f46a971444f32907f7001f46a971444a42607f19e000831f46a971444a41fc088001f46a99f5c5112905810a0007d1aa67d71444b72907f8000006a99f5c51129072109df46a99f5c5113c8a41fc659000007d1aa5c5114047f0bdc007d1aa67d71444a42147f800000879aa5c563444a41fdc00001f46a99f5c4a41081b7
  | 8, 5 => 0x1f46a99f5c511340a41fe000001f46cd9f5c5112904277d1aa67d71444a41fc580be4007d1aa67d9a5c5112907f8001aa67d71444a41fc720be0007d1aa67d712907f0bc1b80020c7d1aa67d714447f0be0007d1aa67d71444a421c7f87d1aa67d71444f62907f10a4006a99f5c5113c8a41fc028001f46a99f444a42247f03e0007d1aa67d9b5c5112907f8001f46a97144501290931fe0007d1aa67d7158d111fc2f80021e7d1aa5c563444a41fe0007d1aa5c511404f32907f87d1aa67d71444f62907f162400001aa5c563444a41fc027001aa67d71444f62907f1ca0007d1aa5c511404a41fc658001f46a99f444a424c7f1961f46a99f5c54b444f62907f97d1aa67d71444a42247f10a4007d1aa67d71444ac290428001f46a99f5c5112907f0a60006a99f5c5112907f19c028001f46a9a35c5112907f1621f46a99f5c511290891fc5897d1aa67d71445012907f0be5fa7d1aa67d71444a41fc429001f46a971445013c8a41fe0006a99f5c511290891fc728
  | 8, 6 => 0x859f46a99f5c511404a41fe400001f46a971444a41fc137001f46a99f5c5113aca41fe1f46a99f5c5112907f1782f9000007d1aa5c51139ca41fdc00831f46a97158d112907f8001f46a99f5c56f444a41fe0007d1aa5c5112907f1080887d1aa67d7158d113c8a41fe400001fa6a99f5c5112904277d1aa67d71444f239ca41fe4007d1aa67d112907f0bc0f8001f46a99f5c511388a41fe2047d1aa67d71445012907f9001f46a971444a41fc580220007d1aa5c563444a41fc138001f46a971445012907f172000001aa5c5112907f1c8087831f46a99f5c5112907f19e4007d1aa67d71444a41fc558000007d1aa5c4a41fc1b021c006a99f5c511290931fc028001f46a99f5c5112907f0861f46a99f5c53b445012907f97d1aa67d71444a41fc420be4007d1aa67d71444c42907f8811f46a99f5c511290981fe5f46a99f5c535444f62907f9001f46a99f5c511290421060006a99f5c5113c8ef2907f8001f46a99f5c5112907f0b20006a99f5c5112907f194028
  | 8, 7 => 0x1f46a99f5c5111fc580be0007e9f46a99f5c511290428811f46a99f5c5112907f17a400001aa67d714447f1c82f7000007d1aa67d711fc2f06dc007d1aa5c563445012907f8001f46a99f58d11290931fe000811f46a99f444a41fc0f8001f46a99f5c5112907f0c61f46a99f5c5113c8a42607f9001f46a99f5c5112907f0ba0007d1aa67d63444a41fc658001f46a99f5c5112907f0e20007d1aa5c563444a42607f8001f46a99f5c5112907f0fe0007d1aa67d71444a42187f87d5f46a99f5c5112907f0be4000021e6a99f5c5112907f7001f46a99f5c5112907f07e20c7d1aa67d71444a424c7f9001f46a99f5c5113cca41fe2047d1aa67d71444a41fc589002047d1aa67d712907f06e20c7d1aa67d71444a41fc6597d1aa67d71444a42247f0da4007d1aa67d71444891fc588001f46a99f5c5114047f0be000879aa67d7158d112907f8001f46a971444a41fc5e022000001aa5c511404a41fc027000007d1aa444a41fc0f021c007d1aa67d71444981fc2f8
  | 8, 8 => 0x7d1aa67d71444f22907f1624007d1aa5c563444a41fc428001aa67d71444f22907f1ca0007d1aa67d713c8a41fc1b8001f46a99f5c5112907f11e1f46a99f5c511340a41fc5e9001f46a97158d112907f162000001aa5c563444a41fc727001f46a99f5c5111fc5e0be1f46a99f5c511404a424c7f9000007d1aa5c5632907f06ddf46a99f5c5112907f19c429001f46a99f5c5113d8a410a000001f46a99f4447f0bc0f7879f46a99f5c563444a41fe5f46a99f5c5112907f1945b9001aa67d7158d112907f00a1f46a99f5c5112907f19c5897d1aa67d71445012907f1964007d1c667d71444a424c7f8001aa67d71444a41fc7219e1f46a99f5c5112907f1605597d1aa67d71444a4260931fe4007d1aa67d712907f19c1b8001f46a99f5c5112908910a0007d1aa67d714447f1082f8001f46a99f5c5262907f1621f46a99f5c511290981fc659001f46a99f5c5113a8a41fe0007d1aa67d71444a41fc5c80020c7d1aa5c511404a41fe1f46a99f5c511404f22907f9
  | 8, 9 => 0x6a971445012907f1c9df46a99f5c511290931fc5e9001aa67d71445012907f00a1f46a99f5c511290891fc2f97d1aa67d71444a41fc6517a5f46a99f5c511290931fc429001aa67d71444a42607f00a0007d1aa67d71444a41fc138001f46a99f5c51139ca41fe20c7d1aa67d7158d112907f97d1aa67d71444f22907f17a400001f46a971404a41fc5e77d1aa67d71444a424c7f1624007d1aa67d113c8a41fc0f87d1aa67d71444a41fc6510a400001f46a971444a4108087001f46a99f5c56e444a41fe0006a99f5c511290931fc728001f57d1aa67d714447f0be0007d1aa67d71290931fc1b8001f46a97158d112907f17a1f46a99f5c5112907f1945897d1aa67d71444a424c7f1524006a99f5c5112907f1c8658001f46a99f5c4a41fc6506e0007d1aa67d71444a41fc3c87d1aa67d71444a41fc6717a4007d1aa5c511404a42607f87d1aa67d71444a41fc651524007d1aa67d71444a41082f87d1aa67d71444ea290981fe4007d1aa67d112907f19c0f8
  | 8, 10 => 0x1f46a99f5c5632907f06e1f46a99f5c5112907f178479001f46a99f5c5112906710a0007d1aa67d71444931fc588001aa67d71444a41fc5e00a000001aa67d112907f03c0277d1aa67d71444e62907f1964007d1aa67d714450c2907f8811f46a99f5c511290891fe4007d1aa67d71444a41fc5b8001f46a971444a41fc2f02220c7d1aa67d71445012907f9000007d1aa67d71444420bddf46a99f5c511290851fc2f9001aa67d71444a41fc4200a0007d1aa67d71444f21fc588000007d1c667d71444a41fddf46a99f5c5112907f1785c9001aa67d71444a41fc5800a20c7d1aa67d71444a42607f9000007d1aa445012907f03dc007d1aa5c5113d8f32907f8001f46a971444f62907f022000001aa67d712907f06c027801f46a99f5c5112907f1964007d1aa5c511404a41fc428001f46a99f5c5112907f13e0007d1aa67d71444a427c7f8002047d1aa67d71444a410a0007d1aa5c511290891fc0887d1aa67d71444f62907f0be4007d1aa5c511404a41fc588
  | 8, 11 => 0x1f46a99f5c535444a41fe20c7d1aa67d71444a41fc5e9001f46a99f5c5112909310a000811f46a971444a41fc0880020c7d1aa67d112907f03e0007d1aa67d71404a41fc5e87d1aa67d71444a41fc5813e5f46a99f5c511290891fc679001f46a98d5c563444a41fe0007d1aa67d71444a41944287d1aa67d7158d112907f17a4007d1aa67d71444f61fc2f87d1aa67d71444a41fc6518e5f46a99f5c511310a42247f9831f46a99f5c5112907f10a6047d1aa67d71444a41fc2f9001f46a99f5c5113c8a410a000001f46a971444a41fc1e7001f46a99f5c5112247f0be20c7d1aa67d71444a41fc5897d1aa67d7158d112907f10a5f46a99f5c5112908921c7f9001f46a99f5c54b444a41fe000831f46a99f5c4a41fc1b8001f46a99f5c5112907f14e0007d1aa67d71444f2290588000007d1aa5c563444a4109c007d1aa67d71444a41fc5487d1aa67d7158d112907f1624007d1aa5c563444a41fc638811f46a99f5c5113d8a41fe4006a99f5c563444a41fc728
  | 8, 12 => 0x1f46a99f5c5112147f0be0007d1aa6217158d112907f87d1aa67d71444a42607f1625f46a99f5c5113c8a42247f97d1aa67d71444a41fc651164006a99f5c511290981fc728001f46a99f5c4a42607f06e1f46a99f5c5113d8a41fc679001f46a99f5c511290420e20007d1aa5c563444a42247f8001f46a99f5c4f22dca41fe0007d1aa67d71444a41083f8
  | 9, 0 => 0x7d1aa67d71444a41fc5e8001f46a99f444a41fc0f77d1aa67d71444a41fc4287d1aa67d71444a41fc588001aa67d71444a41fc727001f46a99f5c4a41fc1b77d1aa67d71445012907f87d1aa67d71444a42607f8831f46a99f5c5112907f87d1aa67d7158d112907f8001aa67d71444a41fc027001f46a971445012907f77d1aa67d71444a424c7f87d1aa67d71444a41fc6587d1aa67d71444f22907f8001f46a97158d112907f77d1aa67d71444a41fc678001f46a99f5c5111fc2f7811f46a99f5c5112907f8001f46a971444a41fc0877d1aa67d71444a41fc2f87d1aa67d71444f62907f87d1aa67d71444a42247f8001f46a99f5c511290427
  | 10, 0 => 0x1f46a99f5c5112907f7
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xef5c83d1f387845ab11eb466
  | 3, 0 => 0xf98292f76f91f6b30eecbd27ec2371eb5b04e68f34e34eb7ddf46cdd05c9d4e77acfcd61cd14accbc043c6fc14c2f319c096cbbf94b0b7475ba413d7a2f4eb95ec6892bf4185544480225f7e83af7c95527862cf75d38a74f1c16a867c5ab14c587a42572aa656221f4cdca545f1de44c85e37bdb43452e12ee8fa29402e28028824bc1b24845315ecc803f29703d67c
  | 4, 0 => 0x57589456d7775697df5687bc55c54a55ba1d527cbb5254ca521a9e5185655039414ae18c49101c47a5fe4771a54572c845286f4426c843be14434d9a411fa34042ec3e14103c77ce3b1a603aca4f39318c392f73367a13357d543567c634c5d53464703422ff2f85982d319d2c397e2b56702a80bf2a5d0024bf7424530320a0081f60381e876a1e0b891db86d1b87b5181f9817b2f61675151541a5141987125d4411e71310971e0f88580ae4970ac95b0a2b0208ca75079bda042713015dd6
  | 4, 1 => 0xb35076b1a882ae84e8aad275a9be88a8c565a64f65a3f7cfa39ec6a0713fa011e69d7c3b98b797984eb295eccb9595bd8fafdd8ecb088e0d488deacc8a851988e364878c16863eb284115882f5d48232b57f22297d43b87abd237a6eb57a60777a5d4278e3f17731ce76190e742dc473073972f64272502871adbe71000670109d6f57016f188b6f171a6efd6e6ea66e6e268f6dffb26dab3c6cc0216ac4a06ab1276aa2aa6a331f679bd265f01f6446525f8f095de87159d08558b6585827a5
  | 4, 2 => 0xffa8c6ff4749feb454fe5e5afd669bfd5920fafb7cf765d1f75adbf50365f2e3c9f2e2c1f1c58df1a0dcefe4b5ef9212eee907e8962ee64bc9e5e97fe47d9fe46feae433d4e3a587e2b40de077a2daf2ceda7619da7157d82c18d6ff7bd501fcd3a498cec1dccb97c1c9e1b9c98698c8ddfbc88f3ac7c804c675a5c60319c5aa4bc56ab9c239a0bf5852be3616bb39cabb087ebaeb07b9254fb7e316b51ca2b4615fb3bd1b
  | 5, 0 => 0x168660164cdd160d9815dece15c3a2151bae14c1ec139a261312e112db9b129800120f791163c01155bd111e4b10c8d00fe7860fb8280f547f0f218f0ea6080d8e3a0d61730d41b40cf63c0c8c800c7e510bcd3c0af7600ad7ff0ab3070a7c7e09fa7d09967e093cb8092bf307c82907b40e0769d9073955073602062b06061ec205a22d053e6805021304e7dd04b1a804a68c04a4f0043747041c2b03cd1303c10a037f0e0370c702585e02507202033c01dedd018ff9015dda00d8170090ef
  | 5, 1 => 0x2c9d012c8c8b2c8c452b510e2b15f52af5252a3ae6298b56296b6d284f272832d527ca9027b40c27afcc27a4542732dd27179326cf9f26ccac26cae526549c259fa024fd43244e5624213324127d23be2c23bc4023a468237b64232690230cbd22c15521fecb21d4be21ab3421a47a20ed90209ea42096f92090671ff9561fbb741e7a4f1e23bb1d9c051c8bcf1c33291c2f2a1bb2641b75851ac6771a6bff1a45bc1a1f971a1c3219f973198cf719301418dda418bce81826911825e216b590
  | 5, 2 => 0x48d45248d27d48a925481b2147f9ca47ac7e46bc9f46901745385f4490f4448341445dd4440de143fbb54308bf422e4542109041b552414d4941038b40ff4540fac840490c3f0b373e5c863e50603e20af3dff3f3dc40e3da32d3c4c2f3bd9273b6b4d3b47ce3b340c3aa8a63a6f7a3a59c839086038c6ea386990384b37383e1c38156d376c5b372ab63708e43683b7362e3936142f35af1e359bf0350ce034c819343358340cf8338ada333159315e8c31597b30408a2f4de12ea8cb2da4b7
  | 5, 3 => 0x613c37610e2f610aba60edf5608a70603bd2601d775f6f415f44d05f191e5f0a955ef7a85ec8eb5e90235e1a7b5deb895d8d665d5a535d58b25d04855c03aa5b94615b54075a681e5911c758fa7f58f7d057339756f6f3568a4e566fe5565e91558ea05569b354f000549f8c546d705430d552dba852dae7529160527909524aaf51dbfe51d81251522f51049b50956e502db55027fb4fd2824f4da74f467c4ee55d4eb3aa4db69d4d9ad84d9a2f4d45a24cf8604ccecc4c0ee24b47464b1b3a
  | 5, 4 => 0x78716b779c1076f1de76d0b276be9276a4567673267568d174c4bf74b42c74a07c748c5173f05473d7a973c514739f977332f272805b720ac371e75370ceac70b11e7059e97025ea70142e6ff2636facc06e97b76e65686e54fc6e43de6e32cc6dab7d6d94f16d8e466c29ba6c10816b2fd86a52c069a1046984ec68ec5568b6d468afc36803a2674ca766fe43668f4465f00065a8c6650fd2640a2663ded563da4b63d14563b4d363275e62ee5e628aa96274a361fda461f0fa61a65b61690a
  | 5, 5 => 0x9317cd9294e8927c6892612d9169099127eb90933e905eb19011ad8fae068f65268f59f78e83658e4dfa8c6a6d8be5708ba17a8b97668b6e1e8b65848aedcd8a84de8a46018a36ea895c1e8870f387e84b87b87686ab9786952186846d851add84eeb284ca3284001c83f77283d52c8319e2821c1c820b3e82087381b9408154b87f7a087ed4957eb9007e97cc7e3b137e2d0f7db35e7da8c57d92757c93ae7c62d97c62287c5d947c10d37b5e787b1cf27a70a279f5b0797a74788602787eb5
  | 5, 6 => 0xa8ee88a8bf01a87665a850aaa848d9a746f6a6f8d7a6c678a6a2dca69679a65a0ea60187a4e50aa4adc1a4a2fca3d9b5a3a05da30e10a2e48ba17f03a17a09a07c95a04b83a036c19fb2e79f67009edac19e97309e92fa9e6e1c9e508a9defbe9d726e9ca9a09c714e9c6c829be0109b2ff39b14f89ac81f9ac3d49aaaaa9a31f59a187b99bbe099289898f72298e5f8979b2d97697e96cdc496564695d19b95c218957386955024954354953ac694dc2e94852894837194327993b86e9372fe
  | 5, 7 => 0xc16c11c0c2d4bf6bdebf6175bf49a7be6ec6be1503bdd556bd7219bd3bf4bcbcbbbc2940bbc2c1bb62aebaeaa2baaa36ba7490ba1388ba0474ba01edb95046b8f5ffb85481b841c3b81656b7a8e1b76dabb7584ab68ea3b64ccdb628ceb5ee63b5aebcb57214b518e4b3b856b35931b293e7b22062b1ec27b1e1f4b1b0a7b188b6b15d4bb0f079b0e2a2afdbedafd207af748eaf27beaeb4d5ae11e1ad5005acbe94ac8051ac5fe0ab92caaa4e32aa1e0ba9ff76a9c468a981dba96d56a92d2c
  | 5, 8 => 0xd8a173d86880d83b96d7b7a4d71d34d66878d6389bd5d195d51395d4e9dcd4dca8d49b60d47a2dd426bcd3be63d365fad23358d226e3d1f36bd128a0d0a4c4d001becf8bcbcf7dc8cf5bcacf4b60ce4e2fce373fcdf4c0cdef9dcdb51dcdb02dcd8b46cd5b1ecc9a17cc73becc0d34cbe71ccb896ecb75ebcb622ccb3f47cb05bacaf9dcca7aa3c9b50fc9491fc886b3c86d59c83989c7b42ac766ccc73887c6a356c6880dc66b1ec65946c49c9cc42ff5c3a942c2e26ac2b490c2243cc20c3d
  | 5, 9 => 0xf0b01df04693efe4b5efbca2ef4ae5ef433def41c0ef2b56ef1f37ee5f7eedd514ed1b6aecd437ec8188ec2babebd175eb9457eb4645eb25e8eb1440eae406eadea1ea873aea43dde9de3ae9cc5be9afede86699e84452e81d76e7af88e7a14de73e06e707d1e6bacfe6a421e60305e5375de4e6e1e47387e40073e3979ae373f6e35964e1c3dbe19307e0d258e0c899e05440dea7b8de05a0ddd80edc5baddc145bdc0da8dc069cdbf94cdb3a38da9184da14fdd986b3d92740d923ded8aa91
  | 5, 10 => 0xffe703ff7095ff6810fee71bfe5c6bfe0b7cfdaff6fd5920fd23edfd17a1fcc049fcb905fc94cbfb9e12fb856ffa7303fa61f4f9a781f93e6cf8c670f8b585f8878cf7e9b4f7b848f72eabf6ab17f6801bf66040f53450f4d49cf48ed1f48470f3ad12f39848f348f5f313e2f302ddf28a5af2737bf1a9c2f1411df10fd1
  | 6, 0 => 0xf032f0ef80a0eb31d0dc2f10d0b040caee50c97690c70180c30fc0c230f0c209b0be3ae0b91690b4aa20b2d990ab8d00a445609c0ec096e94090c7308812308380407bd9406d91906c6c8069b72066d63065af6063a4a05ed6e05e1fd05c12d0589fb05832b0572a305383f053567052c7c05132604da6904c0cb048d1204214d03963c0391c10334c503329e03230d030dab0303ed02f05802c51902a50102450901fee501eb8701984501886e014d850139f500fa9a00bc980045c30041ec
  | 6, 1 => 0x1f4ef31f23c81f0fd21ef3f01eeee71ecfaf1e82b51e57511e2e3f1e218b1decb31cf2491cf0171c815a1c60fa1c5f091c49d51c17c71bf7ff1b9cac1b82891b2f661acfd71a88a51a58af1918f11839c217d14517a4e41770a717649a16e0c016cf9b1683df155111154935153284152f2b15124714dc9014db2014581d142cef140dc413ed5c13e6b413d7e213d4b313359812fd551293fb127ec5126d9312658911550211058910f3b310aef41075101070af106ebd1021540fcecd0f7e60
  | 6, 2 => 0x2e45a72e2ef62e22392df7302deec72dc1c22d78132d44cb2d0ceb2cc6202c6a302c26132be0882ba0042b7c072b7a7d2b72732b488d2aa5172a9e2a2a046b29e4ea2904e62902b428efb328e8bd28b853282b54281d9f26dc5826b65726420225e2dd259bf925896f24ade524873824863c2483e2246ba7238e90231d212318a62313a523076b22e07b22debf22b11022ad6b2258c92232fa22184121e4cd2161de2105bd20f48720dba920d13c20618920583f1fd1541f69d51f5cfc1f512c
  | 6, 3 => 0x3caf583c85f73c6eeb3c19b53c083f3c081f3b60513b07da3ab43b3a9fe43a58d53a1480398baf3971f6394f36390bdc38a0d738879238596e3843df38063237d583372f62370ab8368fd936712c3668c3360493356e5e356d5e3563af35443235360c34dd2834ce78346e76344be4343b653402fe33cd8a33bc2233a8063339873331c033222f32993e31f47831693c315ef3311f66311b2b3119f130f41330dd623042a73035d93000b92fdffc2fd3f02fc0112fb4f92e6b852e68ab2e634e
  | 6, 4 => 0x488bcb487422480bd947b4cd47b239479fbd478b66474bb1473e7d470c6246e47346bf9b46980c4695da464f6f46001945fec945e88445afb0459e4c45907c458c4f4563ab45629d455b1c450b3c44f7ed44dcfa44d99f4490e343df3c43d4e143cb1143b761437613436de0432a7642ffc34272ca425d9842410b423524421730420aa54121b640f8e240b2ed408dd0407c8a4071e5400b823f99ed3eeff23e88043e78a53daf5a3d60b63d40ab3d294b3d1c133d03a93cf1673cdfbb3cdc9d
  | 6, 5 => 0x5359a7534b095316d15312c952c1a45287e952810d52484b51d6cd51c89450d73350889a50842c5025d5500af34ffc4b4feb1a4fd74e4fca014fb52e4f965e4f879e4f68fb4f5b494f14704eed664ecd114e4f404e46684e18e34e0ae74ddea84d74a64d3bb34d00164cb3324c9fcb4c9eb94c935b4c5a8e4c460b4c26df4c16e94c002e4bfbea4bdee14ba2894b7fc04ac8354a8cd34a76724a66264a4a424a281a4a14204a048f4998804981cf4963bf493742492bff492048491d0e48cd5a
  | 6, 6 => 0x62469a6243ab61ba91619e1561706b60c791609d50608548605475603e9f600e445fe3065fce955fac325faa565f9e575f97a85f0b755e4c205e3fa25e15ac5dd4195c978b5c82f55c7fd75c75c85c53d75c1e455b90d95b70f25b68bb5af3dc5ab9935a97f359c7db59b84a599b65596da8594ce959271158fa7f587ac4580d3357a6ca57886d56e22556cef655fa7d55e68c55d76955bcb055aea8559958559915550f8554bef75498b35475405407655401e553ec8053c4c553908c538405
  | 6, 7 => 0x703e206f4b2a6f48286f34e46eed0a6e78fa6e4b426e3e1d6e05356d8fb46d56d26d09ec6cfc216cf6b56ccaf46c97f86c91d06c441e6c43a96c3c186bbfa06bb6776b92446b81e76b3bb16b2c9b6b28526affe76abf0d6a99386a8d146a631a6a248c69f72e68a72d688d90677db06779136720fd671b7f670712665d386642d8661ef16586fe656fdf65428265253165207a65128464ef9764e9f564e5ee6496f6643583643005640bf963d8aa63870163747b634b4f63317262f7be624d39
  | 6, 8 => 0x7f313b7f11dd7edb0f7ec42c7eba197eb2f77e1e697e0aeb7df1f37de21a7dc1377d85cc7d795e7ce4a97cc9397c90317c323f7c24047bcfed7bcb457b90127b1e537b1a767ae5867acc417abd6d7a423179c1e07983d378f3d078f35678ea3e78c6d276d99a76d4777614f775bdcc75a60b7572fc74ec0274eb9074e30674d63974b7c974b66c74a7e4735b3472ff0a72d34872b7a572ad0472770172444272425e71ca7271703c7133177131937123b2710fdc70f9a5709927708182705be8
  | 6, 9 => 0x89fa6489e7f7899b1d8980dd897e1389499d88cb8788707e8862c388461588411a883cae88288888261988203a87dde287a2628782c987329e86cabd86b659865560862e8885df6485a323858e428574cf856c8a853ab4850f1c84d37784c90e84c8a884bb7e8471fa84255283ec1783d52c83cd6283c8a083ac2482f03d82bb5082b857827054822a1c822997821b1e82033e81ebe081d78f81418c8139de8130ea811a278107b08107a180bca880a55f8067cb804b358034177f61a07f4249
  | 6, 10 => 0x99b2e499ae739966309958a0993ace99292c98c0ce9890d3987af098123197ee0797d13196faf296f54896a17d95a90095a1ed958b9e950fcb94f3ca94efc994bf9594b67a9441d4941a4c940aef94022d93667e9338da92fb6592c7b5927eb69218a79171ca914c2990b9fc9054728fdfe28fbb758fb6ea8f8a468f456b8ef7b68ed4818ec63d8ec4b98d8b628cf8638cde508c5fe28bd87e8b97138b95398b8e268b7e118b4da58b06858afb8a8ad4858a8a358a49c88a2b0e8a0d4389fdf3
  | 6, 11 => 0xa7c105a78a53a76055a7507ea73a64a727eaa72240a6e7fca6861ea65efca62c5da5bcdfa5920ea57108a522aaa4c8f2a48ebaa46916a425c3a3d352a3be27a3b843a33961a2bfd2a2b591a2b130a22c8ca22579a20638a1fc61a1f771a1dcd0a188aca0f697a0e546a07cd2a04c54a0037a9f772c9f2b259f26e49efbfd9e884c9df5269d97ac9d768c9d3f089d10589d0f2c9cdb7c9ca0ac9c3a769bf2b69bc77a9ba0799b4abe9b48f89b0c849ae0169ac77a9ac2189a7a1c9a554f9a0a1a
  | 6, 12 => 0xb40ddfb40bc0b2e559b2b413b29428b25328b230aab21174b1ea0ab1e1f4b1ad72b1a58eb1a4c3b17337b13bb1b1146cb1035db0f75ab0eca2b0bb5db0b42eb042adb04024b02c5db01d42affc72afe62cafdd21afb369af6d9eaf617eaf29a1ae5b36ae4d22ae477cae3c07ae081aadb6daad0a8aaccbbbacbe2facb385ac67bfac63b4ac4230ac411cac3a2aac204cabb72fab416cab303aab2560aac382aaa942aa9c08aa6945aa35f8aa2779a9cf72a9c8bfa992b8a95f08a89c13a85e04
  | 6, 13 => 0xbf2baabf1b01befc99beef7bbee59cbed753becfb1bec99dbe7c18bdbf3dbd9cb4bd7a81bd62e7bd4799bd1ec6bd023abcc3b0bc7747bc415abc35c0bc2ef9bc253bbc05bebbfa4abbf606bbccf9bbbdf6bb2c85bae56dbac5d0ba90beba7a57ba5a19b9fc36b9e585b9e50bb9a906b9a518b991bdb885a1b88445b84fceb80430b7ce01b76e47b754c7b71b3bb709a2b6f51ab6d2a4b6cda8b6cb09b6ac51b6915ab6886cb551d0b540c1b53e95b53588b52eafb51f9fb4ff24b46a97b42ec7
  | 6, 14 => 0xcc5653cbe9aecbc280cb7fe0cb71c7cb4973caee00cae2e3cab0bdca993fca6c14ca2d1aca0485c9feecc9de72c99841c967acc8f262c8dd64c8a8c7c83fa9c83f4ac82ab7c791c5c76a30c73772c71d59c70751c6f7b3c6db48c6c7ebc6bc9fc69617c62e7dc5f86ec5bc1bc55529c522eec4d35ac46938c42400c41b85c40ac0c3c1d3c3bccdc39da1c39674c37637c3219cc2e079c2df89c27152c257c0c1c8e4c185bfc17d31c10f91c04b24c0439ac03e19bfde21bfcd5cbfc349bf5898
  | 6, 15 => 0xd9f9fbd9f079d9e0fed9ae26d9a1fdd99f5cd958c5d942a0d92e36d8f25bd8d644d8d574d85a2ed83dc1d82528d7ed3fd73ce4d6d187d69087d66a1ad63cbad5e57fd57e73d560f0d55a7ed52f96d49288d48700d465cad460ced3eb41d342fcd3356cd3055ed2e56bd288c0d2509cd23b74d1b9d9d19058d1652dd15459d13cf3d10545d0c48fd0c3dbd04059d039f0cfe348cf3b61cf2a47cec7face94edce4da9cdca7bcdc9dbcdb168cd9d18cd30e9cd27c9cd277ecd17edcc916fcc5f69
  | 6, 16 => 0xe62357e6145fe60ca7e60316e5d3f2e5806fe579b5e56ed5e5431fe541bde53453e51d31e4dd00e4860fe45965e3f2bee398fbe38a61e386c6e35758e2eda6e2c952e294b3e28032e2675ee1f52de1968ee166f9e14059e0cb73e0763de05da1e02b0adfedabdf985fdf8fbedf435ddf03e7deb88dde5e8ade0dceddeb8adda140dda059dda022dd566fdd51f4dd2296dd07e1dc6811dc4484dc15dddbfc06dbed90dba41fdb9585dade6ddad7a2dab28adaa2b8da58a3da34f4da2c83da17a3
  | 6, 17 => 0xf4d7fbf4a625f49082f48127f465b8f39f04f31149f2d170f27400f2247ef1dacef18d39f14a0ff0f641f0c892f07604f07586efebadefd899efc2deef624fef41feeed47aee4316ede71aedc44ced03b6ecf264ecad70ec93f9ec6877ec2dc6ebdfe0ebcbe8ebc6e9ebae49eb5b43eadf3aeadbabeabdcbea8a04ea7157ea6f27e952a3e933a2e912b6e90f4ce8ce86e8b11fe827abe7f17ce7a639e7a519e7a347e7a0eee76081e75b2ee752a0e707d1e6f5e7e69944e6523ee64384e62b10
  | 6, 18 => 0xfff22eff9ce3ff33ffff1d80feed1afe13aafe05d0fde78cfdcb00fd94b3fd17d6fd1154fcd054fc4ef7fc4a02fc2e11fc15c7fbf414fbce36fbb785fb6f7afb123afaad7efa8159fa4e12fa182cf9fa98f9aa28f990baf928e2f925cff91785f90506f85fcef856ddf7ec6ff7e170f7999df783ecf77424f762c6f750c0f72afcf72543f718a0f70d90f6ce5af65a36f64927f6418df602e9f5c062f5a0caf58773f55e9ff54e78f53be0f53377f4eb9f
  | 7, 0 => 0xe62d20e5ca10e5b350e3e070e2a580e296b0ddc9d0dabd80d98950cf2620c99a40c41e90c35440ba9af0b8c430af4160a256e09df6e09945f09328109040208c27f08bacd089e91083e7107f46607df7507db380742e70720e80713f406dd610654e906159005f93c05e62f05dcac05a088058ccf0559af05431d04d30f048e7e03ff1503ee5703e65a03ba440391a90377170351d602e64a0297df027d3001e7f101d9c101ca5f014a1900f4e200d3c800b96d008e7d00749100726000499b
  | 7, 1 => 0x1ed5a71ec1d51e5a631e4c931deb8a1cf0bf1ce73d1ce4411cde4d1cd20a1ca1be1c87511c53b31bac9e1b210e1ad78a1aa6c01a8aff1934cf1910f218e60218beec18ab651896e818587a17bcd017b150173e961732a4168f2f16882216791716592715830d15633a144aa11440d9140a4413cf3713c0cf13710f136777134a3c12f54012f4d612ede212e1c612df28129cf11256e210e7f710ad1210abf6109bd01077e210556d1000f40fd2ab0f88a40f27620f0ed40f076d0e9e0e0e7270
  | 7, 2 => 0x2fd42c2fcacf2f36252efa9a2e9e202e87742dcf082d90a52d5bd22d2bb42cc10f2c9a932c94802c4f092c31342beea92b9d372b8d6b2b0ab92ae7242aca4b2a5e812a29f72a0af628bf6b285661283ead280d7427b1452762ce274bf3272fc827278526ffa026cc3626b45e25ec9325d19725c6f224d9da24be66248983246f192443fa23c66723c18f2385fa2333ae21f3ab21d00121a67b2170c72167e921461b2121a520de5620d36e20cad1201ad91f9ef91f9d9e1f48961f44df1f13db
  | 7, 3 => 0x400c4c4000993ecae43ec9b33ebdf03ea5043e86343e10313de1483d2ea23c5a893c553d3c0ebd3bf7183ba65b3b769c3b69583af5883aabe03a9a223a91f13a7a633a6f6739fcf33956c138ea9c38e9b838b4343896d7386d973850a63839e63823e337f1dc37e2dc375ac236f2d536d5d836580e36469d363fdf35d36335bf8e359ce7351e7a34f0af34ce8934ac5434732434022033fbc633d3dd334755332d5c32da5532afce31ddc731d2f8319afe317f723153f530e7cf300be12ff459
  | 7, 4 => 0x4f5b114f595b4f2e244f0b494ef4944ee0fa4e817f4e6a944e5aac4e454b4e05464de86d4d6f4e4d69bf4d67524d56104d228d4ce68c4ccdcc4cb5814c9d114c4d5c4c25424bb2d94bac404b20764ad3aa4aa3964a362849e7c349b19c48e63c47d73047bd1d47b09446ed1f46b74b466a18463b4345e55245b1bf45347344ee1d44be6e4490c34452cf43de854399cc438d9b437fb94342de42b90e4279e742583642328a41f19641edd141ecf041b8bc41a7ee412351411e89408f6640730d
  | 7, 5 => 0x610de960bc21609e856088af600a325fcdb85ee6045eb21f5e89325e6b935e39ec5e15ef5dbe395da15e5d9f725d98445d8ffd5d32a25ce5055cddfc5cd1d65c5cd95c42365c027c5b88d25b7cb45aec3e5a93b359e1ec597eff595299594e3058fa7458dbea58d2c758a7a158540557ef2557e08557cfba576905574077570fee56345555cc195578a755760254cce254b9ff53fb8453b1c1536e455352b45351b8534e39523c77520c4051699751508c514d1850ed2a50da7b4f6ace4f60e3
  | 7, 6 => 0x6f38bc6f02446ecb676ea2276e953c6e76fb6e3dcc6deb626de44f6dddb56d3c9f6d01146cee376ce05e6cac216c9ff16c574a6c3eff6c3dd26bd0186b74406b44066b217a6ae6b16ae4456adb3f6a168b69d3eb69b3fc6982ab69666f693c48690b1468c2ed6858e3684a8a68084667f94c67f69b67b6a6673a2e6737796729a06726af66ff19669ddb666779666772655f2d65140a64864a64804564649f63ce0d6396d36390076348e762c1b562b2fa626dd86256ed624ed1624038611855
  | 7, 7 => 0x7f13b37edff37edaa37e425e7e332e7e11fe7df2787d000e7cd55e7cb9877cab787c7b257c3e1d7c3d617c1fed7c1aa07c18967c0d4f7bef8c7ba6d07b66b37b34847ae6fc7a2b3979f720795ca8791c2878d19a78b3eb786fda7855f87849987843c777fd937765f4771225770aa076ca1b76b8dd7698e1765e9e75c43a755f7975547d75518e754624751dde7462b6743c49736c3e72fb6a72e65d71c2f37196437186d6717d3071687e71016b706641700d7c6ffa9e6faf3b6f84c26f7685
  | 7, 8 => 0x8b27a78b176e8afb258ac2158a922c8a72448a3f478a3aee89d0f889a5dd89a33b897e138973a9888286887ce28866ff886680880fb68711ef86ec2f86c87b86a14d8684b1865ead8657a386503d864f94861ded86145085ddb085bc01858f8a856285854c7484f13484e35284a9eb8405e583e7a983d25283c65c838ff483629183622e832282831a2482c87882a44c8296b9828b1782709282696e8160518152268147b48112ca80f8f680de7580a5ee8076ec8019877fe1f77fccb57f97f8
  | 7, 9 => 0x9c71069c525f9c05f99bff2f9bc81e9bb63b9b8e589b27789b0a039ae8659a8c789a6bc49a65789a179899062798dcc098b98898b56c988a8298729f97dc6a97dab597bf19968c2e95bd3a95a4ba959016955ac4954fa9950b5094fadf94dd9394679d9437fd93d128935aa492d94a92461a91a62c913e5f91285991274090cdec909230908d7f904d8e90280e8f93c48f65af8f61488f15068f0fb08eedbf8ed9b78eca0e8e847f8e62288d83c98d48c08c9b0c8c027c8be33f8b77058b3603
  | 7, 10 => 0xa8fbd2a8ac2aa87b32a82552a81487a80644a8056aa7fff2a7d7f7a7d111a7c367a7684fa741cca719bea6bbfaa69feea68c61a5f3caa5d679a5a207a59122a5626ca560e0a55b0fa53792a47e73a43849a40a24a3fc97a38f4ba3482ba33bdba31b6aa30b52a309bca2f31fa2a054a26b04a24f5da24932a23161a20e8ca1e210a1d533a1bae8a1b714a1b27da18ccca18b39a11fc6a03b95a0108fa00fa99ffb519f909d9f64dc9ede069eb9bb9e716f9e5be79e05b09d575e9cf25a9ce800
  | 7, 11 => 0xb9b3a6b9aa71b942b2b8f50fb898beb85aeab83b57b83ae6b81c7eb81375b7d49cb7d48cb7bbe8b785bfb75459b70fe6b65625b655a5b6405eb632b3b5f76cb58256b56ddbb5668cb54d5db51984b46490b3e681b3e4cdb3b052b388a2b31a04b2edeab29aeab28898b26ee5b256a9b15401b09c8bb0738faf7e91af6f4faebdecaeac7cae877aaddb42adb45ead6629ad51bcaca82caca6b3ac8da0ac70c7ac67aaac5802ac00d8abec3fab8d3eab31ebab20e4aa3c19a97382a96e5fa94d78
  | 7, 12 => 0xc78db2c74ceac74001c73329c729f0c7299bc6b50ec64f76c62ec9c62d1fc613cdc5fdbcc5be76c58df8c512cfc4f5bec4d65bc48e83c43314c413d9c3eb40c3b1d9c36247c36115c3219cc2cc66c280acc2242ec1ce09c1b846c1919ec18f91c17df6c1715cc141adc136a9c124c0c11917c0f5b8c0e067c09ffac07320c03ffdbfaddcbf9e8ebf4985be7266be702fbe2aa6be2842be13d7bceea9bcdbb3bc944cbc7e3abc6296bbf23dbbeee5bbb6a7bb29a9bb153dbaa868ba77caba7727
  | 7, 13 => 0xd728a2d67f95d643b1d60395d5de42d5aea4d5a69bd56772d4a069d4a020d49159d42dbdd41c97d35d5bd35597d3188fd2cc2dd2c25fd22b3cd1e4a8d19824d18a0cd17140d13179d1077bd0bf8ed0993fd02f2ecfff7fcffaaecfc64ecfbb5dcf85cccf780dcec5e1ce83efce3deece2211cdc661cdaa5dcd91b6cd76afcd2e01cd2b55ccd8a1cc834dcc7934cc73d4cbf288cbd4b6cbc135cba2a0cb7df9cb7881cadc56cac4f6ca51bbc9f28dc9f26ac94357c93b65c895efc88f2ac88139
  | 7, 14 => 0xe6e33be6baa7e67ed1e675cee6703de605eae5d65be4e338e48d4de4469be3cc62e3bc9ae3ae54e39d45e39142e324f7e30b99e2fa7ae27c34e2416de14343e13970e0ba90e0b269e09327e07a08e06567e059a9dfe6efdfb5bfdf6ee8deed55dedc18de762bde5ed4de245fde08a6de038fddbf48dd31b4dd03a7dd032ddcdd10dc695adc62a7dbf306dbd643dbb009d981e4d96c57d93b70d91d72d91ab0d910e1d8bccfd8b05fd89f50d88f12d82bf6d7fa1dd7c0aed79a5ad772a5d762cf
  | 7, 15 => 0xf79f5ef77ef0f73953f73149f6f34af6f1a6f6c4a8f6bde8f663edf64385f6305cf617d4f5e5eff57971f52d80f4f1a8f4c3bcf3ea2af37168f30112f2d801f2a58af1a4abf14ff9f14524f11b58f10cbef04d2befe553efa059ef9c22ef77ceeef6f1eed5bceed27beec641eeb4b4ee72f7edc254ed934ced8fe2ed88cfed7f55ed1e39ece330ec9a7fec327aec182bec1715ec0fc7eaf213eac127ea082fe9d330e9bcece8b11fe88b8de87e44e81d8be7ebb8e7c897e77258e7694fe707e0
  | 7, 16 => 0xfffb69ffde1effc1b1ffb143ff9d63fef6aafe8396fd87e8fd4aa5fd3a8cfcc702fc9e6dfc7f7cfc5119fbb566fb7dccfb7170fac49ffa8ee6fa8b7cfa8a53fa2badfa1e2af9d15af98fcef961d3f936e9f92ffff903a1f833a1f81a96
  | 8, 0 => 0x2258ab21464620d78e1f9e9d1f7eff1ee5f91e27b41dff0c1dca421dad081d08e21d00d019ea501961a71918b9188d8f184ba217c87b168f8a161c08160bee15e352152f3a14db5514397a1401f513abba12dc841295f012891711e9b811b8b510e07610c19510b2bd10b0c71003600f76f80f3b3b0f35370de1b80ddf490dde4e0c633c0a34420a1c8f09dd6008488c083b98082afa08015a06c43a06116a05b27704dcf504d5fc040b2803ef60034d1b03298602caa00191af010d7c004fd6
  | 8, 1 => 0x4d96df4d88864d24e74bfa0b49cc8c48d4cf4884eb46e71f46e4894651d0458f2844edd044803443a6a2418032416ab54121da40fcba40995c3fed653fbfe03e92343cbf563ca7013ba1943acf723a91333a36a73a1f083a1e4c39774938d19437286635c262357504341da333cb3433740733286531c1613190922eeb012e2a5c2d3fff2c34292beea62bd3612a6ba2292f8c2770862736f6270e302647a825bb48253e952528ee24f7e324d12823ed0c23e9e122e71322df9322a3da225a3f
  | 8, 2 => 0x74b36873f89d738537734e11724c4671a00e7185c270b5016e766c6e16db6dcc226d51466d4db26cd1d16b35bf6b1bac6a7cd26a15da6943e169104e68cfe167b98d66aea466692a658b226427da6425a162b50a6280f6623a5762135a617c195fc5235fa7be5efd7c5ee8f15dfa535dd1ec5d98855cca385c48475c1a075c08be5bd2565b5df95b580859948858245954fbe954807f545d0253c1d353bb8d53295e526d9b51cf4e50f1a650b23c4fb8b54f7e294f54874f4f564f4d384f0c7d
  | 8, 3 => 0x9b69389b63829a9d909a304799840f9922c998e25c98abfb978be7976d0c96563994a4f8941f8d936c0b91e989905ee0903af68ffe808f96bb8f7eed8e39ce8d94e38bafba8b41898ab93c8a990b8a64f78a5da888bb7187a90086c9dc84ae3983e53f80ee8c80bd94808de48056e98043947feff87fac5e7f90a47f7afb7eb7127e9c4f7e9ad67c90a27bb2c47b4db47ae2b67a79d37a559479f97679cd9b79513378942477b771777ed176f12776d9e476d9c776cc117670d6752a627513cf
  | 8, 4 => 0xc6813fc66b10c2b970c26b60c22dacbd5bfdbd02b2bbfefcbb6759bb5404bb30b8b985a5b96263b93f23b91e99b8d589b8ae38b82972b81ef7b77d3ab72fb7b524ffb50a7ab3ec0eb33fd6b2743bb141b7b0ff31b0cd16b0a7fcb08e36af5022ae280bae20a4acef1aac42e2ab97f9aab2a4aa270aa8ee19a871e5a85e22a841e1a832a4a79f97a68050a6462fa60626a5264aa4390aa420bea41718a30019a2f005a2a764a253e19fd7cf9f62d29e6f819e6a009e52a69e00d89dd6ba9d23ca
  | 8, 5 => 0xf73547f6f418f68528f578c6f50283f49615f43a03f31f33f319ecf247c4f24027f21729ef759beecddfede505ed4b39eb4ad0eb3738ea4f61e9eb6be93114e891b9e8150de80642e7cb06e75136e749cfe68069e5377ae477a6e442d4e3fe89e35251e19735e15bcfe14664e0c65eded4c9de8627dcb741dc7b0cdbb979db691ad8e72ad88bfdd7fc3bd7b74bd60c0cd58d07d40014d3bdb1d3306cd2d148d2cdded260b5d1d888ccff60cbb3cacb4374cb238ccab7a8ca98edca3328c7ba30
  | 8, 6 => 0xffe03cff0e98fd13e2fd0e34fbdd3ffbdaf1fb2eb9fae6fbfa38e1f90d33f8c4bdf802dd
  | 9, 0 => 0xf7e0fff5ef6aeed1ecead852e99f61e8f329d9d411d41d53c0f4dcbc40ebaac7229ec3a1906bd48c2e7085317c81307b7b427b7272a9649e5452bc354a8ea841864339be7b27fb17
  | 10, 0 => 0xc1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xf05c78d64f49c6c613c55349c3445f96134495ab3c9236ad7146dd65856b4cf8d34aeb4d3a7dce38db5d2fcd6f2e4ce12202911e2bcf165f6d126a5d066b3c
  | 5, 0 => 0x45732b456eb2450e0c4472f23db1433ca0733b6d863a7dce39ab6c3997e13846e238032b37885937092d35674034dcf633a7de32cdec3238b031cc992e52262e39482c666e2a805828bbb728387327c4db258c8e24c03824bf77248738246a29212d94202684201a6c1d9df71bee0a1beb5b1a79dd1a77bc1a18fe194f6018441817c66b1775d3172f0115478d14ce500fd1450ef7440e7b540cf3940b45ff0b06bf09dfe8089a5c06dd6106970e05517404fdab03f79701d6830121a9004dfa
  | 5, 1 => 0x81183480c7a0809c29801ef27d3bd27b530e7b302d7ab2a279456f77d728771b7876d99a758e3e74ff9474ec0274189d73839f72c9ab72b1d6709d837039c66f7bb86f49c66e29e46d6a4c6d26fa6a8fcf6a04d669e45d697a40669cd6662d256510ce64a84d6006435fee525de71a5c5c975be9565bd0b35b7ce75a0af45963c8569de955f5c055bb0655706c554ee354910954369953f8ea53e00b5311635299ca51737e50c5b75098ce507c314cfa254cd7844b227d48781647adc347a2af
  | 5, 2 => 0xcd2c23ccacd0cb89f9ca739fc8ed0ac76bdcc74bc2c6c613c3f085c38e0cc2ded8c1253bbcad41bbf2aebbeababb33eebac3d3ba6f8fb8da42b74407b640c3b5703bb3d279b3223bafead0af1f15ac4230abe703ab8295aac382aa6945a94ee3a6861ea52407a3e0c5a2f31fa09ce99f997b9e40e39db7139d19fc9ccd079bad0999ae739896ec97d42f978c099585f693263992cb8490ea538eb6098e49388b1a888a5d4d875865858f19853ab4850f0283386282af26822f318130ea8119c6
  | 5, 3 => 0xfff22efed32ffd14e0fc2dc3fb8a74fa9f93f98a05f8054ef75184f59668f2f696f19893ef9384eed47aecbefdebcbe8eaf2dfe9a42ae911aee8e8c8e6ed52e68eeee5ca8fe45965e3bd6ce24ff6e12958e05105de1071daddb5da130ad8e94dd8d644d8c60dd6b719d57ca0d2be5ace2c84ce26a6ce2211
  | 6, 0 => 0x109bd01075f20fde440fbbe30f86970ef5950ea0d90e487c0e130e0dd6aa0d2bb70d04b80cdd440cb24b0c71450c69850c4b7e0c0d6f0ba9890b7dc10b0e290b0c820abd120a744e0a6f2e0a59c709ce10094bcf0947f6093581093281090cdc08ed1108931807d00b07992707715207512907096f06dd6106c7b006c08d064f6105f07a05b23905a09505263f04634504040003b31f0383bd033a2f02e4670295ea027c1e02420b022fb802126701cda7016b3e0164e101516d014a190063a2
  | 6, 1 => 0x1e3c881dffd51d9df71d49e61ce9291cb09d1c85281c4f781c39c81c13721bee0a1be65c1b72cd1b24651ae5101aad771aa7c51a8b7e1a6a15198def19703219578919268118dcf018bfbb18b8c1187d4b17fd1f17d75117ce4617a3aa178dbe1780c91779c5172cf216c9aa16a7ac167e84167d261670f8165927164d3215f6ac15e4b81585861578b51568121546eb14e39514d39014ce4e14a01714907f143c9b13c28c1386e5134a3c1320f212ff8311e77411dd3211960d11691b110528
  | 6, 2 => 0x2d7cb52d7b8d2d5ffb2d3ee52cf5fd2ca9ea2c9ce42c29702c14f92bacec2b8d6b2b55952acfa02a4de72a22932a1be029e25029d45b299e4f29113b28e5ea28e5d228b90728797e282c45281b3627c62d27a61227a3bb27485f272fc826c00f26aeeb2641b225f9ce25bac12570f62505e424d9c424cb8424c8d8248171247dae2477d023a45c2368492366b923208c22c5e822ad582248132188852123362090f11fdebd1f8d0b1f3efa1f2ae51ef5b51ee5291edd3f1eb3d71e9cd21e61d2
  | 6, 3 => 0x426b2d41edd141912c40f64540ed44408772402ac53e942d3e4e613e3a033dd9963dd21d3d0f9b3cf7493cbd333c13823afc033a79c63a0bd239b6b4394d1c39153a38f2d038ee4838b5e43868d13843e338020836e53536d1ac36b8b636580e364bd83648ef3636d4360c4e35a4f135466f3475a4345a6c33ee1833a8e43392d7335038332621329c71327a9f31ddc7319d5f312ff530fa6e3024b72fcacf2f92f92f38212f12d42f0f3c2e3b492e28dc2e1f572e11bf2e06292da0452d8c8b
  | 6, 4 => 0x537809530f555279fa51b41d51a24551704e515e8a515e8650c5ff5072ce5054e84f11464f00dc4eee7a4eda564ecf4c4e7bc04e0c324dd7f74dc6914d8ce24d73a14d481f4d47c34cff244cf8354bdfed4bd8984b4ef44b25d34b169e4ad3e24a56954a41394a15ce49c8e949af3a4989a6493a32492b5048c8e2487f87483f9147d16c4779b4472e1046f5c246b53945dfd345ac01459535457998452d2944a1574468b84452a5444b11443fa24422f643bb634395af4362db428d754284f6
  | 6, 5 => 0x643fd863b2d463a533636fb9636e5d633f2762c73562c62261ffbc61ac956193b9618fd761754660f76e60ec0e60d33060695f604b9f5fa2bf5f73c45f54d95efa675e96ab5deaf65d89605d76dd5d512c5d4f285d37e25cf8895cdca05c85485c5d375c38c45bc1f35b93a85aeafa5a730558ecb458ae6758a329581dee581a7757fde957d7255793c6575a2057493a57299c56fe7a56f02156ccb856975055fc3555fbf755f5c055f40a5594dd5556fd54da2154c819548a5454310d538778
  | 6, 6 => 0x75d53b75d1b675a2bb75518e754d02754260752a9c7513ae74a765745d8c73b0287394b07376057364ce73553e73198a72c53972779f72761d72642a7132f870fb4f70f91370c2017059f86f0ba56ede016e84766e518d6deb626de80e6d6fa36c10436bf9006bdcb06bda106b274e6b23de6aff2f6ad0226a22416999036965d768c23a6861e867f94c67e62867e3ad676e86671ccc66d4a266d34466875766720b66490166403c657ccc6538c4650f8a650d0864fef364e8e164d2fe64894d
  | 6, 7 => 0x89243688cb888881de88634887c235872c98866cec85f90585d7db85ab3784cb1084bece84306e83ca638368e08341cd82fb2082d5a882c79d82abbf82a942827d7882459981b52d81973a81366f80de757fd2847f92487f56e47f25657f1c027ebe607eab957e6cd67e6c657e27577e08357da2d87cab787c2a7d7c01607ba1a17b87217b72167b0a1d7ae6fc7aa7037a9d4d7a98e27a8baf7a2cdb7a186e7a0882792dec78bdd278381b77ce0777c61177643d775c2277235476a18e7625c6
  | 6, 8 => 0x9c51e59c33f99c23d99c19919bef2b9a9c5c9a698f9a0cf39924d59904d498a2f6989ab59896ec986ebe9822f697c23997aee69749fe96fe539695db9669059633e79626749610b394bd8494679d94404393e01193a4a29378a393660f933a009316a793021e92f99392aef692ae8d91b9b391b3069106309092308fdb3a8fa7598f83cb8eedde8ea64c8e893f8e86fa8dc65b8d83428d12d78c841d8c1eef8c179c8c10478b9e5b8b42ca8b39808b2d3f8a8b968a045189f84789c3c6895e5e
  | 6, 9 => 0xabf402abe6f2ab0b53aafe9baaef1caac4ffa999f2a98bc6a97382a8ee19a8e568a8a544a866fba8211aa812b2a7b785a778d8a723e7a6d2d0a6be20a66f38a648dca63247a4d4b2a4c2c1a4ab28a41507a3cd20a3776aa3541fa33144a2cd57a27246a24387a215a0a211aea1a3b0a142f3a1111da0977ea07903a06dc4a033c5a0250ca005319fc5ae9fae449faaa49fa8149f61a99f52e69f42a79eda529ea4f79e7ecd9e40e39e35889e2ad09d4d129d19319d0c419cd4999cac229c525f
  | 6, 10 => 0xbd28ffbd2791bc995dbc9356bc8440bc6d78bc5f13bc020cbbe82bbbe040bb3641ba7fbfba557aba296aba14eab9e6deb9b6ffb95790b92229b88e50b85790b85259b82755b7a6e2b76950b69a04b689d1b630fbb5c17fb596d1b585f0b51483b4df86b4bf7bb4bd6cb48c11b48a42b44fedb42901b3e681b363d7b3435db2c769b2c498b2be95b29442b1ada2b16e7db1505ab0d3b4b0b5d5b089cfb05750af8c39aedd4caec253aea1eeadd1eeadbca9ad3771ad36b8ad096fac63f5ac3d46
  | 6, 11 => 0xce64cbce4938ce254cce2211cdfc02cdc31ccd6207cd2e01ccf8d6cce816cc275ecbed64cbcafecba7f5cb3ef1cb2e9ccabee4ca8e3cca62e2ca39aaca3515ca25f1c97c5dc97a3fc92b41c8d500c8b2f5c88139c8737dc82217c7ed49c786afc73329c708d2c6e1dac6cc61c6813fc61985c5b6ccc59e19c589d8c57a19c5656cc4fd2ac4eb96c4c82fc3d985c394e5c38f7cc32d26c31d4bc2b890c2a82fc29dbec17678c173a2c0e74bc0e745c0065cbfe0e0bfbf1abf44a1bedc6abd6748
  | 6, 12 => 0xdfff53df2512dedc18de90ecde80ebde476fde474ede245fddd6c0ddcb21ddc334dd032ddcd9a5dc8347dc54a1dbda21dbd9b0db9fbcdb66d4db3e8edaf4a7da87cfd9b6d4d9609ed95153d93061d8bbc3d8b389d8b05fd8806ad8099ed7de2dd77ef2d76047d6b3b0d69e80d69c64d66476d64205d5ee42d5c8efd59a40d58d07d4ecded48863d45a86d42268d417e6d417c6d3b366d3a75cd3a1a2d2c843d29d11d25547d23363d2220cd20dced0fd0ad0993fd018cbcf48bacee02fceb22f
  | 6, 13 => 0xf1c35df119c7f0e908f0e2a5f0d4a3f09bacf064b1f024f3efc755ee69a7ee5ca9edec8beddb09ed54e1ed494eed1e15ed196bed0e78ec1087ebce45eb8c60eb13bfeb056cead637eacbd5eac127eaa770ea5e05ea2c43ea1e58ea0a98e9fe37e9ddefe9bed1e90817e87be7e86c44e848a4e82a20e787c9e732ffe72778e6b7dfe65eade5f36be5dfe9e5a45de37c8ae35ae3e2c489e2a08ee29c29e248abe2360ee209f7e1c0b7e1ba69e16316e14b1be12958e0b763e07b00e032c5e01ca4
  | 6, 14 => 0xfff7c7ff8942ff75bbff4b45ff438cff3bd2ff1b47ff0da6feb490fddb98fdae41fd88bbfd11dffc2e86fc1af5fbe006fbd995fb86f2fb1f62fac634fa00b4f9e7c7f9a2e4f96cd6f94677f9027df8f25ef8ef68f8ea00f85675f7e58ff79f5ef79c31f77ef0f77e79f73f7bf6fe90f64385f627f4f5f209f5e080f5becef58dccf4c3bcf4becbf4b83cf48a75f41858f3c1dcf35ef8f34e1af2f31e
  | 7, 0 => 0x65364064b0d0635d806334106116a05f56b05e2ab05ceed05cd1b05bee405b1500596f8057bbf0574dd0566e105622b053f39053c72053673052495051edb04fb0d04f3a604d57004bd6604aaac04a7b6049d230489d70474df045cb504585a042a4003f1d303c3f603a7f403593f034a3a0335070323e5031a2702fbf702f42a02c70702c3b302b74c02a5fd02998002936f028470027f51024ff702355402217d02207301c2cb01b80701a860019e68019592017076015fe60113d8003b73
  | 7, 1 => 0xf95a80f92e30f4bff0f49530f36df0f336c0f01190ebf0c0ebcaa0e20c90e10ff0e03220de6650ddf490d918a0d8e8f0d5fda0d109b0cce3b0ccd270cca190c7ae60c275e0bf2ad0bc81e0bb6bd0ba1e50b652d0b293b0b15360abf100aa78c0a78150a4d360a16910a037909fa2f09dd6009c27609b92309af5609ace8099aae09253509227608f8eb08e10f08cfdd08b9ed089a1908015a07e5c507a55807a18e075e3c07395b072660071ca0071b9c071272070f0806bc5006ab9d0678f4
  | 7, 2 => 0x1770a3173f3817171d1715ec17108016f18d16e78b16d27616b70a168d9e16489916300a15f14015aeed15aa8815878e156bec1551b715047514fbdf14f8d014f86b14edba14e3da14861a147421144d3814483a143535142ac914244914067814031d13fcfe13cf7213c9c4139f2f139bb313630f1335c01300a812b71312ad2f12489e123fec122c0c11eefb11ceee11c836119abe11919d11656e113fc6113d4710c3c310b0a1108ee810747a1005560ffaa30fe3170fdb810fdb660fa300
  | 7, 3 => 0x1f3b861f38241f1a5f1f01a01ef7661ed65a1ea6fe1ea0e91e07171df9ad1df4b11df19a1dd7491dafd61d859c1d84dc1d806c1d760b1d32a01cf6461cd6fe1cc9581cc0331cb86f1c6ea41c5d181c56371c33201c0c301bfdc51bfdb91bfbb31bd4711ba0581b96ff1b92601b909c1b8af91b736a1b57761b0c991ac2011ac1931a92461a21b119ce1d19a8871999e51984c8194a24193a7119332c18bc2f18b8d018b2b6186d6a18682d1852921835831831401808bd17dba517bdcb179dfa
  | 7, 4 => 0x278737277086276371275b162754942711ae26b9db2656b62609d825f5e225df8a25cd5025c89825b77625ab31259d21257f6a2570f6256cff2551c424f16224dd4d24af5724901c2465be242f4d241471240c1a23bb4123ac4423826b236c5d2343ec232a1e22def822c5e822b79a228a842286cc224e182249c4223a9722190722164121b36f21a62121673b21497c2144d620f6f220e6cb20d8f220d35d20c605209b162086732074f1205e34201c11200cf41fde091fda5a1fd01e1f7862
  | 7, 5 => 0x2fa3552f6bfe2f38752f36612ed9aa2ed2ec2e8a4d2e88592e79ee2e737d2e66892e5a9e2e54d22e366c2df6252ddeac2dd6922dca462d941a2d737f2d72bb2d6fec2d6e8c2d4e5d2d23c72d05e72cdf0e2cdc792ccfbe2c197d2c01e42bee5b2bedff2be2c62be07e2bd06c2bc8af2bc72f2b8c462b76712b41a92afdd52af05d2a81362a6be12a39462a36192a1edb2a1c7c2a18612a176e29d6b129bcce29af4d296f19295e752902ca28d73f28d0e12892992863c6283a8127fb1727a9b7
  | 7, 6 => 0x37d6b4379427378e4537879a376ab0373afd370b7e36fd2d36c8d436c5b5365380362e51360e7f35e41d35b6a435809d357504352b7e34c7aa3498cd3496bf34910034791a346aac3453eb33f38c33d67133d590338d5d3385e6337a6f33735733734e334fc233433e33433d332a7532ff1232e5cf32c59d32c37b3241ae32277031e5fa31e35131ca8231bad23175e0315f393155913121e7311f7f310aec30e17a30ca3330c8e630c24a30a12e30865b307575304d50303fc73022c12fe4d7
  | 7, 7 => 0x3fcae93fc7223fc59f3f9ea03f57ee3f43743f3eb03f118e3f02433e9f863e88853e7d963e72c03e5df73e303a3e1e8a3e1b483de98e3dd3dc3dba5d3da66a3d6e973d61d53d49673d48743d38ba3cc06e3cb5fa3ca7013c9a893c7fdc3c79783c63603c55b83c340f3bd18b3b902b3b61983b56df3b47103b20bd3aedf13aeb883aaaa73aa1e53a755c3a73d93a58863a52943a4be33a42ea3a422b39e7cc393cb0393b94391e1f390baa39077538d9d438c8ab3825fc38090638008837daf1
  | 7, 8 => 0x47f0f547ece447b1a147ae3747a333478b58475e88475a7b471dae471bbf46e48946d96346c6d846b12d4625bf45ed4645a4ee454fe74536bb45299d45230a451a5d45162744f3e744e0cd4452a5443e614416e244030343fb8f43f17f43b87243b827437661435ecf4336134335b84322d1432124431e11431a9e43092543002542e86c42e4ea42d2c542a1ba429ce54295d2426d0042525d424ee64243b841b63c419f464196e341535f41283641187840f30e40d8d840d71240cab9409423
  | 7, 9 => 0x5099bd506eb8502de75004e24fb8b54fad984f83054f6b384f5da84f4d384f4a854f3a694f379f4f1f104ee5734e9a7c4e8a7e4e60514e3ecd4e3ab74e32024e2b7a4e05e34de5264de4974dac994d9b774d783f4d475f4d41ad4d25664d217c4cfc334cf7744cd8a64cd31c4c8ccc4c69294c68054bf1714bddcf4bcf764baaaa4b6f714b54904b38204b17334b17094ac4794a6bf64a4f2c4a31b449a6ea49698349186c48f13548cecb48ba10488919488418487aa4482ffa48296a48145c
  | 7, 10 => 0x57f74457b192579800577d405767e1572120572024571a6c570e3556d90156b54256aec7569ed0567c6b567745566b49565f8f564d905606e85602315601c555f40a55ba9355629955474055318754fbee54fbe954d23d549b9f548799542ae2541b1e53d30553ccc453b646539e1c536bb053295e531edb52fb7152fb1e52f18852db5c52d1b2528e1d5268de52021851eaeb51e0a351c4cd51954651856e5183d5517f1151750b51704e5141fa513a9d51384151352150c0c750b23c50af42
  | 7, 11 => 0x5fd5425fc3095fac1e5f8fdd5f6d905f5ee85f2a095f148c5f0bb55eee5b5ee85d5ee6855e88915e7cc05e626e5e5e515e3df55e13d45e0c135dd6585da1b25d74395d70b65d0e475d040d5cfc9f5ce1595cd0e05cc7555cb6915c89d45c6a6b5c0ae65bd5645bc5735bb1b05bb0455b78205b6b4b5b67025b57d05b44075ad9325ac62d5ab7875a88d25a60155a55e55a50d85a4b2d5a48945a25f959c9cf596a18595946594b6b59390d593347592fc7589713586b22583b0a582e365806ff
  | 7, 12 => 0x67573e6755976721fe671e94670b1066ea1166b63f667ea6665dae663a3166028b65ec9565ea2065d1bc65cf0865a76c658af665579e64fde4649d0c649516648e606481e5645b836459fe6435a864350863ebcf63b2036365d06327a063086962ed1462ecb062d5a662ca8162bcf8629fd262998b62900a628468624078622a0b6223ca61c33f61b19d61af3161acbc618a5c61335960ea6d60ea0860c81a60bd7f609118608166606b6c6061e9605a4a6055b56017916004805ff4085fd6de
  | 7, 13 => 0x6eafdc6e8ff46e5c136e07936e05de6e01de6dfa396ded8c6ded016d93d76d937b6d84f06d82a76d730f6d6a966d628c6d40be6cfe5e6cf70f6cc0126cb6546cad866c81d56c78996c78776c5cde6c2d806c15a06be7046ba5c46b94a26b92fb6b8bd76b88926b784c6b69906b51576b40b66b325d6b0f6e6afe706ae7366a87286a7c6e6a627f6a365e69f7f469e38569c41469b62e69629c6946dc693dd06935ab69285368e2d768d160681f3b680c5e67f4ad67e9bb678ad1677ae9676860
  | 7, 14 => 0x75437f75381774f65b74d8fb74c7f074a7ef748c0b745de574010a73f89d73c376739b8973997f73872c737f24736efe7368f2733ac67327b87318b072d4ab72c2c672a5c07272a9726fd5724c46722a56722a477224fc721c1c7206d971ebff71c3a671a31a719bba713f05713142712e4e7121ec71147670ef8270e82b70e47570da5d70d33570a52a70a04c70926d705d7f7017727016946fd81a6fcd226fb7666fb3e76f8b4f6f73c96f571b6f4bd16f3cb96eff7f6efbf16eda0f6ed25d
  | 7, 15 => 0x7d6dca7d54287d15f97cfac67c0ceb7c0a997bfda77bc5e77bb30a7b7bc37b515f7b425c7b25b37b1cfc7af2307af1c37adbcf7ad9797ad4c67ac5317a8fc57a432d7a3ac479fd9179f21e79bd4e79b295797c2d7970ff7929a6791fa5791b297901df78ffeb78c15e78b77a78a189788acf784a4c78327c7809df77fcf077e7cc77cf1177c3a277aa9077782a775614774fc0773e5f76ec8276d98a7672087667077665ed763c2776160375ef2a75ce3075c15c75a6da757c8e757159756543
  | 7, 16 => 0x85eff085df7a85d2af859eb58576a68570878568108524cf851af58513e284f36684ebbb84e80784e19f84d3d5847d378470b583d0288395b1839080835adf834da78334f983122782eac4824cb982391e822f158210ae81e55c81d8fd81d80981d74881cf7881c9b081b09c81ab2e813d4781164580fdb680e19e80e05080dd2180ae578068cc8056e980456e7ffafc7fdd587fbd317f87ee7f83ec7f7afb7f559c7f25f07f24087f122a7ef4767ee5d57e84c37e6a607debc37deae97d77c5
  | 7, 17 => 0x8d50688d470d8d00d98cd9958c80be8c65838c63d18bfe218be9688bcac38b974e8b55a98b0fda8b069a8afb1d8af7898a5be58a11868a0d198a088b8a06e689c94389c7ce899f4f899b8d898a09897ed9893d1389289a88dffb88df9688c8e588c58388c37588c1a9889e2c88961d8888788879d7882f6187d80987d5c687bfb187b48287ac4e87a70a87904f877f8d876a88873ac087370587243c87083986edb886d22086cc7486babb86ba2586aec58693468679b8866397865c0185fe61
  | 7, 18 => 0x930e1193080d92ffdf92f35d92d43992b3a0927cee927240926c21925d3f9254dc923aa592131691f68c91e49191d36391bf37919bd69199eb918f61913b8691281691047a90f7e890b1be90a9bc908971906e93905ee09049e8901b159013809002fb8ff80c8ff6eb8ff61d8fd1ca8fcd088faf428f82258f76888f56198f3bc68f14778ef6938ee4938ecaa98ea5d08e966e8e6d178e5ed88e585c8e2d908e17f88e17788e086b8e02a38dee418deb0a8dd8be8dd5b28d84648d7eca8d5f60
  | 7, 19 => 0x9b08319ae7ab9ae74e9ade209ad7139acf049ac0da9a970f9a62209a1eee9a001d99cc4c99bae599b3b099b20e992dab98f78b98a20e98959b988c8d9866cb9823aa98192998171998147d9813a19802db97a34d9785c5977adb977a3c9777729769b9974a8797042597022496cf83967db196732896606f96548495ff9c9577fc9562f8953090950ee494f2aa94dbbf948de494678e94364894121d940f2e94064d93fc1a93f713939bb49378a39378179376fc936179935fd8934e7b9322ea
  | 7, 20 => 0xa2fb36a2fa2ba2f2c2a2e442a2a544a26d35a2691ba266fba1f2d7a18edca17811a177e9a14866a1278ca0f48ca0bc5ca0a1f4a0951ca0868aa0208aa010909fda949fd9b49f9fa39f76e99f6a6e9f5cd69f52e69f52c89f3a159f00309ee2d49ec91e9e98639e74f19e676b9e45329e23819e00c09dfd209ded6b9de4759de0ee9d99cf9d84ae9d55c19d51789d49449d3aad9d36909d24d29d14b69d110b9d046c9cf1ba9cd3af9c50df9c1daa9be3269bd8939ba8f19b76c09b62359b0baf
  | 7, 21 => 0xabeb82abe3a5abcf68abc42dab8a75ab79faab71e2ab51a8ab3251ab27d4aadc88aa380aaa0666a9be39a9b254a99b9fa99147a98699a982a8a97f38a97f1da96b8ca93b76a8f492a871cfa842e2a8077fa80132a7ef0ba7bc58a7b4b8a7ad96a79a7da77431a763c5a75c27a6de4aa69ddda673fda64d30a642c2a61916a60feda5f51ca5d223a5cf21a5b635a5a2f7a552d7a5259aa512b3a4fe12a4f62ba48de0a473b3a45c68a41718a3d8e8a3d892a39187a3530fa31241a304a0a3038e
  | 7, 22 => 0xb273c8b25d46b24ecfb2224eb20827b1e844b1e45fb1cab4b1c6edb1b1d8b1875ab174f7b15464b137c5b115e2b108c2b0e974b0e42db0c4c3b0bb2bb0b74ab0b439b0a21db08495b06eafb05374b0340db00817afdcadaf8edeaf82b5af5743af4812af4621af35beaf2d11af2a19af23e0af01bdaeba66aeb5dbae8986ae7f6eae46cfae3dc5ae3b06ae3aa0ae20a4ae1fe2ae0ec5ae08b7adfb9dada857ad8045ad4a1bad4092ad0601acef8bacd813acd54eaccfe8acac2aaca22aabeb8f
  | 7, 23 => 0xba9b64ba9792ba5cbaba2b42b9db81b9a351b9991fb991c0b9773ab91bc9b8f43cb8bfc7b8ac72b89ca6b89b57b8989fb89651b892edb88f3cb873c8b82c30b7da1eb7a653b79343b78c50b75f47b746b8b74534b72de6b7184fb70fdab70b89b7050bb702a7b6cca0b68c33b689d1b683ffb6608bb64499b628c1b5f4c7b5e8a4b5e2e1b59062b58a43b535beb52fb6b50e01b4febeb4fc33b4df81b4d9d9b49813b484beb4293cb40010b3d12bb3acb9b3785ab30bcab2dc00b286c4b2786a
  | 7, 24 => 0xc1dc4bc1bb6fc1bad4c179bcc15cd3c13f4dc13cfec0ef8fc0de43c0b13cc0abf1c0a9f0c0a56dc096b4c0569ec039adc0183fc017b5c009aec0005bbfefc2bfe445bfbfeebfa731bf85b8bf1dadbf052dbeda35bec325beaa2fbea202be6911be538bbe5065be4f82bdb528bda3b6bd9ad1bd775cbd6d37bd4952bd19f9bd0ea4bcc998bc1e1bbc1ac5bc1958bbf036bbd37bbbcb0bbbc13cbbaaafbb85c7bb80eabb8091bb426fbb241cbb0b06bb0a66bb06ebbae8b7bae52abad392bab1a5
  | 7, 25 => 0xc88194c860b7c85b4dc845ccc809b7c7d0e1c7ad35c7773cc75012c746b4c73533c719c6c70a6cc6dcc9c69f92c697f0c67952c62f5dc62ab3c6125bc61242c602c0c60120c5ebb8c59458c59295c56b85c563efc55cadc51be1c50757c50008c4f6ebc4c82fc4c43cc4bf4dc4b9e8c4ace4c4a00ac48170c460d8c434e0c42d19c42a27c40c27c40723c3fd0ec3e56dc3dbf7c3d7e5c392f6c38e18c37f19c353e4c33239c3246bc31973c2bb14c2a587c27af8c27738c27241c268dfc1fcfb
  | 7, 26 => 0xceed8aceeab7cee460cedcf6ceb9b3cea908ce8913ce876cce4074ce16bcce09d7cdfaaacdda4acdc539cdb100cd63f3cd4994cd2386cd2197cd1814cd11b7cd04b2ccc641ccb1f7ccae25cc914bcc6d1ccbe107cbcd11cbca7bcbb3cacb9ebccb8ae6cb74f9cb6db6cb4374cb136bcb0616cac99acac45ecaaeb9caa61cca9763ca728eca553cca4fbfca48ceca2e57ca0e88ca0bdcca063ac9fb7ec9fabac9ec50c994dac98f7dc98f30c9829cc941d0c93daac9213ec8f045c8e622c8dc2e
  | 7, 27 => 0xd6694fd65c72d6580fd62262d5d349d5d0e8d5cb2cd58360d5108dd50c2ed4d98ed4cb94d4bc7bd4a57cd45e45d4532dd41725d38832d384bcd37bcad34b55d32831d31aefd312ebd30fb5d2cdded2b0abd293d0d28b01d25f96d24d1ed24202d217e4d1dc8fd1c709d1bb8ed1b590d195e5d16b44d16306d1437dd1295ad11838d114ced10ad8d0f90ed0f7b7d0efdad0e055d0cc5dd0809ad06a72d018cbd007e8cfec2fcfbf7acfb25dcf9cf6cf702fcf6bdecf67a5cf4758cf1c30cef1b8
  | 7, 28 => 0xdf6509df5424dedc73de831fde82b5de6834de608bde4462de3f17de243ade1311de099eddfeaaddf0a7ddeba3ddeb74dde1c4ddc7d3ddb5b4dd776bdd7109dd2585dcfbc0dcb424dc8868dc830bdc7a36dc4f88dc17acdbb979db9246db27a5db2019db094ddae611dac5e3dac17adaa1cada6356da5aedda5ae5da4a85da4147da3283da10a0d9d98ed9ca2bd9bc28d9a8d3d96266d94751d91130d8c6a2d8c4e9d8b1b5d87193d822cdd7c0add72f7cd71457d6f3b3d6aca8d68730d67f60
  | 7, 29 => 0xe77a14e76d57e72ec4e71786e70ba3e6b565e68069e6543fe63466e6198ee5f654e5ee73e5955ae5882ee57f41e56407e54c89e54c51e5405be53f3ce52e2ae5197ae502f2e50049e4ca92e4a436e489dae46fefe42b16e3d62ee3b8f1e3a53de34e16e346efe32128e31bb0e2e7f1e2d2fbe2c7c8e2ad8de261cee22e0be21750e1fbe9e1f3fee1e795e1d93ce1656fe116c0e0f4ace0dbc8e09f74e06bd6e04290e00567dffc05dfdac6dfd923dfc8aadf9b23df9593df9491df7becdf6ac9
  | 7, 30 => 0xee6df1ee5f87ee3c1eee1aa0ee0895edef7dedda33edc6cfedc6abed9b0eed92a5ed9174ed895bed612fed4adfed301ced245ced19a7ed16b3ececf5ece7e9ecd4bcec9683ec7786ec750fec727febf2ceebd180ebd04cebbff8ebaf2eeb9505eb8ea4eb70e1eb6f78eb66f1eb3cb7ead852ea5940ea529fea451dea3041e9bd0de9b219e9a193e98f02e987fee97e28e979d1e97206e95da1e95bc9e92059e90e54e8ed4be8cd63e8a2b2e89eafe7fc40e7d03de7cb06e7c17de7b27ee7a94c
  | 7, 31 => 0xf6ba12f6a15cf6771ef66410f65092f63732f635d4f6175bf609b9f5f65df5f59af5e0cef5db9ef5d297f57c37f52dcbf4de27f4cfa6f4a77df498e6f487d7f47604f46d07f46b69f3cc36f392fef36082f346c5f34344f319ecf2e12af2a3b3f2969af2846ff27230f23e1ff209c9f1f9cef1de89f1d051f1ba0af0df4af0cf7ef0cc12f0c4bdf0c40ff0c3def0a5b4f07b1ff077b5f0609df040a0f04026f02ca3efc30fefbe62efa883ef825fef806bef112fef10b1ef0c0cee7bacee731c
  | 7, 32 => 0xfd9c8afd7973fd63c3fd6104fd5bd0fd2bcafcc644fc8959fc807bfc7ea0fc7cacfc7c53fc4d6efc4246fbfb5afba77cfba6b3fb8459fb834efb81d8fb6c9dfb0f8dfb0b61fb0a31fb0992fb042ffaea2bfada44fad1b8fabb13faab1ffa7555fa6f02fa6118fa4f34fa4a2cfa2aa5fa2a70f9f688f9e2aef9a2f0f992c4f9919bf966d1f96350f940e0f8c601f8c1d3f8b6acf8ab3ff87c54f869fff840d8f7f31bf7cb4bf7bdc7f7b78df797cdf766f7f75a94f75423f72f39f6da77f6cc2e
  | 7, 33 => 0xfff4f4ffd89fff85c7ff849eff7964ff6c62ff54d8ff43d8ff0e98fef3eefef03bfedb26fe7ecbfe6358fe25d7fdc045
  | 8, 0 => 0x11b40a1187b3114e0c10ce9910cc4510b93010122a100d5a100cf80f9ed70f95a80f73920ee9700e57010e153b0dc2ff0dc18d0d71250d633f0cdb2f0c7bc30c6a9c0c18900b600c0adf9f0ad7ef0a41610a33670997f9090c9508a043088229085e7d0856140851fd07493806f82d069d00068fc4068c8b061ea405a95d05a20e05908d05752004dde104750e045c7a03b0790377970358c403437a03238902c39802962a02903a025962024a2301e14001a0d7015d39011ce100ede000b101
  | 8, 1 => 0x29201c28ea7a28d11a28bebe28a8ad285a9427ae5c27089f270551266fab2580fb2493b62447042354dc234b1723131622cc2d2200972107d920f96f2089652079f22017b71f5b421f197c1eface1ecb2c1e8cb61e7fb71e22511e003a1dd7461d96c21d7a361d76191d34531d09391c4c011bda181b38971b118e19213d18dd2c188f44184fef17e63917c378174a9b1744f5172fa816798a166bf1163872158ad61581d9154f0d14c83314767113994112d886122f7b12092911fef111f221
  | 8, 2 => 0x3bbc5e3b87243b02033ae4b339d34339980b39958f3945853944cd392e7e391cda386487383e08379c3a375eec37445f36a7ac369c3235f32735bc263595df358f3834bf6a341b4433145732c8bd32781131f3bb31a82e314da931208a30be693089363036722fa0fc2f362c2edc2e2e98eb2e7e772e5f6b2e06852d72af2d26f02ce4142cc8fd2c994e2c63ef2c5a3f2c3cd82c22292c00b92bf8a82bedff2b12df2b03e72ad0692a97ea2a73122a725a2a57af2a309429fdc229c921299385
  | 8, 3 => 0x55b070556bda544009517c53511c5e51126d51041d508cae5049be4f86e14f5c8e4f47524f14e64eeca04df15e4c6c594c5e7c4c5cc74ac7d94a8ea84a7ac449d02349ce2a493b5548632d482b10480f84480ab0477f8a47529c472a3c467e0446542946191b45a4ee4527ab4468d643c23b435d464351d0432fc8432c6842f58f4287f941b0e6419b01417f3f412e1141184b409b26402b723ff9c23ff5203fb8ef3f63ac3f0c273efb9d3e8c613e5d8b3e2abb3dd4083d7e833c48d13bbf1d
  | 8, 4 => 0x6ce5cb6c6b6f6c405d6bcee66bced96ba23a6ba13c6b327e6abfe46abd176ab4a26a7a0d6a49b569c5e7695f9d68a86768a01268387f678fbd6730a766b64a660d3f64cf176484bc643ae463d27c63c2f062e73862c68162bca9626d3d62243861ab7360eeba60d84a608b22607d446050565fc1ef5fb4c25f52315f301a5ea5f95e3fe35daa725cb1565c7e075c56b65c3c415bff455b4fbf5afeb95a2fcb59db9c59d3ef595a22584fb75822c958195257bc72578a1b576852575625561d34
  | 8, 5 => 0x8585f2852c6883b44483ab41833d98831eea82482b8213cc8204a781586f8033b88010618006ca7f33f37f11987eef7d7ecfd27e85247e62407e50d67e227c7ddf0a7d64a07d5e617d55157c86717c5c2c7b4a087b3d987b23017af5e379f87079d60479bcf278b27c7879ae7824c877d0a377828777408f76b20476364b76093375c76d75bb0c74ec45743f7773140f72c60671b80471a87771061370d54a70ba307084ef70660c7056036ff88d6efd486ebe186e416b6e24c76dffa56d93cf
  | 8, 6 => 0x98ec5298bae29868f098395b97495696625a96119d9539ba950ad394d29f94c6a39478ea945d27943fc19420bb93b2e7938a1b93005392f28b92c59d925a9892595d91b97a91aff49177c291776890fc5690ce5d90c0b4904645901c808ef18a8e5f5b8e54b08e49d58e34cd8df1b88dd2c48cdfbe8cdd468c6c9d8bf6d18bf32e8a949b8a308189ff6289e82c89b4548972e9895896894b248949db89038a88d69c88a0d088730388503d874119873f2587373286fd5f860cfb85fe6185de92
  | 8, 7 => 0xaf83a5af714bae15abad6eaeac84b0ac57c2abef31abde01ab6673ab3b71ab27c3aacc1fa9effca9ec6ca9d847a98e34a911f4a84d06a84a4aa81983a7478fa741d7a6f599a6ecf2a6b3d3a671baa608e6a602daa5cd87a5c512a5b298a57d58a55caea39187a2e5e6a2db53a2ceeea29102a270b9a25c4aa1486ea138c2a0e467a00cf79f86509f56d99f36119eda529ed5549e5fda9e2ce39dade79d6ed39d1bb39cf02b9cd0469bcf939ad25f9ab8599ab4a39a664099ef7f998c78992144
  | 8, 8 => 0xc45b94c44b4ac3cbe1c37f19c360adc343a4c29c5ac284fac2292fc1da4cc10ed1c0b160c06f9ac0605dc04178c003dfbf3a08bee8a0bda9efbd9119bcb9dbbca701bc6d78bc0efbbb5b38baf413babcceba6845ba2247b9fdaeb9b46cb9acb9b99d7bb9760fb972a6b954a3b929aeb86585b818a8b785a3b73913b70c7bb6c334b68179b64e08b62dd6b618ceb5b36bb5a306b58a43b571a5b4de0bb4c147b44a84b3d72fb3483fb2aec7b1ac12b12ddcb0974ab084d1b0652fb04710afc56b
  | 8, 9 => 0xd8eb39d8cd56d85e88d78905d67273d5d6f9d5c513d5bbd5d55b2dd480ded464eed45af6d44f52d411f9d34691d304cbd2ba72d27fc5d26961d223c1d1e0f1d1d3fdd1983ad16286d15a2cd11c27d0bd69d095ffcffd84cfd495cfcdd5ce7d0ecd6360ccaf69cc21c5cc0760cb6c2ccb4be3ca4e6cca01fac9fc6cc969c6c8d7a1c8c868c870f9c86f05c86ce0c863e5c830d5c7849dc7801ac75249c6fe03c69602c67250c61958c610e4c5dd70c595c8c56d20c4eec4c4d6a0c4b9e8c4acfe
  | 8, 10 => 0xf1af4ff191e9f0f54bf0c3dbf08215f056e6efa638eeed52eed1ecedc10fedbb7dedae4eeda17bed15c0eca229ec57d0ec2ba8ec1d2aebdb2beaedb2e98255e85e36e82959e82579e80eabe7c04ee79520e76832e72545e6eb23e69ccbe6790de66b13e4f72ee4649ce35abae325eae2f3eee2d9c6e2bc57e269c6e2351ae1de62e1b174e16d9be0b9cae09585e02827df7c06df4a12df21a2def07cdea1f7de9eb3dd7ed4dcf9e0dcd5c9dc5821dbf819db873bdaac39da5124d9eb89d9eac2
  | 8, 11 => 0xffe710ffca58ffb00fff527cfe8f89fe8baafe730ffd039afcef24fce9a7fcd598fcaee5fc92fbfc660dfc4e7cfb3722fae44cfabd50fa85f1fa7975fa1c96fa139af99f92f94084f8dd78f8ac43f89961f87dfdf86c73f77de8f6e34bf6b438f6874af62800f58345f577ccf566e3f4bbe5f405c6f3f617f3e5f9f39fd2f3754ef34efbf289aaf1c72a
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x63101205a41904058d50080ea262103b20c4204641084039032081000a8883c30c4204841884098d5008080084082640c8204c8190409903208131aa01010010c10586188408c8310812106210263540203
  | 5, 0 => 0x280203404008080080080e3540203c6a804059032081000a0081e40c8204c8190401404308129a621018010c105caa0a4040050040f20641026210c204c6a804078d50080b1aa010180145102caa0a4040041440b2064102635402020021820b5131081c00a008100151107caa0a4040054441e8a801010010c105a2a004040053440c008608263540202002182080054441f20641028014d103c21024074942081700a6901e54c8203c41824074541480800860828010c1050028a2040041440b2064102e3540203641084039132080c0082881640c82040028a2058d50080800a8883e1500201629884078d50080f182090100105102
  | 5, 1 => 0xa021840b8d50080800a8881e210c204c429a407884308131aa010163440202a698840790320800008608261540202c81904099403880e0a6410100140103a02004040054441e9284102e40c8204c819040b0c3108031aa0101e214d202c0a1840b90320817206410280100103a4a1840b9032081000620838010c105c429a4054d30480f2262101e44c820300190204c83108100062083e3540203c6a804040053440b0aa8900e40c8204641084039032081000a8883e3440202ca9804078520080c0086082800c4107c0aa2403494308140062083800c4104a298840b903208131aa0101e1480203a2a0840b903208031842901c30c4204
  | 5, 2 => 0x18820f8d50080f2064102e0151202c2a804058c20480f1aa010163540203ca9884078550080b2a64101e3540203c6a804060053440e808610280151107a021840a0054441c0086082c30c4204a021840b903208150240101d34c8203a898840f8853480f2a8290100105102841884098d50080b0082901610c1203c6a8040581430814006208200105102a4a1840a004144080086082e210c2040021820b8550081400a8883904402030021820a0054441e1862100000c41070021820b0c3108030aa410110440201641084020031041d9042100e154820200210208004304171aa0101b20842010021820a004004071a201010010c105
  | 5, 3 => 0xc48804074d40080f20641020010c105c818840ac821080400860820010c105c6880404c130080f1aa0101e550d2030021820b903208100086082d010c2040029a2078d50080c00a8883d3500203c0a1840a0054441c00a8883d34c1202c6a804058430480c00a6881e1081203c29004078d5008080086082e54c4200a29904040031041f1086102514c8202a02104098d50080b20641028010c104
  | 6, 0 => 0x1822040043041400a288163041202c6a80405952108061042102654842010028020200430411904010080140103c6a804040031041e8a8290163041202002182090c3108000084082e10c1201ca9084030c3108132a42100e4402203409004059032081190401010014d103c418a40200420410008608200108105c6880403881048061860100614802030028020200320409024010080145102002802020032040400a688180145102c80824098051480b2064102654c4203c6102406c821080400a2881000c1103ca990402c531080800a0080e2041204c6a804054d31080e104010264484201c81904018420480c0086082e54c4204
  | 6, 1 => 0xc68804044110080b1aa010161081203c21024060050040a1862102640c82000029a2060053440c0086082001081000021820a00420414006208190440202861804010c3008100062083d01052020028a205910088080082082e10c1201c81904000043041400a00816354020200188206003204048220101e2041201ca988408005004072a64100d00c8202001802079531080c0084082e20c12030021020a004304132a01101e148020360980403912108040064080e2041202caa184019131080c0086082e54842010018820f90320801826010180108105c4182404004204100084082e4484201002802078d1008099042100a0480203
  | 6, 2 => 0x1902059532080a18601026448420184100408005004090240101e20412030021820b8d5008080064081430c0204c029a4058430480b220110110440202c8990402c82008040086082000c4107002802078910080f206410200108100ca8044059530080800a0081a14842010021820a0050040c0003080e3440201ca8044098810480400a0080801081000029a207884308132220101654c82010021820a004304171062900e3540202002802070c3108030a60100801081050028a204c82008069a6090163108200ca880404c82008088220100e54c8201002802070c3008029a60901430c42000021020b082008100062082800c8103
  | 6, 3 => 0x28a20400514408008288163440201c40824058c10480f224210080145102c6102405954308000084082e10812012088040200500407220110165484201c61024040031041c8220102314c420164108403952108071020900800c0103ca804408004304018260100e54c4203a698840400430417184290080041101c6082406005004080084082e54c4203ca804404004204130860900e1108204c6082402411008069a62101320842010021820b4532080b20641026204120186188409912108040086082800c4107001902050c31081000a0080b2080201841004098c1048040040081e548420164108403953208070860901500c8202
  | 6, 4 => 0xc8804403842048059042100800c8103000822040032040710a69010010c105c429a405953208059042100c30c4204ca980406003204072262101d00c8201208804064110080c00a6881e3540202c610240600430417220110080140101002102018c21480f12201016344020100210201910088068082901430c0204002182018810480800a0081d15052020029a207842048088220101e3041201001082038810480b2a0110132084201c6082405814208128064100b04c0202c608240400430416800110063440201c40824058c524807206410200084101421004038810480b1a20101500c8201ca990402c130080b182090164484201
  | 6, 5 => 0x18820b8c20480720641000010c1000021820a004204172a64100e20c1202208804039131080a186210264484201861884084110080400a28828010510200180207881048131a20100e20c1202c8990403950088040064082e5484201c8988406004204131020901800c410786180408004304132a62101d00c8201c418240385300804006208380140102c4218408003204040064082e35402020021820b8442081082201016448420100190209843048072a6210065484201a0218400004304132262101e40c8204002802020050040800840803208420100280203954308000086082e448420220880404c82108040086082e4484201
  | 6, 6 => 0x2088040395210807188410200040103c8190401843048040064081430c42040021820ac82108040086082e4484201c89884060031041c00a0080634402020021820b9131080b00a6901c30c020464108402003204072064102534c8202c68804020031440f2262101d010c200c2182404003204059042100d34c8202a010840390320811084010080084101ca9904039500880708609010010c105caa0a4059530080a8a8290161540202ca990405883048040062083e14c02010021820b842048060a641016014d202c6a804078420480f1020901e20c1201ca9904039132080f2a6410110440201c2218401952108040086082000c4103
  | 6, 7 => 0xc8908403883148070840900801081050029a2059100880c00a0081644c4203001902024110080f122010190440204c68804020031041f2a011026214d2020021820b881048072a6210242080200c429a405453208099042100e30412030021820a0032040b0860900e3041204c8908402004304170860900c2080200a0004400004304170840900d00c820100190204c82008050240100e3440202c2182406c820080a18621020010c105c4082402003104168064100e30412030021820b0820080000840820014010300280202004304168064100e54c42030021820b881048061040102430c0204c89884078051480a186210220480203
  | 6, 8 => 0xc020a40400430414008608200081103641084028120080800a0080e3540203208804024110080b1aa0101644c82010021820b8d50080b0860901e10c1203c88044048120080800a68810010c100ca9904040032040b2a6410080108104c8804405883148072a6210264440202a0108402002104050240100801081050021820b8d5008080062082e54022030018820e0050040f2242100b208420100182202004304168084100000c8101421004020043041000a6881e3440201ca990402004104140084082e548420260980403404208000082881000c8102c6082409952108040064082e354020220880408004304140064080e20c1201
  | 6, 9 => 0x20a205910088072242100e2041204c8990403082008100086082e304020000188208005004080064080e10c1202c89884060020040c0084082800c810200280207912108072242100e2041201ca9084039100880400a68816304120100190202c82108072a42100800c8105c4182404004304032a011010010810486188409843048040062080640c8205208804064110080c00860828010c105c8988406c82008048220101e20c1202002802070c3108108220100e14c02010021820a005344080064081654c4203002182018d50080c00860828010c1050021820b9541480a9a609010014d10200280206004304131aa01016014d202
  | 6, 10 => 0x841004080053440e808290100108104c68804020042040000840820010c105ca908402003204068042100c30c42040021820a004304159040101000c8105002102080021440c00a68818010c105c819040988104808008608263081201ca804403953108000042080b208020182988405884308100082881001081040021820b8910080f008410210440201c88804058910080c0084080000401020029a206004304140062083e54c4203002182099131080c0042881e54c4204c41824079510080b2242100e40c820000190205881048058260100e2041203609804070c3008100084082e44c8202c81904080021040f206410200041103
  | 6, 11 => 0x2182098c10480c00a68818010c104c6082402c531080f2a6210243002200ca8044038830480f1a201010010c100c429a4058d50080c00a68818014d103a29904040032040e8064101304c0203c8908402003104010a42100800c81030028020b8d10080a80641010010c1040029a204003204088220101640c82040028a2058810480f2a62101654c420400280203082008130aa01010014d1030018820f952108040062080634402010028a2040050040400a2881614802030021820b953108000062083800c8102ca8044080032040b2201100e54c4203c88044060042040000a008132084201208804038810480800a688132080202
  | 6, 12 => 0x82882405910088072a621006210c2000020a205402108040086082610c1202208804038830480b1aa0101e3040200c41824038c1048080086082801081040021820a0051440b1820901e44c820286188400005144070840901654c82010021820b953108121042102620412010021820a0031041c8220100e3041204ca9084039531080f2201100e4484201c29004078420480a9a60901640c820064100404c821080400620800010c100001902039531080a186210260145202c89884078d5008080086082b2084201ca98840600420416104010200105102c898840600514408008408263440201002822058550080b1a20100c14c8202
  | 6, 13 => 0x829084058810480c00a00808010c105c8880404c1300808006208280108104a01904030c3108132a62102001051026410840395320805826010165440202c61024039521080400a0080e014d202c60824070820081000a68819044020220880407080088032a01100800c41078618040980534808008608263041201001882098c10080322011008010c105c61024079531081000a0081c30c4200861884080053440c82201010010c104002102098d5008090240100e5484201c29004074032080b1020901e40c820400188201950088072242100e54c8201ca9904020050040b08609018014d10300210208411008040086082e014d203
  | 6, 14 => 0xc41824038c10480590401008004110162988404411008070840900e54c42000021820b8810480710a69016550c2000029a2064110080400a4881c30c420464108402003104132a8290110440201c890840200420414004208080108105c020a4058c10480f2262101e15402020021820b9100880b2242101000c510264100403950088000082881000c4104c6082406004204140062082000c4105c808240984304804008608262041202c819040a0020040f2a01100e3540202c880440591210804008608200108105
  | 7, 0 => 0x1c2020001840c0084082000411020018a2020050040800a0081000c8102c0a10401853208032a861000010c10000180207881008021040100654c420300108203403208080005081000c81010021020841100802180110000108105c80824000050040c00a288100006101c6082408002004121860100000c5101c60804000042041000a288100040104001002040053440a800110000002101001902030c300810008408200016103000802040032040400a0880800c81000021020a00304408006008180016101001822078043080000a28808000a10400280205404308021062102611082000001c2038810480c0086080000c8102
  | 7, 1 => 0x280204003204080020080801401020500c4018042081000208810000e104001882020050040e1040100000c810100190202000084000060081800c4100861884098d10080b184210001802200c0a184018c1048000086082654c4200ca988400005344080003080644022030021820a0000840a8060100000411028410040041100802182090063440201ca988406000184080084082800c41038410040000430414008288132084201861804098c10480c348410000140101000822070c31080000a28815010820000280204000084121820100430c4204001902060032040000200814200e200c819040000310410004008100140102
  | 7, 2 => 0x2802000010440c0042082000c810484100400003104032a01101800c4103861084000051440f102090000041103ca98840000100413000b10031040200a02184010c3108032062100640c820000082203402108000084082000c81040000c20800104404008408200105102c40824000030040c004008162041200208804080050040800090800000a1040020a2040032040400030808010c1050021020a005144072a011020000e10184100400004204171020900000c410300218209950088032a6410080041102002182000051440b0a8610000080104c2004401901048000084082e3080200a000c4000001840a18821000014d102
  | 7, 3 => 0xa021040000320407188410062041200001902044110080400840805010c20000190205850088021805100630412010029a2040000840800640808010c100c880440200320408008608290440204002802024110081280641006050c20000108202411008130a6410003806200c4080400003204040042080621412000000c203950088100040081104402000001c2030c0088032a0110200002102a021040181410803182010063041200001882000053440800010820014d102a0208400003004040001082654c42040008220780430800002008080140101001882060004840000a088080080101ca98840191210804008408062006200
  | 7, 4 => 0x8600c400000184072201100e150c20000004202003204040084080000061040000c20200430400006208080084104a000c400000184072a6210064402202001802060053440c00860828010c104840804000010040f2020900000021030018820595008800000b081d0108200c2a104000032040c000108000012104002182080042040000400810010c1050010020990320812100110062145200001902040020440d90621000000e103001902050c300803088610000108105002802061201880318209018014d1030d210400000384128042100000c4100001082038c1048032a8610000006101c81904000042041000a688186908200
  | 7, 5 => 0xc81904000043040210401006200220000180202004204002c011000480220000188208002104040042080d000a200001882060042041280091006550c2000028a205941048000020880c3108204002822020010040a108210043084200c818040188104800822010000108104002802018442080000400810000210100280202004144080086082001401020000c207954308032262101e04c82000021820a002104132201101500c8201002802020031440800400808004010300190204003104000060081e2440203001882060010040c004008250041200ca804403082008000086082801401020029a20600038404000108042041200
  | 7, 6 => 0xc8082400c83008002403100650412000d210400003204072a01100654c42030008020400008408004208180084101861804000050440400a688150080200c4082400411008080064080d00c42000002c20585008800000308100002101000822060030040800a288164402202c60824000001840000a008100002102001002078143080082201000004010400108206005004072a01100800c81040002c20600420414008408200080103c29804000050040b206410063041200c40824038443080210601006540220200182202c430080280031000010810500080204003004083442100104402008618840140100802186210064041204
  | 7, 7 => 0x21820800504404004008080140103ca8044040031440800a2881000c8102002102080005840f182090031040200ca990402005004040020080c3006200001902060010440a1882100000c81020018820800320408004208200104105a0100400005344040020881e40c820000182202001004040084082000c810186188400004004028084100320c42000021820a00500406800710000006101000802040030440400400810380a200ca80440000320404008608280108104c2a104010c3108031020902001451030028020581420800000508142002200a0218400000184040086082000411018618040000018400008408242080200
  | 7, 8 => 0xc203844308000005080800c81010028a204160288021862100624402020d10840000534404002088161508200002182000020440800a0080e404120000004201084108100042081000c810400280203080188000020880e40022000d200400002104040001081000c0101001082020004841034841000000610120880400411008000040881620412040018220400018412186010000104105c8804407881048100084082e214520000210209903008020820100620412040018a204000184040003081000c8101002182019543080000a0081d050c200002802060050040400840828000a1030020020000420410000108200002101
  | 7, 9 => 0x20880400004304132201100800c8101000042080021040b182090243006200002102080053440800a0081068c0200c81084000031041000050810004010400182204004304140c01100000061040000c208c83008000020880e210c200ca8044014001880000030808000a101208804040030040000600824310820000108208c821080400860820014d103c60824000043041400a688164402202001882020032040400860820000e102001082040030440800a0081000021010028a2040032040400030818004110100208209952108072a42100801451030002c202c820080400420814200e200c298040000058408004008100140101
  | 7, 10 => 0xc81904080020040e186010200145102caa18401953108032242100800c0103001902020000840b1020900000c810100280203404008000020880800c010100024208005004040003081000c4100001082040042041000a28810008410400100202004144080086082630412000d188400004204102c0710000145102002182080010440590621025010c20000218208000184080064080e2041200ca9084020050440800860821044020400004208002104119062100000c81000010020600430410006008000041101ca8044084110080400620806150c200001902020e0288000064080800021020028a204003004040020880800c8103
  | 7, 11 => 0x188204005004040086082800841010028a20441100802828410060145200c80044000053440f2020900001401030029a20400028412186010200016101c4082404c820080800608808010c10520880408002004070a841000010c104002102090c00880000a688164041200002802010c3008000086082d010c200840804090c310812186010042006200ca8044021a40080310209014210420000188207884308000060081e5402200ca9884001a42080000a0081800c8104c0a1040000534408006408080084103c608240990300800000308105812200820804000021040400a0081800c8102000142030c400800008608280108105
  | 7, 12 => 0x1002030c3008121007102640c82040029a204004304130a861006550820000102203901048021803100430c4200001082021a300800000308100040104208804020050040a108210062041201001082098c10480000208810000210400210201082008132201100801081000000c20800414408006208106841200841004080050040c0086082800c8101c60824090c31081000a008063041204c60824020002840e1820900630412048618840000210406186010000080101001902040050440f206410206908200000822060032040b2a621000014d103a0082400001004100020880b20c42000001c20308008810000308000108100
  | 7, 13 => 0x28a2039543080310209000000210300280200004204132a62100000c8101ca8044000000840400a008080145102001002060031040c00400825000220000108203080188032a8610010440200050044000032040400800820000a101caa184000032041000200808008110100108203403108000042080c30c420400024208005244071884100068c420000100209844208031086100500c82020021020a0032040800840800010c100421004000001840b1020900640412000019020788104800006408080108104002102080030040c002008200140102ca9904020000840f0a861000014010000210200005004040020080d00c0200
  | 7, 14 => 0x29a20400104404008408200140103000802020010040800a288080002104c0a18400000084000042081800161010021820188104808006008080140102002822040050040b2242100b2080201000802060002840b182090000006100002182080001841108401003208020000188202004304132062100000c81010d1884000051440800a0081c20c4200002802020020040f2a62102001081000001420781420800008608200145102c8190400003204080062081001081040002c2010440080000a0881000c8101a008040195008806188010064484201002102099100880800620818000e1030001c20400310404008608243100200
  | 7, 15 => 0x180208004304000084082e10022000002c20200500406806010065484201208804010c3108000020080e0016200c6082401814308000020881000c51010028a2059500880a1860100000c810284004401903208000064080d010820064100400000084041c011006000620000280206003004040064081620412040b00c4001201880218209006504120000004205804208028082100001451020001c2020050440b20209000010c105000822028010080000a0081320842010d0804010c3008032a011006204120000280203954308000003080e30412000000c2080020040e108010000108105caa184010c210800006008100006104
  | 7, 16 => 0x2c203950088000020080e2041200841004000020040e808610064041204ca988408002104071020900430c42002088040000018408008608200108104ca988401954308021003100604062000029a2040a008803100310000104105002802060010040c008408041040200000822040001840c000108161108200002182019110080310861000008010200188208000184080001080e404120000282205912108040020081c30c02000021020b90104800000b080800021030010020708104800348410200002101ca804400003104168042100654c820186188401953108100080082000c8101002802020003840c000308100140103
  | 7, 17 => 0x28020708400800006208180002101001902030840080300031004300220000182204001044061040102001041000029a2040002841320a2900420c420000218208c82008080060081000801030010820400514404000708180002103c88804099131080f18209006304120000190202001004072a8610000108105c62104000030040d0840100640c420000280204003104140001080904402000000c200002144042c86100000c4101c81904000050040608801005010c200c819040000500400006408100084101002802054032080318401006304120300180205083008020880100058022006218040140028800000508100016102
  | 7, 18 => 0x822040021040710209000010c104c600c4000e02880318a09005010820000280207852008021862100001451018618840000414408006408164402201001902039532080400860800010c10500190204003204040084082641412000029a204001044099040100000c8105001082020e008803088610060006200002102080010440c0086082d000620000180208005144080084082640c8204ca988406000084040060881654022000018820600008400004008080084101c81904000032040720421000010c104002802059010481218601000014d102ca988401854208032020902000c4100861804000053440f20209020014d102
  | 7, 19 => 0x1002040010440c0084080000411020000c205900188000064082320c4200c2a1040800514404008608262006200ca988400004104000064081420022040d2184018c1048100086082e0108200c8880401400488032a86100420802000021020940320804000708264040200001802054043080034841020480a200001902038810480400a008180145102c81904080050040800a2880800411028408240108200800006408090440200002082000041041000a008080105102001902040050040000a008180100104001882098142080000208810000a10120880400002104040040080c30c4204c6080401400388000086082800c8102
  | 7, 20 => 0xa0210400004204021062102001401010019020400514408000108080108104c4082401083108021862102644c4203000042070c41080000840800010c104c408240000100408006208132084201002182080050040000828810014d1030021820a004204031884100000c810220880400c821080400860820000a1030029a2041a430801886010261500200000802060005840b202090000140103a2a184000010040e104010063145200000042099500880610601000000610486180408005004072a01100000c110362180400003204080062080c30c42000000c2020051440590401008010c105c810040000534408002008080100104
  | 7, 21 => 0x21020990320800006088080080102c808040191008806806410000041102c090840188104802808410021080201000142010c3008000086082800c410184004400000284072a64100e5402200001902038c01880000620826148020000100204841008032a861000010c104002102080053440b2064100000c4104208804010c018800004288100016103862104010c31080000a0081e3041202a02084000050040f2262101e54c42000018a2020010040800640810014d1020b2104018c1048028084100000c0104c810840000200404240710000140101001882000031040b2a8610000016101c81904010820080000070810010c104
  | 7, 22 => 0x2802030c310802186010000108105002822021a320803102090000002102ca8044000031040c0060880e54c42040b0244000020040618821005010c2000010a2020001840400a008180002101caa184000032040800400808014510200080200000184100086082800411040018820e1a43080320a090050104200001082080031040400a008000108100ca98840180420800008608000016101001082020002840000a00810008010300108202c830081320201000000210286180400120288031842100430c4200caa18400004304130286100068c8200001902020032040800a688106841200208804020050040c004208100040100
  | 7, 23 => 0x18020600320408004008100140102c40824000002841000a08808001610200190204005144080040080001401020018220641100810004008080108105000802039131080c00a0081801401018610840140018800000108080108104000042040053440b2a01102000c81020500c4019543080000a00810008010300180208000384021884100430c4200001082020020440800a0880800121040021020a005344080086082000c8102a02104000050040c34821000690c200a021040185400800000708100084101c8082401901048000086082e4440200c800c4000031040c0020080e304120000108207813108031820900320c4204
  | 7, 24 => 0xc8804407901048000042081e3041200c8880400001004080084082430412000d1884000043041400a00815010020000218208004204100020080801081040000c20800008404004088080108105861804080043041000a2881000c8101c40804000050040400640812104020020880408003104000042881e3041202841004080050040c00840820014d1010021020800314408004008065402204000802020020440c0086082000c8102000802034031080312201000014010000004207954308021003102640802000001c2000050040a8a84100000c4104c4082408120388032a42100800c8102002182080050040400640818014d102
  | 7, 25 => 0xc600c40184008802180310000012104001902030c10080218821000000e1020028a205082008100005080c20802040002c2040043041400070825010c20000080204004104131801100430c0200a0080400000084040020080c300a2000021020800104406800110000002102002082080050040e10031006550c2000010a2020050040720a290002802200000142020010040718421006550c20000218200000184068005100038062000029a2040050040f2020902624402040000c2061a320800822010180084102001902038c1048008220101800c8104001002060001840b1820900e40c820000188203403208040064080800c8101
  | 7, 26 => 0x1822038c10480000a0081411002000029a205084108000042080c30c42040010820800104408004208180140100c40824000a01880000a0080c3108200001882070c31080310209000000e10286100400003004040042080c3041200c40824061a20080000a2881000061010d2084010c008800000108090440202001802040030040c0005080868402000021020800320404000708100041102c60824000051440f200310000006103001802070c31080322011015010c2000000420940008803088410000006101000042020041440b2a62100000c1102a01804000032040c3440100000c510300190204003144061860100640c8200
  | 7, 27 => 0x802020050040718a090000140101a0188400004204132a01101000061020021820800310412184010010440200001902020030440400030816110c200001022020010440a186210000108104c002c4000000840e8040100644c420300082202003204071220100605042000000c206003104132a64100e40802000021020b95310800004208083802200c028a4014030080318209000014d10264100405400388000005080800c81010b00c40000320413028410221080200ca9904039031080320209000000e1020021820b404308000082881001451020018820600430410344210000145102841004010c30080000640808014d102
  | 7, 28 => 0x6410840200310417102090200085102840824010c10080000a008180108105a019040400500404000108110440201002802040020040400a0881d0084200c808240000200404006408100108104a02184000042041000a0081000c8101001082050c02880000a68808000a10200080208002004040001080b20802012088040600104404000b080c20802000700c400004204100064081654c420400280202c821080618621000000a104002182080053440b2201101e54c42040d2184018c1048000086082e404120000014202005004040040881e5402200a02004000041041210401000010c105000822038c10480400a688104802200
  | 7, 29 => 0xc81904080010040c000708200140103002102098800880000200810014d10200280206001044040084082c2006200001882020002840f2242100c2040200ca8044060032040a1082100310c0200c89084038c10480310209020010c105ca908403910088072a8610000108105a021040195008810008288142006204ca988408003204040082881000c8105001882040043041000030820010c10486004400002104040086082b20c02000021020184420813108610200002102208804040032040b182090142080200001802098810480000a0080800c8101001082041a2008002c861000000e101001882040042041590401016550c200
  | 7, 30 => 0x282204c8200804008608000141103841004010c310800006408142080200208804014042080000a0080800021000029a2058c104800008288100108104c8108400003104102401100001041040021820b901048000005082500c82028420040980430802186010000041101002802000001840c822010000145102001902070c200800000708200002103a01904020010040000010800014010284082400000084021062100430c0200001082078c51480000628810000e101c22824018810480e10011006440220300100208000084003420100611412000028020400320408000308221040200000802034042080000a688180140102
  | 7, 31 => 0x2802041a430800000308142041204000802040031040c0c01100000c8102c80824001a30080000a008080145102ca8044000000840c0040880e5402200ca8044060004841000840828010c1050021820a0020040e80011000000a1020008020400310403024210000040103c600440000314408002008200108104c40824020003840c00860828010c1040021820a0030040f102090100105102a021840000008408000108080100104c8190400003204040007080e05082008401c401903208000062081001051020d21840140048800006008080006101c8082400160288002405100644842010020820800320408002008262440200
  | 7, 32 => 0x4205404308000042080c20c02040b21040108200813202090000016101002802021603880024071006550c200002102080001840a102010000041103c488040000200410008288100040101641084020005840b1020900604c4200001082034042080210401000010c10400108200001044100040881000c51010000c20788504800006408100002102002182000010040c00a00808000a10100080204000384128042100c30c4204c61004000000840400a2881104402000019020800008410006408080140102641004059500880000a00810000a10200190204c820080b18421000010c10400190202c8200804008408280080101
  | 7, 33 => 0x8400440000500404008608006840200000802038c420810004208000140102001822040050040d88201000010c104000822078c1048100003080800c8103
  | 8, 0 => 0xc206000084000086080000401020021820000500400000108000006101000142000020040800a00810000a1010001420400420400008408000080100001002020032040c0020880000c41000000420000430400002008000100100002802000001840000420818000a10000082200000184000082080000401000020820000008404000b080001401000000c20400028400000108100002100001882000021040c00400820000a10100100208000184040001080000401010001c2080000840c00640800014510100280202003204040020081000061000028a20000048410006008000041100002802040005840400840800000a102
  | 8, 1 => 0xc2000010040800620800010c1000020820000500408000508100006100000142040001840c0001081800c01000020820000008400004208000002100000822020001841000a088100080101001882000005840000640800004010000080200002004000064080800c01000028a20000500400006408000080102000822000042041000050800000a1000001c200003004000003082001081000000c206002004000060080800c810200108200003204080082082001451010002c200000384000003081800c4101001082000020040000820800004110000004204004204000007080000c4102001882040032040c004208080040100
  | 8, 2 => 0x18020800200410002008000016100001882080001840c000708200080100000802080010440c00050800000210000014202000084040084080000841030028a200002004080040081000021040018020800008410002088200006100002102080000840000010820010c100002082000004840000010808010c10400282206000084000062080800121000000c2040010441000200820010810000108202005144000020080800021020000420800028410004008000016101000802000020040000620820010c100002802020032040000a008000100104002182080031040400070800000a1000001c20000420400004008080040102
  | 8, 3 => 0x18820200200400006008000084102000822060051440000030800010410000004204004204000003082000c8104000042000001840000010810008010000218200000084000020880000061000001c200004104000001082000021000008020000420410002008000080100001082080021041000a00800000a100001902080003840000010800000210100188206002004000001080000c810200282200000584000003081801451010000c2080010440800010808004010100282200004104000060081800c410400280202000084080020080000c810300004200002104100003081801401000019020200028400000908000084101
  | 8, 4 => 0x188200001004040007080800061000021820800038400000108200140101001802000043040000840800000e10200004202004004000001080000c01000019020000018400004208000016102000042040000840800800800000210000208200001004000020880000c41000019020000310400000708000141103000822000031040c00420800004010000024208000484100086080000841020028020000320400000508000084103002182000030040c0001080000c410300004200000184000001080000841000000c202003204040080080001451000000c208000184100060081801001000002420800210400002008000140100
  | 8, 5 => 0x420000320410006408000104104000802000042040000a08800000610100280200000284000003082001001040000c208004304100003080000021000000c200004104000064081000021010028220200320410004208200145102002102000000840000a08810001610300210200002104000020080000c4100000242000050040000070810008410200004200002104080005080800061040002c206002004000064080000c8100001802000001840800a0880800c410200004202003104040003080000401000021020800210400000308100012100001902020001840c0062080000411000010820000420410004208000080100
  | 8, 6 => 0x2002000043040000030810000210400108200000484100064080000c41040001c202001044040060080800021000018820000100410000908000006100000142020030040800208820004110400014208001044100003080000c81000028a2060003840800600820000e102002082000020040000030800010c1040018020000038400004208000006104001882060042040000a28818000610100004202000184040003080001411020000c204001044100042080000c01030000420400058400008608000006102002002080040041000030810004010100210200000584000009080000021000002420000038400008608200141100
  | 8, 7 => 0x200200002104000062080000c010000210208004204100001080800801030019020200008408002088100084104001082020003840c0060080000021010001c2020005840c00860800000610000024200001004080003080001411010000c2000010440000a008100141100002182000042040000400808000e1040001420400420410000908000041100000042060020041000860800010010000100208003004080003080800841010028a2000003841000200818010c10000080206000084100062082000021000028a2000050040000050818000610200100202004304000003080000c81010008020800300410000308000141100
  | 8, 8 => 0x218200000584040040081800c81010021020000104408000308000016102002822000003840c0086082000c0100001802000000840000030800010810000024200004004100082080000c010100080204004004000084080000c0101000802060050440400010818001610100280206003004080020880000401010000c2000002840c0020880000c010200282200004204000001080000c410000190200000184000020081800c8102002102000021040000030820010c1000000c2000050040c00860800000a1030000c202002004080003080000c010000208200003104000003081001041000000c20400400400000908000100100
  | 8, 9 => 0x20820800400400000108000002104001002000032041000640808010c10000082200000384000020080000801000001c2020031041000840800010810000108202000284000007080000841000002c200002104040060080800021040021820000504400000b081001451010000c200003004100080080000801010000420000008400000308080016100002002000000840000010818010c10400218200001004000020882000061010002c2000004840000400810008010300280200000284000020880800401000000c20000104400000708180140100001882080042040000010808000a10000188200004304100064081000c4100
  | 8, 10 => 0x822000032040800800800010c1000021820000038404002008200108100000042000002841000420818010c10000188202000584040040081800021030002c2000032040c0062081000c81040002c2040010040c0003080800061000028a20000400400008408200108104002802060051440800420810000a103001882060031040000010810010c1000010820800018400000908000041100002102080051440000820820010410400100200003004000062080001081000001c20000058400006408000006100002102080051440000640810000610100190204003004000001081800411010000c2000050440000640800010c100
  | 8, 11 => 0x86082000c81020028a2040005840000640808000610300004202005044000060081800c41000018020200200410000108200002104002102000041040000208800000e10400180204001004040003082000c410200004200005004040042080000c0100000802080000840c002008200108100002182000002841000050820008410200190206005144000040081801411000000c202000184100001081800021040001c20600420400006008200104100
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 34
  | 3 => 44
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def NN : Nat → Nat
  | 2 => 4
  | 3 => 48
  | 4 => 183
  | 5 => 682
  | 6 => 1211
  | 7 => 1055
  | 8 => 396
  | 9 => 24
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 21
  | 5 => 232
  | 6 => 948
  | 7 => 2128
  | 8 => 750
  | _ => 0
def facts : List SliceFact := [(Restriction21.dom, Restriction21.roots, Restriction21.goal, 9), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 8), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 8), (Restriction24.dom, Restriction24.roots, Restriction24.goal, 8), (Restriction26.dom, Restriction26.roots, Restriction26.goal, 8), (Restriction29.dom, Restriction29.roots, Restriction29.goal, 7), (Restriction31.dom, Restriction31.roots, Restriction31.goal, 6), (Restriction33.dom, Restriction33.roots, Restriction33.goal, 6), (Restriction34.dom, Restriction34.roots, Restriction34.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 563, 10, 128, widthAt, 31, 24, 103079215104,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], true⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction26.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction29.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction31.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction33.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction34.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 24 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 36 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 48 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 60 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_60 : ∀ i, 60 ≤ i → i < 72 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_72 : ∀ i, 72 ≤ i → i < 84 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_84 : ∀ i, 84 ≤ i → i < 96 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_96 : ∀ i, 96 ≤ i → i < 108 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_108 : ∀ i, 108 ≤ i → i < 120 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_120 : ∀ i, 120 ≤ i → i < 132 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_132 : ∀ i, 132 ≤ i → i < 144 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_144 : ∀ i, 144 ≤ i → i < 156 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_156 : ∀ i, 156 ≤ i → i < 168 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_168 : ∀ i, 168 ≤ i → i < 180 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_180 : ∀ i, 180 ≤ i → i < 192 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_192 : ∀ i, 192 ≤ i → i < 204 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_204 : ∀ i, 204 ≤ i → i < 216 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_216 : ∀ i, 216 ≤ i → i < 228 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_228 : ∀ i, 228 ≤ i → i < 240 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_240 : ∀ i, 240 ≤ i → i < 252 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_252 : ∀ i, 252 ≤ i → i < 264 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_264 : ∀ i, 264 ≤ i → i < 276 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_276 : ∀ i, 276 ≤ i → i < 288 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_288 : ∀ i, 288 ≤ i → i < 300 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_300 : ∀ i, 300 ≤ i → i < 312 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_312 : ∀ i, 312 ≤ i → i < 324 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_324 : ∀ i, 324 ≤ i → i < 336 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_336 : ∀ i, 336 ≤ i → i < 348 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_348 : ∀ i, 348 ≤ i → i < 360 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_360 : ∀ i, 360 ≤ i → i < 372 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_372 : ∀ i, 372 ≤ i → i < 384 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_384 : ∀ i, 384 ≤ i → i < 396 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_396 : ∀ i, 396 ≤ i → i < 408 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_408 : ∀ i, 408 ≤ i → i < 420 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_420 : ∀ i, 420 ≤ i → i < 432 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_432 : ∀ i, 432 ≤ i → i < 444 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_444 : ∀ i, 444 ≤ i → i < 456 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_456 : ∀ i, 456 ≤ i → i < 468 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_468 : ∀ i, 468 ≤ i → i < 480 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_480 : ∀ i, 480 ≤ i → i < 492 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_492 : ∀ i, 492 ≤ i → i < 504 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_504 : ∀ i, 504 ≤ i → i < 516 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_516 : ∀ i, 516 ≤ i → i < 528 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_528 : ∀ i, 528 ≤ i → i < 540 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_540 : ∀ i, 540 ≤ i → i < 552 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 540 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_552 : ∀ i, 552 ≤ i → i < 563 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 552 = true)
theorem tagChecked : ∀ i, 0 ≤ i → i < 563 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48))) (range_split (range_split tagChecked_60 (range_split tagChecked_72 tagChecked_84)) (range_split tagChecked_96 (range_split tagChecked_108 tagChecked_120)))) (range_split (range_split (range_split tagChecked_132 (range_split tagChecked_144 tagChecked_156)) (range_split tagChecked_168 (range_split tagChecked_180 tagChecked_192))) (range_split (range_split tagChecked_204 (range_split tagChecked_216 tagChecked_228)) (range_split tagChecked_240 (range_split tagChecked_252 tagChecked_264))))) (range_split (range_split (range_split (range_split tagChecked_276 (range_split tagChecked_288 tagChecked_300)) (range_split tagChecked_312 (range_split tagChecked_324 tagChecked_336))) (range_split (range_split tagChecked_348 (range_split tagChecked_360 tagChecked_372)) (range_split tagChecked_384 (range_split tagChecked_396 tagChecked_408)))) (range_split (range_split (range_split tagChecked_420 (range_split tagChecked_432 tagChecked_444)) (range_split tagChecked_456 (range_split tagChecked_468 tagChecked_480))) (range_split (range_split tagChecked_492 (range_split tagChecked_504 tagChecked_516)) (range_split tagChecked_528 (range_split tagChecked_540 tagChecked_552))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z2_0 : ∀ i, 0 ≤ i → i < 4 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 4 0 = true)
theorem z2 : ∀ i, 0 ≤ i → i < 4 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 36 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 48 → dat.check 3 i = true := (range_split (range_split z3_0 z3_12) (range_split z3_24 z3_36))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_180 : ∀ i, 180 ≤ i → i < 183 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 3 180 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 183 → dat.check 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36)) (range_split (range_split z4_48 z4_60) (range_split z4_72 z4_84))) (range_split (range_split (range_split z4_96 z4_108) (range_split z4_120 z4_132)) (range_split (range_split z4_144 z4_156) (range_split z4_168 z4_180))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_372 : ∀ i, 372 ≤ i → i < 384 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_384 : ∀ i, 384 ≤ i → i < 396 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_396 : ∀ i, 396 ≤ i → i < 408 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_408 : ∀ i, 408 ≤ i → i < 420 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_420 : ∀ i, 420 ≤ i → i < 432 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_432 : ∀ i, 432 ≤ i → i < 444 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_444 : ∀ i, 444 ≤ i → i < 456 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_456 : ∀ i, 456 ≤ i → i < 468 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_468 : ∀ i, 468 ≤ i → i < 480 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_480 : ∀ i, 480 ≤ i → i < 492 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_492 : ∀ i, 492 ≤ i → i < 504 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_504 : ∀ i, 504 ≤ i → i < 516 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_516 : ∀ i, 516 ≤ i → i < 528 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_528 : ∀ i, 528 ≤ i → i < 540 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_540 : ∀ i, 540 ≤ i → i < 552 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 540 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_552 : ∀ i, 552 ≤ i → i < 564 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_564 : ∀ i, 564 ≤ i → i < 576 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 564 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_576 : ∀ i, 576 ≤ i → i < 588 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_588 : ∀ i, 588 ≤ i → i < 600 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 588 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_600 : ∀ i, 600 ≤ i → i < 612 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_612 : ∀ i, 612 ≤ i → i < 624 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 612 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_624 : ∀ i, 624 ≤ i → i < 636 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_636 : ∀ i, 636 ≤ i → i < 648 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 636 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_648 : ∀ i, 648 ≤ i → i < 660 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_660 : ∀ i, 660 ≤ i → i < 672 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 660 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_672 : ∀ i, 672 ≤ i → i < 682 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 10 672 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 682 → dat.check 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split (range_split z5_36 z5_48) (range_split z5_60 z5_72))) (range_split (range_split z5_84 (range_split z5_96 z5_108)) (range_split (range_split z5_120 z5_132) (range_split z5_144 z5_156)))) (range_split (range_split (range_split z5_168 (range_split z5_180 z5_192)) (range_split (range_split z5_204 z5_216) (range_split z5_228 z5_240))) (range_split (range_split z5_252 (range_split z5_264 z5_276)) (range_split (range_split z5_288 z5_300) (range_split z5_312 z5_324))))) (range_split (range_split (range_split (range_split z5_336 (range_split z5_348 z5_360)) (range_split (range_split z5_372 z5_384) (range_split z5_396 z5_408))) (range_split (range_split z5_420 (range_split z5_432 z5_444)) (range_split (range_split z5_456 z5_468) (range_split z5_480 z5_492)))) (range_split (range_split (range_split z5_504 (range_split z5_516 z5_528)) (range_split (range_split z5_540 z5_552) (range_split z5_564 z5_576))) (range_split (range_split (range_split z5_588 z5_600) (range_split z5_612 z5_624)) (range_split (range_split z5_636 z5_648) (range_split z5_660 z5_672))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_372 : ∀ i, 372 ≤ i → i < 384 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_384 : ∀ i, 384 ≤ i → i < 396 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_396 : ∀ i, 396 ≤ i → i < 408 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_408 : ∀ i, 408 ≤ i → i < 420 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_420 : ∀ i, 420 ≤ i → i < 432 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_432 : ∀ i, 432 ≤ i → i < 444 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_444 : ∀ i, 444 ≤ i → i < 456 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_456 : ∀ i, 456 ≤ i → i < 468 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_468 : ∀ i, 468 ≤ i → i < 480 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_480 : ∀ i, 480 ≤ i → i < 492 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_492 : ∀ i, 492 ≤ i → i < 504 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_504 : ∀ i, 504 ≤ i → i < 516 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_516 : ∀ i, 516 ≤ i → i < 528 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_528 : ∀ i, 528 ≤ i → i < 540 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_540 : ∀ i, 540 ≤ i → i < 552 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 540 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_552 : ∀ i, 552 ≤ i → i < 564 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_564 : ∀ i, 564 ≤ i → i < 576 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 564 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_576 : ∀ i, 576 ≤ i → i < 588 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_588 : ∀ i, 588 ≤ i → i < 600 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 588 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_600 : ∀ i, 600 ≤ i → i < 612 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_612 : ∀ i, 612 ≤ i → i < 624 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 612 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_624 : ∀ i, 624 ≤ i → i < 636 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_636 : ∀ i, 636 ≤ i → i < 648 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 636 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_648 : ∀ i, 648 ≤ i → i < 660 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_660 : ∀ i, 660 ≤ i → i < 672 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 660 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_672 : ∀ i, 672 ≤ i → i < 684 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_684 : ∀ i, 684 ≤ i → i < 696 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 684 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_696 : ∀ i, 696 ≤ i → i < 708 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_708 : ∀ i, 708 ≤ i → i < 720 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 708 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_720 : ∀ i, 720 ≤ i → i < 732 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_732 : ∀ i, 732 ≤ i → i < 744 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 732 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_744 : ∀ i, 744 ≤ i → i < 756 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_756 : ∀ i, 756 ≤ i → i < 768 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 756 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_768 : ∀ i, 768 ≤ i → i < 780 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_780 : ∀ i, 780 ≤ i → i < 792 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 780 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_792 : ∀ i, 792 ≤ i → i < 804 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_804 : ∀ i, 804 ≤ i → i < 816 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 804 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_816 : ∀ i, 816 ≤ i → i < 828 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_828 : ∀ i, 828 ≤ i → i < 840 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 828 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_840 : ∀ i, 840 ≤ i → i < 852 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_852 : ∀ i, 852 ≤ i → i < 864 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 852 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_864 : ∀ i, 864 ≤ i → i < 876 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_876 : ∀ i, 876 ≤ i → i < 888 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 876 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_888 : ∀ i, 888 ≤ i → i < 900 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_900 : ∀ i, 900 ≤ i → i < 912 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 900 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_912 : ∀ i, 912 ≤ i → i < 924 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_924 : ∀ i, 924 ≤ i → i < 936 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 924 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_936 : ∀ i, 936 ≤ i → i < 948 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_948 : ∀ i, 948 ≤ i → i < 960 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 948 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_960 : ∀ i, 960 ≤ i → i < 972 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_972 : ∀ i, 972 ≤ i → i < 984 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 972 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_984 : ∀ i, 984 ≤ i → i < 996 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_996 : ∀ i, 996 ≤ i → i < 1008 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 996 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1020 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1020 : ∀ i, 1020 ≤ i → i < 1032 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1020 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1032 : ∀ i, 1032 ≤ i → i < 1044 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1044 : ∀ i, 1044 ≤ i → i < 1056 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1044 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1068 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1068 : ∀ i, 1068 ≤ i → i < 1080 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1068 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1080 : ∀ i, 1080 ≤ i → i < 1092 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1092 : ∀ i, 1092 ≤ i → i < 1104 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1092 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1116 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1116 : ∀ i, 1116 ≤ i → i < 1128 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1116 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1128 : ∀ i, 1128 ≤ i → i < 1140 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1140 : ∀ i, 1140 ≤ i → i < 1152 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1140 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1164 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1164 : ∀ i, 1164 ≤ i → i < 1176 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1164 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1176 : ∀ i, 1176 ≤ i → i < 1188 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1188 : ∀ i, 1188 ≤ i → i < 1200 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1188 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1211 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 11 1200 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 1211 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split z6_36 (range_split z6_48 z6_60))) (range_split (range_split z6_72 (range_split z6_84 z6_96)) (range_split z6_108 (range_split z6_120 z6_132)))) (range_split (range_split (range_split z6_144 (range_split z6_156 z6_168)) (range_split z6_180 (range_split z6_192 z6_204))) (range_split (range_split z6_216 (range_split z6_228 z6_240)) (range_split (range_split z6_252 z6_264) (range_split z6_276 z6_288))))) (range_split (range_split (range_split (range_split z6_300 (range_split z6_312 z6_324)) (range_split z6_336 (range_split z6_348 z6_360))) (range_split (range_split z6_372 (range_split z6_384 z6_396)) (range_split z6_408 (range_split z6_420 z6_432)))) (range_split (range_split (range_split z6_444 (range_split z6_456 z6_468)) (range_split z6_480 (range_split z6_492 z6_504))) (range_split (range_split z6_516 (range_split z6_528 z6_540)) (range_split (range_split z6_552 z6_564) (range_split z6_576 z6_588)))))) (range_split (range_split (range_split (range_split (range_split z6_600 (range_split z6_612 z6_624)) (range_split z6_636 (range_split z6_648 z6_660))) (range_split (range_split z6_672 (range_split z6_684 z6_696)) (range_split z6_708 (range_split z6_720 z6_732)))) (range_split (range_split (range_split z6_744 (range_split z6_756 z6_768)) (range_split z6_780 (range_split z6_792 z6_804))) (range_split (range_split z6_816 (range_split z6_828 z6_840)) (range_split (range_split z6_852 z6_864) (range_split z6_876 z6_888))))) (range_split (range_split (range_split (range_split z6_900 (range_split z6_912 z6_924)) (range_split z6_936 (range_split z6_948 z6_960))) (range_split (range_split z6_972 (range_split z6_984 z6_996)) (range_split (range_split z6_1008 z6_1020) (range_split z6_1032 z6_1044)))) (range_split (range_split (range_split z6_1056 (range_split z6_1068 z6_1080)) (range_split z6_1092 (range_split z6_1104 z6_1116))) (range_split (range_split z6_1128 (range_split z6_1140 z6_1152)) (range_split (range_split z6_1164 z6_1176) (range_split z6_1188 z6_1200)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_372 : ∀ i, 372 ≤ i → i < 384 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_384 : ∀ i, 384 ≤ i → i < 396 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_396 : ∀ i, 396 ≤ i → i < 408 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_408 : ∀ i, 408 ≤ i → i < 420 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_420 : ∀ i, 420 ≤ i → i < 432 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_432 : ∀ i, 432 ≤ i → i < 444 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_444 : ∀ i, 444 ≤ i → i < 456 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_456 : ∀ i, 456 ≤ i → i < 468 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_468 : ∀ i, 468 ≤ i → i < 480 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_480 : ∀ i, 480 ≤ i → i < 492 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_492 : ∀ i, 492 ≤ i → i < 504 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_504 : ∀ i, 504 ≤ i → i < 516 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_516 : ∀ i, 516 ≤ i → i < 528 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_528 : ∀ i, 528 ≤ i → i < 540 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_540 : ∀ i, 540 ≤ i → i < 552 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 540 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_552 : ∀ i, 552 ≤ i → i < 564 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_564 : ∀ i, 564 ≤ i → i < 576 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 564 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_576 : ∀ i, 576 ≤ i → i < 588 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_588 : ∀ i, 588 ≤ i → i < 600 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 588 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_600 : ∀ i, 600 ≤ i → i < 612 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_612 : ∀ i, 612 ≤ i → i < 624 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 612 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_624 : ∀ i, 624 ≤ i → i < 636 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_636 : ∀ i, 636 ≤ i → i < 648 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 636 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_648 : ∀ i, 648 ≤ i → i < 660 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_660 : ∀ i, 660 ≤ i → i < 672 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 660 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_672 : ∀ i, 672 ≤ i → i < 684 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_684 : ∀ i, 684 ≤ i → i < 696 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 684 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_696 : ∀ i, 696 ≤ i → i < 708 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_708 : ∀ i, 708 ≤ i → i < 720 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 708 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_720 : ∀ i, 720 ≤ i → i < 732 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_732 : ∀ i, 732 ≤ i → i < 744 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 732 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_744 : ∀ i, 744 ≤ i → i < 756 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_756 : ∀ i, 756 ≤ i → i < 768 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 756 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_768 : ∀ i, 768 ≤ i → i < 780 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_780 : ∀ i, 780 ≤ i → i < 792 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 780 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_792 : ∀ i, 792 ≤ i → i < 804 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_804 : ∀ i, 804 ≤ i → i < 816 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 804 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_816 : ∀ i, 816 ≤ i → i < 828 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_828 : ∀ i, 828 ≤ i → i < 840 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 828 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_840 : ∀ i, 840 ≤ i → i < 852 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_852 : ∀ i, 852 ≤ i → i < 864 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 852 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_864 : ∀ i, 864 ≤ i → i < 876 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_876 : ∀ i, 876 ≤ i → i < 888 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 876 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_888 : ∀ i, 888 ≤ i → i < 900 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_900 : ∀ i, 900 ≤ i → i < 912 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 900 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_912 : ∀ i, 912 ≤ i → i < 924 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_924 : ∀ i, 924 ≤ i → i < 936 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 924 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_936 : ∀ i, 936 ≤ i → i < 948 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_948 : ∀ i, 948 ≤ i → i < 960 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 948 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_960 : ∀ i, 960 ≤ i → i < 972 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_972 : ∀ i, 972 ≤ i → i < 984 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 972 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_984 : ∀ i, 984 ≤ i → i < 996 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_996 : ∀ i, 996 ≤ i → i < 1008 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 996 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1020 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1020 : ∀ i, 1020 ≤ i → i < 1032 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 1020 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1032 : ∀ i, 1032 ≤ i → i < 1044 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 1032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1044 : ∀ i, 1044 ≤ i → i < 1055 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 11 1044 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 1055 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 (range_split z7_36 z7_48))) (range_split (range_split z7_60 (range_split z7_72 z7_84)) (range_split z7_96 (range_split z7_108 z7_120)))) (range_split (range_split (range_split z7_132 z7_144) (range_split z7_156 (range_split z7_168 z7_180))) (range_split (range_split z7_192 (range_split z7_204 z7_216)) (range_split z7_228 (range_split z7_240 z7_252))))) (range_split (range_split (range_split (range_split z7_264 z7_276) (range_split z7_288 (range_split z7_300 z7_312))) (range_split (range_split z7_324 (range_split z7_336 z7_348)) (range_split z7_360 (range_split z7_372 z7_384)))) (range_split (range_split (range_split z7_396 z7_408) (range_split z7_420 (range_split z7_432 z7_444))) (range_split (range_split z7_456 (range_split z7_468 z7_480)) (range_split z7_492 (range_split z7_504 z7_516)))))) (range_split (range_split (range_split (range_split (range_split z7_528 z7_540) (range_split z7_552 (range_split z7_564 z7_576))) (range_split (range_split z7_588 (range_split z7_600 z7_612)) (range_split z7_624 (range_split z7_636 z7_648)))) (range_split (range_split (range_split z7_660 z7_672) (range_split z7_684 (range_split z7_696 z7_708))) (range_split (range_split z7_720 (range_split z7_732 z7_744)) (range_split z7_756 (range_split z7_768 z7_780))))) (range_split (range_split (range_split (range_split z7_792 z7_804) (range_split z7_816 (range_split z7_828 z7_840))) (range_split (range_split z7_852 (range_split z7_864 z7_876)) (range_split z7_888 (range_split z7_900 z7_912)))) (range_split (range_split (range_split z7_924 z7_936) (range_split z7_948 (range_split z7_960 z7_972))) (range_split (range_split z7_984 (range_split z7_996 z7_1008)) (range_split z7_1020 (range_split z7_1032 z7_1044)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_372 : ∀ i, 372 ≤ i → i < 384 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_384 : ∀ i, 384 ≤ i → i < 396 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 384 = true)
theorem z8 : ∀ i, 0 ≤ i → i < 396 → dat.check 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_12) (range_split z8_24 z8_36)) (range_split (range_split z8_48 z8_60) (range_split z8_72 z8_84))) (range_split (range_split (range_split z8_96 z8_108) (range_split z8_120 z8_132)) (range_split (range_split z8_144 z8_156) (range_split z8_168 z8_180)))) (range_split (range_split (range_split (range_split z8_192 z8_204) (range_split z8_216 z8_228)) (range_split (range_split z8_240 z8_252) (range_split z8_264 z8_276))) (range_split (range_split (range_split z8_288 z8_300) (range_split z8_312 z8_324)) (range_split (range_split z8_336 z8_348) (range_split z8_360 (range_split z8_372 z8_384))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 12 = true)
theorem z9 : ∀ i, 0 ≤ i → i < 24 → dat.check 9 i = true := (range_split z9_0 z9_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z10_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 10 i = true :=
  span_ok (by decide +kernel : span (dat.check 10) 1 0 = true)
theorem z10 : ∀ i, 0 ≤ i → i < 1 → dat.check 10 i = true := z10_0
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
theorem rootChecked_6 : ∀ i, 6 ≤ i → i < 11 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 5 6 = true)
theorem rootChecked : ∀ i, 6 ≤ i → i < 11 → dat.root i = true := rootChecked_6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 11 :=
  dat.lower 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Top
def target (x : Fin 7 → Bool) : Bool := (311925503030045901455029453947788101632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [16, 14]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114548

theorem PEqualNP.Outside.L_meta_114548 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 311925503030045901455029453947788101632 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 311925503030045901455029453947788101632 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 311925503030045901455029453947788101632 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (311925503030045901455029453947788101632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114548.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [16, 14]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
