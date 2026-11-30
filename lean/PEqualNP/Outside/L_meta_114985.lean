import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114985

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
def dom : Nat := 0xf000f000000000
def goal : Nat := 0xe0008000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (37, 39), (37, 53), (38, 39), (38, 54), (52, 53), (52, 54), (36, 39), (36, 53), (36, 54), (37, 55), (38, 55), (52, 55),
  (36, 55)]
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
def dom : Nat := 0xf000f000f000f0
def goal : Nat := 0xe0008000c00080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(67555025202708480, 21, 53)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xf0f00000f0f0
def goal : Nat := 0xe0800000a080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction2
namespace Restriction3
def dom : Nat := 0xf0f0f0f000000000
def goal : Nat := 0xe0e0e08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(17294086451893370880, 37, 45)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction3
namespace Restriction4
def dom : Nat := 0xf0f0000000000000f0f0
def goal : Nat := 0xe0c0000000000000a080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (5, 7), (5, 13), (6, 7), (6, 70), (12, 13), (14, 15), (14, 78), (68, 70), (69, 71), (69, 77), (76, 77), (76, 78),
  (4, 7), (4, 13), (4, 15), (4, 70), (4, 71), (4, 77), (4, 78), (5, 79), (6, 79), (12, 79), (14, 79), (68, 79),
  (69, 79), (76, 79), (4, 79)]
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
def dom : Nat := 0xf0f0f0f0
def goal : Nat := 0xe0c0a080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction5
namespace Restriction6
def dom : Nat := 0xf0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0e080e0c0a080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (5, 7), (5, 13), (6, 7), (6, 22), (12, 13), (14, 15), (14, 30), (14, 46), (20, 22), (21, 23), (21, 29), (21, 53),
  (28, 29), (28, 30), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (38, 54), (44, 45), (44, 46), (52, 53), (52, 54),
  (60, 61), (60, 62), (4, 7), (4, 13), (4, 15), (4, 22), (4, 23), (4, 29), (4, 30), (4, 39), (4, 45), (4, 46),
  (4, 53), (4, 54), (4, 61), (4, 62), (5, 63), (6, 63), (12, 63), (14, 63), (20, 63), (21, 63), (28, 63), (37, 63),
  (38, 63), (44, 63), (52, 63), (60, 63), (4, 63)]
def dictW : Nat → Nat
  | 0 => 0xf000f000f000f0005000500050005000300030003000300000f0f00000f0f000005050000050500000303000003030000000f0000000f000000000f0f0f0f0
  | 1 => 0xa080a080a080a0808080808080808080707070707070707050505050505050504040404040404040303030303030303020202020202020201010101010101010
  | 2 => 0xc0c08080c0c08080c080c080c080c080b0b0b0b0b0b0b0b0a0a0a0a0a0a0a0a0a0a0a0a000000000a0a0a080a0a0a080a0a0a000a0a0a000a0a08080a0a08080
  | 3 => 0xe0e0e0e000000000e0e00000e0e00000e000e000e000e000d0d0d0d0d0d0d0d0c0c0c0c0c0c0c0c0c0c0c0c000000000c0c0c080c0c0c080c0c0c000c0c0c000
  | 4 => 0xf080f080f080f080f050f050f050f050f030f030f030f030f010f010f010f010f000f000f000f000e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0e0e0e0e0a0a0a0a0
  | 5 => 0xf0f00000f0f00000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f0c0f000f000f0c0f080f0c0f080f0a0f0a0f0a0f0a0f0a0f0a0f000f000f0a0f0a000000000
  | 6 => 0xf0f0c0c000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f0a080f0f0a080f0f08080f0f08080f0f05050f0f05050f0f03030f0f03030f0f01010f0f01010
  | 7 => 0xf0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f00000000000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0c0c0f0f00000
  | 8 => 0xf0f0f0f080808080
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x9877ffe1f007e4a17fff0c7004e307fff81f801f07ffffc003fff
  | 1 => 0xad9fffe67e787d44bfff3380432963fff9839e0738ffffc3fc0ff
  | 2 => 0x8500000700767bd7ffffc7fc4c1420000039c07e54fffff03110
  | 3 => 0x3ffffffffffffff5efffffe31fc
  | 4 => 0x40000000e000008000000038000400000001c000200000000e00
  | 5 => 0x200000000383debffffe3fe260a1000001ce03
  | 6 => 0x8500000700760400000038000001000000001c000800000000e0
  | 7 => 0xc0000007e0000080000000380001000000001c1f5efffffe31fc
  | 8 => 0x526000198187806ac00003f3bbc31400001f81d81a100000fce03
  | 9 => 0x52600019818787d7bfffff8c7f3dfbffffe3ffe7e5cfffff031f0
  | 10 => 0x52600019818782bb4000cc7fbcd598000663e1e0a80000331c000
  | 11 => 0x6380001e01f802fbc000cfffbfd69c00067c61f8b4c00033e30f0
  | 12 => 0x6380001e01f807dfbfffff8fff3debffffe3fe27e74fffff03f10
  | 13 => 0x6800001e7000033c4000f07fc0d9e0000783fe00c700003c03f00
  | 14 => 0x7000001f8000037ec000f3fffbdaf400079c7fd8d700003ce3f00
  | 15 => 0x7c00001ffe0003df8000ff8fff1dfa0007e3ffe6e7c0003f03ff0
  | 16 => 0xf800003ffc000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x40012004000001020420048000040804800a00001fc00377f
  | 1 => 0x193265a5868000808220042000020008210000000e1c36c0b7
  | 2 => 0x54915610e400015225467048000a912a338240000000000000
  | 3 => 0xfffa36e896b1bfffc0950090894001fb57fb7bb4000a922ac21c8
  | 4 => 0xfffab00a9e4007ffd5b754f78dfffea9b2a33c65fff52d5435e25
  | 5 => 0xfffd1bb4531b6fffe2d58998b97ffeadbaa7bc6ffff56dd53de37
  | 6 => 0xfffd5bb5731f6fffea80ab90203fff56ed5cc7dbfffa972ac23e8
  | 7 => 0xfffff01ffe4407fffc78f24fd23fff9b366969e5fffab76ae63ed
  | 8 => 0xfffe6cd9a5a797fffffffffffffffffeefffd7dbffffedfffdeb7
  | 9 => 0xfffe7ef9b7b7bffffb6eef2d7ebfffbb36eb79e5fffcd9b34b4f2
  | 10 => 0xffff7ffdf7bffffff7f7ddffbdffffbf36eff9e5fffde0377c880
  | 11 => 0xffff8f1e49fa47ffffffffffffffffdfff7deffffffef9bbef4f2
  | 12 => 0xffff9fbe5bfb6ffffe78fb4ff23fffebd7b37eb5ffff1e3c93f48
  | 13 => 0xffffd01f7a4407fffdfff6ffdfffffefc7b7fe91ffff7ffdbff7f
  | 14 => 0xffffe01fec4407fffffffffffffffff7efdeffdbffffbe3ef7fc8
  | 15 => 0xfffff01ffe4407ffffffffffffffffffffffffffffffdfbfdbffa
  | 16 => 0x1ffffe57ffcaa5
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x6e8cb94480bd3a247e78e8e45ea0d8f47ecd3a2480cd1a24
  | 4, 0 => 0x7ebd1a21eafdb2336415faf468872bf4688f0e57ee519728addb2336515fb6466c8abf5e9d1145467cf1b28afd7a23a395faf4688babf668cd9455e7ce9b28aed7ad36515faf5a60a2bf5e9d10e580bd39b28afda2336515fb0466ca2bf3c74d9457ebd69628afd7ab36515faf466c92bf5e8cc9457ecd1a236b017a344395fb34e6ca2af5aa0d9455e8d11f1caedb2336515faf546c7abf5e9cd945
  | 4, 1 => 0xfd7a436515fb3468872c0668cd945
  | 5, 0 => 0x8cd9408015faf466ca0367ec57a33651803f5e8c60a57ecd7a33651802f465050057ebd19b282d9fb65e8d11b600fd7a336315faf466cb9467ebd11d36519faf4688a0e67ebd1a136519faf466ca0d600bd42336515faf4a8cd94600bd19b180140375e8cd9457ef97a336519fbc6c8cd94600fcd940e115fb55e8cd9467ebd1a036519faf4688d8e67ef57a336519faf4670d9467ebd39b2839803f5e5050757ebd4a336519faf466ca0667ebd19b2821803f5e9cd945
  | 5, 1 => 0x7ebd19b2805803f5e8d10e572dd7a336519faf466ca0c678ed7a336519faf466ca1067ebd6aa365197a3447cd9467ebd19b2815802f467cd9457ebd19b2c519fb3466ca0e67ebd19b2a519faf466ca1165ea942336519faf466ca09600fd19414115faf466ca0f600fd9a336515faf466ca0e67ebd6a344519fbc5eb4d94600ed7a336515faf466ca0267ebd3a336519fb96c8cd94600fd7a328295faf5c8cd9467ebd62336519faf4688d94600fd19b18115fa34478d946
  | 5, 2 => 0x1fba5e8cd94600fd79b181d402f365038057ebd3233651a02f466ca0e67ee17a336519faf466cc1467ec97a336519faf466ca0a6
  | 6, 0 => 0x1faf5a8cd9467ebd52336519faf466ca0a67ebd19b28319fb65e8cd9467ef17a336519faf466ca13600fd19b28115faf466ca0e600fd7a328295faf4688d94600fd7a33651403f5e8cd8c500bd19b28015faf466cd1467ee57a33651803f5e6ca075
  | 7, 0 => 0x3f5e8cd945
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xf1031999b8989876aa576329d2cd2c
  | 4, 0 => 0xf9403f5dffead78e16bddb084d89bdd0956c4778bbc83b9aaab5afbaf9b3a773a984ac9721b867976ef476810f62a8b57a044f8ec4d14b40aef3f5bb36b8f34b4232d4f2e2c72c51a212e91de20165fe0f2a50c92c03ea7
  | 5, 0 => 0xd8ca4d89bdd6200cfbb9ce7bfcd4eabfcf5be766bd8c2b7a1ab71d7b3e4bae28fabf10a9384a7bcfa5ab59f7099721b96a0994a869400991a6b908a88fa248f3ca8732a8534484cce80b257e6a478abe781dc71dd66d4b46d46a6bc5a66fa264b36630fe5ff19564f84f8a24865d45c6443df340944400dc3fb913e44934842343672e6602df222db0a2dab529079239c720ad71d42618f48101320f4c203ea7
  | 5, 1 => 0xff654f6015efb4dede76ea566e7efddfd2bdc856dc422
  | 6, 0 => 0xe2e32e2819dc422cfbb9cc052b6b2dad3f39856496a098732a80b2579dd95ff1959a513a97f11b900fed5
  | 7, 0 => 0x79dd9
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xd96a098bc56940047a9e4083e2ccc21c35f
  | 5, 0 => 0x82f0f2678f
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xc4101c8100c8100c0100c0100c8101c4101
  | 5, 0 => 0xc9102c9102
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
  | 4 => 7
  | 5 => 2
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 5), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 65, 7, 64, widthAt, 20, 20, 85899345920,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], true⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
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
theorem tagChecked_60 : ∀ i, 60 ≤ i → i < 65 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 5 60 = true)
theorem tagChecked : ∀ i, 0 ≤ i → i < 65 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split tagChecked_36 (range_split tagChecked_48 tagChecked_60)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 6 0 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 6 → dat.check 3 i = true := z3_0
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
theorem z4_24 : ∀ i, 24 ≤ i → i < 35 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 11 24 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 35 → dat.check 4 i = true := (range_split z4_0 (range_split z4_12 z4_24))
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
theorem z5_72 : ∀ i, 72 ≤ i → i < 73 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 1 72 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 73 → dat.check 5 i = true := (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split (range_split z5_36 z5_48) (range_split z5_60 z5_72)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_12 : ∀ i, 12 ≤ i → i < 17 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 5 12 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 17 → dat.check 6 i = true := (range_split z6_0 z6_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 1 0 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 1 → dat.check 7 i = true := z7_0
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
theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 8 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 4 4 = true)
theorem rootChecked : ∀ i, 4 ≤ i → i < 8 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 8 :=
  dat.lower 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction6
namespace Restriction7
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0e0c0e0c0e0c0e0e0e080e0c0a080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320265757102059730301108577278172856320, 6, 70)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeae8ea88eac8aa88
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17361641481138401520, 18, 22)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xf000f00000000000f000f000000000
def goal : Nat := 0xe000c00000000000e0008000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1246170260807362054288341569560903680, 38, 102)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xff00ff00000000
def goal : Nat := 0xe8008800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(67555025202708480, 49, 53)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction10
namespace Restriction11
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
end Restriction11
namespace Restriction12
def dom : Nat := 0xff00ff000000000000000000000000
def goal : Nat := 0xe800c8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(1324035698926381045275276563951124480, 101, 117)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xff000000000000
def goal : Nat := 0xe8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f0, 12)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction13
namespace Restriction14
def dom : Nat := 0xff00ff0000000000ff00ff00000000
def goal : Nat := 0xe800c80000000000e8008800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (33, 35), (34, 35), (37, 39), (37, 53), (38, 39), (38, 54), (38, 102), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53),
  (52, 54), (97, 99), (98, 99), (98, 102), (100, 102), (101, 103), (101, 117), (113, 115), (113, 117), (114, 115), (114, 118), (116, 117),
  (116, 118), (32, 35), (32, 39), (32, 51), (32, 53), (32, 54), (32, 99), (32, 102), (32, 103), (32, 115), (32, 117), (32, 118),
  (33, 119), (34, 119), (37, 119), (38, 119), (49, 119), (50, 119), (52, 119), (97, 119), (98, 119), (100, 119), (101, 119), (113, 119),
  (114, 119), (116, 119), (32, 119)]
def dictW : Nat → Nat
  | 0 => 0xee00ee0000000000ee00ee00000000ee00000000000000ee000000000000e000e00000000000e000e000000000cc00cc0000000000cc00cc00000000aa00aa0000000000aa00aa00000000880088000000000088008800000000550055000000000055005500000000330033000000000033003300000000
  | 1 => 0xff00ff000000000000000000000000ff00000000000000ff000000000000f000f00000000000f000f000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x192a0003c431a00000000000039b57fff0ef396ed5fff9f398d
  | 1 => 0x3b7e000fdcffe60c0001e01e0020600003003e112a00060c672
  | 2 => 0xfe00007ff8001c38000fc0fc0264c00187187c
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffeebd7cd73ffffcd38a98a5c000450a0ca300000410940908
  | 1 => 0xfffffffffffffffff8e7f07ea3fffedaebcebe7fffbef6bf6f7
  | 2 => 0x1fffff07ff8103ffff1cfe0fd47fffdb5d79d7c
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xa9524
  | 4, 0 => 0xa86435a95435a98725
  | 5, 0 => 0xa984150a98305a984306a984316a987436a984326
  | 6, 0 => 0xa98435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x40dc
  | 4, 0 => 0xda6a74785bf2
  | 5, 0 => 0xefb5ebbfeb10e59f8f8e2a38
  | 6, 0 => 0x6899
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xe349c766a55d8df8689933052613
  | 5, 0 => 0xfcf8f9e8f632e50ed25ed17acdddccf9caaac30ec2c4b875b3f4adea96128d2c8b367ada7215689a689953f4472b3567344f30e61444129610aa0fc3
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x1d88
  | 5, 0 => 0x1044f1470c02d9d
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
def facts : List SliceFact := [(Restriction9.dom, Restriction9.roots, Restriction9.goal, 5), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 5), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 5), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 120, widthAt, 2, 16, 68719476736,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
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
end Restriction14
namespace Restriction15
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal : Nat := 0xe800c800c800c800e8008800c80088
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1324055902107822182753140131936337920, 21, 53)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeae8eac800000000eae8ea8800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338958310939602478784803873775702507520, 33, 41)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0xf0f0000000000000f0f000000000
def goal : Nat := 0xe0c0000000000000e08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction9.lower
end Restriction17
namespace Restriction18
def dom : Nat := 0xf0f00000f0f00000f0f00000f0f0
def goal : Nat := 0xe0c00000e0c00000e0800000a080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4886793063879824343034704439541760, 14, 46)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xeac80000eac80000ea880000aa88
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4886793065017619517501109583278320, 42, 46)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction18.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0xff000000ff00000000000000000000
def goal : Nat := 0xe8000000c800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction12.lower
end Restriction20
namespace Restriction21
def dom : Nat := 0xff00ff00ff00ff0000000000000000
def goal : Nat := 0xe800c800c800c80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(1324035699234657129277007003501199360, 101, 117)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Restriction21
namespace Restriction22
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeae8eac8eac8eac80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338958311018522360474325031204914462720, 65, 73)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction21.lower)
end Restriction22
namespace Restriction23
def dom : Nat := 0xffff0000ffff0000
def goal : Nat := 0xeae80000eac80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xff000000ff000000ff000000ff00, 8), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction18.lower
end Restriction23
namespace Restriction24
def dom : Nat := 0xf0f0f0f000000000f0f0f0f0
def goal : Nat := 0xe0c0e0c000000000e0c0a080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74566544553830327499919196160, 6, 22)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction24
namespace Restriction25
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeac8eac800000000eac8aa88
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74567682349004793905062932720, 18, 22)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction24.lower)
end Restriction25
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeae8eac8eac8eac8eae8ea88eac8aa88
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 3), (1, 9), (2, 3), (5, 7), (5, 13), (6, 7), (6, 22), (6, 70), (8, 9), (10, 11), (12, 13), (14, 15),
  (14, 30), (14, 46), (14, 78), (17, 19), (17, 25), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (21, 53), (24, 25),
  (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (33, 41), (34, 35), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46),
  (38, 54), (38, 102), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54),
  (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (65, 67), (65, 73), (66, 67), (66, 70), (68, 70),
  (69, 71), (69, 77), (72, 73), (74, 75), (74, 78), (76, 77), (76, 78), (81, 83), (81, 89), (82, 83), (82, 86), (84, 86),
  (85, 87), (85, 93), (85, 117), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (97, 99), (97, 105), (98, 99), (98, 102),
  (100, 102), (101, 103), (101, 109), (101, 117), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 117), (113, 121),
  (114, 115), (114, 118), (116, 117), (116, 118), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126), (0, 3), (0, 7), (0, 9),
  (0, 11), (0, 13), (0, 15), (0, 19), (0, 22), (0, 23), (0, 25), (0, 27), (0, 29), (0, 30), (0, 35), (0, 39),
  (0, 41), (0, 43), (0, 45), (0, 46), (0, 51), (0, 53), (0, 54), (0, 57), (0, 59), (0, 61), (0, 62), (0, 67),
  (0, 70), (0, 71), (0, 73), (0, 75), (0, 77), (0, 78), (0, 83), (0, 86), (0, 87), (0, 89), (0, 91), (0, 93),
  (0, 94), (0, 99), (0, 102), (0, 103), (0, 105), (0, 107), (0, 109), (0, 110), (0, 115), (0, 117), (0, 118), (0, 121),
  (0, 123), (0, 125), (0, 126), (1, 127), (2, 127), (5, 127), (6, 127), (8, 127), (10, 127), (12, 127), (14, 127), (17, 127),
  (18, 127), (20, 127), (21, 127), (24, 127), (26, 127), (28, 127), (33, 127), (34, 127), (37, 127), (38, 127), (40, 127), (42, 127),
  (44, 127), (49, 127), (50, 127), (52, 127), (56, 127), (58, 127), (60, 127), (65, 127), (66, 127), (68, 127), (69, 127), (72, 127),
  (74, 127), (76, 127), (81, 127), (82, 127), (84, 127), (85, 127), (88, 127), (90, 127), (92, 127), (97, 127), (98, 127), (100, 127),
  (101, 127), (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0x3333333333330000333333333333000000ffffffffff000000ffffffffff000000ff00ff00ff000000ff00ff00ff00000000ffffffff55555555ffffffff00000000ffffffff0000ffffffffffff00000000ffffffff00000000ffffffff0000000000000000555555555555555500000000000000000000ffff0000ffff
  | 1 => 0x3300ff003300ff003300ff003300ff0033003300ff00ff0033003300ff00ff0033003300330033003300330033003300220022002200220022002200220022001100110011001100110011001100110000ffff0000ffff0000ffff0000ffff0000555555555555000055555555555500003333ffffffff00003333ffffffff
  | 2 => 0xff00ff00ff00ff00ff00ff00ff00ff00ee00ee00ee00ee00ee00ee00ee00ee00770077007700770077007700770077005500ff005500ff005500ff005500ff00550055ffffffff00550055ffffffff0055005500ff00ff0055005500ff00ff0055005500550055005500550055005500440044004400440044004400440044
  | 3 => 0x111155551111555511115555111155551111333311113333111133331111333311111111ffffffff11111111ffffffff1111111155555555111111115555555511111111333333331111111133333333111111111111111111111111111111110f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 4 => 0x33330000333300003333cccc3333cccc33330000333300003333000033330000332233223322332233223322332233223300330033003300770077007700770033003300330033003300ff003300ff0022222222aaaaaaaa22222222aaaaaaaa222222222222222222222222222222221f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f
  | 5 => 0x33333333333333333333000033330000333333333333333322222222222222223333333300000000777777770000000033333333000000003333ffff0000000033333333000000003333333300000000333333003333330033333300333333003333222233332222333322223333222233330000333300007777000077770000
  | 6 => 0x444444444444444444440000444400003377337733773377337733773377337733337777333377773333777733337777333333ff333333ff333333ff333333ff33333333ffffffff33333333ffffffff3333333333333333777777777777777733333333333333333333ffff3333ffff33333333333333333333333333333333
  | 7 => 0x55555500555555005555550055555500555544445555444455554444555544445555000055550000555500005555000055445544554455445544554455445544507050705070507050705070507050705050505050505050505000005050000044444444cccccccc44444444cccccccc44444444444444444444444444444444
  | 8 => 0x55555555ffffffff55550000ffff000055555555555555555555ffff5555ffff555555555555555555555555555555555555555555555555555500005555000055555555555555555555000000000000555555555555555544440000444400005555555555555555000000000000000055555555000000005555555500000000
  | 9 => 0x707070707070707000000000000000007070707000000000707070700000000070700000707000007070000070700000666666666666666666666666666666665577557755775577557755775577557755557777555577775555777755557777555555ff555555ff555555ff555555ff55555555ffffffff55555555ffffffff
  | 10 => 0x8888000088880000888800008888000077777777777777777777777777777777777777777777777777770000777700007777777777777777000000000000000077777777000000007777777700000000777700007777000077770000777700007700770077007700770077007700770070707070707070707070707070707070
  | 11 => 0xa0a0a000a0a0a000a0a0a000a0a0a000a0a08080a0a08080a0a08080a0a080809999999999999999999999999999999988888888ffffffff88888888ffffffff88888888888888888888888888888888888888888888888888880000888800008888888800000000888888880000000088888800888888008888880088888800
  | 12 => 0xaaaa888888888888aaaa888888888888aaaa0000aaaa0000aaaa0000aaaa0000aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa00aa00aa88aa88aa00aa00aa88aa00aa88aa00aa88aa00aa88aa00aa22aa22aa22aa22aa22aa22aa22aa22aa00aa00aa00aa00aa00aa00aa00aa00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 13 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaa000000000000aaaaaa88aaaaaa88aaaaaa88aaaaaa88aaaaaa88aa88aa88aaaaaa88aa88aa88aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aa00aa00aaaaaa00aa00aa00aaaa8888aaaa8888aaaa8888aaaa8888
  | 14 => 0xc080c080c080c080c080c080c080c080bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaabbbbbbbb33333333bbbbbbbb33333333bbbb3333bbbb3333bbbb3333bbbb3333aabbaabbaabbaabbaabbaabbaabbaabbaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 15 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c08080c0c08080c0c0c0c0c0c0c0c0c0c00000c0c00000c0c0c0c0c0c0c0c0c0c0000000000000c0c0c0c0c0c0c0c08080808080808080c0c0c0c0c0c0c0c08080808000000000c0c0c0c0c0c0c0c08080000080800000c0c0c000c0c0c000c0c0c000c0c0c000
  | 16 => 0xcc44cc44cc44cc44cc44cc44cc44cc44cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc000000cc000000cc00cc00cc00cc008800880088008800c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c88888c8c88888c8c8c8c8c8c8c8c8c8c80000c8c80000c8c8c8c8c8c8c8c88888888888888888
  | 17 => 0xcccc8888cccc8888cccc8888cccc8888cccc888888888888cccc888888888888cccc0000ffffffffcccc0000ffffffffcccc0000cccc0000cccc0000cccc0000cccc0000cccc00008888000088880000cc88cc88cc88cc88cc88cc88cc88cc88cc88cc88cc00cc00cc88cc88cc00cc00cc88cc00cc88cc00cc88cc00cc88cc00
  | 18 => 0xcccccccccccccccc0000000000000000cccccccccccc0000cccccccccccc0000cccccccc88888888cccccccc88888888cccccccc00000000cccccccc00000000cccccccc00000000cccc000000000000cccccccc000000008888888800000000cccccc00cccccc00cccccc00cccccc00cccccc00cc00cc00cccccc00cc00cc00
  | 19 => 0xcccccccccccccccccccccc0000000000cccccccccccccccccccc8888cccc8888cccccccccccccccccccc0000cccc0000cccccccccccccccccccc000000000000cccccccccccccccccc88cc8800000000cccccccccccccccc8888888888888888cccccccccccccccc8888888800000000cccccccccccccccc8888000088880000
  | 20 => 0xe000e000e000e000e000e000e000e000dddddddddddddddddddddddddddddddddddddddddddddddddddd0000dddd0000ddddddddccccccccddddddddccccccccdddddddd55555555dddddddd55555555dddd5555dddd5555dddd5555dddd5555ccddccddccddccddccddccddccddccddcccccccccccccccccccccccccccccccc
  | 21 => 0xe0e0e0e000000000e0e0e0e000000000e0e0e0c0e0e0e0c0e0e0e0c0e0e0e0c0e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0e0e00000e0e00000e0e0c0c0e0e0c0c00000000000000000e0e0c0c000000000e0e0c0c000000000e0e00000e0e00000e0e00000e0e00000e0e00000c0c00000e0e00000c0c00000
  | 22 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0c0e0e0c0c0e0e0e0e0e0e0e0e0e0e0a0a0e0e0a0a0e0e0e0e0e0e0e0e0e0e00000e0e00000e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0e0e0e0e0e0e0e0e00000000000000000e0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c00000000000000000
  | 23 => 0xeaeaeaeaeaeaeaeaeaeaaaaaeaeaaaaaeaeaeaeaeaeaeaeaeaeaaaaaaaaaaaaaeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaeaeac0c0eaeac0c0eaea0000eaea0000eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaeae8eae8eae8eae8eae8eae8eae8eae8eac8eac8eac8eac8aa88aa88aa88aa88e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
  | 24 => 0xeeee0000cccc0000eeee0000cccc0000eecceecceecceecceecceecceecceecceecceecceecceecceeccaa00eeccaa00ee88ee88ee88ee88ee88ee88ee88ee88ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00aa00aa00ee00ee00aa00aa00ececccccececcccce0e00000e0e00000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
  | 25 => 0xeeeecccceeeecccceeee0000eeee0000eeeecccceeeecccc0000000000000000eeeeccccaaaa0000eeeeccccaaaa0000eeeecccc00000000eeeecccc00000000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaacccc0000eeeeaaaacccc0000eeee8888eeee8888eeee8888eeee8888eeee0000eeee0000eeee0000eeee0000
  | 26 => 0xeeeeeeee00000000eeeeeeee00000000eeeeeeee00000000eeeecccc00000000eeeeeecceeeeeecceeeeeecceeeeeecceeeeeecceeeeeecceeeeaa00eeeeaa00eeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaaeeeeee00eeeeee00eeeeee00eeeeee00eeeecccceeeecccceeeecccceeeecccceeeecccceeeecccceeee8888eeee8888
  | 27 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000000000eeeeeeeecccccccceeeeeeeecccccccceeeeeeeecccccccceeeeaaaacccc0000eeeeeeeecccccccceeee0000cccc0000eeeeeeeecccccccc0000000000000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee88888888eeeeeeee88888888
  | 28 => 0xf000f000f000f000f000f000f000f000f000c000f000c000f000c000f000c000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeecccceeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaeeeeeeeeeeeeeeeeeeeeaaaaaaaaaaaaeeeeeeeeeeeeeeeeeeee0000eeee0000eeeeeeeeeeeeeeeeeeee000000000000
  | 29 => 0xf0e0f0c0c0c0c0c0f0e0f000c0c00000f0e00000f0e00000f0e00000f0e00000f0c0f0c0f0c0f0c0f0c00000f0c00000f0c0f0c0f0c0f0c0a080a080a080a080f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a000000000f0a0f0a000000000f0a0f000f0a0f000f0a0f000f0a0f000f070f070f070f070f070f070f070f070
  | 30 => 0xf0f00000c0c00000f0f00000c0c00000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e00000000000000000f0e0f0e0f0c0f0c0f0e0f0e0f0c0f0c0f0e0f0e0c0c0c0c0f0e0f0e0c0c0c0c0f0e0f0e0c0c0c0c0f0e0f0a0c0c00000f0e0f0e000000000f0e0f0e000000000f0e0f0c0f0e0f0c0f0e0f0c0f0e0f0c0
  | 31 => 0xf0f0c0c0c0c0c0c0f0f0c0c0c0c00000f0f0c0c0c0c0c0c0f0f00000c0c00000f0f0c0c0c0c0c0c00000000000000000f0f0c0c000000000f0f0c0c000000000f0f08080f0f08080f0f08080f0f08080f0f05050f0f05050f0f05050f0f05050f0f0505050505050f0f0505050505050f0f00000f0f00000f0f00000f0f00000
  | 32 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c080f0f00000f0f0c0c0f0f0c0c0f0f08080f0f08080f0f0c0c0f0f0c0c0f0f00000f0f00000f0f0c0c0f0f0c0c0e0e0c0c0e0e0c0c0f0f0c0c0f0f0c0c0c0c00000c0c00000f0f0c0c0f0f0c0c0a0a08080a0a08080f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0
  | 33 => 0xf0f0f0c0c0c0c0c0f0f0f000c0c00000f0f0f05050505050f0f0f00050500000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f000f000f0f0f000f000f000f0f0f00000000000f0f0f00000000000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0e0e0e0e0f0f0e0e0e0e0e0e0f0f0e0e0c0c0c0c0f0f0e0e0c0c0c0c0
  | 34 => 0xf0f0f0f080808080f0f0f0f080808080f0f0f0f050505050f0f0f0f050500000f0f0f0f000000000f0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f000f0f0f000f0f0f0c0f0c0f0c0f0f0f0c0f0c0f0c0f0f0f0c0f0c0f0c0f0f0f000f0c00000f0f0f0c0c0c0c0c0f0f0f0c0c0c0c0c0
  | 35 => 0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0c0f0c0f0f0f0f0f0c00000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c08080f0f0f0f0c0c0c0c0f0f0f0f0c0c00000f0f0f0f0c0c0c0c0f0f0f0f080808080f0f0f0f0c0c0c0c0f0f0c0c0c0c0c0c0f0f0f0f0c0c0c0c0e0e0e0e0c0c0c0c0
  | 36 => 0xf0f0f0f0f0f0f0f0f0f0f0a0f0f00000f0f0f0f0f0f0f0f0f0f0f00000000000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0a0f0a000000000f0f0f0f0f0f0f0f0c0c00000c0c00000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f08080808080808080
  | 37 => 0xf8f8f8f8f8f8f8f8f8f8f0f0f8f8f0f0f8f8f8f8f8f8f8f88888888888888888f8f8f8f888888888f8f8f8f888888888f8f8c8c8f8f8c8c8f8f8c8c8f8f8c8c8f8f88888f8f88888f8f88888f8f88888f5f55555f5f55555f5f50000f5f50000f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 38 => 0xfaf8faf8faf8faf8faf8faf8faf8faf8faf0faf0faf0faf0faf0faf0faf0faf0faf0fac0eac0eac0faf0fa00eac0aa00faf0fa00aa00aa00faf0fa00aa00aa00faf0eac0faf0eac0faf0eac0faf0eac0fa00fa00fa00fa00fa00fa00fa00fa00fa00ea00fa00ea00fa00ea00fa00ea00f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 39 => 0xfafafafafafafafaaaaaaaaaaaaaaaaafafafafa00000000fafafafa00000000fafaeaeafafaeaeafafaeaeafafaeaeafafaeaeafafaeaeafafaaaaafafaaaaafafaeaeafafaeaeafafa0000fafa0000fafaeaea00000000fafaeaea00000000fafac8c8fafac8c8fafac8c8fafac8c8fafac8c8fafac8c8fafa8888fafa8888
  | 40 => 0xfcfcccccfcfcccccf8f88888f8f88888fcfcccccfcfcccccf8f88888f0f00000fcfcccccccccccccfcfcccccccccccccfcfcccccccccccccfcfc0000cccc0000fcfccccc00000000fcfccccc00000000fafafafafafafafafafafafafafafafafafafafafafafafafafaaaaafafaaaaafafafafafafafafafafa0000fafa0000
  | 41 => 0xfcfcfcfc00000000fcfcfcfc00000000fcfcfcfc00000000fcfcf0f000000000fcfcfcfc00000000f8f8f8f800000000fcfcfcccccccccccfcfcf000cccc0000fcfcf000cccc0000fcfcf000cccc0000fcfcccccfcfcccccfcfcccccfcfcccccfcfcccccfcfcccccfcfc8888fcfc8888fcfcccccfcfcccccfcfc0000fcfc0000
  | 42 => 0xff00ff0000000000ff00ff0000000000ff00ee00aa00aa00ff00ee00aa00aa00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fcfcfcfcfcfcfcfcfcfc0000fcfc0000fcfcfcfcfcfcfcfcf8f8f8f8f8f8f8f8fcfcfcfcccccccccfcfcf0f0cccc0000fcfcfcfcccccccccf8f8f8f888888888
  | 43 => 0xff33ff33ff00ff00ff33ff33ff00ff00ff33ff3300000000ff33ff3300000000ff22ff22ff22ff22ff22ff22ff22ff22ff11ff11ff55ff55ff11ff11ff55ff55ff11ff11ff11ff11ff11ff11ff11ff11ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00
  | 44 => 0xff77ff77ff77ff77ff77ff77ff77ff77ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff00ff55ff00ff55ff55ff55ff55ff550000ff550000ff55ff55ff00ff00ff55ff55ff00ff00ff55ff00ff55ff00ff55ff00ff55ff00ff44ff44ff44ff44ff44ff44ff44ff44ff33ff33ff33ff33ff33ff33ff33ff33
  | 45 => 0xffaacc88ffaacc88ffaacc88ffaacc88ffaa0000ffaa0000ffaa0000ffaa0000ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff00ff88ff00ff88ff88ff00ff00ff88ff88ff00ff00ff88ff8800000000ff88ff8800000000ff88ff00ff88ff00ff88ff00ff88ff00ff880000ff880000ff880000ff880000
  | 46 => 0xffaaffaaffaaffaaffaa0000ffaa0000ffaaffaaff00ff00ffaaffaaff00ff00ffaaffaaaa88aa88ffaaffaaaa88aa88ffaaffaa00000000ffaaffaa00000000ffaaffaa00000000ffaaff0000000000ffaaff88ffaaff88ffaaff88ffaaff88ffaaff00ffaaff00ffaaff00ffaaff00ffaaff0000000000ffaaff0000000000
  | 47 => 0xffccaa88ffccaa88ffccaa88ffccaa88ffcc0000ffcc0000ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ffc0ff00ffc0ffc0ffc0ffc0ff80ff80ff80ff80ffbbffbbffbbffbbffbbffbbffbbffbbffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ffaaff00
  | 48 => 0xffccffccff00ff00ff88ff88ff00ff00ffccffccccccccccffccff00cccc0000ffccffcc00000000ffccffcc00000000ffccff88ffccff88ffccff88ffccff88ffccff88ff88ff88ffccff88ff88ff88ffccff00ffccff00ffccff00ffccff00ffccff00ffccff00ff88ff00ff88ff00ffccff0000000000ffccff0000000000
  | 49 => 0xffccffccffccffccff88ff88ff00ff00ffccffccffccffccff88ff00ff88ff00ffccffccffccffccaa88aa88aa88aa88ffccffccffccffccaa88aa8800000000ffccffccffccffccaa880000aa880000ffccffccffccffcc0000000000000000ffccffccff00ff00ffccffccff00ff00ffccffccff00ff00ffccff00ff00ff00
  | 50 => 0xffccffccffccffccffccffccffccffccffccffccffccffccffccff88ffccff88ffccffccffccffccffccff00ffccff00ffccffccffccffccffccff00ff00ff00ffccffccffccffccffccaa88ffccaa88ffccffccffccffccffcc0000ffcc0000ffccffccffccffccffcc000000000000ffccffccffccffccff88ff88ff88ff88
  | 51 => 0xffeeffaacccc0000ffeeffaacccc0000ffeeffaa00000000ffeeffaa00000000ffee0000ffee0000ffee0000ffee0000ffee0000cccc0000ffee0000cccc0000ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe000000000ffe0ffe000000000ffe00000ffe00000ffe00000ffe00000ffddffddffddffddffddffddffddffdd
  | 52 => 0xffeeffeeccccccccffaaffaa00000000ffeeffeeaaaaaaaaffeeffeeaaaaaaaaffeeffee00000000ffeeffee00000000ffeeffccffeeffccffeeffccffeeffccffeeffccffeeffccffee0000ffee0000ffeeffccccccccccffeeff00cccc0000ffeeffccccccccccffaaff0000000000ffeeffaaffeeffaaffeeffaaffeeffaa
  | 53 => 0xffeeffeeffeeffee0000000000000000ffeeffeeffccffccffeeffeeffccffccffeeffeeffccffccffaaffaa00000000ffeeffeeffaaffaaffeeffeeffaaffaaffeeffeeff00ff00ffeeffeeff00ff00ffeeffeeccccccccffeeffeeccccccccffeeffeeccccccccffeeffaacccc0000ffeeffeeccccccccffaaffaa88888888
  | 54 => 0xfff0ffc0ffc0ffc0fff0ff00ffc0ff00fff0ffc000000000fff0ffc000000000fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00ffc0ff00fff0ff00ffc0ff00fff0ccc0fff0ccc0fff08880fff08880ffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeaaaaffeeaaaaffeeffeeffeeffeeffee0000ffee0000
  | 55 => 0xfffcffccfffcffccfaf8aa88faf8aa88fffcffccffccffccfffcff00ffccff00fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00000fff00000fff0fff0f0f0f0f0fff0ff00f0f00000fff0fff000000000fff0fff000000000fff0ffc0fff0ffc0fff0ffc0fff0ffc0fff0ffc0fff0ffc0fff00000fff00000
  | 56 => 0xffff333333333333ffff333333333333ffff1f1fffff1f1fffff1f1fffff1f1fffff1111ffff1111ffff1111ffff1111ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000aaaa0000aaaa0000ffff0000cccc0000ffff0000cccc0000ffff000000000000ffff000000000000fffcffccfffcffccfffc0000fffc0000
  | 57 => 0xffff8888ffff0000ffff8888ffff0000ffff888888888888ffff888888888888ffff5555ffff5555ffff5555ffff5555ffff5555ffff5555ffff0000ffff0000ffff555555555555ffff555555555555ffff555555555555ffff000055550000ffff555500000000ffff555500000000ffff3333ffff3333ffff3333ffff3333
  | 58 => 0xffffc0c0ffffc0c0ffff0000ffff0000ffffc0c0c0c0c0c0ffff0000c0c00000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaaaa00000000ffffaa88ffffaa88ffffaa88ffffaa88ffff8888ffff8888ffff8888ffff8888
  | 59 => 0xffffccccccccccccffff0000cccc0000ffffccccccccccccaaaa888888888888ffffcccccccccccc0000000000000000ffffccccaaaa8888ffffccccaaaa8888ffffcccc88888888ffffcccc88888888ffffcccc00000000ffffcccc00000000ffffcccc00000000eeeecccc00000000ffffc0c0ffffc0c0ffff8080ffff8080
  | 60 => 0xffffccccffffccccaaaa888800000000ffffccccffff0000ffffccccffff0000ffffccccffff0000ffff8888ffff0000ffffccccf0f0c0c0ffff8888f0f08080ffffccccccccccccffffccccccccccccffffccccccccccccffffcccccccc0000ffffccccccccccccffff8888cccc8888ffffccccccccccccffff888888888888
  | 61 => 0xffffcfcf0f0f0f0fffffcfcf0f0f0f0fffffccccffffccccffffccccffffccccffffccccffffccccffffcc88ffff0000ffffccccffffccccffff8888ffff8888ffffccccffffccccffff8888ffff0000ffffccccffffccccffff0000ffff0000ffffccccffffcccceeeecccceeeeccccffffccccffffccccaaaa8888aaaa8888
  | 62 => 0xffffeeeeffff0000ffffeeeeffff0000ffffeeeeeeeeeeeeffffeeeeeeeeeeeeffffeeeeccccccccffffeeeeccccccccffffeeeeaaaaaaaaffffeeeeaaaaaaaaffffeeee00000000ffffeeee00000000ffffeeccaa00aa00ffffeeccaa00aa00ffffe0e0ffffe0e0ffffe0e0ffffe0e0ffffe0e000000000ffffe0e000000000
  | 63 => 0xffffff00ff00ff00ffffff00ff00ff00ffffff00cccccc00ffffff00cccc0000ffffff0000000000ffffff0000000000ffffff0000000000ffaaff0000000000fffffcfcf0f0f0f0fffffcfcf0f0f0f0fffffcfcf0f0f0f0ffff0000f0f00000fffff0f0fffff0f0ffff0000ffff0000ffffeeeeffffeeeeffffeeeeffffeeee
  | 64 => 0xffffff8888888888ffffff8888888888ffffff8800000000ffffff8800000000ffffff5555555555ffffff0055550000ffffff0f0f0f0f0fffffff0f0f0f0f0fffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffaaff00ffaaff00ffffff00ffffff00aaaaaa00aaaaaa00ffffff00ffff0000ffffff00ffff0000
  | 65 => 0xffffffaaffffffaaffffffaaffffffaaffffffaaffff0000ffffffaaffff0000ffffffaaffaaffaaffffffaaffaaffaaffffffaaff00ff00ffffffaaff00ff00ffffffaaaaaaaaaaffffffaaaaaaaaaaffffffaa00000000ffffffaa00000000ffffff88ffffff88ffffff88ffffff88ffffff88ffff0000ffffff88ffff0000
  | 66 => 0xffffffccff00ff00ffffffccff00ff00ffffffccccccccccffffffccccccccccffffffccccccccccffffff8888888888ffffffccccccccccffffff00cccc0000ffffffccccccccccffff0000cccc0000ffffffcc00000000ffffffcc00000000ffffffcc00000000ffffff0000000000ffffffc0c0c0c0c0ffffff00c0c00000
  | 67 => 0xfffffff0f0f0f0f0ffff0000f0f00000ffffffccffffffccffffffccffffffccffffffccffffffccffffff00ffffff00ffffffccffffffccffffaa88ffffaa88ffffffccffffffccffff0000ffff0000ffffffccffccffccffffffccffccffccffffffccffccffccffffff00ffcc0000ffffffccffccffccffff0000ffcc0000
  | 68 => 0xffffffff0f0f3f3fffffffff0f0f3f3fffffffff0f0f0f0fffffffff0f0f0f0fffffffff00550055ffffffff00550055ffffffff00000000ffffffff00000000ffffffff00000000ffff000000000000ffffffff00000000aaaaaaaa00000000fffffff0f0f0f0f0fffffff0f0f0f0f0fffffff0f0f0f0f0ffffff00f0f00000
  | 69 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaffffffffaa88aa88ffffffffaa88aa88ffffffffaa00aa00ffffffffaa00aa00ffffffff88888888ffffffff88888888ffffffff88888888ffffffff88880000ffffffff55555555ffffffff55550000ffffffff11111111ffffffff11111111
  | 70 => 0xffffffffccccccccffff0000cccc0000ffffffffcccccccceeeeeeeeccccccccffffffffcccc8888ffffffffcccc8888ffffffffcccc0000ffffffff88880000ffffffffcc00cc00ffffffffcc000000ffffffffcc00cc00ffffffff88008800ffffffffc0c0c0c0ffffffffc0c00000ffffffffc0c0c0c0ffffffff80808080
  | 71 => 0xfffffffff0f0c0c0ffff0000f0f00000ffffffffccccccccffffffffccccccccffffffffccccccccffffffffcccc8888ffffffffccccccccffffffffcccc0000ffffffffccccccccffffffff88888888ffffffffccccccccffffffff88880000ffffffffccccccccffffffff00000000ffffffffccccccccffffcccccccccccc
  | 72 => 0xffffffffffccffccffffffffffcc0000ffffffffffccffccffffffffaa88aa88ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffaa00aa00ffffffffff00ff00ffffff00ff00ff00ffffffffff00ff00ffaaffaaff00ff00fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0c0c0fffffffff0f0c0c0
  | 73 => 0xffffffffffffffff3333000033330000ffffffffffffffff2222222222222222ffffffffffffffff1f1f1f1f1f1f1f1fffffffffffffffff1111111111111111ffffffffffffffff0f0f3f3f0f0f3f3fffffffffffffffff0033003300330033ffffffffffffffff0000000000000000ffffffffffff0000ffffffffffff0000
  | 74 => 0xffffffffffffffffaa88aa00aa88aa00ffffffffffffffffa0a08080a0a08080ffffffffffffffff8888888888888888ffffffffffffffff8888888800000000ffffffffffffffff8888000088880000ffffffffffffffff5555000055550000ffffffffffffffff3333333333333333ffffffffffffffff3333333300000000
  | 75 => 0xffffffffffffffffcccc0000cccc0000ffffffffffffffffbbbbbbbbbbbbbbbbffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000ffffffffffffffffaaaaaa00aaaaaa00ffffffffffffffffaaaa8888aaaa8888ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffaa88aa88aa88aa88
  | 76 => 0xffffffffffffffffff880000ff880000ffffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff0000000000fffffffffffffffff0f00000f0f00000ffffffffffffffffeeeeaaaaeeeeaaaaffffffffffffffffeeee0000eeee0000ffffffffffffffffe0e00000e0e00000ffffffffffffffffcccc8888cccc8888
  | 77 => 0xffffffffffffffffffff3333ffff3333ffffffffffffffffffff0000ffff0000ffffffffffffffffffff000000000000ffffffffffffffffffccff0000000000ffffffffffffffffffcc0000ffcc0000ffffffffffffffffffaaffaa00000000ffffffffffffffffffaa0000ffaa0000ffffffffffffffffff88ff8800000000
  | 78 => 0xffffffffffffffffffffffff00000000ffffffffffffffffffffffaaffff0000ffffffffffffffffffffffaaaaaaaaaaffffffffffffffffffffff0000000000ffffffffffffffffffffaaaaffffaaaaffffffffffffffffffffaaaaffff0000ffffffffffffffffffffaaaaaaaaaaaaffffffffffffffffffff8888ffff8888
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8003fff03ffffffffffffffffffc000001ffffff000fffffffffff0007ffe000fffffffffffffffff8000003fffffe0000003ffffffe0000003ef5dbebfffffffffffff0000000000003fe3fe27c73ff2400000001fc07ffffffffffffffe0000000000000007fff0007fff
  | 1 => 0x8176edd02add55fffffffffffffc0033e79f3cf3000c8779f30a37007fffe00ffffffffffffffffff80003fffffffe0000fffffffffe00f1e3c01e3c3ffffffffffffff00007f83fc1fc0001ff83fc07fc001ffffdebffffffffffffffffe000000ffffffffc7fc4fffffff
  | 2 => 0x88102041000400fffffffffffffc1800200100100600000010000103f80fe07f01fffffffffffffff8007ffc001ffe001fffc001fffe076edd80f5dbebfffffffffffff000f8e7c73e70003fe27c73ff240bbfff8157ffffffffffffffffe0019f3ffffff800643bfffffff
  | 3 => 0x8a3c68f1478d0ffffffffffffffc19c1fe0f307f06707fe0f301ff1468f1e2851e1ffffffffffffff83383cc1fe0fe0ce00ec1fe03fe28d1a3450a3417fffffffffffff06707983cc1cc19c01d83cc00d811224482144828000000000000000e0e3071831803803b071801b
  | 4 => 0x8c1bfff1857ffffffffffffffffc1e0039ffffff0780789fffffff1830f1e30a1e1ffffffffffffff83c00701fe0fe0f00f101fe03fe3060c18614182bfffffffffffff07800e00700701e01e20070072020408104281050000000000000003000c00600600c03c400600e4
  | 5 => 0x8e3c78f1c78f0ffffffffffffffc1fc1fe0ff07f07f07fe0ff01fe0c58b1618f161e000000000000000f83bc1de0de03e0ffc1de03fe38f1e3c71e3c3ffffffffffffff07f07f83fc1fc1fc1ff83fc07fc61e1878c3c307fffffffffffffe0f00ff00e03f83c03ff00e00ff
  | 6 => 0xd952eddb285d55ffffffffffffff3832219f3cf3ce0c8019f30a37b2a54a9650a8a1fffffffffffffe7064432219219c190032201402dff67fdbeecddffffffffffffff39ffff9c3fffce7fe1f9c3c38fdb66cd9b6cd999fffffffffffffe73e70f3879c79cf9c073878307
  | 7 => 0xd9daa76b3d54faffffffffffffff383e39910f9cce0ff89910ffc9b2ed4bb655a8abfffffffffffffe7067cf2219e79c190ef220146f654fffeca1fffffffffffffffffce0c887ffffff3832007ffffffeca9dbb5943b7d7fffffffffffff9c1910f8e7ce6706400f8e7fe4
  | 8 => 0x5142850a3850f000000000000003203201900c80c80f801900fe000448912085120a0000000000000003838c1c60c600e00ec1c6006c089122410a24140000000000000007071838c18c01c01d838c00dffefdfbffcfbb9ffffffffffffffffff1ff8ffcfffffc07f8f8707
  | 9 => 0x5a02e80b555daa0000000000000339c0019f3000ce737899f3f5c8b405d01680ba00000000000000067380033e60019ce00033e600014d9b3669ab65540000000000000c87cf1e78f38f21f21de78c28da8a142871c387800000000000001901900c806407c07c00f807f00
  | 10 => 0x5b74000b6a80000000000000000339f3e6000000ce7c8760000000b685da16d0baa00000000000000673e4033e79019cf90033e61401689ba26d0b74140000000000000ce7071e7cc18f39c01de7cc00dad017407e03f80000000000000019ce000cf98007ff8000fff8000
  | 11 => 0x5b76eddb405d000000000000000339f3e79f3cf3ce700019f30000b6eddba085120a0000000000000673e7cf3e79e600e00ec1c6006d6dd0003ffe00000000000000000ce7cf98000003ffffff80000002dba0005bfc000000000000000019cf9f3000000673ffff0000000
  | 12 => 0xdb77fffb6affffffffffffffffff39f3e7ffffffce7c877fffffffb6eddbbffffffffffffffffffffe73e7cf3e79e7ffffffffffffff6ddbb76dff77fffffffffffffffce7cf9e7cf3cf39ffffe7cffffedbb76edb56eaaffffffffffffff9cf9f3cf9e79e73e43bcf9851b
  | 13 => 0x2489122480220000000000000000c60c1860c30c318000060c0001befdfbf7dfbebffffffffffffffe7fe7ff3ff9ff9ff9fff3fe17ff6ffbbfedff77fffffffffffffffce7fffe7cffff39ffffe7cffffedbf76fdb7eeafffffffffffffff9cf9ffcf9e7fe73e7ffcf985ff
  | 14 => 0x493264c9264ccc000000000000031831e18f0c70c60c7f18f0f9f092244892008800000000000000063060430218218c00003020000092244892548aa800000000000003183061830c30c60de21833d72124489124a91550000000000000063060c30618618c1bc43067ae4
  | 15 => 0x7dc3b70fb876f000000000000003fe3e01f1cf80ff8f801f1cfe00f917645f2aed5400000000000007fc1833e38619ff06f13e39eb91f00ec03e01d8000000000000000ff80007c70003fe00007c700003ae5cb975eb97d00000000000001f31f0cf867c67cc7fc4f867fe4
  | 16 => 0x7ddbb76f80000000000000000003fe3e39f1cf9cff800000000000fbb76ec900440000000000000007fc7c73e39f386300000c180001f76edd800000000000000000000ff8f8e7c73e7000000000000003eec0007de800000000000000001ff1f1c0000007fc7fc40000000
  | 17 => 0x7ddbffff807f0000000000000003fe3e39ffffffff80001fff0001fbb76edf7fedfffffffffffffffffc7c73e39f39ff1ffffe39fffff76eddbef5dbebfffffffffffffff8f8e7c73e73fe3fe27c73ff23eeddbb7c03b0000000000000001ff1f1cf8e7ce7fc0000f8e0000
  | 18 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffbff6fff7fedfffffffffffffffffc7fffe39fffff1ffffe39fffff7fedffeffdbfffffffffffffffff8ffffc73ffffe3ffffc73ffffeedffffdebfffffffffffffffffff1f1cffffffffc7fc4fffffff
  | 19 => 0x493264c0000000000000000000031831e18f0c7000000000000000926000124c0000000000000000063063c00000018c18fe00000001200980240130000000000000000c6000063c000318000063c00001356ad5a6bd5d78000000000000063e6ef3779b798f9bff377faff
  | 20 => 0x7ffc000fff800000000000000003fffffe000000ffffffe0000000fc07f01f80fe0000000000000007ff8003ffe001ffe0003ffe0001c70e1c38e1c3c00000000000000f80f807c03e03e03e007c03f8024993264932666000000000000018c18f0c7863863063f8c787cf8
  | 21 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff01fc000000000000000fffffffffffffffc0007ffc0003ffffff800000000000000000001ffffffffffff80000000000000
  | 22 => 0x0
  | 23 => 0x4000000800000000000000000000000e000000000000e0000000008000001000000000000000000000001c000000000001c00003654a952ca15143fffffffffffffce0c88644324338320064402804001fff8003ffffffffffffffffe000000ffffff8000000fffffff
  | 24 => 0x448912085120a0000000000000003838c1c60c600e00ec1c6006c0000000000000000000000000000000000000000000000000000000102040010402000000000000000000e007003000000380700018
  | 25 => 0x20000004000000000000000000001c0000000000070000000000004009000801200000000000000000380001c600000e00001c6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 26 => 0x20000004000000000000000000001c0000000000070000000000004009000801200000000000000000380001c600000e00001c60000080000010000000000000000000007000000000001c0000000000010024002004800000000000000000e00007180000380000718000
  | 27 => 0x22448904009000000000000000001c1c60e306300700000e30000044800008500000000000000000003838c00000000e00ec0000000089000010000000000000000000007071800000001c0000000000010024002004800000000000000000e00007180000380000718000
  | 28 => 0xdb76eddb6add55ffffffffffffff39f3e79f3cf3ce7c8779f30a371468d1a2851a0bfffffffffffff83383cc1e60e60ce00ec1e6006e08912241fe27fffffffffffffff007071838c18c01ffff838ffff811224482144828000000000000000e0e3071831803803b071801b
  | 29 => 0x80000000000000000000000000000000000000f001b6eddbb6d5baabfffffffffffffe73e7cf3e79e79cf90ef3e6146d6dd1226daa24140000000000000ce7cf9838c18f39f21d838c00dedbb76edb56eaaffffffffffffff9cf9f3cf9e79e73e43bcf9851b
  | 30 => 0x400000000000000000000000000000000000007800
  | 31 => 0x40088000000000000000000000000000000780000f1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 32 => 0x40088000000000000000000000000000000780000f1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 33 => 0x248912249522aa00000000000000c60c1860c30c318378860cf5c84102040820414000000000000001801800c006006006000c01e8008204081000800000000000000003003001800c00c000001800000104081000000000000000000000060060030018000000000000000
  | 34 => 0x2401100000000000000000000000c6000060c000000000000000004102040820414000000000000001801800c006006006000c01e8008204081040828000000000000003003001800c00c00c001803d00104081020810500000000000000060060030018018018003007a00
  | 35 => 0x2401100480220000000000000000c6000060c000318000060c000048000009000000000000000000018c000000000063000000000002900fffd201fffffffffffffffff3180007fffffcc600007ffffff920088024011000000000000000063000030600018c00003060000
  | 36 => 0x2488000480000000000000000000c60c180000003180000000000049100000000000000000000000018c18300000000000000000000092044812408a8000000000000003183001830c00c60c001833d00124081024810500000000000000063060030018018c18003007a00
  | 37 => 0x2489122000000000000000000000c60c1860c30c00000000000000491220092a4400000000000000018c1830c180006306f10c1800009220001254000000000000000003183060000000c60de20000000124400024a80000000000000000063060c00000018c1bc40000000
  | 38 => 0x2489122410000000000000000000c60c1860c30c3003000000000049122440000000000000000000018c1830c18618000000000000009224488000000000000000000003183061830c300000000000000124489100000000000000000000063060c30618600000000000000
  | 39 => 0x2489122490000000000000000000c60c1860c30c3183000000000049122449004400000000000000018c1830c186186300000c1800009224489200880000000000000003183061830c30c600001830000124489124000000000000000000063060c30618618c00000000000
  | 40 => 0xfddbb76fbd76fafffffffffffffffe3e39f1cf9cff8ff89f1cffc9fbb76edf7aedf5fffffffffffffffc7c73e39f39ff1ff13e39ff92b264c996549aabfffffffffffff37830e1870c70de0de21873d72124489124a91550000000000000063060c30618618c1bc43067ae4
  | 41 => 0x80000000000000000000000000000000000000f001fbb76edf7aedf5fffffffffffffffc7c73e39f39ff1ff13e39ff91f76eddbe01d8000000000000000ff8f8e7c73e73fe00007c700003eec8917de915500000000000001ff1f1c3061867fc7fc43067ae4
  | 42 => 0x4000000000000000000000000000000e00000000000000000000000000080000000000000000000000000000000000f00000000000010000002000000000000000000000003800000000000380000000000000000000000000000000000000000000000000000000000
  | 43 => 0x200000060000000000000000000001c000000000007f0000000000008000081110000000000000000000001c00000000f001c1e38000010000102220000000000000000000003800000001e00383c70000020000004000000000000000000000007000000000000700000
  | 44 => 0x204080020804000000000000000001c00e006000000700e0003000408100000000000000000000000003801c00c00000000000000000800000180220000000000000000007000000000001fc0003c7000100000000000000000000000000000e000000000000000000000
  | 45 => 0x20408006088c000000000000000001c00e006000007f00e0f1f000408100081110000000000000000003801c00c00000f001c1e380008102000820100000000000000000070038018000001c038000c00102040000400000000000000000000e007003000000000700000
  | 46 => 0x22448904289050000000000000001c1c60e306300700760e30036004081000c1118000000000000000003801c00c00000fe01c1e3e00000000000000000000000000000000000000000000000000000000102040030446000000000000000000e007003000003f807078f8
  | 47 => 0x22448904289050000000000000001c1c60e306300700760e300360448912085120a0000000000000003838c1c60c600e00ec1c6006c089122410a24140000000000000007071838c18c01c01d838c00d810024002004800000000000000000e00007180000380000718000
  | 48 => 0x208102041020a000000000000000c00c006003003003000600f4004100000820000000000000000001801800000000600600000000009225488000200000000000000003183061bb0c300000000380000011224482344c68000000000000000e0e307183180383fb071f8fb
  | 49 => 0x26011004c0220000000000000000c7c00060c00031f000060c0000491224492a4554000000000000018c1830c186186306f10c19eb909224489200880000000000000003183061830c30c600001830000104081020810500000000000000060060030018018018003007a00
  | 50 => 0x26255894c2ab0500000000000000c7c1c66ef06331f00766ef00364c4a2009854400000000000000018f838cc1800063e00ecc1800009805601300ac00000000000000031f0001bbc000c7c0001bbc0001300ac026015800000000000000063e00037780018f80003778000
  | 51 => 0x26895a24c02b0000000000000000c7cc186ef30c31f00006ef00004d12b440000000000000000000018f9830dde618000000000000009a212013542400000000000000031f306038c000c7cde2038c000134400026a80000000000000000063e60c00000018f9bc40000000
  | 52 => 0x26a55a94d2aba500000000000000c7cdc66ef36331f30766eff4364d02b409a05740000000000000018f9800dde60063e6000ddfe8009a25689354aea8000000000000031f3061bbcc30c7cde21bbfd721344ad126015800000000000000063e60c37798618f80003778000
  | 53 => 0x26ac0004d7800000000000000000c7cdde00000031f37fe00000004d580009aa0000000000000000018f9bbc00000063e6f1000000009a25689354aea8000000000000031f3061bbcc30c7cde21bbfd721344ad126015800000000000000063e60c37798618f80003778000
  | 54 => 0x26ad1224c0220000000000000000c7cdde60c30c31f000060c00004d5a2440000000000000000000018f9bbcc18618000000000000009ab122535e2414000000000000031f377838c18cc7cdff838c00d935600026bc0000000000000000063e6ef00000018f9bff0000000
  | 55 => 0x26ad5ab042890500000000000000c7cdde6ef36f00700760e300364d5ab560000000000000000000018f9bbcdde6de000000000000009ab448935e8aa8000000000000031f3779830c30c7cdff9833d72135689126151000000000000000063e6ef30618618f803b3060000
  | 56 => 0x26ad5ab4c2ab0500000000000000c7cdde6ef36f31f00766ef00364d5ab56985120a000000000000018f9bbcdde6de63e00ec1c6006c9ab56ad300ac00000000000000031f3779bbcdbcc7c0001bbc0001356ad5a6000000000000000000063e6ef3779b798f80000000000
  | 57 => 0x410204082040c000000000000003003001800c00c00c001800f80080040010008100000000000000060000030000018000003001e0009ab56ad35eaebc000000000000031f3779bbcdbcc7cdff9bbfd7f9356ad5a6a95d50000000000000063e6ef3779b798f9bc4377fae4
  | 58 => 0x412244882248c4000000000000030031c18e0c60c00c0718e0f830824000104400000000000000000600638000000180180e00000001040910208123000000000000000c00c0063830030030006383e0024993264932666000000000000018c18f0c7863863063f8c787cf8
  | 59 => 0x4100000820000000000000000003003000000000c00c000000000080048010009000000000000000060000031c000180000031c00001040810200100000000000000000c00c00600300300000060000002081020000000000000000000001801800c0060000000000000000
  | 60 => 0x41200008260088000000000000030031c0000000c00c7f0000f1c0824000104400000000000000000600638000000180180e00000001048000209800000000000000000c00c7000000030031fc00000002081220412246400000000000001801800c7060060063c0c707ce0
  | 61 => 0x4800000900000000000000000003180000000000c6000000000000824489104c9198000000000000060063831c18c18018fe31c1f3e1048912000000000000000000000c00c706383180000000000000020910204132064000000000000018018e0c0060060063f8c007ce0
  | 62 => 0x48026009004c00000000000000031800018f0000c6000018f000009224c892489990000000000000063060431e18218c18f031e1f381244891249113200000000000000c60c0860430431831e06043e7024013004802600000000000000018c0000c780006300000c780000
  | 63 => 0x4800000904000000000000000003180000000000c600780000000090000012000000000000000000063000000000018c000000000001200000000000000000000000000c600000000000000000000000024000004820000000000000000018c000000000063003c00000000
  | 64 => 0x48026000040888000000000000031800018f000000007800e0f1c09004c000000000000000000000063000031e000000000000000001200980000020000000000000000c6000063c0000000000038000024000004820044000000000000018c000000000063003c000078e0
  | 65 => 0x48026009044c88000000000000031800018f0000c6007818f0f1c09004c012009800000000000000063000031e00018c000031e00001200980240130000000000000000c6000063c000318000063c000024013004802600000000000000018c0000c780006300000c780000
  | 66 => 0x4900000920000000000000000003183000000000c60c00000000009044c1120c9918000000000000063003831e00c18c00fe31e1e3e1208102241822300000000000000c6007003801831801fc0383c7c24100004830044000000000000018c00e000000063003f800078e0
  | 67 => 0x4900000920000000000000000003183000000000c60c000000000092244892408800000000000000063060430218218c180030200001240990248133000000000000000c60c0063c300318300063c3e0024810204902060000000000000018c1800c006006306000c007c00
  | 68 => 0x49026409204cc0000000000000031830018f0c00c60c0018f0f80092040812488190000000000000063060030018018c18f03001f381240810248100000000000000000c60c006003003183000600000024800004920044000000000000018c180000000063063c000078e0
  | 69 => 0x49300009260000000000000000031831e0000000c60c7f00000000926448924c8800000000000000063063c30218218c18fe3020000124c000249800000000000000000c60c7800000031831fc000000024813204922664000000000000018c1800c7860063063c0c787ce0
  | 70 => 0x49300009260000000000000000031831e0000000c60c7f00000000926000124c0000000000000000063063c00000018c18fe0000000124c000241002200000000000000c60c7800000031801e00003c7024980000030044000000000000018c18f000000000003f800078e0
  | 71 => 0x493264c0000000000000000000031831e18f0c7000000000000000926408124c8000000000000000063063c30018018c18fe3000000124c000249802200000000000000c60c7800000031831fc0003c7024980004930000000000000000018c18f000000063063f80000000
  | 72 => 0x493264c8220000000000000000031831e18f0c70c00c07000000009264c980000000000000000000063063c31e18e00000000000000124c993000820100000000000000c60c7863c31c000001c038000c24993260000000000000000000018c18f0c7863800000000000000
  | 73 => 0x493264c9224c00000000000000031831e18f0c70c60c0718f000009264c992400000000000000000063063c31e18e18c18000000000124c993240930100000000000000c60c7863c31c318001c63c000c24993264802600000000000000018c18f0c786386300000c780000
  | 74 => 0x48026009004c00000000000000031800018f0000c6000018f00000fbb7eedf00fc0000000000000007fc7c73ff9f39ff00003ff8000365cb972cb97373fffffffffffffce0cf867c33c33833fc67c3efc24993264932666000000000000018c18f0c7863863063f8c787cf8
  | 75 => 0x493264c9264ccc000000000000031831e18f0c70c60c7f18f0f9f09264c980000000000000000000063063c31e18e00000000000000124c000249800000000000000000c60c7800000031831fc000000024013004822644000000000000018c0000c7800063003c0c7878e0
  | 76 => 0x48026009044c88000000000000031800018f0000c6007818f0f1c082040810408180000000000000060060030018018018003001f001000800200102000000000000000c0000060000030000006003c0024993264932666000000000000018c18f0c7863863063f8c787cf8
  | 77 => 0x493264c9264ccc000000000000031831e18f0c70c60c7f18f0f9f09264c9924c9998000000000000063063c31e18e18c18fe31e1f3e1240000248000000000000000000c60c000000003183000000000024800004900000000000000000018c180000000063060000000000
  | 78 => 0x4a266899404d000000000000000319c1c78f3063c6700018f30000944800128d00000000000000000633838c0000018ce0fec00000012809a0251136200000000000000c6700063cc00319c1e063cfc7025013404a02680000000000000018ce000c798006338000c798000
  | 79 => 0x4b366cd04289050000000000000319f1e78f3c7300700760e3003696680012cd00000000000000000633e3cc0000018cf8fec00000012899a2651b36340000000000000c67071e3cc18f19c1fde3cfc7da513344ca16682800000000000018ce0e3c79831e33803bc79801b
  | 80 => 0x6c88000d95000000000000000003de0c18000000f7837880000000966cd9b2cd9b9a0000000000000633e3cf1e78e78cf8fef1e7f3ed2cd9b3650b34140000000000000c67c79e3cf1cf19c01de3cc00da59b366ca02680000000000000018cf8f3c79e39e338000c798000
  | 81 => 0x6c8b7229004c0000000000000003de0c19efc30cc6000018f00000d916e45200980000000000000007bc1833df86198c000031e00001b22448b6548aa80000000000000f783061830c33de0de21833d7236448916c0110000000000000001ef060c3061867bc00003060000
  | 82 => 0x6d01100da0220000000000000003de300060c000f78c00060c0000d916e45b2add5400000000000007bc1833df8619ef06f13df9eb91b22dc8b601b8000000000000000f783067bf0c33de00007bf00003645b916c0370000000000000001ef060cf7e1867bc0000f7e0000
  | 83 => 0x6db8000db7000000000000000003de3df8000000f78f7f80000000db70001b4c000000000000000007bc7bf0000001ef18fe00000001b6e000249800000000000000000f78f7e00000031831fc000000036c48916d0110000000000000001ef1e0c3061867bc60003060000
  | 84 => 0x6dbb76ed806e0000000000000003de3df9efcf7cf780001efc0000db76edd24c999800000000000007bc7bf3df9ef98c18fe31e1f3e1b6e448b69888000000000000000f78f7e1830c33de31fc183000036dc891493000000000000000001ef1efc30618663063f80000000
  | 85 => 0x71c0000e38000000000000000003e03e00000000f80f8000000000e100001c20000000000000000007c01800000001f0060000000001b6eddbb6ddbbb80000000000000f78f7e7bf3df3de3dfe7bf3f7e36ddbb76d3376600000000000001ef1efcf7e7be7bc63f8f7e7cf8
  | 86 => 0xf9d3a74f3874f0fffffffffffffff83e21f10f90fe0f801f10fe00e3870e1c70e1e000000000000007c07c03e01f01f01f003e01fc01c70e1c000000000000000000000f80f807c03e00000000000000038e000071c000000000000000001f01f000000007c07c000000000
  | 87 => 0x7bf7870f7af0f000000000000003f9ffe7f00f80fe7f877f00fe00f7e8001ef5000000000000000007f3ffcc000001fcff0ec0000001cf9f3e79ebe7d40000000000000f87ff1ff8ff8fe1fe1dff8ff8dfce9dbb79c3b7d7ffffffffffffffc1f10f8e7ce7f07c00f8e7fe4
  | 88 => 0x7ddb870fbd70f000000000000003fe3e39f00f80ff8ff89f00fe00fb876e1f70ede000000000000007fc7c03e39f01ff1f003e39fc01d72e5cbaf5cbe80000000000000f98f867c33e33e63fe27c33ff27dfbf7efbd7efafffffffffffffffcfff3ff9ff9ff3fc3bff9ff1b
  | 89 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffbb76edf7aedf5fffffffffffffffc7c73e39f39ff1ff13e39ff91f76eddbee1dbc00000000000000ff8f8e7c73e73fe3e007c73f803eeddbb7c03b0000000000000001ff1f1cf8e7ce7fc0000f8e0000
  | 90 => 0x71c3870e3870f000000000000003e03e01f00f80f80f801f00fe00e380001c70000000000000000007c07c00000001f01f0000000001c70e1c38e1c3c00000000000000f80f807c03e03e03e007c03f803801c00700380000000000000001f00000f800007c00000f800000
  | 91 => 0x7283ca0e5079a000000000000003e1cc01fe3300f873001fe3f400e407901c80f20000000000000007c38003fc6001f0e0003fc60001c70e1c38e1c3c00000000000000f80f807c03e03e03e007c03f8038e1c3871c387800000000000001f01f00f807c07c07c00f807f00
  | 92 => 0x73e4000e78000000000000000003e1ffc6000000f87f8000000000e7879e1cf0f3e000000000000007c3fc03fc7f01f0ff003fc7fc01cf0f3c39e1e7c00000000000000f87f807f8fe03e1fe007f8ff8039e000073c000000000000000001f0ff000000007c3fc000000000
  | 93 => 0x73e7cf9e40790000000000000003e1ffc7fe3fe3f870001fe30000e7cf0e1cf5e1e000000000000007c3ff8fe01f01f0ff0efe01fc01cf900039ea00000000000000000f87ff18000003e1fe1d800000039f200073d400000000000000001f0ffe30000007c3fc3b0000000
  | 94 => 0x71c3870e3870f000000000000003e03e01f00f80f80f801f00fe01f7efdfbef5fbebfffffffffffffff3ffcffe7fe7fcff0effe7fc6dcf9f3e79ebe7d40000000000000f87ff1ff8ff8fe1fe1dff8ff8db9f3e7cf3c3cf800000000000001f0ffe3ff1ff1fc3fc00ff1ff00
  | 95 => 0x7403900e80720000000000000003e60001f0c000f980001f0c0000e807201d00e40000000000000007cc0003e18001f300003e180001c70e1c38f1c3e00000000000000f80f807c03e03e03fe07c03ff038e1c3871c387800000000000001f01f00f807c07c07c00f807f00
  | 96 => 0x75c3870eb870f000000000000003e63e01f00f80f98f801f00fe00eb872e1d70e5e000000000000007cc7c03e19f01f31f003e19fc01d70e5c38e1c3c00000000000000f98f807c33e03e03e007c03f803ae000075c000000000000000001f31f000000007cc7c000000000
  | 97 => 0x75cb870e3870f000000000000003e63e19f00f80f80f801f00fe00eb92245d70440000000000000007cc7c30c18619f31f000c180001d720003af400000000000000000f98f860000003e63fe200000003ae1cb875c397800000000000001f31f00f867c07cc7c00f867f00
  | 98 => 0x75cb972000000000000000000003e63e19f0cf8c00000000000000eb972e4000000000000000000007cc7c33e19f1800000000000001d72e1c3af5c3c00000000000000f98f867c03e03e63fe27c03f803ae5c3875c387800000000000001f31f0cf807c07cc7c00f807f00
  | 99 => 0x75cb972e3870f000000000000003e63e19f0cf8cf80f801f00fe00eb972e5c70e1e000000000000007cc7c33e19f19f01f003e01fc01d72e5c800000000000000000000f98f867c33e3000000000000003ae5cb9000000000000000000001f31f0cf867c600000000000000
  | 100 => 0x75cb972e80720000000000000003e63e19f0cf8cf980001f0c0000eb972e5d00e40000000000000007cc7c33e19f19f300003e180001d72e5cba0000000000000000000f98f867c33e33e6000000000003ae5cb971c387800000000000001f31f0cf867c67c07c00f807f00
  | 101 => 0x75cb972ebd72fa00000000000003e63e19f0cf8cf98ff89f0cffc8eb972e5d70e5e000000000000007cc7c33e19f19f31f003e19fc01d72e5cbae1cbc00000000000000f98f867c33e33e63e007c33f803ae5cb975c387800000000000001f31f0cf867c67cc7c00f807f00
  | 102 => 0x71e3c78e3e78fc00000000000003e03fc1fe0fe0f80fff1fe0fff0e3c0001c7c000000000000000007c07f80000001f01ffe00000001c00f003801e0000000000000000f800007f80003e000007f800007eeddbb7debb7d7fffffffffffffff1f1cf8e7ce7fc7fc4f8e7fe4
  | 103 => 0x77e5100efaa20000000000000003e7ffc660c000f9ff87660c0000efc8001df5000000000000000007cfff8c000001f3ff0ec0000001d80f603b01ec000000000000000f9f0007fbc003e7c0007fbc0003b00880760110000000000000001f3e0003060007cf80003060000
  | 104 => 0x77cbdf2ec07b0000000000000003e7fe19feff8cf9f0001fef0000ef92245df0440000000000000007cffc30c18619f3ff000c180001df2448b9e000000000000000000f9ff861830c33e1fe0000000003bf3efcf7d7dfa80000000000001f3ffe3ff7ff1fcffc3bff7ff1b
  | 105 => 0x77ed122e7a800000000000000003e7ffde60c30cf87f8760000000efd8913dff120a00000000000007cfffbc1c60c7f3ffffc1c6006ddfb0003bfe00000000000000000f9fff78000003e7ffff80000003be5ef977ebdfd00000000000001f3ff0cff7fc67cfffc4ff7ffe4
  | 106 => 0x77ef870efff0f000000000000003e7ffdff00f80f9ffffff00fe00efda245dff455400000000000007cfffbcc18619f3ffffcc19eb91dfb448bbea88000000000000000f9fff79830c33e7fe1d98300003bf689173d400000000000000001f3ffef3061867c3fc3b0000000
  | 107 => 0x77efdfb000000000000000000003e7ffdffeffef00000000000000efdf2e5dffe5f400000000000007cfffbfe19f19f3fffffe19ff91dfbe5cb9ea00000000000000000f9fff7fc33e33e1fe1d80000003bf7e7cf7ffcfa80000000000001f3ffefff1ff1fcfffffff1ff1b
  | 108 => 0x7883e20f007c0000000000000003f80c01ff0300fe00001ff00000efdfbf7dfff7fe00000000000007cfffbffdffdff3ffffffdffffddfbf7efb0bec140000000000000f9fff7ffbffbfe7c01dffbc00dbbf7efdf603d8000000000000001f3ffefff7ff7fcf8000ff78000
  | 109 => 0x79c3870f3870f000000000000003f83e01f00f80fe0f801f00fe00f380001e78000000000000000007f07c00000001fc1ff000000001e70f9c3ce1f3c00000000000000fe0f807fc3e03f83e007fc3f803ce1c3879c387800000000000001fc1f00f807c07f07c00f807f00
  | 110 => 0x79f264cf384c0000000000000003f83fe18f0c70fe0f8018f00000f3e0001e7c000000000000000007f07fc0000001fc1ffe00000001e70f9c3cf1f3e00000000000000fe0f807fc3e03f83fe07fc3ff03ce1f387803e0000000000000001fc1f00ff87c07f00000ff80000
  | 111 => 0x7dcbf729004c0000000000000003fe3e19ffcf8cc6000018f00000fb972e5f70e5e000000000000007fc7c33e19f19ff1f003e19fc01e7cf9f3cf9f3f00000000000000fe0ff87fc3fc3f83ffc7fc3ffc3cf9f3e7803e0000000000000001fc1ff0ff87f87f00000ff80000
  | 112 => 0x7e03f80040090000000000000003ffc001fff00000700000e30000fc02201f80440000000000000007ff8000c18001ffe0000c180001f800003f0000000000000000000fff0000000003ffc00000000003ee5fb97c03f0000000000000001ff1f0cffe7c67fc0000ffe0000
  | 113 => 0xff76eddfeadd55fffffffffffffffff3e79f3cf3fffc8779f30a37ffbffefff3fee7fffffffffffffffffc7fffff3fffff01fffe1c1ffd4ff53fa1fd43ffffffffffffffffc887fff243fff2007ffc2803f01fc07e03f8000000000000001ffe000fff8007ff8000fff8000
  | 114 => 0xffdbb76ffd76fafffffffffffffffffe39f1cf9cfffff89f1cffc8ffb76edf80ec0000000000000007fffc73e39f39ffe0003e380001ff60003ff400000000000000000ffff8e0000003ffffe200000007fbbfeeff57faafffffffffffffffff9f3fffe79fffe43bfff851b
  | 115 => 0x7e03f80fc07f0000000000000003ffc001fff000fff0001fff0000fc00001f80000000000000000007ff8000000001ffe00000000003ff6ffdbff5ffebfffffffffffffffff8e7fffe73ffffe27fffff23fedffb7e03f8000000000000001ffff1cffffce7ff8000fff8000
  | 116 => 0x7e24489fc2890500000000000003ffc1c60e3063fff00760e30036fc48001f85000000000000000007ff838c000001ffe00ec0000001f80fe03f01fc000000000000000fff0007ffc003ffc0007ffc0003f01fc07e03f8000000000000001ffe000fff8007ff8000fff8000
  | 117 => 0x7e03f80fc07f0000000000000003ffc001fff000fff0001fff0000fc00001f80000000000000000007ff8000000001ffe00000000001f89fe27f0bfc140000000000000fff071fffc18fffc01dfffc00dbf13fc07e17f8000000000000001ffe0e3fff8007ff803bfff8000
  | 118 => 0x7e88000fd5000000000000000003ffcc18000000fff37880000000fd10001faa000000000000000007ff9830000001ffe6f100000001fa2000135400000000000000000fff3060000000c7cde200000003f01fc07e03f8000000000000001ffe000fff8007ff8000fff8000
  | 119 => 0x7e89122fc0220000000000000003ffcc1860c30cfff000060c0000fd12244080000000000000000007ff9830c1861800e00000000001fa2448800000000000000000000fff3061830c3000000000000003f442407ea848000000000000001ffe60c0718007ff9bc40718000
  | 120 => 0x7e89122fd522aa00000000000003ffcc1860c30cfff378860cf5c8fd12245faa440000000000000007ff9830c18619ffe6f10c180001fa2448bf0088000000000000000fff3061830c33ffc00018300003f448917e0000000000000000001ffe60c3061867ff80000000000
  | 121 => 0x7e8bfa2040000000000000000003ffcc19fff30c00700000000000fd17f01faafe0000000000000007ff9833ffe001ffe6f13ffe0001fa2fe03f01fc000000000000000fff3067ffc003ffc0007ffc0003f453007e0260000000000000001ffe60cc780007ff8000c780000
  | 122 => 0x7e8bfa2fc07f0000000000000003ffcc19fff30cfff0001fff0000fd17f45f80fe0000000000000007ff9833ffe619ffe0003ffe0001fa2fe89354aea80000000000000fff3067ffcc30c7cde21bbfd723f45fd1020048000000000000001ffe60cfff98600380000718000
  | 123 => 0xfecd9b3fddb333ffffffffffffffffce1e70f38ffff3f8e70f060efd17f45faaff5400000000000007ff9833ffe619ffe6f13fffeb91fa2fe8bf41fc000000000000000fff3067ffcc33ffcc007ffc0003f45fd17e03f8000000000000001ffe60cfff9867ff8000fff8000
  | 124 => 0x7eac000fd7800000000000000003ffcdde000000fff37fe0000000fd10001faa000000000000000007ff9830000001ffe6f100000001f88fe23f19fe300000000000000fff0707ffc183ffc1fc7fffc7c3f100007e3000000000000000001ffe0e00000007ff83f80000000
  | 125 => 0x7eaff80fd7ff0000000000000003ffcddffff000fff37fffff0000fd5ab57faf575e00000000000007ff9bbcdde6dfffe6ffcddfebfdfab448bf5e8aa80000000000000fff3779830c33ffcdff9833d723f56244febc48280000000000001ffe6ef071831fff9bff071801b
  | 126 => 0x7fba64cff74ccc00000000000003fffdf98f0c70ffff7f98f0f9f0ff74c99f80980000000000000007fffbf31e18e1ffe00031e00001fccff33f01fc000000000000000fffc787fff1c3ffc0007ffc0003f57fd5febffd780000000000001ffe6effff9b7fff9bffffffaff
  | 127 => 0x7fc3870ff870f000000000000003fffe01f00f80ffff801f00fe00ff82241ff0440000000000000007fffc00c18601ffff000c180001ff00003fe000000000000000000ffff800000003fffe0000000003fe000073c000000000000000001ffff000000007c3fc000000000
  | 128 => 0x7fc3ff0ff87ff000000000000003fffe01ffff80ffff801ffffe00ff87fe1cf0f3e000000000000007fffc03ffff01f0ff003fc7fc01ff0ffc010024000000000000000ffff807fffe0001c000038c0003fe1fc07fc3f8000000000000001ffff00fff8007fffc00fff8000
  | 129 => 0x7fc0000ff8000000000000000003fffe00000000ffff8000000000ff80001ff0000000000000000007fffc00000001ffff0000000001ff6eddbfe1d8000000000000000ffff8e7c73e73fffe007c700007fe6cd9ffcd999ffffffffffffffffff0f3879c7ffffc073878307
  | 130 => 0x7fe4489ffa890500000000000003ffffc60e3063ffff8760e30036ffc8001ff5000000000000000007ffff8c000001ffff0ec0000001ff0ffc3fe1ffc00000000000000ffff807fffe03fffe007ffff803fe1fc07fc3f8000000000000001ffff00fff8007fffc00fff8000
  | 131 => 0x7fe7ff9ffafff500000000000003ffffc7ffffe3ffff877ffffe36ffcff01ff5fe0000000000000007ffff8fffe001ffff0efffe0001ff9f3e7febe7d40000000000000fffff1ff8ff8ffffe1dff8ff8dbff3c387fd787800000000000001ffffe3f807c07fffc3bf807f00
  | 132 => 0x7fc9122fc0220000000000000003fffe1860c30cfff000060c0000ff90001ffa000000000000000007fffc30000001fffff100000001ff20003fe000000000000000000ffff860000003fffe0000000003fe00007fc000000000000000001ffff000000007fffc000000000
  | 133 => 0x7fcb870ffd70f000000000000003fffe19f00f80fffff89f00fe00ff92245ffa455400000000000007fffc30c18619fffff10c19eb91ff2448bfe000000000000000000ffff861830c33fffe0000000003fe48917fc110000000000000001ffff0c3061867fffc003060000
  | 134 => 0x7fcbff2fc07f0000000000000003fffe19ffff8cfff0001fff0000ff972e5ffae5f400000000000007fffc33e19f19fffff13e19ff91ff2e5cbfe1c8000000000000000ffff867c33e33fffe007c300003fe5cb97e0390000000000000001ffff0cf867c67ff8000f860000
  | 135 => 0x7ff264cfc04c0000000000000003ffffe18f0c70fff00018f00000ff97fe5ffafff400000000000007fffc33ffff19fffff13fffff91ff2ffcbfe1ffc00000000000000ffff867fffe33fffe007ffff803fe5ff97e03f8000000000000001ffff0cffffc67ff8000fff8000
  | 136 => 0x7ffc000fc0000000000000000003fffffe000000fff00000000000fff8000085000000000000000007fffffc00000000e00ec0000001ffc9933ff933300000000000000fffff863c31c3fffffc63c3e7c3ff93267fc260000000000000001fffff0c786387fffc00c780000
  | 137 => 0xfffd9fffffb377fffffffffffffffffffe70ffffffffffe70f0e3ffffb367fff6667fffffffffffffffffffce1e71fffffffce1e0c1ffff0c1bffe182bfffffffffffffffffff8070073ffffff80700723ffe0007ffc00000000000000001ffffff0000007ffffff0000000
  | 138 => 0x7ffc000fff800000000000000003fffffe000000ffffffe0000000fff8001fff000000000000000007fffffc000001ffffffc0000001fffeddbfffd8000000000000000fffffffc73e73fffffffc700007fff52a7ffea287fffffffffffffffffffc886487ffffffc880500
  | 139 => 0x7ffc489fff890500000000000003fffffe0e3063ffffffe0e30036fff8913f85120a00000000000007fffffc1c60c7ffe00ec1c6006dfff0003ffe00000000000000000ffffff8000003ffffff80000003ffe0007ffc00000000000000001ffffff0000007ffffff0000000
  | 140 => 0x7ffd020fffa00000000000000003fffffe600300ffffffe6000000fffa041fff000000000000000007fffffcc00601ffffffc0000001fff0003ffe00000000000000000ffffff8000003ffffff80000003ffe0007ffc00000000000000001ffffff0000007ffffff0000000
  | 141 => 0x7ffd122fc0220000000000000003fffffe60c30cfff000060c0000fffa2449af455400000000000007fffffcc1861863e6ffcc19eb91fff4403ffe88000000000000000ffffff9830003ffffff98300003ffe8807ffc00000000000000001ffffff3060007ffffff0000000
  | 142 => 0x7ffd122fff800000000000000003fffffe60c30cffffffe0000000fffa245fff000000000000000007fffffcc18619ffffffc0000001fff448bffe00000000000000000ffffff9830c33ffffff80000003ffe8917ea915500000000000001ffffff3061867ff9bc43067ae4
  | 143 => 0x7ffe600fc04c0000000000000003ffffff8f0000fff00018f00000fffa245fff455400000000000007fffffcc18619ffffffcc19eb91fff448bffe88000000000000000ffffff9830c33ffffff98300003ffe8917ffd10000000000000001ffffff3061867ffffff3060000
  | 144 => 0x7fff870ff870f000000000000003fffffff00f80ffff801f00fe00ffff0e1cf5e1e000000000000007ffffffe01f01f0ff0efe01fc01fff9933fff33300000000000000ffffffe3c31c3ffffffe3c3e7c3fff3007ffe64400000000000001ffffffc780007ffffffc7878e0
  | 145 => 0x7fff972ffff20000000000000003fffffff0cf8cffffffff0c0000ffff2e5fff000000000000000007ffffffe19f19ffffffc0000001fffe1c3fffc3c00000000000000fffffffc03e03fffffffc03f803fffc387ffc00000000000000001fffffff807c07ffffff0000000
  | 146 => 0xfffffff6fbb377ffffffffffffffffffffffffff39ff87e70f0e3fffffffe2851a0bfffffffffffffffffffffffffe0ce00ec1e6006dffffffc00000000000000000000ffffffffffffc00000000000003ffffc07ffff8000000000000001fffffffff8007fffffffff8000
  | 147 => 0x7ffffffb405d0000000000000003ffffffffffffce700019f30000ffffffe085120a00000000000007fffffffffffe00e00ec1c6006fffffffffe7ddcffffffffffffffffffffffffffffffe03fc7c383fffffffd942a287fffffffffffffffffffffffffe706400c880500
  | 148 => 0x7ffffff000000000000000000003ffffffffffff00000000000000ffffffff00ec0000000000000007ffffffffffffff00003e380003ffffffedab7557ffffffffffffffffffffffffff39f21de7cc28dbffffffdb5400000000000000001ffffffffffffe73e43b0000000
  | 149 => 0x7ffffff000000000000000000003ffffffffffff00000000000000ffffffe000100000000000000007fffffffffffe00000001c00001ffffffc00000000000000000000ffffffffffffc00000000000003ffffff800000000000000000001ffffffffffff80000000000000
  | 150 => 0x7ffffff040090000000000000003ffffffffffff00700000e30000ffffffe080120000000000000007fffffffffffe00e00001c60001ffffffc10024000000000000000ffffffffffffc01c000038c0003ffffff800000000000000000001ffffffffffff80000000000000
  | 151 => 0x7ffffff480220000000000000003ffffffffffff318000060c0001fffffff6d5baabffffffffffffffffffffffffff9cf90ef3e6146dffffffc10a24140000000000000ffffffffffffc01c01d838c00dbffffff821400000000000000001ffffffffffff803803b0000000
  | 152 => 0x7ffffff4c2ab0500000000000003ffffffffffff31f00766ef0036ffffffe980560000000000000007fffffffffffe63e0000dde0001ffffffc00020000000000000000ffffffffffffc00000003800003ffffffa40110000000000000001ffffffffffff98c00003060000
  | 153 => 0x7ffffffe00700000000000000003fffffffffffff800001f000000fffffffc70e1e000000000000007fffffffffffff01f003e01fc01fffffff8e000000000000000000fffffffffffffe03e0000000003ffffffc80260000000000000001ffffffffffffe300000c780000
  | 154 => 0x7ffffffe80720000000000000003fffffffffffff980001f0c0000fffffffcf5000000000000000007fffffffffffff0ff0ec0000001fffffff901e4000000000000000fffffffffffffe1c0007f8c0003fffffff1c000000000000000001fffffffffffffc07c000000000
  | 155 => 0xffffffffeaff55fffffffffffffffffffffffffffffc877fff0a36ffffffff80fe0000000000000007ffffffffffffffe0003ffe0001ffffffff0000000000000000000fffffffffffffffc00000000003fffffff5c000000000000000001fffffffffffffcc7c000000000
  | 156 => 0x7fffffffc2ff0500000000000003fffffffffffffff0077fff0036ffffffff85fe0000000000000007ffffffffffffffe00efffe0001ffffffff0a24140000000000000fffffffffffffffc01d838c00dbfffffffe03f8000000000000001fffffffffffffff8000fff8000
  | 157 => 0x7fffffffff800000000000000003ffffffffffffffffffe0000000fffffffff5fe0000000000000007ffffffffffffffff0efffe0001ffffffffea24140000000000000ffffffffffffffffe1d838c00dbffffffffc000000000000000001ffffffffffffffffc000000000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x3fff01ffffc000001f7ffff000f9bff7ffffe000000000000000007ffe000fff8000003effffe0000003eff7ffc00000000000000000000224108000000000000029428c0506182000000000000000000000000fc07e0000000000000007cdf0002f3f
  | 1 => 0xa142800a28500012849424c200048249420a2400000000000000003fffe003fff80000f7effffe0000937eff7ffc000000000000000070e1c0061c300001e80f40f400012680f4076800000000000000001fffc483ffe000000fbffffd285180fbfffff
  | 2 => 0x3f80fe03f01f8007dfc001ffe001fb7c001befc000000000000000428508041080000a0c50628600029405063860000000000000000051fff8053ffe000942fbffff8002412fbfdfff
  | 3 => 0x41c007041800c08817a08003d02204da080015a00000000000000080070e0800e1811020017a07a044008017a03b400000000000000100000010000002204002000000880100200000000000000000000200000020000004408004000001100200400000
  | 4 => 0x80bfff0807ffc140031f7ffff0500601f7fbffe00000000000000101070e1000e1828006007a07a0a00c0007a03b400000000000000202040820008005000c0060060140180006006000000000000000040408104001000a001800c00c028030000c00c0
  | 5 => 0xe1c3870e1870c1ec17a0bd03d07b06da0bd01da000000000000001c3870e1c30e183d82f417a07a0f60db417a03b400000000000000302040830008007204c02600601c8190026006000000000000000040e083840c1060a003d00c01e828034d00c00ed
  | 6 => 0x142800028500000009424c200000009420a2400000000000000000000000000000000000000000000000000000000000000000000cb932e4cba65d18d5a38c1d71c63560b8c1c38b80000000000000193264c9934c9a31a3071838c38c68c071838307
  | 7 => 0x1080420100000002830000a18000a500000c10000000000000000014005001400a00025080009840009048000144800000000000000000fffc001fff0000007dffffc0000007dfefff8000000000000000010a10002100000000a0c50c0000000a0c50c0
  | 8 => 0x50a142851e28f12112849424c2484f9249425e2400000000000000a943d7aa947bfa5327097cebce94c90c97ce3cfc0000000000000152850a1528a144a64e12709309299219270828900000000000000193264c9934c9a31a3071838c38c68c071838307
  | 9 => 0x5401400555a8ad2981009c20004a6b1da9c2545a00000000000000a802800a80500253020138400094c008138400000000000000000152850a1528a144a64e127093092992192708289000000000000002850a1468d34289089424a12617427492ea13512
  | 10 => 0x54a000054a00012993840800004a64864080000000000000000000a942850a9450a253270938498494c90c938414480000000000000152850a1528a144a64e127093092992192708289000000000000002a00a006e0350094c0804e100077b0120eed1040
  | 11 => 0x54a142854028012993849c24c24a600409c2000000000000000000a942850a9450a253270938498494c90c938414480000000000000152800037680004a64e10200003bdbad90201000000000000000002a500002afc00094c9c20400002537cff0402000
  | 12 => 0x54a3fff54a7ffd299385ffffff4a64865fffbffe00000000000000a942851bb4d4a2532709384985dedd6cbbb4d5480000000000000152850a157ea3f4a64e1270930929be7fa70979f800000000000002a50a142a5142894c9c24e126125324324e10512
  | 13 => 0x890a1428804202942831418a18a500601418a18000000000000000b952a54b9454a27b27693b49b49ec9cc93b417480000000000000156a51a9568a144a6eed270bb6929bb59270b2c9000000000000002a5ea17aa5d42e94c9ff4e127fa53267f4e105bf
  | 14 => 0x8d0a1428d042029ca931498a18a72a741498e18000000000000001121428510084052850628314314a00c02831430000000000000002242af5e2415eba50a0c58f6cf69429c058f7d768000000000000044850a144821014a1418a0c50c5285380a0c70c0
  | 15 => 0x89021408904202942801418a00a50a301418e08000000000000001121428512084052850628314314a14e02831c300000000000000022008402201080a50000506000294008050608200000000000000044850a144821014a1418a0c50c5285380a0c70c0
  | 16 => 0x890a1428800002942831418a18a500600000810000000000000001121428510084052850628314314a00c028314300000000000000022428508000000a50a0c5062860000100000204000000000000000448400044800014a141800000052853800002000
  | 17 => 0x890bfff8807f02942831f7ffffa500601f7fa18000000000000001121428513f85fd2850628314314a1ff7e831fffc00000000000002242850a241080a50a0c50628629429c050638600000000000000044850a144021014a1418a0c50c5280300a0c50c0
  | 18 => 0x8d0a1428d042029ca931498a18a72a741498e1800000000000000113542d513484a528756a831db54a1de4a831d74800000000000002247851e247083a50a1ed0628f69429e6d063876800000000000004485fffc483fff4a1418fbffffd285380fbfffff
  | 19 => 0xcd8b16200000039cb9b1cd8e5800004000008100000000000000019b100019b00007397360100001ce5cec0100800000000000000003300c403301880e7204073600039c80907360820000000000000006ed5ab56ed3529dedddaeed76d77b77b2eed75d2
  | 20 => 0xdda8000dda0003bdbbb4080000ef6ef64080400000000000000001b806a01b80d4077b0203bb4001dec0483bb4410000000000000003468d1a3469a14e84ea1750bb0ba13a49750ba890000000000000066c58b166c3121ce5cd8e6c72c73973b0e6c74d0
  | 21 => 0xffffffffffffff2200a8022015004240002250001090000225000000000000000001bb56ad5bb4d4a77b776bbb5db5deddecbbb5d7480000000000000376ad5ab701a80ef6eed776bb6bbd8190776a860000000000000006ed5ab50000001dedddaeed76d00002000004080
  | 22 => 0xffffffffffffff2254a9522595ac42444a225125109109a225145bfffffffffffffe44a952a4402a0084889444a24a212000044a0003fffffffffffffc8950000896000109112800000042442680000007fffffffffffff91205481120ad021220011288008488001128a00
  | 23 => 0xffffffffffffff448122044824c10891808e044042240608e01821fffffffffffffe882240888249121102811c004084401a11c020a3fffffffffffffc8952a5489656b10911288944944244268894516ffffffffffffff912bfff912fffe212225fbffff884884dfbfdfff
  | 24 => 0xffffffffffffff72e1eb872e3df1635684b675c258d5824b671e25fffffffffffffee9c3870e9c71e2d32f09784b84b4cb0c97843c4bfffffffffffffdc3870e1c38e3c5845a12d097096116092d087897fffffffffffffa24891222492648448e047023021120784700c38
  | 25 => 0xffffffffffffff7654a9576595ad6bc54a2a51255af10da2a5145bfffffffffffffeec03d00ec07a02d782017ce000b5e00817ce0003fffffffffffffdcbd7af5cbef7f58d5b3ad9d79d63562fad9c79fffffffffffffffb97ae1c397dc78b1ab675a12e12c6ac5f5a10f12
  | 26 => 0xffffffffffffff76f5ebd76fbdfd6bd7cebe75e75af58febe71e7ffffffffffffffeedc3d70edc7be2d7af097ceb84b5eb0c97ce3c4bfffffffffffffddb870e1db8e3c5af5e12f097096bd6192f087897fffffffffffffbb2af4abb2ded6b5e2a55f3892ad7886d5f38a2d
  | 27 => 0xffffffffffffff76f5ebd7603d016bd7cebe75e75af0040be70001fffffffffffffeede8000edf0002d7af9c100000b5eb1fc1000003fffffffffffffddbd0001d800005af5f382000016bc01002000007fffffffffffffbb7af5ebb7defeb5ebe75f3af3ad7ac7f5f38f3f
  | 28 => 0xffffffffffffff76a1ea876a3d516bd384be74c25af4864be70a25fffffffffffffeedebd7aedf7bfad7af9d7cebceb5eb1fd7ce3cfffffffffffffffddbd7af5dfef7f5af5f3af9d79d6bfe7faf9d79fffffffffffffffbb7af5ebb7defeb5ebe75f3af3ad7ac7f5f38f3f
  | 29 => 0xffffffffffffff8112244811448a802841420a20a00a191420f051fffffffffffffeedebd7aedf7bfad7af9d7cebceb5eb1fd7ce3cfffffffffffffffddbd7af5dbef7f5af5f3af9d79d6bd63faf9c79fffffffffffffffbb7aa143b7d428b5ebe74e12612d7ac7f4e10512
  | 30 => 0xffffffffffffff891a346001048a942871438a3800004900209151ffffffffffffff123468c00200052850e287147000009200010203fffffffffffffe2468d18000100a50a1c50e28e000010000820407fffffffffffffc4811a044823414a1400a1c5005285180a1c7840
  | 31 => 0xffffffffffffff891a346891468a942871438a38a50a791438f1d1ffffffffffffff123468d1028d152850e28714714a00d2287163a3fffffffffffffe2468d1a201180a50a1c50e28e294018050e28607fffffffffffffc48d1a344000014a1438a1c51c52803000004080
  | 32 => 0xffffffffffffffab5ebd7ab5d7aed66c7b63db3db59b79b63df5dbffffffffffffff56bd7af54baf5dacd8f6c7b67b6b22d36c7b6bb7fffffffffffffead7af5ea815c0b59b1ed8f6cf6d6418058f68607fffffffffffffd5af5eb912cad76b363db1ed9e8848a4d112caad
  | 33 => 0xffffffffffffffa94a952a9452a2d42c31618b18b50b701618f581ffffffffffffff42850a1428a145805802c016016016202c01e803fffffffffffffe850a142801400b00b005802c02c0000058028007fffffffffffffd0a14281020851601600b0058008008001004a00
  | 34 => 0xffffffffffffffaa02b802201502d6400163d00010900002250001ffffffffffffff46ad5ab46bab5d84d896c4b64b6136336c4be8b7fffffffffffffe8d5a1428d7428b09b12d802c02c26c66d803d007fffffffffffffd1a156851a2ad1613600b12d80584d880b12fa00
  | 35 => 0xffffffffffffffaa56b95aa5d7aed6444b63d125b59129b63d34dbffffffffffffff54a952b54b2b5dac889444a24b6b2253444a28b7fffffffffffffea80fffea81fffb590007dffffed640807dfefffffffffffffffffd5015c05502b816b2000b1e8005ac8100b1e9040
  | 36 => 0xffffffffffffffab5c000aa00002d66c7a000000b5906000000001ffffffffffffff56b800044b0005acd8f400000021229340000003fffffffffffffead0af42ad15e8b59b0058f6c02d66cc058f7d207fffffffffffffd5a142855a28516b3600b005805acd980b007a00
  | 37 => 0xffffffffffffffab5ebd70000002d66c7b63db3d00004000008101ffffffffffffff56bd70156bae05acd8f6c7a0016b36f36c7ac103fffffffffffffead72a56ad656bb59b1e8894496d66de68895516ffffffffffffffd5ae00055ac0016b363d0000005acdbcd0002000
  | 38 => 0xffffffffffffffab5ebd7a358002d66c7b63db3db09b59a000c101ffffffffffffff56bd7ae44b2b5dacd8f6c7b67a212293444b2ab7fffffffffffffead7af5c896000b59b1ed8f6cf442452680020407fffffffffffffd5af5eb9100a816b363db1ed9e8848200112c080
  | 39 => 0xffffffffffffffab5ebd7ab40002d66c7b63db3db59b700000c101ffffffffffffff56bd7af54baf5dacd8f6c7b67b6b22d36c7b6bb7fffffffffffffead7af5ea815c0b59b1ed8f6cf6d6418058f68607fffffffffffffd5af5ebd5000016b363db1ed9edac83000004080
  | 40 => 0xffffffffffffffab5e142ab5c202d66c7b418a18b59b79b418e181ffffffffffffff5615785560ae05acd062c7b4316b34e02c7bc303fffffffffffffead7af5ead75ebb59b1ed8f6cf6d66de6d8f7d76ffffffffffffffd5af5ebd5aebd76b363db1ed9edacdbcdb1efaed
  | 41 => 0xffffffffffffffc183060c1860c3803881c40e40e00e121c40f821ffffffffffffff56bd7af56baf5dacd8f6c7b67b6b36f36c7bebb7fffffffffffffead7af5ea815c0b59b1ed8f6cf6d6418058f68607fffffffffffffd5af5ebd5aebd76b363db1ed9edacdbcdb1efaed
  | 42 => 0xffffffffffffffcd1b34600000039ca971cf8a3800004000008101ffffffffffffff9a300019a200073952e0100001ce54fa01008003ffffffffffffff300cc03301980e7204073e00039c809073e08207fffffffffffffe6011806602301ce4080a5c0007390120a5c1040
  | 43 => 0xffffffffffffffcd98000cd900039cb9f0080000e72e7f00804001ffffffffffffff9b366cd9b2cd973973e39f1cf1ce5cfe39f1f3e3ffffffffffffff346cd1b3459a2e72a5c73e28e39ca9f473e3c747fffffffffffffe68d9a36603301ce54b8e7c51c7390320e7c50c0
  | 44 => 0xffffffffffffffcd9b36644924cb9cb9f1cf8e7842244f08e09971ffffffffffffff9b366cc00000073973e39f1cf000008000010203ffffffffffffff3668d1b3651a2e72e7c52e28e39cb9fc52e3c747fffffffffffffe6cd1a30000001ce5cf8a5c51c00002000004080
  | 45 => 0xffffffffffffffcd9b366cd966cb9cb9f1cf8e78e72e7f1cf8f9f1ffffffffffffff9b366cd9a2cd173973e39f1cf1ce54fa39f1e3a3ffffffffffffff366cd9b3259b2e72e7c73e39e39c91bc73e2e7c7fffffffffffffe6cd9b36603301ce5cf8e7c73c7390320e7c50c0
  | 46 => 0xfffffffffffffffef7fbdfefffffffd7cffff5e7fff5afffff3effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffdcbef7ffddfbffdffffd63572fad9e7dffffffffffffffff7efdfbf7efbf7ef7efdf7efbefbdfbfdf7efefd
  | 47 => 0xffffffffffffffffffffffeffffffffffffffffffff5efffffbfffffffffffffffffffffffffdf7bffffffffffffffffebdfd7cf3effffffffffffffffffffffddbef7fffffffffffffd6bd73faf9e7dfffffffffffffffff8dfe37f03f81fff4b8fffd1c7ff8320fffd0c0
  | 48 => 0xfffffffffffffff1e3c78f1e78f3e13e85f42fc2f84f925f42fe25ffffffffffffffe3c3871e3c71e7c27d09684b85f09f249684bc4bffffffffffffffbd7ef5f301980f7bb5efbf6cf79c819073e28607fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 49 => 0xfffffffffffffffe02b80fe05703ffc1016bd000fff02416bd2081fffffffffffffff7ffffff7fffffeefdffeffffffbbff7feffffffffffffffffffffeffffffeb9ffcfddfbffdffffff757897dfefe97ffffffffffffff9fbf7ef9ffefff1bf67fb3ff3fc6fcdffb3ff3f
  | 50 => 0xfffffffffffffffef7fbdfefffffffd7cffff5e7fff5afffff3efffffffffffffffffded701fdfae07ffaf9ed7a001ffeb5fed7a4103fffffffffffffff95fe57f97febfff152fffc497ffc4b6fffcd36ffffffffffffffff01fc07f03f81ffe080fff8007ff8120fff9040
  | 51 => 0xffffffffffffffff5ffd7fe07f03ffed7bfffb3dfff0641fffa181fffffffffffffffebffae0000007ffdaf7fff67a00008000010203fffffffffffffffd77a03fd6f40fffb5eaf9c003ffedf6af9d0007fffffffffffffffae0007fac001fff6bd0400007ffdbed0402000
  | 52 => 0xfffffffffffffffff7ffdfffffffffffcfffffe7ffffbffffffeffffffffffffffffffc7ff1ffcffe7ffff0bffff85ffff6cbffffd4bfffffffffffffffd7ff5ffd7febfffb5efffecf7ffedf6ffffd76ffffffffffffffffaffebff2ffd7fff6bdfffd9efff8b6dfffdaed
  | 53 => 0xfffffffffffffffffc000fff8003fffffe080000ffffffe0804001fffffffffffffffff8001feb0007fffffc100001fff6fb41008003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff73ff9fffffffffffffffaf32fffdfd2
  | 54 => 0xfffffffffffffffffebd7fe05703ffffff6bdb3dfff06416bda181fffffffffffffffffd7ae0000007fffffed7b67a00008000010203fffffffffffffffff7af7ffef7fffffffaf9d79fffffffaf9d79ffffffffffffffffffe54afffcad7ffffff152892fffffff152aa2d
  | 55 => 0xfffffffffffffffffffff76fbdffffffffffffff5af5cfebe79f7fffffffffffffffffffffe0000007fffffffffffe00008000010203fffffffffffffffffaf5ffff5ebffffffdaf6cf7ffffffdaf7d76ffffffffffffffffff5ebff7eb81ffffffb5ed9efffaf7fb5ed0c0
  | 56 => 0xffffffffffffffffffffffeffffffffffffffffffff5efffffbfffffffffffffffffffffffffdf7bffffffffffffffffebdfd7cf3effffffffffffffffffffffff81fc0fffffffffffffffc1907ffe8607ffffffffffffffffffffff00001fffffffffffffff83200404080
  | 57 => 0xffffffffffffffc183060c1860c3803881c40e40e00e121c40f821ffffffffffffff8206081820c107005003881401c014203881e003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaffd7fffffffffffffffdbedffffaed
  | 58 => 0xffffffffffffffc593264c5964cb88b9c1ce0e60e22e1f1ce0f871ffffffffffffff8b200018b20007117380100001c45c3e01008003ffffffffffffff160c983161930e22e60738390388b8587383e087fffffffffffffe6c58b166c3161ce5cd8e6c72c73973b0e6c7cd0
  | 59 => 0xffffffffffffffcd9a346cd846039cb9f14b8a38e72e7614b8e181ffffffffffffff9806601980cc073902039f0001ce404839f04103ffffffffffffff266cd9b201980e50e3c71e39e394018071e28607fffffffffffffe4cd9b32049265ca1c78e3c73c20022584304cb8
  | 60 => 0xffffffffffffffcd9a346cd9468b9cb9f14b8a38e72e7f14b8f1d1ffffffffffffff9b3468d9b28c073973e2971471ce5cfe2971c303ffffffffffffff3660003364000e72e7c02000039cb9fc02010007fffffffffffffe6cd9b366cb365ce5cf8e7c73c73973f8e7c7cf8
  | 61 => 0xffffffffffffffcc02300cc046039c81014b8000e7202414b82081ffffffffffffff9b366cd9b2cd973973e39f1cf1ce5cfe39f1f3e3ffffffffffffff366cd98000000e72e7c73e39e000010000020407fffffffffffffe6cd9b366cb365ce5cf8e7c73c73973f8e7c7cf8
  | 62 => 0xffffffffffffffcc13304cc1668b9c8141cf8020e7202d1cf830d1ffffffffffffff9a166859a0cc073952639f1431ce54e839f1c303ffffffffffffff342850b341080e72a4c52628639ca9d052638607fffffffffffffe6019806603301ce4080e7c0007390120e7c1040
  | 63 => 0xffffffffffffffcd1a346cd146039ca9714b8a38e72a7d14b8e181ffffffffffffff9a3468d9808c073952e2971471ce40c829714303ffffffffffffff3468d18000000e72a5c52e28e000010000020407fffffffffffffe68c0006688001ce54b804000073953e80402000
  | 64 => 0xffffffffffffffcd1b346cd1668b9ca971cf8a38e72a7d1cf8f1d1ffffffffffffff9a3668d1008c073952e39f14714a00c028714303ffffffffffffff346cd19104922e72a5c73e28e108813423824547fffffffffffffe68d1a3668a345ce54b8a5c51c73953e8a5c78e8
  | 65 => 0xffffffffffffffcd1b346cd1668b9ca971cf8a38e72a7d1cf8f1d1ffffffffffffff9a3668d9a2cc073952e39f1471ce54fa39f1c303ffffffffffffff346cd1b3059a2e72a5c73e28e39c81b473e2c747fffffffffffffe68d9a36603301ce54b8e7c51c7390320e7c50c0
  | 66 => 0xffffffffffffffcd80000cd800039cb980080000e72e3600804001ffffffffffffff9b366cd9b2cd973973e39f1cf1ce5cfe39f1f3e3ffffffffffffff366cd9b3659b2e72e7c73e39e39cb9fc73e3e7c7fffffffffffffe6cd1a366ca345ce5cf8a5c51c73973f8a5c78e8
  | 67 => 0xffffffffffffffcd9a346cd846039cb9f14b8a38e72e7614b8e181ffffffffffffff9b142859b08407397362931431ce5cec2931c303ffffffffffffff360cd833619b0e72e6073e39039cb8d873e3e287fffffffffffffe6c183066c3061ce5cc0e6072073971b0e607c10
  | 68 => 0xffffffffffffffcd9b366cd866c39cb9f1cf8e78e72e761cf8f9a1ffffffffffffff9b366cd9b2cd973973e39f1cf1ce5cfe39f1f3e3ffffffffffffff366cd9b361980e72e7c73e39e39cb9d873e38607fffffffffffffe6cd1a366ca345ce5cf8a5c51c73973f8a5c78e8
  | 69 => 0xffffffffffffffcd98204cd9048b9cb9f00a0020e72e7f00a05051ffffffffffffff9b342859b284073973e2931431ce5cfe2931c303ffffffffffffff3660003364000e72e7c02000039cb9fc02010007fffffffffffffe6cd9b366cb365ce5cf8e7c73c73973f8e7c7cf8
  | 70 => 0xffffffffffffffcd9a346cd946039cb9f14b8a38e72e7f14b8e181ffffffffffffff9b3468d9b209173973e2971471ce5cfe0141a2a3ffffffffffffff3668d1b3451a2e72e7c52e28e39ca9f452e3c747fffffffffffffe6cd1a366ca345ce5cf8a5c51c73973f8a5c78e8
  | 71 => 0xffffffffffffffcd9b36600000039cb9f1cf8e7800004000008101ffffffffffffff9b366cd9b2cc073973e39f1cf1ce5cfe39f1c303ffffffffffffff3668d1b3651a2e72e7c52e28e39cb9fc52e3c747fffffffffffffe6cd1a366ca345ce5cf8a5c51c73973f8a5c78e8
  | 72 => 0xffffffffffffffcd9b366c5900039cb9f1cf8e78e22e5f0080c101ffffffffffffff9b366cd1008c073973e39f1cf14a00c028714303ffffffffffffff366cd99124932e72e7c73e39e108913c238265c7fffffffffffffe6cd9b30008245ce5cf8e7c73c000024801048a8
  | 73 => 0xffffffffffffffcd9b366cd966039cb9f1cf8e78e72e7f1cf8e181ffffffffffffff9b366cd9b000073973e39f1cf1ce5cec01018203ffffffffffffff366cd9b3259b2e72e7c73e39e39c91bc73e2e7c7fffffffffffffe6cd9b36603301ce5cf8e7c73c7390320e7c50c0
  | 74 => 0xffffffffffffffee57b95ee5f7afdec54befd125f7b12dbefd34dbffffffffffffff9a16685980cc073952639f1431ce40c839f14303ffffffffffffff366cd9b3659b2e72e7c73e39e39cb9fc73e3e7c7fffffffffffffe6cd9b366cb365ce5cf8e7c73c73973f8e7c7cf8
  | 75 => 0xffffffffffffffefdfbf7ef977cbdefdfbefdf7df7be7f1efdf9f1ffffffffffffffdfbf7ee44b2b5fbdfbf7dfbefa212293444b2ab7ffffffffffffffbf72a57bf656bf7bf7e8a94497defdfe8a95516fffffffffffffff7afdebf7afbd7ef76bdf7ed9efbddbedf7efaed
  | 76 => 0xfffffffffffffffdfbf7efdf7efbfdbff5ffaffaff6fff5ffafff5ffffffffffffffe3c78f1e3cf1e7c27d0be85f85f09f24be85fc4bffffffffffffffc78f1e3c79e3cf84fa17d0bf0be13e497d0bf897ffffffffffffff7efdfbf7efbf7ef7efdf7efbefbdfbfdf7efefd
  | 77 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7efdfbefdf7fb7febff5ff5fedffebff5ffebfffffffffffffff7efdfbf79fbcff6ffd7febfebfdbfd97febfe97ffffffffffffffef0e1c7ef1c79fedfc25e12e17fb7db25e12f12
  | 78 => 0xffffffffffffffffffffffe07f03fffffffffffffff0641fffa181fffffffffffffffff8001fff0007fffffc100001ffffffc1008003fffffffffffffffd7ff5ffd7febfffb5efffecf7ffedf6ffffd76ffffffffffffffffaffebff2ffd7fff6bdfffd9efff8b6dfffdaed
  | 79 => 0xfffffffffffffffffffff76fbdffffffffffffff5af5cfebe79f7ffffffffffffffffff8001fff0007fffffc100001ffffffc1008003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffaf7ffffdfff
  | 80 => 0xffffffffffffffef5c000ef58003deed7a080000f7bb7da0804001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffd7bffffeffffffffffffffffffffffffff03f81fffffffffffffff8320fffd0c0
  | 81 => 0xffffffffffffffef5fbd7ee5f7afdeed7befdb3df7b16dbefdb5dbffffffffffffffdebf7afdcbcc07bddaf7dfb67bef62db79f14303ffffffffffffffbd7af5fbd75ebf7bb5edaf6cf7deedf6daf7d76fffffffffffffff7af5ebf702b81ef76bdb5ed9efbd8320b5ed0c0
  | 82 => 0xffffffffffffffef82b80ef85703def9816bd000f7be3616bd6081ffffffffffffffdebf7afdebef5fbddaf7dfb67bef76fb7dfbebb7ffffffffffffffbd7ef5fb97debf7bb5efbf6cf7dec5b6fbf6d76fffffffffffffff7afdebf703b81ef76bdf7ed9efbd8320f7ed0c0
  | 83 => 0xffffffffffffffefdc000efd8003defdfa080000f7bf7fa0804001ffffffffffffffdfb8001df20007bdfbf4100001ef7cfe01008003ffffffffffffffbf70003bf6000f7bf7e8200003defdfe82010007ffffffffffffff7ef5ebf7c2b81ef7efdb5ed9efbdf3b0b5ef0c0
  | 84 => 0xffffffffffffffefdfbf7ee07703defdfbefdf7df7b0641efda181ffffffffffffffdfbf7efdfbefdfbdfbf7dfbefbef7eff7dfbfbf7ffffffffffffffbf7af5fbe55c0f7bf7edaf6cf7def9fc5af78607ffffffffffffff7ef5ebf7ecad7ef7efdb5ed9efbdfbfd152eaad
  | 85 => 0xfffffffffffffff1e0000f1e0003e13e84000000f84f9240004001ffffffffffffffe3c3871e3c71e7c27d09684b85f09f249684bc4bffffffffffffffbf7efdfbf7dfbf7bf7efbf7df7defdfefbf7f7efffffffffffffff7efdfbf7cbbe5ef7efdf7efbefbdf3f8f7efcf8
  | 86 => 0xfffffffffffffff1e3c78f1e78f3e13e85f42fc2f84f925f42fe25ffffffffffffffe3c78f1e3cf1e7c27d0be85f85f09f24be85fc4bffffffffffffffc78f1e1c38e3cf84fa17d0bf096116092d0a7897ffffffffffffff8f0e1c78f1c79f09f425a12e17c27c925a12f12
  | 87 => 0xfffffffffffffff5e3c78f5e78f3e9bf85fc2fc2fa6f965fc2fe25ffffffffffffffebc0001ebc0007d37f08100001f4df2c81008003ffffffffffffffd78f1e3d79e3cfa6fe17f0bf0be9be597f0bf897ffffffffffffff8f1ebd78f3d79f09f42fad7ed7c27c92fad7fd2
  | 88 => 0xfffffffffffffff9ebc78f9e78f3f53eb5f42fc2fd4ff25f42fe25fffffffffffffff3c7af1f3cf5e7ea7d0beb5f85fa9f64beb5fd4bffffffffffffffe7af5ebe79ebcfd4fad7d6bf6bf53fc97d6bfe97ffffffffffffffaf1e3c7af3c79f4dfc2fe17e17d37cb2fe17f12
  | 89 => 0xfffffffffffffffdebd7afde7af3fdbfb5fdafdaff6ff65fdaffa5fffffffffffffff3d7af5f3cf5e7ea7d6beb5fb5fa9fe4beb5ff4bffffffffffffffe7af5ebe79ebcfd4fad7d6bf6bf53fc97d6bfe97ffffffffffffffcf5ebd7c03d01fa9f5afad7ed7ea0300fad50c0
  | 90 => 0xfffffffffffffff3f7c78f3ff8f3e37ecff42fc2f8df9bff42fe25ffffffffffffffe7e8001e7f0007c6fd9c000001f1bf37c0008003ffffffffffffffcf8fbe3cf9f7cf8dfa17d9ff0be37e497d9ff897ffffffffffffff901f407903e81f1a000fb38007c68000fb39000
  | 91 => 0xfffffffffffffff757ed5f75fdafebed4bfe7b25fafb1dbfe7f45bffffffffffffffec07d01ec0fa07d78203fce001f5e0083fce4003ffffffffffffffcfdfbf7cfff7ff8dfb3fd9ff9fe37e6ffd9ff9ffffffffffffffff9fbf7ef9f3ef9f1bf67fb3ff3fc6fc92fb3ff12
  | 92 => 0xfffffffffffffff7f4000f7e0003ebffce080000faff9640804001ffffffffffffffefefdfbefffbffd7ff9ffcffcff5ff3fffcffcffffffffffffffffdf8fbe3df9f7cfaffe17f9ff0bebfe597f9ff897ffffffffffffffbf00007bf0001f5ffc20400007d7fcb20402000
  | 93 => 0xfffffffffffffff7f7efdf607d03ebffcffe7fe7faf0041fe7a001ffffffffffffffefef8f1efff1e7d7ff9ff85f85f5ff3fff85fc4bffffffffffffffdfd7af7dfef7ffafff3af9d79febfe7faf9d79ffffffffffffffffbfa0007bfc001f5ffe70400007d7fcff0402000
  | 94 => 0xfffffffffffffff9fbf7ef1f7cfbf53ef5f7affaf84fdb5f62ff75ffffffffffffffefefdfbefffbffd7ff9ffcffcff5ff3fffcffcffffffffffffffffdfdfbf7dfff7ffafff3ff9ff9febfe7fff9ff9ffffffffffffffffbfbf7efbf3ef9f5ffe7ff3ff3fd7fcb2ff3ff12
  | 95 => 0xfffffffffffffffaf7fbdfaffffff756cff7f5e7fdd5abff7f3efffffffffffffffff407f01f40fe07ee8003efe001fba0403efe4103ffffffffffffffe7efdfbe7dfbefd4fbd7debfebf53fed7debffd7ffffffffffffffcfdfbf7cf3f79fa9f7afbd7fd7ea7f92fbd7fd2
  | 96 => 0xfffffffffffffffbf7efdfbffdfff77ecff67fe7fddfbbff67fe7ffffffffffffffff7c7ff1f7cffe7eefd0befff85fbbf64befffd4bffffffffffffffef8ffe3cf9f7cfddfa17dfff0be37e497d9ff897ffffffffffffffdf00007df0001fbbf420000007eefd920002000
  | 97 => 0xfffffffffffffffbffc78f3ff8f3f77efff42fc2f8dfdbff42fe25fffffffffffffff7fd7aff7cae07eefdfec7b67bfbbfe4ac7bc303ffffffffffffffeff0003efe000fddfbf8000003f77fef80010007ffffffffffffffdfbffefdffffffbbf67fbfff3feefddffbfff7f
  | 98 => 0xfffffffffffffffbfffff7203d03f77efff7ffff58d0400b678101fffffffffffffff7ffffe0000007eefdffeffffe00008000010203ffffffffffffffefff1e3effe3cfddfbffd0bf0bf77feffd0bf897ffffffffffffffdffe3c7df3c79fbbf7ffa17e17eeff92fa17f12
  | 99 => 0xfffffffffffffffbffffff3ff8f3f77efff7fffff8dfdbff42ff25fffffffffffffff7fffffe7cfbe7eefdffeffffff1bfa4becffe4bffffffffffffffefffffdcbef7ffddfbffdffffd63572fad9e7dffffffffffffffffdfffffb97c001fbbf7ffbffffac6ae5f0004080
  | 100 => 0xfffffffffffffffbffffffaffffff77efff7fffffdd5ebff7fbffffffffffffffffff7ffffff40fe07eefdffeffffffba0c03eff4303ffffffffffffffeffffffe80000fddfbffdffffff7418000020407ffffffffffffffdffffff9ffefffbbf7ffbfffffc6fedffb3ffbf
  | 101 => 0xfffffffffffffffbffffffbffffff77efff7fffffddffbff7ffffffffffffffffffff7ffffff7fffffeefdffeffffffbbff7feffffffffffffffffffffeffffffef9ffcfddfbffdffffff77fc97dfffe97ffffffffffffffdffffffdf3c79fbbf7ffbfffffeeff92fa17f92
  | 102 => 0xfffffffffffffffdfbf7efdf7efbfdbff5ffaffaff6fff5ffafff5fffffffffffffffbf0001fbe0007fb7fe8100001fedffe81008003fffffffffffffff00fc03f01f80ff60407fe8003fd80907fe88207ffffffffffffffdffffffdffffffbbf7ffbfffffeeffdffbfffff
  | 103 => 0xfffffffffffffffff6b80fffd703ffffcf6bd000ffffbff6bd6081ffffffffffffffffe8001fff0007ffff9c100001ffff7fc1008003fffffffffffffff80fe03f81fc0fff0407ffc003ffc0907ffc8207fffffffffffffff015c07f02b81ffe080b5e8007ff8120b5e9040
  | 104 => 0xffffffffffffffffffffffe07f03fffffffffffffff0641fffa181fffffffffffffffffd7afffcae07fffffed7b67bffffecad7bc303fffffffffffffffffaf5fdf8000ffffffdaf6cf7ebff5902030407ffffffffffffffffbffefffffffffffe7fffff3ffffdfffffff7f
  | 105 => 0xfffffffffffffffffebd7f7f8003ffffff6bdb3dfaffdfe080c101fffffffffffffffffbd7bfff7bfffffffd7cebcfffffffd7cebcfffffffffffffffffff0003ffe000ffffff8200003ffffff82010007fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 106 => 0xffffffffffffffffffc78ffff8f3fffffffc2fc2ffffffffc2fe25fffffffffffffffffd7affffaf5ffffffed7b67bffffffed7bebb7fffffffffffffffffaf5ffff5c0ffffffdaf6cf7ffffffdaf78607fffffffffffffffff5ebfbfcad7ffffffb5ed9efd7feff152eaad
  | 107 => 0xfffffffffffffffffffff0000003ffffffffffff00004000008101fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfe000fffffffffffffebff7f82030407ffffffffffffffffff7effffeffffffffff3ff3fffffffff3ff3f
  | 108 => 0xfffffffffffffffd5bf56fc57eabfdad71ffab38ff616d1ffab5d1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffd7bffffeffffffffffffffffffffffffff03f81fffffffffffffff8320fffd0c0
  | 109 => 0xfffffffffffffffdfbf7efde7ef3fdbff5ffaffaff6ff65ffaffa5fffffffffffffffbf0001fbe0007fb7fe8100001fedffe81008003fffffffffffffff78fde3f79fbcff6fe17febf0bfdbed97febfa97ffffffffffffffef1fbc7ef3f79fedfc2ffd7e17fb7db2ffd7f52
  | 110 => 0xfffffffffffffffdfb366fde6603fdbff5cf8e78ff6ff65cf8e181fffffffffffffffbf0001fbe0007fb7fe8100001fedffe81008003fffffffffffffff7efdfbf7dfbeff6ffd7febfebfdbffd7febffd7ffffffffffffffefdfbf7e03f01fedffaffd7fd7fb0320ffd50c0
  | 111 => 0xffffffffffffffffffffffeffffffffffffffffffff5efffffbffffffffffffffffffffffffffcffe7ffffffffffffffffecbfffff4bfffffffffffffff7efdfbf7dfbeff6ffd7febfebfdbffd7febffd7ffffffffffffffefdfbf7e03f01fedffaffd7fd7fb0320ffd50c0
  | 112 => 0xfffffffffffffffe03f807603d03ffc101fff0005af0040be70001fffffffffffffffc05701fc0ae07ff8202d7a001ffe0482d7a4103fffffffffffffff800003f80000fff0400200003ffc09002000007ffffffffffffffffffffff03f81fffffffffffffff8320fffd0c0
  | 113 => 0xfffffffffffffffea1428fea2853ffd3849c24c2fff4a649c20a25fffffffffffffffccff33fcdfe6fff8e1fffe30fffe349fffe4d1ffffffffffffffff80fe03f81fc0fff0407ffc003ffc0907ffc8207fffffffffffffff01fc07f03f81ffe080fff8007ff8120fff9040
  | 114 => 0xffffffffffffffff0a142ff04203ffe931498a18fffa741498e181fffffffffffffffe14285fc08407ffd262931431ffe0c829314303fffffffffffffffc20003fc0000fffa4c0200003ffe9d002010007fffffffffffffff51fd47f53fa9ffe9c2fffa617ffa532fff9552
  | 115 => 0xfffffffffffffffe57f80fe5ff03ffc54bfff000fff12dbfff2081fffffffffffffffca952bfcb2b5fff8a9454a24bffe25b454a28b7fffffffffffffffc2ff0bfc1fc0fffa4c7ffe863ffe9d07fff8607fffffffffffffff85fe17f03f81fff498fffd0c7ff8320fffd0c0
  | 116 => 0xfffffffffffffffef5ebdfefbdffffd7cebe75e7fff5afebe71e7ffffffffffffffffde8001fdf0007ffaf9c100001ffeb5fc1000003fffffffffffffffbdfef7fbfffffff5f3fffd79fffd6bffffcfbfffffffffffffffff2bfcaff2ffd7ffe2a5fff892fff896dfff9a6d
  | 117 => 0xffffffffffffffff1bfc6fe07f03ffe971fffa38fff0641fffa181fffffffffffffffe3468dfc08c07ffd2e2971471ffe0c829714303fffffffffffffffbdfef7fbfffffff5f3fffd79fffd6bffffcfbfffffffffffffffff7bfc07f7ff81ffebe7fff8007ffad7ffff9040
  | 118 => 0xffffffffffffffff5ca95ff595afffed7a2a5125fffb7da2a5545bfffffffffffffffeb8001feb0007ffdaf4100001fff6fb41008003fffffffffffffffd70003fd6000fffb5e8200003ffedf682010007fffffffffffffff8dfe37f0bfc5fff4b8fffd1c7ff8368fffd8e8
  | 119 => 0xffffffffffffffff5ebd7fe05703ffed7b6bdb3dfff06416bda181fffffffffffffffebd7aeecb2b5fffdaf6d7b67ab5e29b454b2ab7fffffffffffffffd7af5c000000fffb5edaf6cf400010000020407fffffffffffffffaef4affaded7fff6bd5f3892fffdbed5f3aa2d
  | 120 => 0xffffffffffffffff5ebd7ff5d7afffed7b6bdb3dfffb7db6bdf5dbfffffffffffffffebd7affebae07ffdaf6d7b67bfff6fb6d7bc303fffffffffffffffd7af5ff975ebfffb5edaf6cf7ffc5b6daf6d76ffffffffffffffffaf5ebff2cad7fff6bdb5ed9efff8b6d152caad
  | 121 => 0xffffffffffffffff5ffd77658003ffed7bfffb3d5af14da0808101fffffffffffffffebff01febfe07ffdaf7ffe001fff6fb7ffec103fffffffffffffffd7fe03f97fc0fffb5efffc003ffc5b6fffc8207fffffffffffffffaf9a37f2f345fff6bde7c51c7ff8b6de7c58e8
  | 122 => 0xffffffffffffffff5ffd7fe5ff03ffed7bfffb3dfff16dbfffa181fffffffffffffffebffaffc0fe07ffdaf7fff67bffe0c83fff4303fffffffffffffffd7ff5ffd7febfffb5efffecf7ffedf6ffffd76ffffffffffffffffaffebbb2ded7fff6bdfffd9ead78a6d5f3caad
  | 123 => 0xffffffffffffffff7cc99ff79937ffef7e387187fffbfde387460ffffffffffffffffebffaffebff5fffdaf7fff67bfff6fb7fffebb7fffffffffffffffd7ff5ffd7fc0fffb5efffecf7ffedf6ffff8607fffffffffffffffaffebff2ffd7fff6bdfffd9efff8b6dfffdaed
  | 124 => 0xfffffffffffffffffc000fff8003fffffe080000ffffffe0804001fffffffffffffffffb871fff71e7fffffd784b85ffffffd784bc4bfffffffffffffffe6ff9bfe5ff2fffe7c7fff9e3fff9fc7fffe7c7fffffffffffffffcc0007fc8001fffcf80400007fff3f80402000
  | 125 => 0xfffffffffffffffffff80fffff03fffffffff000ffffffffff6081fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaf5ffff5ebffffffdaf6cf7ffffffdaf7d76fffffffffffffffffef5efffdeffffffff5f3af3fffffff5f3af3f
  | 126 => 0xffffffffffffffffdf366ffde6cbfffdfbcf8e78ffff7fbcf8f9f1ffffffffffffffffbe6cdfc0cc07fffbf79f1cf1ffe0c839f14303fffffffffffffffe6ff9bf81fc0fffe7c7fff9e3ffc1907ffe8607fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 127 => 0xffffffffffffffffe3c78ffe78f3ffff85fc2fc2ffffb65fc2fe25ffffffffffffffffc57a1ffcae07ffff0ad7b601ffff6cad7bc103ffffffffffffffff80003ff8000ffffe10200003fffed902010007ffffffffffffffff00007bf0001ffffc20400007d7fcb20402000
  | 128 => 0xffffffffffffffffe3ff8ffe7ff3ffff85ffffc2ffffb65ffffea5ffffffffffffffffc7ff1efcfbe7ffff0bffff85f5ff2cbfcffc4bffffffffffffffff8ffe1db8f7cffffe17ffff096bd6192f9e7897ffffffffffffffff1fc07ff3f81ffffc2fff8007fffdb2fffb040
  | 129 => 0xfffffffffffffffff4a95fff95afffffce2a5125ffffbfe2a5545bffffffffffffffffe8001fff0007ffff9c100001ffff7fc1008003ffffffffffffffffa850bff9080ffffed5262863ffffd952638607ffffffffffffffff264cfff4c9bffffc71c38c3ffffdb71c3a307
  | 130 => 0xfffffffffffffffff5ebdfffbdffffffcebe75e7ffffbfebe75e7fffffffffffffffffe8001fff0007ffff9c100001ffff7fc1008003ffffffffffffffffdfff7fffffffffff3fffff9ffffefffffffbffffffffffffffffffbfc07ffff81ffffe7fff8007fffdfffffb040
  | 131 => 0xfffffffffffffffff7ffdfffffffffffcfffffe7ffffbffffffeffffffffffffffffffeff01ffffe07ffff9fffe001ffff7ffffec103ffffffffffffffffdfbf7ffff7ffffff3ff9ff9ffffeffff9ff9ffffffffffffffffffbe3c7fffc79ffffe7fe17e17fffdfffe17f12
  | 132 => 0xfffffffffffffffffebd7fe05703ffffff6bdb3dfff06416bda181fffffffffffffffff8001fff0007fffffc100001ffffffc1008003fffffffffffffffff0003ff8000ffffff8200003ffffd902010007ffffffffffffffffd1a37ff2301fffffaa5c51c7ffffb2a5c70c0
  | 133 => 0xffffffffffffffffffc78ffff8f3fffffffc2fc2ffffffffc2fe25fffffffffffffffffd7affffaf5ffffffed7b67bffffffed7bebb7fffffffffffffffffaf5fffe56bffffffdaf6cf7ffffff8a97556ffffffffffffffffff5ebfff2b81ffffffb5ed9efffffb2b5ef0c0
  | 134 => 0xffffffffffffffffffffffe07f03fffffffffffffff0641fffa181fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9fc0fffffffffffffffffd97fff8607ffffffffffffffffffffff03f81fffffffffffffff8320fffd0c0
  | 135 => 0xfffffffffffffffffb366fe06603fffff5cf8e78fff0641cf8a181fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9ffcfffffffffffffffffd97ffffe97ffffffffffffffffffffff7fffffffffffffffffffaf7ffffdfff
  | 136 => 0xfffffffffffffffffc000fe00003fffffe080000fff06400800001fffffffffffffffff8000edf0007fffffc100000b5eb9fc1000003ffffffffffffffffecd9bffd9b2fffffd73e39e3fffffd73e3e7c7ffffffffffffffffd9b37ff3301fffffae7c73c7ffffb2e7c70c0
  | 137 => 0xfffffffffffffffffccb9fff9977fffffe3875c7ffffffe3874e2ffffffffffffffffff9933fff326ffffffc70e30fffffffc70e8c1ffffffffffffffffff040bffe080ffffff8260063ffffff82610607ffffffffffffffffe0007ffc001ffffff0400007ffffff0402000
  | 138 => 0xfffffffffffffffffca95fff95affffffe2a5125ffffffe2a5545bfffffffffffffffff952bfff2a07fffffc54a24bffffffc54a8003fffffffffffffffff850bfff080ffffffd262863ffffffd2638607ffffffffffffffffe0007ffc001ffffff0400007ffffff0402000
  | 139 => 0xfffffffffffffffffdebdfffbdfffffffebe75e7ffffffebe75e7ffffffffffffffffffbd7bfdf7bfffffffd7cebcfffebdfd7ce3cfffffffffffffffffff7af7ffef7fffffffaf9d79fffffffaf9d79ffffffffffffffffffee1c7ffdc79ffffff5e12e17ffffff5e12f12
  | 140 => 0xfffffffffffffffffe850fffd003ffffff680b00fffffff680e001fffffffffffffffffd0a1fff2147fffffed01601ffffffc501a803fffffffffffffffff8d1bfff180ffffffd2e28e3ffffffd2e38607fffffffffffffffff1a37ffc245ffffffa5c51c7ffffff05068a8
  | 141 => 0xfffffffffffffffffebd7fe05703ffffff6bdb3dfff06416bda181fffffffffffffffffd7affffaf5ffffffed7b67bffffffed7bebb7fffffffffffffffffae57fff5ebffffffdaf4497ffffffdaf5d36ffffffffffffffffff5c07ffca81ffffffb5e8007ffffff152a000
  | 142 => 0xfffffffffffffffffebd7fff95afffffff6bdb3dffffffe2a5d55bfffffffffffffffffd7affff2a07fffffed7b67bffffffc54b8203fffffffffffffffffaf5fffe000ffffffdaf6cf7ffffff82030407fffffffffffffffff5ebffaebd7ffffffb5ed9efffdbedb5efaed
  | 143 => 0xffffffffffffffffff346fe06603ffffffcf8a38fff0641cf8a181fffffffffffffffffd7affffaf5ffffffed7b67bffffffed7bebb7fffffffffffffffffaf5ffff5ebffffffdaf6cf7ffffffdaf7d76ffffffffffffffffff5ebfffeb81ffffffb5ed9efffffffb5ef0c0
  | 144 => 0xffffffffffffffffffc78ffe78f3fffffffc2fc2fffff65fc2fe25ffffffffffffffffff8f1efff1e7fffffff85f85f5ffbfff85fc4bfffffffffffffffffcd9bfff9b2fffffff3e39e3fffffff3e3e7c7fffffffffffffffff9a37fff345ffffffe7c51c7ffffffe7c78e8
  | 145 => 0xffffffffffffffffffffffffff03ffffffffffffffffffffffe181ffffffffffffffffffffffff7bffffffffffffffffffffd7cfbeffffffffffffffffffff1e3fffe3cffffffff0bf0bffffffff0bf897fffffffffffffffffe3c7ffdc79fffffffe17e17ffffff5e16f12
  | 146 => 0xfffffffffffffffffffff32e9977ffffffffffff18d5c2e3078f2fffffffffffffffffffffe0800007fffffffffffe04408801010203ffffffffffffffffffffc000000ffffffffffffc00010000020407ffffffffffffffffffc07ffff81fffffffff8007fffffffffb040
  | 147 => 0xfffffffffffffffffffff5402803ffffffffffff4a604409c28101ffffffffffffffffffffea9450a7fffffffffffe94c98c9385164bffffffffffffffffffffcc9a64dffffffffffffc6347038c1e1c3fffffffffffffffffffff8000001ffffffffffff80002000004080
  | 148 => 0xfffffffffffffffffffff2201503ffffffffffff10904002258101fffffffffffffffffffff1008407ffffffffffff4a00c028314303ffffffffffffffffffffd528a14ffffffffffffd299319270a2c97ffffffffffffffffffffaa50001ffffffffffffa5326320404080
  | 149 => 0xfffffffffffffffffffff72e3df3ffffffffffff58d5c24b679f25ffffffffffffffffffffe8824917fffffffffffe84409a11c122a3ffffffffffffffffffffc89656bffffffffffffc4245268896556fffffffffffffffffffff912c001ffffffffffff8848a4d0004080
  | 150 => 0xfffffffffffffffffffff76e3df3ffffffffffff5af5c64be79f25ffffffffffffffffffffeecb7b5ffffffffffffeb5e29b57cf2ab7ffffffffffffffffffffdd80f40ffffffffffffd6bc1102f9e0407ffffffffffffffffffffb97deffffffffffffffac6ae5f5b3cfbf
  | 151 => 0xfffffffffffffffffffffaa05703ffffffffffffb59060163da181ffffffffffffffffffffeedf7bfffffffffffffeb5eb9fd7cf3effffffffffffffffffffffddbef7fffffffffffffd6bd73faf9e7dffffffffffffffffffffffbb7c001ffffffffffffad7ae7f0404080
  | 152 => 0xffffffffffffffffffffffeffffffffffffffffffff5efffffbfffffffffffffffffffffffffc0fe07ffffffffffffffe0c83fff4303fffffffffffffffffffff301980fffffffffffff9c819073e28607ffffffffffffffffffffd52ebd7ffffffffffffdac8b4db1edaed
  | 153 => 0xffffffffffffffffffffff207d03fffffffffffff8d0401f67a101fffffffffffffffffffffe3cf1e7fffffffffffff09fa4be85fe4bfffffffffffffffffffffc78000fffffffffffffe13f4900030407ffffffffffffffffffffe603301fffffffffffff390320e7c50c0
  | 154 => 0xffffffffffffffffffffffa07f03fffffffffffffdd0601f7fa181fffffffffffffffffffffeff0007fffffffffffff5ffbfc1018203fffffffffffffffffffffd81f40fffffffffffffebc1107f9e8407fffffffffffffffffffff9fc001fffffffffffffc6fedf0006080
  | 155 => 0xffffffffffffffffffffffea7f53fffffffffffffff4e65fffaba5ffffffffffffffffffffffc0fe07ffffffffffffffe0c83fff4303ffffffffffffffffffffff80000fffffffffffffffc19002020407fffffffffffffffffffffdf0001fffffffffffffeeff920006080
  | 156 => 0xffffffffffffffffffffffeffffffffffffffffffff5efffffbfffffffffffffffffffffffffdffe07ffffffffffffffebdfffff4303ffffffffffffffffffffffbef7ffffffffffffffffd7bfaf9e7dffffffffffffffffffffffff2ffd7fffffffffffffff8b6dfffdaed
  | 157 => 0xffffffffffffffffffffffff8003ffffffffffffffffffe080c101fffffffffffffffffffffffffe07ffffffffffffffffffffffc303fffffffffffffffffffffffef7ffffffffffffffffffffaf9f7dfffffffffffffffffffffffff0001fffffffffffffffffb20406080
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x43cc61c0d35280703
  | 3, 0 => 0x65d1128070443ca01c0614568fc20870489190414c047b190454c047b995454bf4654ff2807048ed5a51cc046dd0f2807048ed903e0c046551b344704568bf2a8a045690b2fca04568fc2fca046550f280704568ef28070471190468c047b95a544bf47b15a540c044d124280704926002c465471190540c0465d0f2807044910b3187049b9fd2dc654995c42c4654851283187046f91b2807045690e2807048919051cc04
  | 4, 0 => 0x9ba2480cb71956247a95a2dc65571196470a01c15ff6ed282807058921b568b71955ea6551b2807057b15a454c0269649801283746556411a3e0a01c155a454ac2807058915a3e0c0279624569072fca056551b3dca01c163f568fc2807050015a43ca01c11c4641153009a55693a410a01c1649710ea1fc65580d5a454bf2815c4568f228070580d92478a01c15ee569511f4705569152fca019961965d282807059b9704a0c61c165f7f5283187055693e414a01c16244c5042807055691a414a01c166571128374655925c455cb119565d8916d3e0c05
  | 4, 1 => 0x569434a09e1c15da5b528274705568ac2a8a01c15ee569152fca058759546ca01c15da4c9242807057695a4a0821c15da5692838c5b589128320c320155a505152806a58915a5247f1c16244a0c32746857f528490c61c1624640f83009a5891ec641283016498ad6d3e0c057b95a454bf2756247b9954a0bf58ed5a51c7f1c15e056928258705711a74a0a019566e5c128280655569394549d1c155a42ca01f47055692843ca01c155a3fca0274705568fc2807d1c155a51d1a2807058ed903e07f1c155a46ccf2807058915a414c0269624649282186c5
  | 4, 2 => 0x7f5283189d1c162471190484c057a9744a0a019566e4a10b318705891bf5687f1c15c1569152fca058415a4a0a01c15904550528070586d744a0a01955b446ca02747057f55a490831c16144a0a01c0615926245b4fb301624641051fc7058edc4640b71c161b5691e2807057f5974907f1c155a4e1152807057855a4a0941c16247a96d2dc7058912833cc316d63c6552834470580d9546ca01c155a5211b2807056551b280701995ec641151fc7058915a300a92696244c905280705568af2b0a01c163c655132807057117c46ca01c15c4569153009a5
  | 4, 3 => 0x8915a4b09d1c155a454fe280705891c45b4bd2dd6245b5072747057b99546c9d1c15fd5690f28070599624710b71955c4569152fca058919051c7f1c16247115a2e4b755693b3f0a01c1624569072087057b9954547d1c155a5111b2807054910b28070185624568bf2b4a058915a41ce316d5cc569162807058915a3e0c026955a408fc2807059b9344a0a01c15c26551b2807055694042ca01c16497116d45cc057f55a4a0bf28155a500fc2807055694d414a01c15c46551e2807057118d569153016247a8c32dc5b57115a454e320d66e7f528394655
  | 4, 4 => 0x7f9954a0a01c159546cf8280705851974a0a01c1649801972c4705568fe3f0a01c155a531282807059ba24568ad19566e55d282806b5925743e07f195649892002dc655569283309e1c165d71190454c058918d568f8301624568f838c8359b958400a01c15c45691a3009a55694a46c9d1c15ee6551b2807059b95a42c831c16557116d454c055692242ca01c166e568fc20c705891c45b53f2dd66e7f5972dc705569223f0a01c155a2f4af2a4a05891c45b521301665711972c47055d15a418a01c15ff619282807059b99742c7f1c15c4568c02bc9a5
  | 4, 5 => 0x71165458a01c15c46411a1fc7058edc4641283015c46551b2807057115a46cbf28155a454bc2807057695a4a0bf28165d891903e0c055690f2809d1c15fd4a0c52807058915a414831c15974910b2807058f19541ca01c16245690f2807058915a4009e1c15ec569501fc7058915a51c7f1c165d7116d454c057b15a454831c16558916d3e0c057115a2fcaf2815c46b528280655925fd710b719555a4f0fc2807057595a454a01c15da5692420c705891ec640b71c15c16551b280705711905407f1c16497416d454c058915a434bf2815e456915280705
  | 4, 6 => 0x78d584a09d1c1624710c32dc8055691b3449d1c15e35691b2747058515a43ca01c1624568ad2787058915a414c028155a5050b2807055694546c9d1c155a504fc2807056895a4a0a01c15fd4c9242807057b15a454c028163b568f83009a59ba245b4ad1c166e569002547057b95a454811c15db569282747057115a454c0279605569282807058916f4a09d185649711742dc6557118846ca01c155a54105280705851954a0a01c15e26552828070571195454bf28159545504280705
  | 5, 0 => 0x8919051d282807068915a41c9a230706925c45d528280656975c4568c02bca069b9da5692820c7067695a54d28280706926247116d2e07067b1ba56928280706925fd65cf81fc706891c4640b72687067695a4a1222807067118d569151fc7069262430cb72a45b6891c4569422dc9a6891c4568c02cca069ba24569282806b69262b7116d2dc7067b95a4a09d1c02c68915a4a0fe2807068915a4a09d1c027678d5a4a124250706891ec4a0c3280706925c45b4d72dc7069b9da6f4e72807068f15a4a0cf2807067055a495152807067f55a505282807065692842ca0274706891c4641211fc706926247115a2dc656976247116d4c0e56925c4454c32dc5b6
  | 5, 1 => 0x9ba24569102807069b9974a10b2807068921b65d28228706926245e4f81fc65671174569272807068de2456907280706855c4569282807067b95a46ca02747068915a4a0d527470692624320c32dc5b67115a35cb72687068915a33cad2807069b9574a0a01c06969b9da569422806065c55a49115280706851fd56928280706891ec569551fc706956247116d4a0c065692835ccf2807068d1ec569282807067b95a454a01f47068f9ec569282507069ba2441cc3280706925c4611151fc7069b9da559282807069b95a4f4fc280706891ee56930274706925c45b5171fc7067115a490af2807069cd70569282807068915a320b72687069ba244a0c3280686
  | 5, 2 => 0x891e156928280706962247115a2dc6567b95a4a0d727470692624710c32e05b6925fd711283946568915a529072747068915a4f50428070697624711904a0c06926245b4f82dc7069262b710c32dc5b69b9da5b5282807067b95a53d282747067b574569282807069ba04569282807068ede5569282807067115a491153945b6925c435cc32dc5b6891c056928280706891ea65d282287067f55a490a01fc706891955292827470689218569282807068915a508f83949a6891ec64128394706891ec56128280706891ea5b5283945b6891ea5ad282807067f5974a0a02747069ba3e56907250706711aa5692826c706925c45d137280656891ec568b7268706
  | 5, 3 => 0x89128320c32687068a5c459528280706891ee5f1282747067e5e3569282507068915a3e0b72687068f21d65528280706995c4569002807069ba2465d5a2b470691a1c56928280706891c45b5211fc706925975d0f81fc70689192569282806c684992569282807067a95a35cb728070656907410fc2807069cd5a4a0cc28070692624710c42dc70671195491152807067118a5d1282806567f55a50924280706891ee6552838c706891974910d2807067695a4a0a01c0446891ee6f4e72747068e5c463d282807067f55a490e72807069ba2456107280706891c430cbd2dca068adee569282747068919256907280706899ee569282747068921c65d28218706
  | 5, 4 => 0x8f1c45f1282807067115a4a0d72787069a9c45d128280656926247416d4a0c069ae24569282806c6891b3569282807069ae1256928280706891ec569521fc7067055a454a01f47067115a454ed280706926243e0c32dc5b6891c45b4b725c7067115a4689a1fc7068915a41d02280706891c45b4de2dc7069ba2465d283487067f95a4a0a02747068edc4569283009a67115a5091538ca065691b3e0a02747069ba2456933280706891ee5692838c5b691e0364928280706891ee56942274606925744a0f82806568919256914280706891e4569282807068b1ee569282747069b9fd569283945b6955c45b5151fc706925c45b4b72bc7069ba2f56900280706
  | 5, 5 => 0x8915a519282807065691541ca02747068f203655282807069ae2456914280706891c4568c02dc9a694a24568fa280706891ec6f4e7280706891d6569282807069ba24568ad1c05b68f15a5212828070678d5a4a09d2507068adec56928280706891ee5b528274706891ee569541f4706891ee5691d274706899ec569282807067115a2dcaf268706975c4641151fc7068f1954a0a01c066692624710f630c5b67115a490ea280706891ec4a0a01c02467b15a4a0d72807068918d568f81fc706891ee569283147068c1c4641282807069ba0365d151fc7068915a4ed072807067b9745692827470692624710f622861678dda569282747067b15a53d28280706
  | 5, 6 => 0x891c430cb725c5b6891c4378c32dc5b68b1ec569282807068c1ec569282807067a92835cc3280706711744a0a025c6569262b7116d4c0e56711ad65d28280706925fd711972dc706926247116d2dc616711a9569282807069ba2b56907280706891ea568f628070671190541282807068915a2f4b72a4a067695a4a0e1280706976247116d4a0c06925c430cb72bc5b69b95a41cd728070692624710eb1fc6569cdff55d28280706891ec5692820c706926247116d2dc70680d924a1152807068921b568f62807069b9f256928280706925c465d0b1fc706925c45d128394656001ee5691b27470592624610f81fc70680d5a489152807067f55a4a0a01f4706
  | 5, 7 => 0x7a9a556928280706925d05b5151fc706995c4568b128070699a49891c42dc6568915a51d282807068915a4a0bc280706891d7569002807067a970569282807069ba2c569072807069b9fd599282807067b174569282807069b95a42ca01fc706891c4568b7268706891ea621282807068915a320bd2dca06845954a0a027470686da5569282807067a95a2dcaf2807069b95a3f0a01fc7069ce2456900280706926245690732c5b68915a549052807068edc461d282807068f15a41ca0274706891d86412828070678ddf56928250706925d05692d4a0e56891ee4a09d1c02367f5954a0a0274706891ec56942280606915ee55d282747068915a48907280706
  | 5, 8 => 0x569073f0a0274706956245b4f81fc7069ba065b5282807069b9da65d282187067b95a4a11b274706926247115a2b46567895a4a0a0274706926247115a2c46569b9fd4a0a01c06569b97456907280706925c455d282806b69b95a5090b2807067b95a4f928274706891c4655282fca068915a2b4ac2807069de6e569002807069b95a508fc280706891ea56d282807067115a35cbd2dca06891925c5282807067115a458a01c044689214569282807069b9fd568b728070692624710b72286169ba245c528280656891ec5b528280706891ec5691d280706891eb63d2828070656924454d128070678d5a491152807067b15a5412828070692624711792dc656
  | 5, 9 => 0x711a1569282807067b95a4549d1fc7065d15a48cf82807069262d7115a2dc6565c15a4a1242807068915a304b72807069b95a55d002807067695a50528280706925c465d742dc7069ba245b5282806c68915a41ca01c0446891ec56928300a06915ec55d282807068915a4a0d4280706711904a11a2807068915a508f838ca069ba2465528344706891ee5692820470677dda569282807069755a455052807067b9954a1152747065692835cc8268706975c45b5151fc7069b9704a0a01c0616891c4569283009e69b9ef569282807068f1c46551b2807068f1c2655282807068915a4910c28070697dfd4a0a01c06168515a4a0a02747069ba245b507280706
  | 5, 10 => 0x891c46355a2dc706891954a0d12747069b95a455002807069ce24568ad280706891e365528274706891b8569072807068915a490e92807067b15a4f92828070692624711572dc6569b9c45b5151fc7065691a3e0a02687068915a410fc280706961c45d1282806567b95a509152747067b15a4a11a280706891c4568b72c86568edc4641281fc7068c9ec569282807067a95e5692828070692600568b1280706891ec605282807068f1ee655282747068edc45ed282807069ba4555d072807069ba24568ae2807068919544ca027470697624640f81fc7067a95a4a0cc2807068920365d241fc7069b95a330ad2807067f55a4a0e32807069ba24569283545b6
  | 5, 11 => 0x905ee569152747068915a434a01f47068ed5a3e09a1fc7069b9b65690728070656928490cc2807068915a410e62807067a95a4a0d92806e67b95a539282747068f1ee5692824c7069ba2480d283946567115a2f4b72bca06891ea569283946568915a45505280706891b5649282807067115a4549e1fc706925c465d572c47067695a490a01fc70692624711842dc7068913f4a0c830ca068921b56928394656891dc569282747068915a4f1072807068915a4a0e5274686891d7568ad280706891ff6f1282807068915a4a92828070680d97491152807067055a4a09e2507067115a454a01f87068c5c465528280706891c4568bf2dca069ba245b5282806a6
  | 5, 12 => 0x919c4641282807067e57056928280706891ea5b128280706925c465cea1fc70671195545282807067b15a5091528070692624710c42dc5b691e1b569282807068915a414a01fc706891ea63928280706911ec56928280706891c4641283009a68bde356928274706711925691e2807069262b7116d4a0c06891c4635282447067695a509242807068915a41ce128070689203569282fca067695a490e7280706891c44a0e130c5b68f15a52928274706711a85692828070692624710b729c6567115a454b42807067113f4a0d730ca067b95a489152807067fd5a491152807068915a4a0bf2806669b9fd569551fc7068f1ee655282807067b15a454a01fc706
  | 5, 13 => 0x926247116d2b47060021456928280705926247116d2c4706949c9569282807068adea5b5282807069b9fd5693028070697d5a4a0fc2807068ed5a4a10528070689128320c325c5b6891ec569283009a689128378c830c5b692624710e72dc6568bdeb569282806e69b95a400fc2807068915a5090528070676997569282747069ba245693d2805e6891ec65d28218706925c44a0ea2806565691b3dca02747069b9da4c928280706891ea569002807068915a414e72807067f55a50128280706891ee655282147069b9da5e5282806168915a4a0ac280706976245b4f81fc706859c45692827c706976247115a2dc6569b9da569283945b6891c4569303949a6
  | 5, 14 => 0x7115a46ca01f47069ba1265d2821870691dc46552828070656925454a01c0666891c4569282f8a067115a470a02787069ba247115a2dc65692624568c02a45b68921b65d5a2dc7068915a529282787069b9fd5f528280706891df655282807067695a4a0a01f47067a95a4a0a01c02c67fd574a1242807069ba2465d072187069b95a454ad2807065c15a4a0a0274706769bc569282807068f1954a0f8280706891c45691f2dc6568915a4a0e533c5b68edec6412828070656928344cc2747069b9c46551b28070692624710c32dc6567f528490a01c06167a95a46ca0274706956247116d2dc70697d5a4a10b280706905ec569152807068f5c465928280706
  | 5, 15 => 0x97dfd65d282807068921e649282187068915a3e09e1fc7069d1c4569102807068915a400fe280706891cc595282807069ba2465d14218706769954a0a0274706881fd569282807069b9fd65d281fc7068915a3e8a01c044671195454a01f470697624711902dc7069ba244c507280706891c4568ad2687068915a491002807067f5c463528280706891c4568b1268706891c46551b2807068915a4e5282747068f1c1655282807067e55a4a0cc280706891954a0cf2807067695a4a09d1c05b6891c45b5241fc706711904549a1fc7069a9c4568f32807069ba2480d972dc706891ea65d5a2dc7069ba2465d282186c6926247455a2dc6569ba245b4f81fc706
  | 5, 16 => 0x9ba40568fc2807069ba245c92828061656924454a01c0686891ea568b71c05b656928330a0274706891ee569282fc9d69b9da568b7280706711a765d28280706925c45b52d4a0e560015a410fc2807059b95a4e9072807069cde3569282507067b15a4549a1fc7067116d491152807068e5c4651282807068919256928344706891c4568df2dc5b69b9fd5692820c7067f55a54d28280706891ea568e52dc5b69ba24569283446567f55a4a122280706891ee4c928274706891c45692f38ca06891ec61d282807069b9975c12828070695624710c32dc5b67f59764928280706891ee5e5282746168ed904a0f8280706891c45b4b72c87067119546ca0274706
  | 5, 17 => 0x8f1c4569282fca069ba246e4e6280706926247416d2dc70678d5a55d282747068ed5a51d282807068edc4641283947068915a505282806a68f1ee5691b2747069adfd65d282807068915a4149a1fc706891ea5b52839470692624568b72a46569b9da569283187068edc4568b72687069b9da56936280706891ea65128280706891c45b52e4a0e56891ee5692838c5a6926247115a2e86569b9fd569422806060015a4910b280705891ea568ad280706891cc58928280706891ea568b12807069ba245bd282806169ba24568f02807069ba1a55d28280706568b22bca9280706891ca569282807060015a490fc280705891a356928280706925c4569152dc656
  | 5, 18 => 0x9ba2456912280706976247116d2dc7067115a46ce32807065692833ccc2807067f55a4a0a01c04468fe24569072807068f1c46212828070656915414a02687068915a52528280706891ec4c928280706705865692828070692624710f62186567695a4a0e3280706891ec5e52828061692624568c82dc656891ee569282fca06926245690023c7067118d5d128280706891ff64928280706891ec569283945b68921c641282807069b9fd5b528280706891c430cb72c85b69262b5692b4a0e568915a33cb7280706891c464d2821870684dfd569282807067115a2d0af280706891e3569002747069a99c569282807060015a45505280705891ee62128274706
  | 5, 19 => 0x9b9da4a0c3280706891903e09a1fc7068a5cc5692828070692624740c32dc5b6891c465d5a2f4b769262480dc42dc6568919756907274706891ec641281fc70680d5a454a01f47068c5ee569282747069b95a2b4aa28070697d5a45507280706891ee568b72747069262b5b4f81fc70656928490fc2807067fd574a0a0274706891ea4a0e530c5b67695a4a09a2307069ba245e5072806168f9da56928274706891ec5ed28280706569152807d1c06667f5282809d1c061656924454a01c06a69b92842ca01c0616925c4568d72dc6569b9e3569002507069ba24569073945b656928454d12747068915a490ad280706891c4569283009a678d5a4a115274706
  | 5, 20 => 0x7b1904a1152807069ba07569282807069b9da569551fc706925c45c128280656975c45d1282806568915a41ca01f47068921b5e5282806567a95a4a0dd2507069ba247116d2dc7068bdee569282746e6926245b52b4a0e5656928455052807068915a400a02747068f15a4a0d12747068919552128280706891c46295a2dc6568f1e3569282747068915a4e1282807069b9fd56910280706711955691b2807068a9ee5692827470680d5a46ca0274706925c4568c02bc5b6891c45b51f2dc706891ee56936274706921e056928280706956247116d4c0e5697624568c02a4a065691b2809d1c06668915a55507274706569284910b280706891c45693038ca06
  | 5, 21 => 0x8919541ca02747067f55a4a0e12807067b15a535282807069ba2465d0d1fc7067f5974a124280706891c4568bd2b4a06926247116d2dc6568915a344ad2747069b95a400a0250706891c4568bd2c4a06001c46551b280705891c4568b727870676992569282807069ba246f50c280706925c455d283746567b95a5452827470692624568f82dc656891c430cb72687067115a454b528070687dfd5692828070692624710b7218656891c4568bd2dc5b68915a41c9d1c05b69b9da569002807069ba27569072807068e9c4639282807067b15a4a0a01c02d69262b7415a4c0e568916f569282747068912833cc3280706891ea5e52828065697624710c32dc5b6
  | 5, 22 => 0x891c4569182687067a9975d128280706925c45b5152dc706891c4569422d4a069ba24710c32dc5b6891ea568a01c0506891ee4a0c3274706925d15d128280656891ec5692831870697d5a41cfc280706891c46355a4a0c067a95a4a0a01c05367f55a498f8280706891ec569362807068915a4890d2807067695a501282807069b9c45d1282806567115a509153949a686d975d128280706891c45692838c8368cdee56928274706891c447cc32dc5b67115a454a01c03a6891ee5692f2747069ba245b52834470692624568ad23c706925c45e5151fc656891ec568b7280706711744a11f280656891df56900280706891c1569282fca06891904a105280706
  | 5, 23 => 0x891ee5691b2747067255a4a0a01c0446991fd65d282807067115a454b7268706891ee655281f47069ba2f569072806e68915a4a0d028070656928454cf2807068edd8569282807069ba2456907318706926247416d4c0e56891c4568b725c656891ee5b1282747067e9da56928280706891c4568de2dc656891bf56928280706926245b4fb1fc706926245b4b72a47068915a4a0d12787069ba2456928318686891ea30cb72807069ba24568f9280706925c45d1281fc656891e3569282787067a9e3569282507067b9ba56928274706891c45b53f4a0e568bdec569282806e69b9fd65d283947069b9da569302807067a9954a115280706925c4568b72bc656
  | 5, 24 => 0x891c44a0c32787068915a41ce3280706569283f0a02747069255a52d28280706891c4569032687068915a2dca926870689203591282807068adea569283945b6891ee56128274706891c4569282fca068915a4a0e32806867a95a4a0e535c5b6926245b4c82dc706711954a11b2807067b95a4549d1f4706926245b5072307068f1ea655282807068915a2b4a0274706
  | 6, 0 => 0x1ee569284549d1c1a244a0de320c32807079ba24569073f0a01c1e6e7115a46ca02747079b95a4a115280701a9e6e7695a4a0a01c06178f5c4569282809e1c1c009b9fd568a01c01869d1fd569282808c1c1e6e92624568ad2807078edc4569283949a1c1e498915a280701404d7925a5569283e0a01c1e6e8921a56928280707926247115a420a01c1e74859c456928280707891c45892828070105e247b95a4a0a01c0447925c456957400a01c1e6e8915a4a0ad2807079c2247115a4a0e516dc009b9fd65d28280706926247116d4a0a01b1e5d5d15a4a0f82807079ba2456907280700c1e6e5c570569282807079ba2b7116d4a0a01c1c00926247115a2dc656925d05692835ca01c1e49891c45b4e52dc7077055a4a1152809d1c1e53891d056928280707
  | 6, 1 => 0x891c4568f6378a01c1e49891c4568ae280707976247115a394b716de247115a4a0dd2647079b9fd5692828070115e747f55a4a0f8280707891c4569072809a1c1e49891c460d282807079262b7116d4a07f1c1e6d891c4568b72807079b9da56928280861c1e24711b156928280707926244a0c32a4a01c1e6e8915a4a0a01c0677891c45b1282809d1c1e2456928494a01c0667891df569282809d1c1e247b95a55128274707926246755a3d8a01c1e498915b4a0f82807079b9c456928280700b1e51769c456928280707891ee5692827470169e49891d05b528394707925c4568cc2b4a01c1e2456928344cf280707976245b5283e0a01c1e6e7f55a4a0a01c05b7936247115a2dca01c1e244a0c830ca025c707926247115a4a0d516de3c569283e0a0274707
  | 6, 2 => 0x976247115a2b4a01c1e5d891c4568b1280707926247115a3945b141e597115a4a0d7280707925c4569283945b14de497555a4a0d7280667976247415a4a0e516de498915a4a0e5320657891af6755a4a0a01c1e49891c45d1282806579c2247416d4a0a01c1e5c891c460928280707891c456928484e516de245692833ca0274707891c4568e52dc9a1c1e24711954a0a01f47079ba248256d4a0a01c1e4971174599282807079ba2471197568b71c1e5d891c4568b71c05b79cd5a4a11528070199e247416d4a0a025c7077115a4a115384a01c1e498a1c456d28280707926247115a424a01c1dc44a0d730ca025c70797624711974a0911c1dc44a0de35cc3280707891da569282809d1c1e6e82dfd56928280707891c4641282687f1c1e247115a3d8a025c707
  | 6, 3 => 0x22478d5a4a09d1c19c46955a4a0de280707925d05d15a4a0a01c1e49891c4681282806377117056928280971c1e6e8916d4a0f8280707925c45d12828070195e497115a4a0e535c65792624710e530cb716de49891c456937394657975c4569283f0a01c1e49891c45b4b72807078e2247115a4a09d1c1e496959d569282807077117456928490a01c1e5d8915a4a0fb2807078920365d282809d1c1e5d891c45b528394707956247b95a4a08c1c1e3b7b1c45692828070792e247115a41ca01c1dc4568b72bca025c7079b974569283e0a01c1e49891c45b5282806a77115a378b72bca01c1e49891c4568a01c03b79262d711794a0a0195e6e7f55a4a0a01c06070023c7b95a4a09d1c1a557115a4a1153945b79ba2456907398a01c1e4971174568b7280707
  | 6, 4 => 0x98a2456928394c816de247115b4a0a025c707926247115a4a0b7195e247415a4a11f3945b77115a4a0dd368941c1e247115b4a0de2807079262474128394c316dde87115a4a1152807078915a4a124280701a1e4989203711283946579ba247115a394b716ddc4569282809a1c02d7891ee569283949d1c1e4956928374c72507078915a4a0f8280991c1c00891cd569282804467115a4a0a0274700b1e49891c430cb71c05b7891c4569282807a1c1e247b15a4a09a1fc7078921c65d5a4a0a01c1e49891c465d5a2dc657891c45b528490a01c1dc464128454a0268707001da56928490a01c1a55891c4568a01c050700224569283449d1c1a5d7115a4a10b280707956247115a4c0e516ddc46955a4a0a025c707955c4569282807014de49891d056928394577
  | 6, 5 => 0x891c4568b72809a1c1e247118a569283946579ba387115a4a0941c1e6e891c4568b1280707891ee56928384a01c1e49891c4568f6228707926247455a4dca01c1e247b95a4a09d1c06178915a4a0f82809e1c1e497f55a4a0cb280707891c45b52847ce51c1e6e891d0569283945b7891c4635794a0a01c1c00891ec569281c03060026e8915a3e8a0115a4971128364c22806e79ba247056d4a0a01c1e5c8915a4a0c8280707926247555a2b4a01c1e498915a3d8ee2807079255e569283e0a01c1e6e7f55a4a0a01c0187925d05692845ca01c1e6e891c4568b71c05b7001ec56928454a01c1a247b190569282807079ba2465d5a4a0d11c1e24569283e0a01c04470025f8915a41ca01c1a498adc45b530280707891ff569282809d1c1e49711b656907280707
  | 6, 6 => 0x925c45692835ca0195e49891c430cb72805b7891c1569282809e1c1e49891c456d28280707925da7115a4a0e516de59891c45b528280707955c456928394d716de49891d55b5282806679b9ff56928280941c1c009ba24569071c0306972247115a2c4a01c1e5d891c44a0e530c5b7925c4569572c4a01c1e6e71173569282807079ba2480d5a4a0e516de4989197568b72a47077f5c456928498a01c1dec56928454a02687070022456928414a01c1a247055a4a0a01c0447965c45d15a4a0a01c1e497557456928280667891ee56928274861c1e6e8915a4a0e51985b79ce245c55a4a0a01c1e6e891c45b5283947077115a4a0e135ca01c1c009b9e356928250706926246755a2dca01c1e49891cf569302807079262456928320a0195e558915a4a0e53205b7
  | 6, 7 => 0x955da7115a4a0a01c1e49891ee568b7230707926247115a4a0dd195e6e7d1da56928280707925c4569003f0a01c1e24781c456928280707926247116d4a0e5195e608d5c456928280707891c456928380a01c1e2456928414a02687079ba247fd974a0a01c1e247115a4a0e52787077115a4a0cc280971c1e6e859fd56928280707926247115a4f4a0179e49891c45b55a2dc7079255a4a0f8364a01b9e6e891954a0a01c06678921c6355a4a0a01c1e6e8915a4a0d11c05b79ce247115a4a0e516de24711904a0a01ec7079d5fd7115a4a0a01c1e498915a4a0f839465792624568b12a0a01c1e2471128394c326870797e0356928454a01c1e247115a4a0e4274707975fd711974a0a01c1e558adc4569283945b7925f37115a4a0e516dc00891ec64128280706
  | 6, 8 => 0x9ba2456928394a01a1e51891c4569283945b789203569282807d1c1e5f8915a4a1072807075692835cc8280971c1e247555a4a0a026866756928378d7320a01c1e24711954a0e32807079ba24569282807017de49891c5569283945b7925d056928454e516de498915a394b72a45b7891c44a11f394c316de24569282807d1c0667891ee56928274941c1e2456928490a01c06a7891c456928388a01c1e5d7115a4a0dd250707891ec641282809a1c1e5d7115a4a0af280707925c46092835ca01c1dc45795a4a0a025c7079ba245692828070179e247b95a4a09d1c06e79262465d5a320b71c1e247b15a4a0e5280707925c465d28454911c1e49891975690723070792624711794a0a018de24875954a0a0274707891c430cb72c8a01c1dc45692835ca0274707
  | 6, 9 => 0x891ec56928280861c1e557415a4a1152807079622d7115a4a0a01c1e49891c4568bb2dca0700249891c45b4b71c1a247b15a4a0a01ec707926247415a28070141e49891d15b528280707891c4568a01c05013de247115a4a0a52807079ba2456907394a01c1e49891d0569303945b78915a4a0f8384a01c1e49891c45ad283945b7925d0569282807014de2479dc456928280707975da569282808c1c1e498a1c456929280707891c456928278861c1e53891c456930280707925c45b528454e51c1e495692835ca9280707925c465d5a35cb71c1e6e8915a4a0cd2807079ba2471128394c316de247b15a4a0a01c0617891d056928484a01c1e49891c45a5283945b792624568b72a47016de6e891ce56928280707926247115c4a0a01c1e5d891c45e528280657
  | 6, 10 => 0x9b9fb7695a4a0a01c1e55891d056930280707932247155a4a0a01c1e55891c45ad2828070792624569072307016ddc456928364a025c6e7975c456928454e516de6e8915a41ca01c0617891c46455a4a0a01c1c009b9fd5692828045698a24568c82dca01c1e247115a4a0e525c657891c45692838ca016de6e885fd56928280707925fd65d7e4a0a01c1e55891c45a528280707891c456928394de195dc45692847cdd250707891954a0a027470199e558915a4a0f83945b7972247116d4a0a01c1e498915a394c82dc5b7925c44a0c32bca01c1e49891c45b530394707975da569283e0a01c1e6e925e3569282507079ba245692828068185e6e7255a4a0a01c04579262480dc465cb71c1e5f891fd569282807077055a4a124280941c1e49891c4568b7228707
  | 6, 11 => 0x8915a4a10d2809d1c1e5d891c4568a01c0507976247115a4c0e516de5d7115a4a0a01c053771174569282809d1c1e247555a4a121280667925c4568e535cb716de247115a4a0a01e47077115a4a1153949a1c1e24641283e0a02687079ba2456907280861c1e24711976295a2dc7079ba247115a464a01c1e7671174569282807079b9c456928374941c1e2b7115a4a1202807070026e5692828070019a498ad6d4a0f82807079b9c4569282bca01c1e24711794a11f2806570026e569073f0a01c1a51891c456907280707891c156928384a01c1e6e8921756928280707925fd711974a07f1c1e247a15a4a0a0230707891c462d5a4a0a01c1e498915a320b71c05b789203655282809d1c1e55891c45b5283945b79be245692828070099e49891c4568c32dc5b7
  | 6, 12 => 0x8915a4a0a0274701a1e5d891c430cb72807079ba2480d5a2dca01c1e247115a4a0dc280707925c45693a41ca01c1e538adc456928280707891ec56928280941c1e5d78dc456928250707925d056928394d716de498adc4568b71c05b792624745794a0a0195e247116d4a0a0274707001da569282809d1c1a247115a4a09a244707891ec56928280701b9e49891c456928344657925c4568d72dc7016de6e8915a2dca01c06679b97156928454a01c1e498916d4a0e532070797e247115a4a0e516de247115a4a0b5280707925c465d704a0a01c1e49711825d1282807079ba2480d664a0a01c1e247115a4a09e250707891e8569283e0a01c1c00891c4568b7268706925c46695a2dca01c1e5d711975d1282807079ba24711794a0a0195e498adc4568e52dc5b7
  | 6, 13 => 0x9ba2456907280701b9c008915a41d04280706891c4569424a0e5269e6e7115a4a1153945b7891c4569283b0a01c1e498ad5a4a0fb2807079ce247115a2dca01c1e5d8915a4a0e53205b79262b7116d4a0e51c1e6e7f55a4a0a01fc707926246755a4a0a0195e247115a4a0a01f07079ba2480d2828070195e247115a4a0a01c03a79b9da569554a0a01c1e49891c4568f0280707925c45b528394d71c1c0092624710c32dc5b68915a2dcb22a4a01c1e747f5c465d2828070792624711794a07f195e497cdc4568b72807079b9da65d5a4a0a01c1e49891c556d28280707925da7115a2dca01c1c007115a46ca02747069262473d6d4a0a01c1e4971128454e530c5b79262b7415a4a0e516dc00925c45d128280656926245693028070149e497115a35cb1280707
  | 6, 14 => 0x925e37555a4a0941c1e5d891c456918280707891c4568b72d0a01c1e6a5d15a4a0f8280707926247155a2dca01c1e495d15a4a0c8280707891c4609282809a1c1e6e711975d128280707975c456928394d716de6e891c4568a01c050778dc45692847c941c1e2b7116d4a0a025c7079ba247115a4c0e516de6e7115a4a0a01c05379b95a4a0d1330a01c1e49891c4569283945d78915a4a0e53209a1c1e49891c45b5282dc7079562b7415a4a0a01c1e49891c45e528280647925f07115a2dca01c1e4989128280701485179ba2456907280941c1dc465d744a11f2807079ba408915a41ca01c1e5d765c456928280707891c4641283949a1c1dc45692847ca01c05379262471130394c316de4971174568f3280707891c4655924a0a01c1e247115a400a025c707
  | 6, 15 => 0x926247116d394b716de6289128320c32807079262465d283e0911c1e6e891a456928280707892035692838ca01c1e245692847ce53205b7952247115a4a0e516de4971197568b72bc707975c4569283a8a01c1c009b9da568a01c0186926244a0e5320c316de6e891c430cb7280707926245b528320a01c1e6e85dda569282807077115a4a0e535c9a1c1e5d891c461128280707925c45e528454a0195e6e7695a4a0a01c0177925fd7116d4a0a01c1e51891c4568b728070792624711974a0771c1e247116d4a1202807078915a4a0e328070199e6e711954a1152807079b9fd569424a0a01c1e5c891ee5692823070798a247115a4a0e516de24568c82dcb22807079762b7115a4a0e516de49891c6568b728070792624711974a0891c1e6e891974a10d280707
  | 6, 16 => 0x926247416b4a0a01c1e4971128394d730c5b7926247115a448a01c1e497116d4a0d7280707925c465d744a0a0195e53891c45b528280707891c465d5a2dc971c1e6e7695a4a0a01c0457891ec569594a0a01c1e247b1c464128280707891c465d5a378b71c1e49891c45b4b71c05b792624741694a0a01c1e49569283f0a02307079cdc1569574a0a01c1e49891c4568f63945b7891c4569282dc9a1c1e24775c4569002807079ba2456928394c816de6e7f55a4a0a01c030799e247116d4a0a01c1e51891d0569282807079ce2456928344a01c1dc4568d72dcb2280707891ec569283949a1c1e73891e356928280707891e97115a4a09a1c1e49711975d1281fc7079262b5692828070149c009b95a4a0a01c00869b9da569282807016de6e8915a4a0a01c0697
  | 6, 17 => 0x891c460928484a01c1e49891c44a0c32dc5b7925c4568ad2a8a01c1e2456928320a0268707926245b5283eca01c1e618915a2dca9280707891c45952828070111e5d8edc4641282807077f5c4569282809a1c1e6e7115a4a0e535c5b7891c4569282807010de58891c4569283946579255a4a0c82bca01c1e517115e569282807079ba3c711954a0a01c1dc45692846ca0274707926247115a428e516de4c891c4569283945b78adc45692847ce516de498916d4a0f83947079ba247b95a4a0e516de498adc44a0e530c5b7925e37115a400941c1e24569282809d1c06a7926247115a41ce516de70891c4569302807079255a4a10b2808c1c1e247b95a4a09d1f4707891c456928280700dde49891d05b5283945b77115a4a11f394d716de497119757928280707
  | 6, 18 => 0x7055a4a0a0274941c1e3c7115a4a0a01f47079259c5d15a4a0a01c1e497115a2dcaf1c05b79b9c4569283a8a01c1e49891c45d9282806579ba248595a4a0a01c1e5f891c4568b7280707925f37112830ca01c1e49891c44a0e5310707891de7115a4a0a01c1e24711964a0a0278707956247115a41ca01c1e498915a3e8a01c03d7711954a1152809d1c1e247b95a55528274707956247416d4a0a01c1e5d891c456903280707891ec56928280921c1e6e7695a4a0a01c0607891c156928494a01c1e5d7415a4a115280707975c4569073f0a01c1e5d8915a2dca9280707891ee65d5a4a09d1c1e497115a394b72bc5b79ba2b7115a4a0e516de2471164569282807079ba247fdbd4a0a01c1e49891c45b52837470797dee56928454a01c1c009b9da4a0a01c0176
  | 6, 19 => 0x92635711844a0a01c1e58891d156928280707891c4568b725c7016de5d7f1c456928280707926247115b4a0e516de247115a378b71c05b797624711974a08a1c1e24569283e0e526870792624711794dca0195e24711af568f62807078f224711954a0a01c1e497115a374b12507079259d5692835ca01c1e5d891c45b5283945b7925c4568b12bca01c1e497115a4c0a01c0537891c4569282748a1c1e697117456928280707976247415a4c0a01c1e4989128320c32805b7976247116b4a0a01c1e497f5c4569102807079b6247116d4a0a01c1e737055a4a1152807077115a4a0d72809a1c1e247115a394b725c5b7891ee56928274700c5e247115a394de2dc5b7946247555a4a0a0199e49711a5569283945b7891c46355a4a07f1c1e5d8915a4a0f83945b7
  | 6, 20 => 0x925c44a0d730ca016de497f5974a0a02307079c22b7115a4a0a01c1e24711904a1212807079b9da5692828070061e247115a2b4a025c707926247152830ca01c1e247118f4a0a0264707926245b52828070149e6e8915a4a0a0198657891c4568b1280971c1e247115a4a0db2807079262430cb72a4a01c1e247115a4a0dd2687079c2247415a4a0e516de247b15a4a0a01c03279b9e3569574a0a01c1e4981dc4569282807079763b7b15a4a0a01c1e4956928454e53205b797624568c82dca01c1e247415a4a0e525c5b7891fd56928490a01c1e498915a4a0d5230707891ee569282807d1c1e5d8915a41ca0230707891d056928394de16de49891c4568f32807070026e7255a4a0a0115a49891c4611281fc70794a247355a4a0a01c1e6e7697956928280707
  | 6, 21 => 0x925fd65d283e0a01c1c009b970569282807069b9745b95a4a0a01c1e5d7115a35cb7280707976367115a4a0941c1dc46355a4a1152807079262456930394c816de5d891c461d28280707891c456928404a01c1e6e8915a2dca92807070025f7f55a4a0a01c1a247b95a4a09d1c05b7926247155a4a4a01c1e2456928484c8280707926244a0f8394c316de247116d4a0e525c70792624710a01c051141e49769c4569002807079ba2478d5a400a01c1e3c711954a0a02747077f5c456928484a01c1e5d7555a4a115280667891c45b528394de1c1e497695a4a0cb2807078be247b95a4a09d1c1c00891ee5689d1c0186925c44a0a01c053145e49711745b528280707891925692828070199e247b95a4a09d1c0177925c46955a3d8a01c1e245c55a4a124280707
  | 6, 22 => 0x9762b7415a4a0a01c1e247b15a555282807078ee24711904a0a01c1e6e891c465d28228707926247116d4a0d11c1e49891d0569283945b7925c456930394d716de247b197569282807079ba247116d4a0e516de49890c830cb72807079ba24711654a0a01c1e6e891d056930280707925c461128454a01c1e6e891c45ad282807077115a4a12135ca01c1e247115a4a1243945b7891ee655282809d1c1e4c891c456d28280707925c45b52845ca01c1e6e891b956907280707711af6955a4a0a01c1e247b95a4a09d24c707891c465d2847c8a1c1e247118a5e5282806579ba24569283e0e516de62891c4568b7280707925ee5692835c8c1c1e247b95a4a09d1c0457925c456900280941c1e247116d4a11f3945b78919d6295a4a0a01c1e247116b4a11f280707
  | 6, 23 => 0x925c45e5744a0a0195e49710d730cb72807078e9c456928280981c1dc456928454e32807079ba245690728070179e6e891c1569283945b79ba24655283e0a01c1e54891d0569282807070026e7f55a4a0700c1a247b95a4a09d1c0607926247116d4a0e51c1e496757456928280707891c4568ad2aca01c1e6e8915a320b72807079b224711824a0a01c1c008915a41ca0274706891ee5692827470009e6e56928454d128070771174569282809a1c1dc4568b72c8af280707002247b9282747005da247118e4a0a02607079255a4a0f8374941c1e247115a4a0a01c0557956247115a2dca01c1e247b15a4a1212807079b9e356928454a01c1e498adc4568a01c05070026e8915a28070065a498adc4569303945b7926247115a2dc6116ddfd7115a4a0a027c707
  | 6, 24 => 0x956247116d4a07f1c1e2f891ec56928280707002247b15a28070061a6e891c1655282807078add05692847ca01c1e6e8499756928280707891c4569283449a1c1e247b979569282747078a5c45692828070111e247b15a4a0a01c01779ba2456928430a01c1dc465d8a5d1282807079c2247116d4a0a01c1e498ad5a4a0e53205b79895a4a0d7320a01c1e2471128394c325c5b7891c44a0e5378c316de4956928394d73205b79b9c4568d72dca01c1e49891c4568f92807079562b7115a4c0a01c1e247b95a4a0e32747079ce247fd5a4a0a01c1e6e8919756907280707932247115a2dca01c1e497f5c465d283947079b9da6f55a4a0a01c1e6e891ee568b7280707891c46418d4a0a01c1e49891794a0f8280657891c465528490a01c1c008920364928280706
  | 6, 25 => 0x92624711794a0e5195e47711925692828070792624568a01c052141e247115a4a0ed280707926247115a3d0a01c1dc45d15a4a121280707925c45b528454e516de497cd5a4a0c828070799a49891c44a0e5195e5f891da56928280707891ec5692828070115e6e89172569282807079255a4a0a01c053149e2456928368c7280707926247116d4a0700e1dc45d15a4a0a026c707926247115a2dca61c1e0356928454a02747078f1c45692838ca01c1e247115a5092838ca070026e56928330a01c1a6e8add056928280707925ee5d15a4a08c1c1e5d89128320c3280707925c46955a2dca01c1e247b95a4a09d1c018756928454a027470199e51891c460928280707916247b95a4a09d1c1e59891c4569283945b78ee247b15a4a0a01c1e6e89197569282806c7
  | 6, 26 => 0x8921e6495a4a0a01c1e6e80d5a4a0d72807079ba2480d974a07f1c1e247116d4a121280707925975d1283e0a01c1e49891c45a530280707926247555a4a0d116de24655283e0a02747077115a4a0dd25c941c1e6e8be24569072807070026e7695a4a0a0115a6e7f55a4a0e5280707711745692848ca01c1e6e8916f56928280707891ee6555a4a09d1c1e5d891c4568f62807077115a4a115280981c1e55891d5569282806679255a4a0f82807014de6e8915a41ca01c01778915a4a0e3320a01c1e6e89197569142807078915a4a0a0268700a1e49891ee5b528230707925c465d284548a1c1e2480dc4635282807079ba495c15a4a0a01c1e247118c56928280707926247115b2dca01c1dc456928338cc2807079b95a4a0d728070199e247055a4a0a01f4707
  | 6, 27 => 0x926247115a4a0a01ade2480d5a4a1222807078912847cc830ca01c1e247ad5a4a0a02647078915a4a1072809d1c1e737115a4a0d72807078920365d924a0a01c1e3c569282809d1c06679ba24568d12b4a01c1e4989199568b72807079ba245690728070115e247b15a4a0a01c0607891c4568b72cca01c1e6a711975d12828070797e2480d974a0a01c1e557116d4a115280707891ec5692828070009e5d891c4641281fc707891c45e52828097195c00891ec4a0a01c017698a247112830ca01c1e5d711824a115280707926247116d28070141e49891c45b5303945b7891ee5692838ca01c1e58891c456937280707925c45b5282807014de49891c45ad30280707976247416d4a0a01c1e246755a4a0de2807079ba24569072807016de5d7112835cc3280707
  | 6, 28 => 0x925c45693d3f0a01c1dc456928454a02707079ae248795a4a0a01c1e498916d4a0e53205b7002247b9954a09d1c1a247b9bd569282747079ba245690728070009c00891ee569281c0316975c46955a4a0a01c1c009ba2441ca01c01767119256928454a01c1e247115a4a0e53845b79262456928324a01c1e5d7117056928280707891ee569282688c1c1e247b15a549282807078fa247b95a4a09d1c1e6e89128320c3280707956247116d4c0a01c1dc456928468a02687079462456928320a01c1e497115a2c4a02507078f1c46555a4a0a01c1e497115a4a0e53605b79ba24569283a4a01c1e24705954a0a0274707891c456928268700e1e517f5c4569282807078f203569282809d1c1e24711814a0a026870798224711844a0a01c1e5d7115a2dcaf280707
  | 6, 29 => 0x92624825684a0a01c1e6e891c1568b7280707932247115a4a4a01c1e498ad5a4a0f83945b79ba245693d41ca01c1e6e891d05b5282807079ae2480d974a0a01c1e6e7112835cc3280707891ec5692828070061e5d711904a1152807079b9da569282807f1c1e49569283e0e535c5b7976247115b4a0a01c1e517115a4a0d7280707916247b15a4a0a01c1e245c55a4a0a02747079262d7115a4a0e5195e6e891c4568f6280707926247110a30ca01c1e246355a4a0f8280707891c44a0a01c054145e4c891c44a0c3280707925c465d744a0e51c1e6e80d974a115280707891d05b52847ca01c1e49891d0568b7280707972247115a4a0e516de247b17956928280707925c55692835ca01c1e49568d72dca92807077112847cd730ca01c1e247f55a4a0a0274707
  | 6, 30 => 0x9b9da5692839ca01c1e6e7115a2dcaf2807079255a35cc82dca01c1de37115a4a097250707891e5569282809a1c1dc45c15a4a11f2807079ba24569282806a16de6e8916d4a0a01c06678edc4569282687f1c1c008f1c4655282807069b9ff56928454a01c1e6e8917956907280707926247115a440a01c1e49711974a10b2807079ba4956928330a01c1e498adc45b5283945b7891c4568f63d4a01c1e498add05693028070792624611283e0a01c1e247119356928280707711975d128280971c1e247115a280971c05079755a4a115320a01c1e49891f8569283205b7925c45b528394d716de247b95a55d28274707925c430cb72bca01c1e6e5d15a4a0a01c066792624711974a0781c1e498adc45a5282807077115a4a0a025c7014de5d7115a4a0a01c02d7
  | 6, 31 => 0x962247116d4a0a01c1e49891d5568b7280667891ee569284848c1c1e498915a41ccb280707002247b95a4a09d115a24569283e0e3280707891c45692838ca01bde737117456928280707925da7116d4a0a01c1e498b5d1569282807078915a4a124344a01c1e3b711905692828070792624711824a0e516de49891c4568f6280657891e356928490a01c1e558ad5a4a0f82807079b9da569424a0a01c1e6e891c462128280707972247115a41ca01c1e6e892035b528280707001fd56928490a01c1a49891d05b5281fc707925d55c15a4a0a01c1e6e7055a4a0d9280707891c430cb7280971c1e6e9162456907280707926245692832ca01a1e61891c4568b7280707891c4569283949d16ddc46955a4a11f280707891c4378c32dca01c1e49891c44a0eb280657
  | 6, 32 => 0x9762b7115a4c0a01c1e5f7115a4a0d7280707891ee569284549d1c1e497115a2807014c5078915a4a0a027870199e6e7695a4a0a01c0307891c465d8a4a08a1c1e6e891c456d282807079262456928394a916de247115a4a0a01c047792624711975e4b71c1e247b99256928280707892035692828070111e6692624711972dc7079ba247f5974a0a01c1e494a115320c3280707926247115b4a4a01c1e73891c45b5282807070026e8915a400a01c1a5d7b15a4a1152807079255a41cfc2808c1c1e2456928394c825c5b7926245f95a4a0a01b1e2456928394de3205b7891c46355a4a0e51c1e558adc45b5282807078915a4a0a01c066111e6e711a556928280707926125f95a4a0a01c1e247115b4a11f280707966247115a2dca01c1e49891cf569283945b7
  | 6, 33 => 0x769c4569282809a1c1e49891c465d5a2b4707925c467d5a4a0a01c1e49711a5569282806579262471197568b11c1e497255a4a0a01c03d778ddd7115a4a0941c1e5d8915a4a105280707975c45795a4a0a01c1e247115a4a0e32805a7925d05b528454a01c1e247115a400fd280707976247116d4a07f1c1e2b7115a4a0e525c5b78da247115a4a09a1c1e2b7115a4a0e53785b7926247115a2dc70195e517117456928280707952247115a4c0a01c1e55891c456930394a07926245f95a450a01c1dc456928394d725c5b7891c15692838ca01c1e247b1bd569282807077115a4a0e5378d716de55891cf56928280707975c456928330a01c1e3e891ec5692828070792624711844a0e51c1e55891c460928280707926247115a394b7195e6e891975c528280707
  | 6, 34 => 0x92624569283948f199e49891c465d283487077115a4a11f330a01c1e49891c45692816c4c78f2247b95a4a09d1c1e6a711aa56928280707891ee569282747f1c1e49891d05b5302807078915a4a0a01c054149e5d891ec64128280707891c4621282809d1c1e58891c45e5282806579262456928394c816de49891974a0f8228707972245692831ca01c1e6e8fa2456907280707891ec569574a0a01c1e497f5c4569283945b7001ee5692827470009a49711975d1282287079755a4a0d7320a01c1e6e8915a4a0d1274707891c456928480e516de498916d4a0f83945b792624711974a0d31c1e51891c45b528280707926245ad283e0a01c1e6e891e356928274707926247115a2dc8f1c1e498a1c556928280707891c4651282809c1c1c008edc464128280706
  | 6, 35 => 0x891ee569424a09d1c1c008edec5692828070695e24711824a0a01c1e55891c4568e52dc5b7925c456d28454a01c1e498917f569282806679ba2456928354a01c1e5d891c456928394657891da56928490a01c1e498915a3d8c8280707891ee5692839c9d1c1e6e8915a55d07280707975c45b528454a01c1e627115a4a0d72807077115e5692847ca01c1c00891ec5692828045692624711974a0901c1e558915a4a0c8280707891ec56928280841c1e6e8adc456930280707972247115a2dca01c1e557f5c456928280707925c456928394d716de49568b72bca928070794e247115a4a0e516de498915a4a0cb2806a7956245b5283e0a01c1e3b711904a0a02687079262471128394c416de497555a4a0cc280707925c4568f63c4a01c1e247115a384b7280707
  | 6, 36 => 0x955c45692835ca01c1e6e9262456900280707891ec56928454a01c1e5d891c45b530280707926247115a3a0a01c1e246495a4a0f82807079ba2456928400a01c1e498915a428c8280707769c456928484a01c1e498915a4a0d123c707956247115a2dc7016de4c8915a4a0c82807078edc4569282807b1c1e5f8915a4a10d280707926247115a2b47016de498915a4a0e5230687891c456907404a01c1e49891c4568b11c05b79262478d5a4a08f1c1e498915a4a0fb3945b7972247415a4a0a01c1e24568b72a4a025c7079b9c45795a4a0a01c1e5f71174569282807078915a378b72a4a01c1e497115a280701404e79ba247116d4a07f1c1d5a4a11f35cc8280707891c4568b12c0a01c1e49891c4568b72806579252835cc830ca01c1e5d7115a4a0d92806e7
  | 6, 37 => 0x956247116d4a0e51c1e6d891c4569283945b79c2247415a4c0a01c1e6e7b95a4a0d72807078edec569282809a1c1e497115a41cd728070797624641283e0a01c1e247116d4a0e525c5b792624711974a0881c1e5f8915a4a0a01c06879ba2456928348a01c1e247355a4a0a01c04478920356928384a01c1e247b15a4a0a022c707891c45ad28280971c1e247116d4a0e53785b7891c4568b72809d1c1e68891c45b5282807079255a320b72bca01c1e2480d974a124280707891ee56928274700c1c009ba2456907280456891c465d5a2dcb21c1e247115a4a0a01f8707925c4568f635ca01c1e5f891c45b5282807079b95a4a0d7320a01c1c0097dda56928280706956247415a4a0e516de5d7f55a4a0a02307078915a4a0e128070199dee56928454a0274707
  | 6, 38 => 0x972247555a4a0a0199e247115a4a0b42807079262456d28320a01c1e247b95a4a1222807079ba247115a4a0e5195e247fd5a4a124280707946247b95a4a08c1c1e6e891c4568b6280707891ec569282807f1c1e24711874a0a02687079b9c45b528454a01c1c009ba24568ad2807069ba24568fa28070115e41891ee569282747079262d7115a4dca01c1e737055a4a0a02507079b9c456928358a01c1e24568c82dca025c7077115a4a11f364a01b9c007b15a4a0a01c0026891c16495a4a0a01c1e24568de320b7280707925a556928320a01c1e247115a4a11f394657891c4569282787f1c1e5d7f55a4a0f8280707925c45690a35ca01c1e558915a4a0fb280707931c45692835ca01c1e498add05b528280707891c465d2825c8a1c1e49891c4608b7280707
  | 6, 39 => 0x891ec5692839ca01c1c007f55a4a0a0274706926247116d4a0e516de497f5c4599282807070026e56907280700098009b95a4a10b2807067115a4a11528070111e6e891cb569282807079ba247116d4c0a01c1e5d891c4568b72687077115a35cb7280971c1e6e8915a4a0a01c02a7891c4568e52dcb216de247ad5a4a0a01c06e79ba2480d974a0e51c1dc4568de35cb7280707891c46c15a4a0a01c1c009b95a4a0fc280706925c45d15a4a0e516de49891d056930394a07926247455a4a0e5195e5d569283e0d7280707926247b95a4a0cb16ddc456928454a0264707976247115a400a01c1e247115a338ad280707891c46295a3d8a01c1c009b9da569281c03068f1ee569282809d1c1e6e56928454a01c06879b9c456928364a01b9e498915a4a0e516c527
  | 6, 40 => 0x92624568c72c4a01c1e6e7f55a555282807079c22b7415a4a0a01c1e247115a280701505079ba247116c4a0a01c1dc456928280701505378ed5a4a0f82809a1c1e4971174568f62807078add056928280971c1e54891c45b5282807079255a4a0d731ca01c1e557117456928280707925fd7115a2dca01c1e5d7b95a4a11523070792624711714a0a0195e497115a4a1173945b7891c44a0e130ca01c1dc456928454a02787077055a55d282809d1c1e247b15a50928280707956245692828070149e49891f1568a928070792624568bb2dca9281e6e8920362528280707891c45692828070109e2456928344a0274707891c4568b72c87016de5d8adc45b528280707925c456d2835ca01c1e24889ec56928280707891e3569282809d1c1e5d891c464128394707
  | 6, 41 => 0x891e377d5a4a0a01c1e497115a4a1153946577115a4a12435ca01c1e498919d569283945b79b9da56928394a01c1e2b7116d4a11f28070795a247115a41ca01c1e6e78d5a4a0a02507079b95a4a0f835ca01c1e6e891ee5b528280707926247415a394b716de5d891c465d5a2dc707926247116d41ca01c1e497115a4a0e52bc5b7891ee56928274851c1e5f8915a4a0a01c06a7955c45692845ca01c1e49819c45b5282807079262456928394c916de49891d556900280707925c4679824a0a01c1e467118d569282807079b9ee5d15a4a0a01c1e247b15a4a0a01c0307891d056928480a01c1dc46958a56928280707925fd7112828070195e497117456907280707891c4568da2c4a01c1e6e78dda569282807079562471128394c316de494a0f835cc3280707
  | 6, 42 => 0x925c465d283a8a01c1e41891ec56928280707926248216d4a0a01c1e49891d0568b71c05b79ba245690728070065e4c8a1c456928280707
  | 7, 0 => 0x25d7f5c456928280707002497115a4a0a01c0087002247115a4a0a011400792624755c4568b7280708972247115a4a0dd2807089ba247115a4a0a01c0468925da7115a4a0a01c05b8926247115a4a0a01c069892624711b25692828065894a247115a4a0a01c04589ba245692828070198458926247d9c45692828070892624711a456928280708926245692835cc82807080025d891c4641282807079ba2480d5a4a0a01c05b8002497117456928280457926247115a4a0a01c01580026e711282807005c0279ba247055a4a0e528070894624711975692828070892617769c45692828070800249891c45692816c1a7002498add056928280707925c465d795d12828070800251891c456928114307926247115a2dca01c00a89ba2456928280701985b80026e8920365d28280707926247115a4a0a01c03c8926247115a4a0cb2805b8002247115a4a0a0270707
  | 7, 1 => 0x25d891282807005c0a7966247115a4a0e5280708926247555a4a0e5280668926247416d5692828070894624711c156928280708926247b9c4569283945b8926247115a4a0a01c014800249891c44a0450c01770026e8912828070198177926247116d4a0a01c0658926247115a4a0a12807089ba43891c456928280708926247112830ca01c01a8926247115a4a0a01c0298926245692831ca01c06e892a247115a4a0a01c00d89ce247115a4a0a01c05b80026e891ff56928280707925da7115a4a0a01c04589ba247115a4a0a01c05a89255a4a0e535cc82807089262456928320a01c0308926247115a4a0ca280708926247115a4a0e53205b89ba2480d5a4a0a01c0458925fd7115a4a0a01c030800249891c45b528280457976247115a4a0d12807089562b7115a4a0a01c05b80025d8915a4a0c82807079ba247055a4a0a02747089762478dc456928280708
  | 7, 2 => 0x926247f55a4a0a0230708002247115a4a0a02684579262478dd55692828070800273891c44a0a01c0177956247b9c45692828070892624859c456928280708946247115a4a0a01c05b8926247115a2dca02507089ba2487997569282807080024989128320c32807079ba247115a4a0e12807080025d891ec569282807079ca247115a4a0a01c06e800249891c44a0a01c0157926247119758128280708926247115a2dca01c06e8002517115a4a0700c00270025c891c4569281c030792624711975e52839470800249769c44a0a01c01779ba247115a4a0a01c01a8976247a1c456928280708891c4569282809d1c06f8925c45692835ca01c03089762474dc456928280708002247115a4a0700c0017926247115a4a0a02247080025e891c4569281c03070025d7115a4a0d72807079ce247115a4a0a01c0458976247115a4a0a01c048897624711904a0a0268708
  | 7, 3 => 0x925da7117956928280708926247115a4a0a01c0078926247115a4a0e523c70800249891d05b528280707976247115a4a0a01c0388926247116d4a0a01c0598972247115a4a0a01c0668976247116d56928280708002497112835cc3280707926247116356928280708926247415a4a0a0250708891c456928280991c06e8926247117a56928280708925c456928364a01c06e800249891c4568f6280707926247115a4a0e516c568946247115a4a0a01c0458002495692835ca01c00a70023b7115a4a0a0268707926247415a4a0a01c06e8926247116b4a0a01c05b8002497116d4a0a01c0027926247115a4a0e51c06589ba245e55a4a0a01c0668891c465d925692828070892624711895e528280708926247055a4a0a023c708926247555a4a0d128070894624711605692828070897e24711975692828070892624711694a0a01c05b8001c45692828070008007
  | 7, 4 => 0x9262478dc456900280708002497115a2dcaf280707926247115a4a0e52305b8926246c95a4a0c8280708956247115a4a0a01c0568926247117f56928280708956247116d4a0a01c05b8976247115a4a0a01c0118891c4569282809a22c7089ce247117956928280708976247115a4a0a01c033800251891c44a0a01c01779262480d5a4a0cb2807080026e7115a4a0d728070700249891c4609281c03079ba247115a4a0a01c04880026e891282807005c0a7926247115a4a0a0198658926247115a4a0a3280708002245692828070198007926247115a4a0a01c010892624711824a0a01c00f89722480dc4569282807089b6247115a4a0a01c0308976247b95a4a0a0230708002247115a4a09d1c0307926247115b5692828070800249711281c03005c027891c4569282809d1c05a892624711985692828070800249725c456928280457976247b15a4a0a0268708
  | 7, 5 => 0x92624711624a0a01c0458956247115a4a0a0230708925c46ad5a4a0d7280708966247115a4a0a0250708926247115a4a0e52806580025d891c45b528280707926247555a4a0a02506680023c7115a4a0a0274707925c46c95a4a0d728070892624711b9569072807089ba247355a4a0a01c045897e247115a4a0a01c05b89262471197569283945b8966247115a4a0a01c06e8925c45d15a4a0a01c0308926247555a4a0a01b866800249711a556928280707002497117056928280707925c45d16e56928280708976247115a4a0cb280708001c4569282809a1c00270025d7117456928280707972247115a4a0e5280708926247115a4a0a01c009800249891ee569282304570025d7115a4a0a0114027926247115a2dca92807089ae24711975692828070897624769c456928280708891c456928394e1280708926247215a4a0a01c0268926247115a4a0a01d8218
  | 7, 6 => 0x926247115a4a0a01c049892624711975e528228708002247b95a4a0a0274707892227115a4a0a0268708926247115a320b72807089562471197569282807089ba247995a4a0a0250708946247115a4a0a01c02b8002495d15a4a0a01c00a797642891c456928280708926247115a374b1280708976247115a4a0a01c00d800249569282804502802796e247115a4a0a01c06a80025d891c44a0700c0177972247115a4a0a01c00a800249891c4568a01c0197002518915a4a0700c00a7002747f5c4569282807079ba247115a4a0a01c0388925c456928374d72807089ba247116d569282807089262b7415a4a0a01c05b8956247115a4a0e51c05b897e247115a4a0a01c04589762480dc465d28280708926247e15a4a0c8280708926247116d4a0a01c030800249891c456d28280707946247117956928280708926247115d56928280708976247115a4a0a0228708
  | 7, 7 => 0x97636891c4569282807089261271197569282807089762b7115a4a0a01c05b895624711c1569282807089262471197568e52dc708002497115a4a0d71c0307891c4569282809a1c030800249891281c03005c0a79262456928320a01c01a89ba247115a4a0a01c06d80026e71174569282807070026e7115a4a0a0114027002497b95a4a08c1c00279ba247b99756928280708976247fdc4569282807089be247115a4a0a01c0308926247119756907280708926247b9c4568b7280708002498916d4a0a01c00a792624711824a0e52807080025f891c44a0a01c0177925f87115a4a0d728070897224755c4569282807089ba247115a4a0a01c01189ba247115a4a0a01c0338002498915a4a0c81c0307926247115a41ca01c05e892624711c1569283945b89262471197568f6280708976247115a4a0a01c02e8002497f5c4569281c0307891c456928394a0274708
  | 7, 8 => 0x9262b7115a4a0a01c0578926247115a4a0a01c0058926247115a4a0a01cc7089262480d975f928280708925c45692835ca01c0668002247115a4a0a01c044700224569282809a1c00a79ba247115a4a0a01c00d89262471172569282807080025d8915a4a0a01140a7926247115a4a0a01c87080026e891c44a0700c017700252891c4569282804570026e8915a4a0a0198457925c46c97456928280708925c45692835ca01c01a8925c46959756928280708002497115a4a0cc2807079262b741c456928280708976247115a4a0e5268708002247115a4a0a0264707952247115a4a0a01c05b897e247117956928280708956247115a4a0e52805b80026e8915a4a0a01c0687926247115a4a0e516c45892a247119756928280708926248797e569282807089ba247115a4a0a02287089262471197569282806c80026e891c45b528280707000009b9da56928280706
  | 7, 9 => 0x891c4569282809d1c06e8926247115a344ad280708926247115a41ca01c0458976247115a4a0a0248708962247115a4a0a01c0658926247115a2dca023070897624711765692828070892624711844a0a023c70800273891c456928280457926247b95a4a08c1c0308002495692835cc82807070026d891c4569281c03079ba247b95a4a0a01c05b80025d891ee56928230707975c456928280941c06e8926247115a41ca01c05b8926247415a4a0a01c0568002247115a4a0a0278707926247115a2dca01c0208956247115a4a0a01c0458926247416d4a0a01c05b8926037115a4a0d728070800249891c44a0e516c17700249769c45692828045798e247115a4a0cb280708925fd7115a4a0e5280708926247116f56928280708002497115e56928280707926247fdd556928280708926247115a4a0a01b86589262471197569142807080026e8920356928280457
  | 7, 10 => 0x251891c456928280457976247116d4a0a01c05b892624835c4569282807080026e80d5a4a0a01c0027926246c99d569282807080026e8915a4a0a01140a700249891c456928394657002247115a4a0700c00070026e891ee4a0a01c017797624711895692828070800249891c441ca01c0177926247415a4a0e51c05b80025d56928280700280270024971174569281c03079262471128320c3280708002497115a4a0450c00270026e56928280701980279262471179569283945b892624711824a0a02507089262471197568b7280708926247115a4a0a01c01e896a247115a4a0a01c0688926247115a4a0e528076897624711975692839470892624711824a0a01c06e8891c4569282809d25070800255891c44a0a01c0177002497115a4a0a023470700249891c8569281c02679ba2b7115a4a0a01c05b8926247115a394b71c05b89ba247b95a4a0a01c0458
  | 7, 11 => 0x926287115a4a0a01c01a8926247115a394b72805b8926247117956907280708926247116d4a0a01c057892624711824a0a01c0638976247115a4a0a01c04089ba2471176569282807089b6247115a4a0e5280708925d57115a4a0d72807089ba2470597569282807089c2247415a4a0a01c05b800249891c44a0a01c01679262471179568f6280708925c45d15a4a0a01c066800000891ee56928274706926247115a4a0a01c0228002737115a4a0a01c002792624711c1568b7280708002497f55a4a0a02307070026e8915a4a0a01c06a7926247115a4f50728070892624741c45b5282807089b9c456928280941c06e8956247117956928280708976247115a4a0a01c032892624711a656928280708925c45692835ca01c00a8002247055a4a0a027470792624741975692828070800249891c45b5281c0307976247115a4a0a01c0568002497115a4a0d92806e7
  | 7, 12 => 0x892237115a4a0a0274708925c45d15a4a0e52807089ba245692828070198308926247b95a4a0cb280708891c470d5a4a0a0268708926247415a4a0e52805b80026e56928280700280270026e891cd569282804579722471176569282807080026e7055a4a0a0250707002247115a4a09a1c03070025d891c456928114307002738915a4a0a01c0667002247115a4a0e1280707942247115a4a0a01c03089262456928320a0250708972247b9c456928280708926247115a2dca01c05b89262480dc45b528280708926247119b568b7280708925c47055a4a0d9280708926247115a4a0d92805b892624711974a0a02447089ba247119756928394708976247115a4a0e51c05b89262456928320a01c06e8891c46415a4a0a0268708926247115a4a0a01a85b80026f891c4569281c0307926247116d4a0a01c06689ba247b979569282807089262b7116d56928280708
  | 7, 13 => 0x9ce247115a4a0a01c030800249891c42dca01c0177002498915a4a0450c00a7002498adc45b5282807079262471128394c31c05b89ba247055a4a0a01c05b893a247115a4a0a01c0308891c4569282809a1c0668926247119756928394658926247415a4a0a01c045892624711975c528280708926247115a2c4a01c06e8976247115a4a0a01c0688925da7115a4a0a01c0308926247116d4a0e5280708925c4695795692828070800255891c4569283945b7926247f5c465d282807080025f891c4569282804579ba2480d5a4a0a01c030800249891c4569002807070025d769c45692828070792624711ab56928280708975c45e574569282807089ba247115a4a0a01c05689ba247116d4a0a01c05b800249891c458928280457926247115a2dca01c04589662471197569282807089262475597569282806689ba247118956928280708002517115a4a0a01c0027
  | 7, 14 => 0x926247695a4a0a0230708926247555a4a0a01985b8891c456928394a026870892624755c45b528280708926247115a4a0a01c00f8002247115a4a0a01c47070026e891c45692811430792624711795992828070800000891ec5692828070600249891d04a0a01c01770025d7115a4a0700c0027925d571174569282807089ba237115a4a0a0250708976247115a4a0e52805b89ba247115a4a0e51c05b8002247a1c456928280707926247116d4a0a01c00a8926247115a4a0a01c03f8891c456928280701144489ba247055a4a0a01c0458925c45815e56928280708926247118260128280708002497115a4a0a01c05c797624749c456928280708892037115a4a0a0268708926247115a4a0a021c70892624711b25692822870800224711904a0a0268707926247115a4a0a01c04a89ba247115a4a0a01c0408925c45d15a4a0a01c00a89ba2e891c456928280708
  | 7, 15 => 0x9262480d974a0a0230708891c4569282809a1c00a8926247115a4a0d52807089262471128394c32805b893a247115a4a0a01c0218926247417956928280708926257115a4a0a01c011892624711794a0a01c0658002247b15a4a0a0268707946247115a4a0a01d870897224711975692828070800249569281c030028027000009ba24569072807069ba24711954a0a0274708966247115a4a0a01c04589ba247115a4a0a01c0318926247555a4a0a0198458976247118d56928280708925c45d15a4a0a01c011800249891c465d5a2dc70792624711ac569282807089b9c45e574569282807080026e891c14a0a01c01779262471179568b7280708926247459756928280708926246755a4a0e528070893e247115a4a0a01c03080025f7115a4a0a01c0027972247115a4a0a0230708966247115a4a0a01c05b8976247116056928280708926247115a4a0a0238708
  | 7, 16 => 0x891c465d5a4a0a02747089ba247116056928280708926247115a4a0d22807089262465d5a4a0e5320708926247116d4a0a022870800249891c4568e52dc5b792624711975d1282807080026e891ee56928280457976247115a4a0d928070800249891c456907280457926247b95a4a0e5230708925c45692835cc8280708976247115a4a0a01c06a8926247116d4a0a02507080026e7115a4a0700c0027891d57115a4a0a02687080026a7117456928280707976247115a394b72807080025f89203569282807079ba247115a4a0e52805b8925c45d15a4a0a0228708926247116d5692839470800249891c44a0a01c00f79ba24705795692828070897224751c456928280708926247116d4a0a01c06e800259891c44a0a01c0177926247115a4a0d328070800249891d54a0a019817700255891c456928280457002518915a4a0a01c00a79ba2456928280700c0268
  | 7, 17 => 0x891c4569282809a1c06e8925c465d5a4a0e535c70800249891c4568ad280707972247115a4a0a01c05b8926247115a3e8a01c04580025d8915a4a0700c00a7925c46a974569282807089260f711745692828070800249891c4568b1280707975c47055a4a0a0250708891c4569282809d1c0318966247117956928280708926247115a4a0a01c00e80026e8915a4a07019830792624755795692828066800249891d0569283945b7926247115a4a0e516c598926247115a4a0a02407089ba247115a4a0a024c708976247115a4a0a628070892624711282807015851800250891c4569281c030797e247115a4a0a01c030892624711976092828070800249891c4568b71c05b7925c456928374a0250708002247055a4a0a01c0007946247115a4a0a01c0218926247115a4a0a01c034800249891c465d28244707925ee7115a4a0d7280708002497115a4a0e516c027
  | 7, 18 => 0x9ba247115a4a0e32807089262480dc462528280708926247115a4a0e535c5b800224711282807005c0179ba247115a4a0d9280708926247115a4a0a02207089262b7115a4a0a01c056898a2456928394c82807089262b7116d4a0a01c05b80026e7b95a4a0a01c002792624711a06092828070800273891c4569281c0307002497115a41ca01c00279262472dc4569282807089ba247115a394b72807080024e891c4569281c030700255891d056928280707956247115a4a0a01c0598926247115a4a0a01c02a897624755c3569282807089262480dc465d28394708972247115a4a0a01c0458926247115a4a0e5228708891c4569282809a25070800249769c4569281c030700249891c45b528394707002557115a4a0a01c00279262d7115a4a0a01c0658976247115a4a0a01c0048976247115a4a0a01c02b80026e89203569281c030792624710e530cb7280708
  | 7, 19 => 0x926247b95a4a094230708926247115a4a0a01c035892624711824a0a01c04580024f891c4569281c0307925c456928394d71c05b89ba2456928394a01c066800249891c4568b7280457925ee71174569282807080026e8915a4a0700c00a70026e891fd56928280707926247b95a4a08c1c06e8925e3769c456928280708002247115a4a0e5268707891c4569282809d24c708925c45692835ca0230708891c4569282809d1c04589262473d5a4a0a01c05b89ba247115a4a0a6280708925d57055a4a0a02507089262465d5a4a0c828070892624711824a0a01c05b8926247115a4a0e516c308976247555a4a0a01c06689262471dc456928280708926247115a4a0a01c00c89260e71174569282807080025d891c4569283945b7891c4569282809d1c05b892624711ae569282807080025c891c44a0a01c0177926247d5c4569282807089262456928394c81c05b8
  | 7, 20 => 0x9262456928394c82805b8926245692828070158528002497f5c465d282807079ba247b95a4a0a01c0308946247115a4a0a01c0668926247115a41ca01c0308925c45c570569282807089ce247115a4a0e52807080026e8915a4a0700c0267926247115a4a0a01c00b80025d891c4569072807079ba247119556928280708926247115a41ca01c019800249891c44a0e530c5b7925f37115a4a0e528070800249891d056928280457002497115a4a0a01c01d700224711282809d1c0177925da7115a4a0e5280708002498915a4a0e516c0a7972247117956928280708956247115a4a0a01c0308926247155a4a0a01c01a8925e37115a4a0a0250708926247b9c45b528280708925c465d5a4a0d72807089762471128394c32807089ba24569282809d1c06689ba2480d5a4a0e52807080026e89171569282807079262b7115a4a0e51c05b89ba247115a4a0a01c02b8
  | 7, 21 => 0x2497115a4a0dd25070792624711aa569282807089260b7f5c45692828070892624711825e5282807089262456928320a01c045897624711975e528280708925c456928394d72805b8891ee7115a4a0a02687089b6247119756928280708926247115a4a0a01c0638925fd7115a4a0a01c0458926247155a4a0e528070892624568e52dca9280708891c45e55a4a0a0274708002497115a4a0a01c0137926247116d4a0a01c0568926247115a4a0a01c0678002497115a2dca01c0027926247115a4a0a01c01c89762471166569282807089262456928320a01c05b8925fd7115a4a0a01c05b8002558915a4a0a01c00a79462480dc456928280708926247115a41cfc2807080026e891c4569283945b7891c45692838ca0274708002247115a4a0a01144470026e891c15692828045792624711975692837470892624869c456928280708926247115a4a0a01d4708
  | 7, 22 => 0x891c46555a4a0a02747089ba2456928280701b8668925c45692835ca01c04580024989128320a01c0177926247415a4a0a01c0598891ec7115a4a0a0268708926247116d4a0a0230708002497695a4a0a02307079c62474dc4569282807089ba247119256928280708976247115a4a0a01c065894624721c45692828070800249891c45e528280657926247116d5a128280708002247115a4a0a01c0327926247355a4a0a01c03d8002497415a4a0a01c002792624825c45b5282807080026e891c465528280707925c45692835ca01c05b89ba2471128394c328070800259891c456928280457925c45d15a4a0a023070894e247115a4a0a01c05b8926247115a4a0a01c012892624711b2569283945b8891c4569282809a248708926247116756928280708946247115a4a0e52807089262b7115a4a0e52805b80025f891c4569281c030792624569282808f1c0668
  | 7, 23 => 0x9a9c45e57456928280708925c4568e535cb7280708926247115a2dca01c0308976247115a4a0a02447089b6247115a4a0a01c05b8926247115a4a0a016c2189ce247115a4a0a01c06e8926247116d5a9282807080025d891c4568b728070794624755c456928280708002497112835ca01c01779ba247116656928280708891c4569282809a1c03289763b7115a4a0a02687089ba2480d5a4a0a0250708926247115a35cb7280708926247e1c4569283945b892624711975b528280708956247415a4a0a01c05b892624711b2568f6280708926247d1c4569282807089ba2480d5a4a0a01c06e8946247115a4a0a01c00a8926247115a4a0dd1c05b892624568e5320b72807089ba2456928280941c0668976247115a4a0a023c70892624569282808c1c0688926247115a4a0a01c01b8926247116d4a0e51c05b8926247115a4a0a01c039800249891c4568a01c0207
  | 7, 24 => 0x926247115a4a0a01c0628976247f5c456928280708926247115f5692828070892624569282807016c5289ba247115a4a0a01c0658926247415a4a0a01c030800249711975d12828070792624741c4569283945b800249891c4568fa28045700224711954a0a027470700249891c4568a01c050792624711c15b528280708002247115a4a0a01c0317002497115a4a0a01c05370025d891d0569282807079b6247115a4a0a01c0458976247115a4a0a01c0598891c4569282809a23070897e247115a4a0e5280708976247118556928280708926247115a4a0a01c0588926247115a4a0a2280708925c456928364d72807080025f891ee56928280707926247119756928344708946247115a4a0a01c0268002597115a4a0a01c00279ce247115a4a0a0250708002497555a4a0a0198027926245e55a4a0c8280708926247115a4a0a01c01f89ba24711975e528280708
  | 7, 25 => 0x926247115a4a0a4280708925c456928280701585389262480dc4569283945b895624741c456928280708925c45795a4a0a01c0308926247118456928280708925c45d15a4a0a01c04589762456928394c8280708946247115a4a0a025070892624711975e5282806589262471128364c22807080026d891c44a0a01c01779ba247055a4a0a01c030892624711974a0a0228708926247115a4a0e51985b800249891c430cb7280707926246759756928280708946247115a4a0a01c06e897624711715692828070800255891c4569281c03070024978dc4569282507070025c891c456928280457926247115a4a0e516c578926247116d4a0e52805b800273891c156928280707891c465d5a4a0a0268708925c45d15a4a0a01c05b8926247455a4a0a01c0658925c46c9a556928280708002498915a2dca01c00a7925c45e55a4a0d7280708926247115a4a0e516c1a8
  | 7, 26 => 0x9562480dc4569282807089ba247115a4a0a01c0598966247115a4a0a01c0308002247115a4a0a0274457926247fdc465d282807089262456928374c7280708926247555a4a0a0198308926167f5c4569282807089ba247118556928280708926247115a4a0a01c064800249711282804505c027975c456928394d7280708926247115a4a0d11c05b8926247115a4a0a01c03e892624569282808c1c06a80025d891d556928280667956247115a4a0a01c0668891c47055a4a0a026870800251891c44a0700c0177926357115a4a0a023c708956247115a4a0a01c0578926247116d4a0a01c0458002498915a4a0e53205b70026e891c4568b7280707976247115a4a0d72807080026e891ee569281c03079ba2488d5a4a0a01c0668925ff7115a4a0a0250708926247c5c4568b728070897624809c456928280708926247115a2807015850800249891c4569071c0307
  | 7, 27 => 0x891c4569282809a1c045892624739c456928280708926247115a4a0e5280688926247115a3d8e52807089ba3c7115a4a0a02747089ba2456928394c8280708926247115a4a0a01c0368926247115a4a0e516c0a8956247115a4a0e528070897e247115a4a0a01c06e89ba38891c456928280708926247112835cc328070800249891c4611282807079a62471179569282807089ba247117756928280708926244a0e5320c3280708926247557156928280708002498adc4569283945b7926247b99756928230708976247115a4a0a01d870892624711b2568b7280708976247a5c45692828070800249891c460928280457001c45692828070008017002497115a4a0e535c5b700224711282807005c007925f4769c45692828070898a247115a4a0e52807089262471197569281c03889b6247117956928280708932247115a4a0a01c01a8002247118d56928280707
  | 7, 28 => 0x9b9c456928394d7280708925c97115a4a0a01c0458926247115a4a0a01c0258976247115a4a0a01c0218001c4569282809d1c00279aa247117956928280708926247115b4a0a01c01a8926247116d569283945b8926247115a428e528070892624711795b528280708926247116b569282807089ba247115a4a0a01c02f8932247115a4a0e5280708002247115a4a0e3280707925c45d95a4a0a0250708926247115a2dcaf280708926247e1c4568b72807089ba247b95a4a0e528070892624755c4569283945b8926247115a41ce5280708002558adc4569282807079ba247115a4a0d72807089c2247115a4a0a01c05b8926247115a4a0a01c04b8925c44a0e535cc32807080026e8915a4a0d1280707926247115a4a0cd2807089262471161569282807080026e891e35692828070797e247115a4a0a0250708000009b9fd569282807069762480d5a4a0a0230708
  | 7, 29 => 0x972247115a4a0a01c0308925c46955a4a0e5280708946247b9c456928280708002497115a4a0a01c0067956247116d5692828070897624711b256928280708002497115a41cfc2807079ba247115a4a0a01c0038002498915a2dca9280707976227115a4a0a02507089262485dc45692828070895624755c456928280708976247118256928280708926247b95a4a08c1c05b89ba247115a4a0a01d870897a247115a4a0a01c0308002498915a4a0c828045792624711975d92828070800249891c4568b71c0307002497f5c45692828045792624711a056928280708926247115a4a07016c3889ba245e56e56928280708925c4568e52dcaf28070800249711824a0a01c002792624711824a0a0244708926247116d4a0a01c01589ba247055a4a0a01c06f897624711745692828070800224711282809a1c0177956247115a4a0a01c00a80025d891c44a0a0114177
  | 7, 30 => 0x26e891c1569281c030700249891c465d282287079262482dc4569282807080022456928280700280179ba2465d5a4a0a01c066800249891c45692839456792624675795692828070800249891c45b5283945b7926247115a2dca01c066800249891c45ad28280707925f77115a4a0d728070897624805c4569282807080022480d5a4a0a0274707891c45e55a4a0a02687089262480dc459928280708926247115a4a0e52505b8926247115b4a0e5280708002497115a4a0d7280457976247115a4a0dd28070800249891282804505c0a7926247115a2dca01c01a8926247115a2807016c50800249891d0569281c0307926247115a4a0e51b85b897a247115a4a0a01d8708926247115a4a0e5298708891c465d8d56928280708926247b95a4a08c1c0458925c4569282807016c53800224569282809d1c0667976247415a4a0a01c05b800249891cd569282803d7
  | 7, 31 => 0x9ba247b95a4a0a01c06e89ce2471197569282807080026e891da56928280707926247115a41ca01c06e892624711824a0a01c030800255891c45b5282807079262480dc44a0a01c06589762471190569282807080024956928320a01c0027956247115a4a0a02507080025d891c460928280707891c4569282809d1c0308962247119756928280708926247115a4a0a01d07089ba24711745692828070892624831c456928280708925da71197569282807089ba247115a4a0a01c04480026e891c44a0a0114177002498915a320b72807079ba247115a4a0a01c0218956247115a4a0a01c06e8926247415a4a0a01c0578002498915a41ca0230707002497115e569281c03079ba24711785692828070800249891ee4a08c1c01770025d711282807005c0270025c8915a4a0a01c00a79ba247115a4a0e42807089262480dc4568b7280708002247115a4a0a0260707
  | 7, 32 => 0x926247e1c44a0c328070897624755c156928280708976247115a4a0a01c01a8002247119256928280707982247115a4a0a023c7089ba247115a4a0dd280708926247415a4a0e5280708946247115a4a0a023070800224569282809d1c00a7926247b979569282307089260a7117956928280708925c456928344cc280708002494a0a01c0170280279ba247415a4a0a01c05b80026d891c456928280457002497115a35cb72807079ba247b95a4a0a025070800259891c4569281c0307926247115a41ca0250708926247115a4a0a61c038800249891d5569281983079ba24711b2569282807089262483d6e56928280708
  | 8, 0 => 0x249891c4705282807005e249891c456928280700c00a9002498915a4a0e52807002a000976247115a4a0a01c00a89262471179569282808c1c2649891c87115a4a0a01c030900249891d5569282807019a249891c47055a4a0a01c045900000926247115a4a0e516de49891c456928394a01c030900249891c4569281c030086249891c47055a4a0a01c05b90025d891c456928394a01c20000026e891c4569281c0307926247115a4a0e535ca01c240092624711282808c1c017800249755c4569282807000a249892037115a4a0a01c030992624711975692828070116400926247115a4a0a02504580025d892037115a4a0a01c2000926247115a4a0a01c02b800249891c4569282806e116249891c45692828070198309002497115a4a0a01c00a00a00092624735c4569282804580000092624569281c030029c00925c47055a4a0a02507089262471197569282807016e400976247115a4a0a01c0668926247115a4a0a023070116400926247115a4a0a6280708
  | 8, 1 => 0x2497b9c4569282807000a0009262456928280941c00a800249891c4569282808f1c2249891f87115a4a0e5280709002498915a4a0a01c06e02a0009262480dc4569281c030892624711795692828070116649891c456928298a01c045900249891c45692828070196000926247115a4a0701983089262471179569282807016e649891c456928280941c03090025d891c456928280941c2249891c456928280701b830900249891c465d794a0a01c2000926247b9c45692828045892624711b256928394a01c2400976247115a4a0a01c06e800249891c45995a4a0a01c200092624711282807011417892624711c15e55a4a0a01c24009ba247115a4a0a0274708926247115a4a0a01c03009a40092624711282807016c1780026e891c456928394a01c20000026e891ee5692828070700000926247115a41ca01c1e49891d57115a4a0a01c03090025d891d57115a4a0a01c20009262471128394c3280708926247115a4a0a01c05b11640000255891c456928280707
  | 8, 2 => 0x2497115a4a0a02307000a00092624711c156928280458926247b9c456928280700c2400926247115a4a0700c026800249891c45692835ca01c2000976247b9c456928280708926247119756928280701964009262456928394c8280708926247115a4a0dd280701ba40092624755c4569281c03089262480dc456928394a01c240092624711715692828070800255891c4569282807016e0000026e891c15692828070700249891c465d5a4a0a0116249891c456928394a01c066900249891c4569281c03002a000926247f5c4569282807080025c891c456928280701ba249891c456928280701143d9926247115a4a0e52807006a40000249891d05692828070700249891c45692828070166000926247115a4a0a023045800249891c46155a4a0a01c200092624721c4569281c03080026e891c456928280941c2000926247115a4a0a011440800249891c456928280911c20009ba247115a4a0a01c06e800249891c456928394700c200000249891c4568b7280707
  | 8, 3 => 0x926247119756928280700c240092624711b256928280708926247115a4a0e5280701ba4000025c891c45692828070700249891c46095a4a0a01c2000925c4569282807016c0280025d891c465d5a4a0a01c2000002247115a4a0a01c00179262480dc456928280941c2400926247117456928280708926247115a4a0a0230700c240000249891c44a0a011417700249891c45692828070086000976247115a4a0a02307089262480dc456928280701ba649891c456928280941c0669926247115a4a0a01c06e19a649891d57115a4a0e52807090024989203569282808c1c2000976247115a4a0a026870892624711976155a4a0a01c2649891c456928394a01c00a900249891c456928250700c2000926247115a4a0a016c45892624711665692828070116400925c465d5a4a0a01c002800249891c456928280761c2000926247115a4a0701b83080026e892237115a4a0a01c2000925c456928394d728070800000966247115a4a0a01c1c0000249891d556928280667
  | 8, 4 => 0x97624711282807005dc0092624569282807016c0a892624711b265d5a4a0a01c240092624755c15692828070800249891c4569282807006a249891c4569282807011430900249891c456928280450f6000925c45e55a4a0a01c00280025d891c45692828070116249891c45815a4a0a01c030900251891c456928280700c2249891c4569282807016c3090026e891c465d5a4a0a01c2000976247115a4a0a01c05b892624755c456928280941c2400926247b9c4569281c03080000092624711824a0a01c1e49891d57115a4a0a01c06e900000891c4569282809d1c1e49891c456928280941c00a992624711c156928280700c240000249711282807005c0270024989197569282807002a249891c456928280701b80a90025d891c47055a4a0a01c200092624711795692828045800249891c456928374a01c2000926247115a4a0a6280458002497115a4a0a01c04500a000926247415a4a0a01c05b8926247115a4a0a01c05b166649891c456928394a0250709
  | 8, 5 => 0x249891c456928280700ce0009ba247117956928280708926247115a4a0e52808c1c2400926247b95a4a0a0230708000009b6247115a4a0a01c1c00926247115a4a0a01c038800249891c45b55a4a0a01c200092624711c1569281c03089262471197569282807019a400926245e55a4a0a01c00a8000009ba24711282807005de49891c456928280700c02b900249891c465d5a4a0700c2000926247116656928280458926247117956928280700c24009262474dc45692828070892624711795b95a4a0a01c2400002497115a4a0d72807070025d891c45e55a4a0a01c2000926247115a4a0a01c04880026e891c4569282807011600000249891282807005c0a700249891c456928230700c20009ba247115a4a0a01c05b8926247b9c456928394a01c2400926247115a4a0d1280708000009262456928320a01c1c009262478dc456928280708002498915a4a0a01c04502a000002497f5c456928280707926247115a4a0e5320a01c24009262471128280700c0178
  | 8, 6 => 0x249891ff7115a4a0a01c2249892037115a4a0a01c045992624755c465d5a4a0a01c2649891c45692828070198459926247118956928280941c2400926247115a4a0a01c00d89262480dc4569282807016e40000249891c44a0700c017792624711c156928394a01c2649891c465d5a4a0a01c00a9926247115a4a0a01c06616e4009262480dc465d2828070800249891c4569282808a1c2249891c4569282807016c57900000926247116d4a0a01c1e49891c46c9795692828070900000891c45692828070001c00926247115a4a07011430892624741c4569282807016e400926247115a4a0cb28070800000925c45d15a4a0a01c1e49891ee7115a4a0a025070900000925c45692828045009e49891c45d95a4a0a01c06e9926247119756928394a01c24009262471160569281c030800000946247115a4a0700c1e49891ee7115a4a0a01c06e900249891da7115a4a0a01c2249891c45e5745692828070900249891c4569281c05b0c2000926247115a4a0a01c0118
  | 8, 7 => 0x926247115a4a0a01c0450e2400926247117656928280708002497115a4a0a01c03000a0000026e891c45692828045792624711975692828070036649891d57115a4a0a01c045900000926247b95a4a08c1c1c000025d7115a4a0a01c0027002497115a4a0a0250701ba249891c45b55a4a0a01c05b992624751c456928280701ba649891d57115a4a0a01c05b9926247115a4a0a01c04502a649891c45e55a4a0a01c066900249891c44a0e52807005e000002498915a4a0a01140a7926247119756928280941c26498921e7119756928280709926247115a4a0a01c05b02a649891c465d5a4a0a01c06e900249891c4569281c0300ae249891c45692828094230709002498adc4569282807016e249891c456928394a01c045992624711975f95a4a0a01c24009262471179569281c030800249891c456928280450c2249891c4569282808c1c06e900249891c44a0a01c06605e000002247115a4a0a026870700000976247115a4a0a0115e49891c456928394a01c05b9
  | 8, 8 => 0x2498915a4a0a01c03002a0000026e8920356928280707926247115a4a0d9280941c24000025d8915a4a0a01c00a700000926247115a4a0450c1c000026e8915a4a0a01c0667926247115a4a0a01d8700c2649891c45e55a4a0a01c0119926247b9c465d5a4a0a01c2400926247115a4a0e51c05b800249891c44a0a02507005e0009262471128280701b817800249891c45692828070102249891e67115a4a0a02507090025d891c456928280700c2249891d57117956928280709000009b9c45692828070009e49891c456928280941c04599262471179569282807002a649891c456928280701b845900249891c4569282807015a000926247116d4a0a01c05b892624735c45692828070116649891c456928280941c05b900249891c46255a4a0a01c200097624889c456928280708000009255a4a0a01c00a009e49891c456928280701b85b900249891d5711282807005e000926247119756928394708926247117956928394a01c240092624711282807005c0a8
  | 8, 9 => 0x25d891c470d5a4a0a01c2000926247115a4a0a01c06a800000976247115a4a0700c1c00926247115a394b728070800249891d57115a4a0a0116249891c4569282807016c5690024980dc4569282807000a000926247115a4a0a01140a800249891ee711282807005e000925c456928280701980289262483dc45e55a4a0a01c2649891ee7115a4a0a01c045900249891c45815a4a0a01c2249891c465d5a4a0a023070900000946247115a4a0a01c1c00926247115a4a0e5280458000009ba245692828070029e49891ee7115a4a0a01c05b900000925c4569281c030009c00926247115a4a0e52805b800249891d27115a4a0a01c2249891c456928280700c021900249892037115a4a0a01160009ba247115a4a0a01c03089262471179569282808a1c2400926247115a4a0a0198458000009ce247115a4a0a01c1c00926247115a4a0a01c0688926247117956928280941c2649891c45e55a4a0a01c06e900000925da7115a4a0a01c1c00925c45e57456928280708
  | 8, 10 => 0x249891c4569281d8700c2249891c45692828070114409926247b9c45e55a4a0a01c24000025f891c4569282807070026e891c456928280701be249891c4569282808c1c05b900249891c456928364a01c2000925c456928394a01c002892624711c165d5a4a0a01c2400926247115a4a0a0114388
  | 9, 0 => 0x249891c44a0a01c0177926247115a4a0a01c0458926247115a4a0a01c05b892624711c156928280708926247119756928280708926247115a4a0a0230708926247b9c456928280708926247115a4a0a0250708926247115a4a0a01c06e892624755c456928280708926247115a4a0a01c00a8926247115a4a0e52807089262480dc456928280708926247115a4a0a01c066800249891c4569281c03070026e891c456928280707002498915a4a0a01c00a7926247115a4a0a01c03080025d891c456928280707002497115a4a0a01c002700249891c456928280457926247117956928280708
  | 10, 0 => 0x249891c456928280707
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x9ce85f451523
  | 3, 0 => 0xf6d7e0ecf954e28755dd1bf0d40b5ccfb061be6da5b0a143a32785a22c648bd6b0897a66759b3372ff9e6b1b7f5baed657aa8b52ff4848aa3845c4d542d95b3a792b3a6a7f3a296429ad0e26b6811a7648137bab0ff09d038359
  | 4, 0 => 0x55d4c15489325243335146284f835d4ee4a74bd51a4a3cd34a195147c40346844a43911643838742a63f419ae140f9833ff00b3d3fe63a456c393fbb3920a733e40530ba0230a7792fd27f2ead4f2e0be42ce4b82bd08d2ae4852ab3b52916b5287106282a8527bf20259a3e247fbb234e4421a3211f61141e6fd91c89111c1d091b4edb1b449c1a542d14954713721412ed2a10503e1029c90fd8ff0f001d0e0b8e0d20fc0b67700a8cac08f84708390506fe4a067d4f033e3a0247cf006fec
  | 4, 1 => 0x95cd8895c31c93e44d938aaa9146a5910af490fd038ed0b48d27828d1f028afa728ad6928abca78aac918a3a5989c1f0893e4b87561d86fc3b865071825cf981aea28185de8029907ef5567eea497d16987ccbe07c400c79d15479a39379698677a75377581676e34876c18876961575008274dc7274ad1373387e70d2fd6db1366a873d68375766c01965e27065c1d465892864e0dd64d42864905d645a8c63617e6180636020d55e77965daf855d56785ceebf5ad8ca5ab35b5a84cb57c810
  | 4, 2 => 0xe3d137e14eb4e087bee0274ee00813df474edc4d63dc2107db5b29db2d93d9135bd7ab84d6a0bed36567d32a01d24e61d17d7ed13bc1d002c7cef510cd206dccd94ecca903cb8ffacb18c6cb0943c6f593c6571cc41d54c3b506be68c9be1cfbbde06cbd092cb7f868b70422b50276b4b581b2cf07b1ce32b10a38ad1fddad01ccacecdcab7437a8d7bea8b2f9a54250a48852a29cc2a0ef379fc0e59f83dc9e53a29e43ce9dd7d59ce8479c70719ba6fb9ae148995a2299223c98c7299617c9
  | 4, 3 => 0xff55ddff376cfc165afb2b29fa9fcbf9a18bf98debf8bd9af8971df62205f5930bf18c9af07d57efc429ef34dfef0379ee581eee2c71ece8deec8e71ebe92feb1c1beb08bee94befe8a968e574e2e556ece45369
  | 5, 0 => 0x1483e81443a8143e8413acc613656012f5d312f53312dc6c1285b511080b1048a40faed20fa6c60f61b40f3ed30e98dd0ddbf60d506a0cd3080c542d0c526e0c04fc0bff060b524b0b49280b19f80aafc209cdb9095b86094fdf09276d08e43508a401084938080d6907ae9007a16707889a07282f06cecb06c1e7065c4b06360c05e43505cf00056e8f05060504fc1704af8f03f9020352a1034d310320d702ee7302e84b02b7cf026f530247120217bd01375000fc3f00ec1600a2ca004098
  | 5, 1 => 0x28ae522887ea27fc4827a565279425270e2b2705cd26f9ce265ad4254b242534ff24914323ae442249d02248d521ce8121af68219205218a02218654212b9b20791a202cc71fecfa1fc1e21f97b71f878e1f21891e76341e31de1df8541d4cff1d2ed31cb5211caef01c69261c657b1adf8a1aa3d31a7c611a33cc19f08619dc5119aae81983531958531873af185f4118294217fdcb17e94e17cfef1766b016f93a16cfad16b20b1676fb166c8f15e84f15297315158f15015d14abb4148d58
  | 5, 2 => 0x39ec09395b73390b3138f52d38ead638c1c338a8b438a84b38328537aba33744a33731ee37117c36f9ea36b47036b40e36afb336910536026435bea5359ea3356b81356aaa35186034da8b34b5533355bf3349af3331383321e03280e93266a2320f9931d631315a7f31448b313bb53078fc3058b6304212300cc82f9e7f2f74c32f2a762ee6792e9fae2e91482e699c2e20162e1f832d78b12d48d62d197d2cc51d2cb6222c96df2c86b72c4abb2bac802aa6b929decf29650e294f5a292a1a
  | 5, 3 => 0x4d773c4d592f4d280f4d159e4cf9fd4cd6d34c98fb4c73f84c73064c1a8d4becf24b0df04ab2474a87da4a7c8949df3349cc7248b0df48725b47f6b6474503473fa047250a46e06846874e46753946710445db3545da73455299454f34453784446b6d43d23f43627342e66041d0b5417d61412c6141041540d3ca40c7c640b9ba4042813fdf333f99d33f437e3f18fd3ecb463e90513e7b3d3e4ae63de0853d924c3d51ee3c61643c34693c08923bc31e3ad8933ac06d3a86763a12723a019c
  | 5, 4 => 0x61bb2f6165c661602e61359a60dea85fddce5f9b265f6fca5f46e25f3d2e5f2e3f5e0cdc5e0aee5d23cc5ccb335cacdc5c2bd85be7a35bdcde5bbfa05b4c7e5b2a895adfea5a9da15a78635a4f575a2a1659397059289d59093c58e91258ddc9589acd589939570abc5626b255fda555cafc55b48c5575b4550ca154fd8554ca2754c45553fc3c52e671528abd5239fc5228c051adba519dc0518da251158350f350501e9c4ff6204fd3b54fcd364f702a4efa884ed72e4debfd4dcae04dbea9
  | 5, 5 => 0x79a69f79750f796852796429795d4a793b8a793a54792e2278cd4e782d7e7804cf77e6fd77d32f76d85b768d077672967527fc7498597462ef743c3373f09273df3773c6a9731085731032726b7f723a1a7230f6712a62703b7b6ff37a6fc00f6f2a436ef4b86e8e1e6e6e406e09876d53086cf1b46cb7f66c8e516c205b6c079e6bdcab6b6de46b1c2b6afc406ab2a76a2be769e89069ac19694ae96927d168d17367e101671b8166c54466469565c53064f29a644d20632a5d62e10b61dc8f
  | 5, 6 => 0x9230d492233091db8c914fbb9076bc90228a8fecaf8f5a828f4d528f32a68eb4248ea7f68dec4b8dcd788ce8798c4e218c46a08c17978bccbd8b84468b7ccb8b1acf8af9dc8ae0018a91188a2bd38a18968a141587ef8487c0208736dc872f1986f45f856336847e37847b0584024683d7e583cf228377d9833214827de1819f588101997fccfe7f8fa87f54dd7f14327ede617e1a757db94e7cefc47c49b47c13207be53b7bbfd37ba6807b84267b2ed17b0dae7ab0817a93047a27907a2180
  | 5, 7 => 0xa67a67a5dda7a5c132a58fa7a54d3ea3824ca34107a33280a331ada2214ca09480a063329fd7139fc3ac9f912d9f857f9f6fee9f3be59ef76e9e49879de1ea9de1d89dc2e39d86d89d17bc9d163d9ca0b49c9bcd9c554c9b878f9b76e19b54869b14599aa4909a81e59a678c9a54f999434f99009198f3c598aa82987d2d97810b97657c9759a99600a1956f4e95282a9505a895027494e41b9493fa94917d94901f94463f9440e894245094063c93947c938dee92ab1c928844926259924722
  | 5, 8 => 0xb792e1b6adfcb69f3db63e0ab5c1ebb59ee8b55388b4c335b45803b457deb44cd5b42831b41f20b37a35b3712fb351a4b344efb33cb9b24c8db209a7b1d64cb19259b1694ab13d11b13c4eafe492afdfceafa4a3af47bfaf3ab7ae9db6ae99c9ae5ec0ae4027adb673ad8e03ad8116ad7f90ad76a9ad4b6ead1c9ead0c8babb28cab920eab474aab04b6aaf846aaf29eaabde7aa495aaa308daa06e7a938b1a8ddffa8b1f6a85c13a8382da80ecca7ec13a7ad91a760fea74d0ca7187fa6ed30
  | 5, 9 => 0xccfd8ecc4a68cc0cd0cbe034cba93ccb6cfbcb4f99cb3f0acb360fcad49acabfcacaac67caabd4ca9dacca77efc9931ac98dccc947c0c92d4bc91ba3c8f424c82d42c7b848c7b38ac6d27dc68273c67660c63854c61c33c5fd09c55795c53102c4d437c425f8c3f3c8c30f13c2d4bac2a36ac2938cc244d8c200c9c16db0c138c9c0b947c03918c01cb8bf613cbed5adbed0bfbde306bd5c7dbd27c1bcb3b9bc8444bc5976bc53c5bacfecba80ceba54d3b9f639b97decb937c9b9030fb8803b
  | 5, 10 => 0xe233f8e1c0f0e19589e194bfe105a7e0e649e0e4ffe0e0a7e0a1bfe09101e0274edfd315df3066def0a8decf88de9b65ddcdf4ddcc6dddc7d2ddb973dd8d87dce1f3dc8850dbde05dbc9fcdba5c6db1991da80c7da5bf7da56d1d985d6d966efd92c04d882a0d7eb11d6dffad678e3d65b21d5db0cd56a1fd56669d50564d4ef0dd44047d3a94bd3a128d2ff33d2d13fd2b5f7d27062d22975d20feed1df38d1c00dd1b516d0f755d0a65acf2c05cf27eeceed3fceb740cd15e9cd1384cd0c48
  | 5, 11 => 0xf9908df92278f874bff85ffaf84c2cf6d1b1f5d43bf4ea5ef3a538f32098f31c0ff2c49ef27698f23f5ef22b70f21294f1db80f08e09f00b35f005c7efcd99efccc1ef6592ef2004eeb627ee1311ee0046edc11eed944ded7a97ed541dece982eb43dfeb0e0feaffa1ead667eaa760ea600bea32b9ea2fa4ea1005e9ebc1e9cf91e98934e97906e96214e85172e8380ee7b954e79b82e76345e73318e64525e6384ce60e26e5ff8de59e89e54849e4789be3678ee34a40e2d9e1e29007e23c98
  | 5, 12 => 0xff59faff3a90fe9bbbfe99fcfe97e6fdee62fde501fdd147fdbb41fc6039fc1fbffc0a03fbc714fb6486fafc51fae8dffad912fa20d5
  | 6, 0 => 0x9e01e09c139099c82099039097b84094918093a1709181f08f9060894e9086d790860510838040830be081d2307f71107a5260789c1076ed007512906d6ad06a3240686be065bb506265206187c0590940581ea05752f05499704d88404d3a404c64604b06904a20d0463fa044bae04301503cb51039cc103925a03407c0336ad0334c5031aab030db302c9ca02b5d502b56202b51102971b02952d0275cf02609302392301b0500191c5017d0a014cc800ec1600c56f00a1a7009c9f007c2a
  | 6, 1 => 0x17834f1778271747b7171716170e1116d105167bae163eeb15e29e15af6915a2da156ded1524ee1506d914b3f714332013ed6b13e27013cff613acab13835b134af812f0c112bc0412b1ca12a1091290eb128a97124b3b123c181200ec118da91127f410d2ac1075100fcc1d0f9e390f74790f56900f1db40efb2d0e74f90e68930e60f70e222e0e028d0e02000df2b70db4e20d899a0d2b580d239e0d0a840d00830cd9860cc5d10ca6cc0c6ace0bd4d60bd1a00b7c680ad08a0aa5c20a794c
  | 6, 2 => 0x22ce46228db7221d6222131d21a1472194a8217369216540213db120e7c320b3cd2097012085942065332064752046e8201ef51fc8011fc6601f51a41f4f881ed9f91e9e9e1e640f1d82001d66f11d63781d217b1cfeb41ccf7c1cc0ff1c601e1c5d001c47d31c294e1c27ed1c206d1baea51b9cac1b96fc1b45f81b29731adcf31a80491a684c1a536319e97e19d4d8199f8d1969ba1901c718d6cf18c78d18a9ee18943b1892bc18887c187aca186e80183e6f18259418115517a3f317a3aa
  | 6, 3 => 0x32388b320a0931fd6d30ec2e30c96d30a74f30a1773065682ff6e62fd45d2fcd572f8f8d2f8cb32f4fa32f42952f3a8e2eddc32eccbe2ec37a2e9c2f2e5ffd2e45fc2dcb3e2d8a6c2d89632d88e52d16da2c9cd12c30922bec062bb8ff2b7e512b0b312aaee42a8ba12a6f4b2a32d12a2ea92a24c229d70529b9732975c6296fba29236728b95d28b27c28a2c72852f827d46026c3c9269294266f6b264e6525f6c125a2a42599fa253f8f2522e124c230247bc324431023f53923e9fa23038b
  | 6, 4 => 0x3e5e5e3e35f33df4523db8433d51ee3c77093c6eeb3c65773c59a63c4ae43c34993c19b53c0db13bfd543b98143b3f4b3ade873ad6143ac9e53ac60a3abc193ab43b3aad3a3a9f213a63d83a20fa3a1c093a1ab3398baf392a1f392833391b713919c838f8fe38c594383bec37c5ce37375e372ca036d22636abda364aa136303936049335f4c435bcc735aa0735430f35362134ffba34c01a34b33934863c34463233d65833928a338c0333240632ae7f32adce32a6fa32a1653255bb32557b
  | 6, 5 => 0x4a04e649f5a649a070491ecf48d7c348cb13485ed5484ad5481c7247c6e7476ef146fc0646c342465aba46402b4638f8462bf9461a2b45f3aa45ecce45d1ed45a49c455ba1452593451d4145146944cba744c4ba449e6b44874e447c55447b8544642f441f6f441b5344030e43e68543d46d43b6f443318d42d70742a4af429ccd428116426ba842305a422a1342206d41e7e841d11741959e417043414bc4413d9e40f95540a59540954540644a4016bc3fc9423f97c23f754f3e8c743e68e8
  | 6, 6 => 0x555ed7555bc8552b0754f76554c23b54bcb7549fca547e67546c075468135442e053f74c53d099539dab53679052e08752a4c35292e55277b0523c7252082051f8cc51a1405184b550729e5066f85056f34ffd104fe0274fa4d94f965e4f94ff4f69c44f63344ee2944edb6e4eae814e8c7c4e65c14e4bc24e18e34dad354cd2324cb8074cac484c84d64c4e444c34a64be5f14bd9c74bd6f74b838c4b63864b57574b0ac14b08844ade854ad1484acb274ab2474aaeba4aa3aa4a5be24a2619
  | 6, 7 => 0x62c1616223b261e2aa61cd8361a503614fc4612ac261144960f65660f4ce60c48360a3a5604fd260232d60051c5ff5215ff51a5fd9af5f80395f38cb5eebb85ed4405e9c365e2a295e1e785de7e05de7da5db0bb5d66e25d512c5d284f5d113e5cea2e5cdaa65cc9465c91ec5c8a6e5c6f8e5c49215be41b5b9f9e5b36175b1d1f5b10d55ae0e15a5f40599407592c9b58e3e5588f2657e5e157df2a57c10a57b98e57765457750756adfd5628235618c355f02c55e68c55d3d355c97455b4e8
  | 6, 8 => 0x6ddcd66dd01d6dbbbf6db02b6d57ff6d55986d41b26d27bf6ce0926ce00f6c92996c71996c54556c31716baf1e6ba4306ae0df6a595d6a383f69f04469bf2669acfe6972556966db69344968b98a689585688bd6687eb4687b6f6870fb6842e267f72f67e5ba67d02c6771096762b16727c466ef6566d39166a0c2668ec166563766487d66148e65f9f065f71265f43865ef7f65ecee65bed8653840651c1664f2d964d7ea64d1f26449d063ecb963a469639059635cd06347af62d9f762d4ab
  | 6, 9 => 0x787c3d78359978281c7825cb77c2bf778eee777ee977509d774e4276ec2276823c76488f76462c76022a75fc0e75e1f475b302759b27759a4b7590c9757dea75256a74fa9174ea0a74d16274a10074107f7407d273a1e3738c417373ba72eb1f72b040729f27726ae8724d007236c772307871aa1671a353717fb1716be0713f95713a3b713a037107a070f309709cbb708129702ead6fe2ff6fe2a46fd6976fb0cf6fa1ec6f85296ed66b6ec5e46ea7536e748c6e653e6e63456e33396df10f
  | 6, 10 => 0x823e6682399482396d81df6b8162608160b481418c8119ad81034f80c59a80a52f800f227f94f87f43e07f313b7ee6ee7edbfb7ed9fa7ed10b7e77fe7e74477e5fd97e4dc07e3fd07e32627e29f97e05247df3517d93847d0eda7cf7ce7cce587cb2007c87a87c7ffc7c78be7c32067c2c727c11537c02ae7bf8187bd9977bd72a7bce2e7bcb457bc39e7bc31e7bb8eb7b91297b7e957b58cc7b58107abe347a5b0e7a008f79e3ea79e1f379dfff79c1e079bb2e78f26d78e1d078d8f0789e9b
  | 6, 11 => 0x8e600c8e25878e0de18df9a18dd56a8d79808d5e548d249d8d1c418d17cf8d0e668cc8748cafa08bfea58bd4258badc08b9b838b6f528b53aa8b39018b263a8b1cb58b0d8e8af2b78ace328aa9cb8a84218a7f3d8a2a218a2a0789c56c89bce88960bd895875893b4e88bf5a889a7e8882868862c387922587429b87045086f85386dabc86ceca86be5b86651785eec685baca859371854a3884b6da84842b846088845046842c90842b908427a7840d258408bc839db482d3878294f8824f47
  | 6, 12 => 0x9d7b219d45ad9d3f089d2e049d230d9ce75f9cdbd39cdab19cd2169ccd5c9cc4769cb2ef9c68319bfe339bfc779be5b99bc7189bc5e69b7e969b08369ab8369aa12e9a8f6d9a451999cc0e99673198bd1998b3a6987d19978934976c5b97021d96f49396ee1c96e5b396ac4496321a961f1e95fad795d3c695cc3695ca9495c0c195b4c9951b449507fe949fe99427e5938eb79340ba931fdc92c8b6922fc1916b45910e6a90a2b890992a9090429039278ffef38f5d058f29458f218a8eb3b1
  | 6, 13 => 0xa7f80ca7a1f7a71676a70ddea6eaf8a6a2e6a67189a6420ea633c6a5f2c4a5d509a5d389a59defa58546a53e5fa4e18da4573da4208aa41fefa3e1f4a3ae8ca3719ca31a85a2c54fa2c162a2b1a9a243aea2410fa1fc05a1ef29a1db6fa16650a15835a0e5b0a0e544a0c7a3a0b17ea05e6ea033c5a02734a004389ffeaf9ffcbc9fdb149fbb889faf169f876b9f74ce9f6cb99f374a9f2ca39edb279ec1149ebb959eb67f9e6fb19e58929e33e69e221b9e1eb29e028c9dff9a9ddce39d9c4d
  | 6, 14 => 0xb3ce55b3b94db3a3b4b374b6b36935b33c76b31bfbb2a6c1b222ebb20d84b1c020b1ad72b14355b13be7b138d3b0f224b0f212b0b53fb0a791b094dfb03f6bb0200faf035aaed23eaecd62aec253aea64fae8f80ae8d8aae477cae37adae245bae15edae0ae6ae02a7ada346ad9ecbad6e52ad67d0ad4a9dad0cd7acf287acf0efac7f47ac3d46ac0993abd00aabbe91aba3edab858aaacb09aa62f8aa1ab0a9bff6a99abca98f03a989d8a97524a95cd0a94b17a94adba88e89a84996a8467a
  | 6, 15 => 0xbda3b7bd715dbd63bfbd4148bd31e7bd2dccbd2620bd252ebcd846bcb612bc66b3bc53cebc4353bc33d5bb7b82bb7a70bb7685bb5de6bb51edbb483cbb306fbae8b4baa7ffba9d0cba67b2ba4966ba2677ba197dba1292b9de34b9ce84b9c765b987e8b986ebb98087b95040b8ed8ab8daf0b8bdb5b83f6fb7c3acb7b21cb7a5d2b7a013b77fddb73f9db6a0bdb68bc1b658c2b623e2b602f5b5fb5cb5a828b4fa24b4d8a6b4d20ab4c47db4a36eb48c96b45f2bb44ac2b424e0b4234db3fb11
  | 6, 16 => 0xca389fc9f5c3c9f097c9cbdec9a07bc99598c98846c94f25c941b4c8e344c8d5aec86fc2c86f6fc86b60c82644c7d232c7c2ebc7be2fc76e7dc74b04c6c73dc6a41cc67bbcc62a0cc60aeec5b738c48835c45fa7c454d1c4490dc43bcfc3fe7cc3aa9dc3a66fc39666c38a9ec2ac1bc2904dc29008c283c6c27152c24eebc1e970c1b8b0c198b2c14065c130b3c11ec2c10d16c10572c0e06bc03e91bff902bf82e5bf0dc5bee9b7bee6bbbe917bbe8fe5be4d48be2ac6be14b2bdc901bdb17e
  | 6, 17 => 0xd8abb0d89c3bd877acd821a6d81cfed80a65d7d8d4d77c98d7589cd715ead6bd13d66fbbd65c69d62ac3d61311d5eda1d5e3e7d5b017d4f22ad4eb0ed4e61cd4e07ed4cb94d4ae8bd4824fd4238ed415b8d3acf7d38b9ad326a1d319f8d2bf14d2afbed16591d15992d15459d11b5bd0e7b1cef54bcebf2acea278ce3ae2ce26c6ce1072cdaa5dcd8cbdcd7a8ecd703acd5f28ccdac4cccb63ccc384ccc150cc6b82cc2ecbcc0ffecbd081cb9e73cb8bbecb8051cb79d3cb4db3ca8ea5ca6b2e
  | 6, 18 => 0xe26794e2551ce206d9e2020fe1de04e17732e141afe106a8e0c88de0bab8e0b063e0abade084e8e083a7e08268e06d7ae0525fe04568dfe796dfc99fdfc578defe34dedd6edeb9e7de3721de08fbde01c1ddfd3cdddbb4dd867add7c1bdce245dcd14edcc8f2dc5220dc45e5dc3436dc251adc1da3dc0291dbcc54dbb1f3dba8c2db7b0fdb63e6db55dadb2e7adb24dedb0261dad932dac6c2dab28adaa02ada89a7da8225da28b7d9f079d9e86ad9afe0d992add97af4d90815d9076cd8cfef
  | 6, 19 => 0xef78cdef543bef2e20ef1682ee97b0ee6e70eded50ede38eed8656ed6ed8ece3e9ecd422ec8f09ec7971ec5845ec4abbec3e5aebd2dbeb4ddceb3f25eb3359eb2e08eacbd5eab553eab06aea9f59ea85edea744eea673aea4e97ea1060e952a3e94f34e93605e8e471e8be56e8bd09e89d33e83a8fe7c6c4e7b105e79ee5e79cdae757f5e73b4ae73624e73222e6fdabe6932de5c2b2e5a14ce5871de5730ae52984e4adf3e44df5e41c8ce33d38e323c8e2b844e29c46e2859ce28367e28320
  | 6, 20 => 0xfecfe4fe5641fe31affe0343fd3321fcddb4fcb5a1fc97c2fc6e79fc649bfc15c7fbeae7fbd9befb32a3fad0c2fab7cffaaa7dfa06b1f990baf94ed6f940aaf90420f88457f88132f828a6f81df6f80896f7f97af7f35ff7d408f7a88bf77424f62655f60f83f5cd4bf5c4e5f55443f4ee0ef4e4d1f4b969f4653bf3d037f39fd3f35396f31a91f2f885f2cfaaf2a4c3f245f9f20986f1a9a7f1676af1585df119c7f0f45ef0eaaef0d4cdf08a7ff01625f00c57f005a8efb7aaef9f4eef938b
  | 6, 21 => 0xfff784fff1deffeddcff9ce3ff666bff5c6f
  | 7, 0 => 0xd9de60d85790d2dd50d109b0ce5c80cbb1b0cb4a10c99a40c542d0c44920c2b140bd5790bae4a0b814e0a836d0a33220a031809f81f09cf86096469093cff0903ce08e1c008bacd083f7c08343507f40007919e078f21072af306ebee06a66d065b5a0643a406108d05f7ea05f77305ee4a05d5ec05d0a005c2c1055d090536af04e21c04c97804bd66045fd10445e20413bc0403b103b6b50375c5036362031f220297df028cb3028ad3024fc4015fe6013d1501248b00f4be007260005d33
  | 7, 1 => 0x1b9a901b4f761b364b1b27fb1af3971ad4d61ab3931a97561a924619eeff19c08619819718dfa518d2ba18a0c41896e81895b31852921802f317a90917a06f178d7c177f631701b917011416385116325f16300a16032715cdea15bdce15aa091582901554591544d9151a3014c0d514a60b149c1914067813c90f13710f1328d51290de125e48121b1112149811eefb11e94011e3c111a5e810ed0410a89f10a5da1070251025050feac20fcd800f6f160ea8020e4c2a0dfcb20dec9c0da19a
  | 7, 2 => 0x29baff29768129410528c73428c48d28aeb6286f9027f1c627c60d27b2cf2752772706a126f30f26afb726a74d2658132638cd2535892535622526b024edd524ce7224a294249d2b24901c2481f123c18f23ab86228387227b8c226b2b22691421cd002172702170c720a4d6209ca22090f2202a691ff7d21fea5f1fc7bc1fba461fb3311fabbb1f8c9b1f80c51f2d0d1ede571ed58c1eab8c1e47811de90f1de5471dbc601dae8d1d66d11d50041c57eb1c33201c2d491bf6f41bee621bd2a7
  | 7, 3 => 0x39bd0b391b133909fd387b2f38669638090637e7ea375ac237094a369e7f360ee335c26234299834298a33c81e33c534339ead32fae832b51e323f98321db931ef8631d5c131384330fab730e7cf30d15f307575305e9c302119301836300ed7300dcc2f66122f34922f1e622efa9a2ef8c92ee55e2ed5e72ed4da2eb7932ea33a2e8eff2e88592e67072d545a2d3dbd2d26162d10e22c673a2c34082c1cb82bd7c72b83422b653a2b003b2af48a2ace4f2a87912a6f4b2a60bd2a4c8b29c5b0
  | 7, 4 => 0x493915492fbb48d0fe48c47f4814b447b094475a114741e54725dd4723ad45ed4645928e456241454ad244f11844d7644490c3445bd34452cf442b1a441e8a43e1a54342de42f8b142df4b42d70942ab0b426daa42668a41eecb41b78a4168a741571741274041235140ee0b40d8d8403f9d4015773fcf703faee43fa9933f63e63e94cb3e86343e5fda3e48553e2a813df6a53db42b3d9d233d2b503d07a03ccddd3ccb453caa643ca0e43c25603c17c83bd4b73b062139fe1239ef2739e368
  | 7, 5 => 0x5aeaaa5ae4775a9c0859f25f59b958591f3d589a8258516157fb0657e3e4576639575d0f575bf7575b2057189357159556bf5956b54256b270569dfb56652a56386b56318955f624549a6b53743e53630252eeec52ecea526b9252177e51fbe551bede51a545516a1451022350fdbc50ea0450a88e50881f5079595039c84fee7c4f595b4f430f4e8b4e4e817f4e3ecd4df9564df06a4d81534d32dc4d309d4c96eb4bc83a4ba75f4b69d64b50924b48984a93df4a4f2c4a4a6e499f4d495bdb
  | 7, 6 => 0x69b96e6982ab69666f69384d692632691c9b68c252689bbd686666681f3b66fa716678996670e3658c42652a6564f400648e65642ca864296663fc3863dc6063b36763aaa86389a56357ef62e5b662e42a62652d61f398619bf4617a3961585a61575c614a2160f36b60c81a60a753609e85608380607ba25ff71f5fe7605fcbeb5f60075f5cd15f2bd35f11545ee85d5ed8bf5e6b935e44315e3df55d99015d489d5d1ccb5ce7d05ce0165cd0e05ccda95bb9aa5ba9355b3b645b26e55b20ed
  | 7, 7 => 0x7b4ba07b25e77ad4c97a6b5c7a060079ea4579b2a8791e3c79161679131d7910b378ffeb78e4e07742587725e976ee2a76ce45766f92753c6d7516dd74ee8d74ca167433b3743037742a6673ff8873cad873c2e2738e6b732c4f73136a72f82972da9d72d4ab728abe725d9270d72b70b98c70a078702c286fd44d6f3cb96ef9836e7d4e6e4fd06e25406e20876de9496dc58e6da15a6d2fc66d16356ccb476cb2906ca6d46c1ab06ba48a6b28416b23946ae5096aaf166a5fae69e54a69dfeb
  | 7, 8 => 0x8bb4fc8a69b28a53ea8a496a8a373f8a21258a1ad08a0b8389fea289b75f89b70a88f0f388e7c788d76c88994f888286882f61882aae873e338723e086fdd386f55586bcf786adb7864f948647af86270785961d85081d8500cc84fe0484e807847cf68453db83ac5883487b82ea8f82c878829fc082850681fced81fa2981c68180fdb6806dfa806c208039f47fbdeb7fb00e7f98c77f69277f65b17f0a4b7ef7067eee8b7ee13f7ea22a7e54a37e43677e17487debc37d54457c7ffc7c0729
  | 7, 9 => 0x9d083c9ca36f9be0089baed99ba2699b963f9b8e589b804c9b61969b5b7b9af0bf9acffd9a6ebf9a071399b3b099af479954999864519855cb9814c197e66e97e21c9788fb97134396e54296953096094195b5ad958663956082948e739481329448f093e6a3939bb4934a41933d5e930f5492a115925945922edc921e82921b2e919d6f9193a590df8390d93890a65390884090351b8fd0178f94918f543a8e43048e25608dcc798d70438d0e668cedc18c952d8c18d38be62a8be0398bdee3
  | 7, 10 => 0xae2bb0ae022badcc7fadab12ad4712ad4638ace793acc0e9acbf80acab3cac7779ac46e6ac00d8ab7a51ab6860ab3c5dab2cb3ab27d4aa72f4aa2d9fa94d78a87ddfa81563a80f0fa79e02a749b2a711d0a658f1a63f60a62834a609a8a5e3b2a5c65ca560e0a55c88a51897a50642a48dbaa478ffa45c42a3eb2aa2e58fa2b4dfa26516a26260a24f5da1b544a14866a0d515a0ccc5a02f16a00fa9a00e0e9fe7d69fa98e9f93b79f60909f35f89f1fac9f0c689e9f0c9e29449d69ad9d269b
  | 7, 11 => 0xbe6b41be5b1abe21e9be1b9dbdf837bdf210bd8680bcbcdcbc490ebc2870bb85c7bb6e10bb1fa3babf84b9e0c7b9db81b9ac9db99884b97ecfb8eeb1b8ea89b7c94ab7906cb760ebb739e3b6d7fab6d69bb6c7f9b666bdb604f5b5ff8db58256b52df6b4c07db46849b46490b4293cb42686b4163cb40a7db3bbb1b3403eb31fb3b2caecb24767b1ea23b1dddab11ecdb0e1e2b0b0d7b07c76b06eafb0601db04f14b035f8b0256ab00097af8324af49b7aef544aef543aeaed7aea0f8ae52d9
  | 7, 12 => 0xcc5a34cbac76cb9ebccb98b0cb1a8fcb09b7caea91ca7aacca36feca053fc973e6c90f4fc8d2f1c8c6dec895efc88f2ac86da7c81f81c7f943c7cbd7c777b8c76c2fc74ceac74a1fc73c57c6f8ddc6f0f7c6d674c686bac64f76c63353c5e798c5cedac52b7ac50224c4f5bec46024c3dbf7c3cfa0c392f6c3606ac34556c3219cc31aeac2f128c24ac5c2031cc1f1d1c1aff7c17695c15fcbc103c1c0f8b9c0f5b8c0bf40c08586c05f6dc01a00bfe890bf9dfdbf90ecbf121cbea0e6be86a9
  | 7, 13 => 0xdc2b2edc2614dc15bddbf07ddbeec8dbbb1ddb4fa5db2019da8aaada8a09da780dd96266d92117d83db5d778b0d6c0c8d697afd692d8d634a0d62360d5c2f1d53b30d50933d4ef6ad4cb94d404e0d3e823d3e41fd3c166d3bcdbd3b84ad3b301d3a476d2f068d2e2a5d2d872d2c94cd2ae0ed28b01d24b98d24432d1e36cd1bb8ed19be3d19824d0c521d0c510d0b226d09ba9d07b43d04417cf5db7cf52a4cecad5cdaa5dcd897fcd1c4accfc98ccdec4ccb568ccae25cc9994cc834dcc71bb
  | 7, 14 => 0xe9ffc0e98886e92b6ee927eee91c7ae903bae8cde2e8bd24e8b11fe85a7ee82188e7bdd7e7ac89e76d57e763d1e6c401e6703de65b3fe605eae5a0a4e50d12e4fa1de4dbfbe4c229e4a2afe455afe3fc9ae3d713e39e92e348ace325d3e2dcc8e2dc54e2c537e2a991e2a660e271eee2529ce121ace116c0e0dd24e095dfe09280e08f82e055a2e04beee0475be04290dfec6adfbb6bdfb81ddf308ede9892de5cbbde18eaddf75ddde1ffddc19fdd9b16dd8687dcd66edca186dc8b5bdc4a72
  | 7, 15 => 0xf8e5a9f8ca61f8b388f85accf79cc4f733daf6cc8ef64871f609b9f5cc65f5c3e9f56c03f568a6f4ff2bf4df03f4c249f49d35f43c9ff41d39f3ea2af3e6d1f3b4e8f346c5f30bf5f2fe90f2a7f0f2846ff27644f22d4df1eff0f1de89f1bf06f0b6f2f0aadff026f2f0170cf0045eefa059ef6b02ef2e20eed5bceea9e0eea419ee66cbee1833edf638edda7aedc6abedbf04ed9174ed5a65ece330ec2765ec182bebbff8ebaf2eeb84afeb8390eb70d9eb66f1eb4154eb0f66eaf9abea47f8
  | 7, 16 => 0xff734fff6881ff682eff433cff2b10fe9ad6fe7ecbfde11afd9990fd31fbfcc8dbfc8ffcfc7cacfc3a1cfb1afcfb0b61fafd26fac6a6fa7249fa71a1fa6f02fa442bfa1d68
  | 8, 0 => 0x351a77314da93002912fa8e22f362c2edc2e2d8d1f2d3fff2c4ba92bd36129938529201c27474127089f26722e2580fb257f69252fc423599522df9321dd3420bc201f031e1ee5f91d45f71c6bb21be0d51b118e1938b3184ba217c87b173af1172fa816798a160bee14a0af12d88611b40a10b4f110122a0f35370dde610c633c0c18900c05860a87240997f9082afa08177906f82d068fc4068c8b051f5205122004750e03ef60037f75037797034d1b02e35502962a021685010d7c004fd6
  | 8, 1 => 0x624c80622fb061ab736152db60d87f608b226073a55f3c9a5cdcbc5cca885cca385c08be5bd2565af15d5ac53f59d3ef57bc7255b46255766851f79651ed8f511c5e51041d50f1a65049be4f526b4f4f564eeca04e8e7c4ac7d94a35c049de1c49d023493b5548148c46e71f464840463bb144098143a6a243005242f58f419b0141253940318040260c3fb8ef3e92343e5d8b3e57703dccd23da2e63be3dd3b2f123adbed3a36a73a2fb739980b3887b238648737479336703535c262357504
  | 8, 2 => 0x98e63c98b171976d0c9692c79501a8941f8d93c34c93b2e79300539177688e03e58dbf058a30818972e98949db8916b887d7f087782087710087189286e66786c9dc84ae3982eccd82b76080bd948056e97fd2637fac5e7f87507eb7127e9c4f7cc3747bb2c479ed88789477789424777ed176cc11764fc675a5f674ec4574526f73853771b41671ac5c70f61d6ff88d6eefdf6edea06cbf1e6c5e196bcee66ba23a6a7a0d6a469c69f60b66b64a66865b66692a6484bc6425a163d27c63c2f0
  | 8, 3 => 0xc10fb6c08607c04178c00f92bf78cdbf54d2be76c8be689dbe1d0ebcb9dbbbab09bb5b38babcceb9fdaeb93f23b8d589b8310fb6c504b6c334b61992b5a306b2aec7b235f3b221a5b17d96b12ddcb0a7fcb0974aaf5022af3b05aecf21ae280bacf414ab3b71aa2281a832a4a7f732a7baf5a741d7a68050a671baa58a7da4390aa42080a2f1a6a2f005a1daaca0eae39ff7399f62d29f36119e52a69dfa689df91b9dade79cfffe9cef549cd0469c36709be19e9baf7d9b85bb9b69389923c8
  | 8, 4 => 0xfa221bf999f0f946b3f8c4bdf87dfdf43a03f3fe18f3e5f9f3754ef0f54becae11ec57d0ec3f60ebdb2beba58aeb4ad0ead0b0e85e36e82579e75136e546a6e47f3be4649ce2a323e1acd9e15bcfe10c89df9cd9df2e6add16eddcdf5ddcb59bdb691adb4f53d9ba57d9903fd88bfdd84686d7fc3bd7defbd7257fd60c0cd480ded26961d24b33d1e153d162b2d11fdccfa90ecd6360cc87d8cb4be3cb4374cad13bca4e6cc969c6c965bec8992ac86f05c75249c67250c4d355c3ecafc1da4c
  | 8, 5 => 0xffe03cff3b5cfe22dafe1012fda745fd13e2fb28e3fae44cfadfd9fa38e1
  | 9, 0 => 0xf5ef6aeed1ecead852e32201d99f9bd41d53bf67a7a073379e5bba9264a98dcca585317c7e4b487b427b7272a959f63e52bc354a8ea848b5cd37949327fb17009cf6
  | 10, 0 => 0xc1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0x149547
  | 4, 0 => 0xf8fd25edac72d6b591d45f50ca5977c5b57fc4bbc9bcfa3db1d64caf3ab7addd7d99d78a9223308e46388bb96888f199839cc464de7354173453d3d44e4a413ac06d3815eb14847e
  | 5, 0 => 0x6e0ad76cb5b36c4a4d69c91765d34e65d10664326b63a26b6337b961098d60a0985ec5585cb3735b93b05b20a757fc36540bee520e265178e1511ca24fa4d94fa0ef4c593e484169473cab46a2df465b92456bd1455c80438b2b4328a7426357414f973bfba038d6373866333673a62f43cb2e4bf92e24be26c7f6264d80247bc3242dea2405a021792e1d82001ce269186e8017834f0f65080c710a0bcb1609aaeb08a9a407da6807d87c079ddd06f19b04c6460399f4026093024da3012496
  | 5, 1 => 0xdb166ad9ba17d56c17d41e26d18d53d08da4d087f3d048d1d02512cd74f9cce838ccc80ccc6732c9e091c9191bc89c65c538d7c30773c0e078c0e06bbdee90bdad2dbbd9beb94f6bb83f34b5b032b37f90b36e6faf09fdaeb768aeb68fabbfbaa65b52a60a1c9fbb649deb5a9cd0999cb2b59ab83696cde596cc2495116693231b906bf88eb3b18c07638ae2658976de890871877636856f0d855d0a832e09813c1080c50e7cb6ab7b1e7179116775d0dd7584bb72e926728f0a70a66c6fa581
  | 5, 2 => 0xfd2bbdfcaf46fc11ecf90920f226b6f1f7aef1f3e9eebd6fee8cf7ee6e70ee24c6ebd2dbe90385e8df96e80544e757f5e2929be28098df99ffdd32e4dc62fb
  | 6, 0 => 0x110e4b10c69810990210136e0f5a8a0f46a50f35370ef2ce0ef00a0ecfdc0ebf330e72f00e56130e4d010e4c2a0e21940dcdc30dbca80d0c460d08780bfc340baaa00b3f2f0b208e0a85350a7eaf0a483308efcd08310307efc407eb7307e8d4079c1c0783ad075a2d072af306a0bf066c4c06232406181e05bc6905b58e056c9d0563b404cb4704b5ff04702c045fd104013403cda903c08c03a52a02b15e0281a202243002176701d99201b3d8018d27016c13011a4100f83a00de0a009d63
  | 6, 1 => 0x24e38e24dfad24ce722372e423026b22d33922870e226865217270210ea420dc2120ba2c20564d20333f1fd8851fc77d1f8c9b1f87481efd191e491a1e15eb1defe11da0f91d34791d2dd91d15471c87981c3eb11c16641b86861b71cc1b58331b468e1ae7d81ad1b71a96091a535c193cc619240d18a6331874dc184e8117cb8a1751501700d016f4b4166827165d5f16105b1609f715eed915d7f315b09d151fc3150e3214ea0a14df4b144b4912a1761216c11193611147bd113bbd11326c
  | 6, 2 => 0x38c38d38aefc386dc938421638314738241f37bbab3797053792c13783d937526f364d80360ee3357504352d4934e5fc34e40e34ca27341cbf33ee1833b6c1337e3b334845331e7f32e11a32817c31d58b31c2d8319b5a318f0a3154f43116b531148e3079d82fa15f2f86062f3a442f167d2d49ff2d37132d27d62d27c82cb23d2c831f2c813e2c00e42b34442b0c5329dfe029b2472944ad2917ab28e3dc28b07c28aeb6288ef12888542841412830f8281bce27ef6a27db652696732629fe
  | 6, 3 => 0x4a41394a14c849092e48c91048b8e04898d7483edc47b48a47b15b473cab463cfc45bc0145201d45155544f9c343c9f54384294378ef431e1342cae242bfa142b0b3427c1742587e42552b42472e42138341d8804109b440e74f40df4440d508409d3a405a29404111403f9d3fa66a3f553c3ebf683e83843e0b5b3dfc763da0853d90053d71863d71033d15693d0f9b3cbccf3c63993c4cc43bedf53b5f903b2acb3b0f4f3b07803acefe3a851e3a16363a10653a0dc939ef27390aa23901ef
  | 6, 4 => 0x61189960fd37602f395fe7605f8c335f5a675f30275f2bd35f261c5ef95a5ed3025eced95da4dd5cfd575c88515c69565c5f495c3b8f5c2fdb5b81c05a341f59a9f1598856595d49593c2458d3c5586fb5584fdc58141b57e68657cd3457725c56e5f5567b8556335755d1e655c42255c32354384353d22153a6c15312e852fa4f52eeec52dbc3526e66523c1251b84e5191975190ee515ab5513c1c51127050a88e50a22b5025d54f39864e587d4dd1914dcaca4d5bab4c9eb94bbae54b6bb4
  | 6, 5 => 0x74da6b74d2397488237477357426af73bfd573bf8873154c730a9972f1ea72bd487241ce720df771cd17716228714e027135927097546ff9836efff96e69796e66586e06ec6dfdc16dfbd56dc0486d80956d28956cc67e6cb41d6ca8ec6c9c346c29406b9c116b60ac6b18bc6ae5096ae41d69925b69097668ff0c68e92f68d0ef6817ad67835c671d1e66e35166e18766790a6621666607a4654d8b64a4c4648e656393c86372a463036d62ad6f621f8261ba74619fa0619bcd617f0a616ee1
  | 6, 6 => 0x8ee6828ea4878e73d98e6ec28e1aa58dacc78d62ac8bddb58b777d8b13008a57628a53ea8a0057890268883ad687d63986574e86417586382685d46985bd6f8500cc82c878823dbf821b2e80e25d809c51800a6e7f96bd7f89377f67b57f4d917ec5f17ebfb07e66b17e40587d96257d3d387cc5bd7cb0cc7c1c1f7bfce37b47ee7ab6da7aaaca7a708f79c9a479ace879161678ba9578afd877d5387780027741b1773a1076eadd76d95476c6e17698a6768d51768138759a5a7575277516dd
  | 6, 7 => 0xa4d6a2a4a023a45996a452daa3e4f4a3bb6aa37060a2acf4a1daaca10a8ea037a3a01a119fb2989faded9fa4279f92f09f81af9f3cb99ef9ae9ea2d89e6e5c9cb68d9caf529c9a339c66ff9bfcf59b54839b03de9a7e2b9a6ebf9a58839a40c199df1e99cda699b1189955199904d498cadc988e5d976e439740cc9735109609419527c294cdfe94a3b89496e59447d993c06293792e9347da931a0692e0bf92382391cf1a91bf5c912a3890978390843e90768c906e778fa3a38f39c28f33ee
  | 6, 8 => 0xbb1ccfbaf471bae0abba3fc2b9b72cb952f3b91be3b90552b8e9a8b8ae60b8a794b89c61b81184b767f8b719c8b6ca3ab60781b4ef68b4dd80b3d122b3bdfbb36ba0b361d5b3032bb2a2bbb24767b1cf16b1a741b19b46b144f2b07c76b05472b0043db00167afb0bcaf85d8af82d7af550eaf272eaefafbae451dadd69dad3e90ad35bdad0e46ac6febabf647abe02aabbaeaab6a7eab156caaa2fbaa819daa5517a8ff51a8b2daa86a2aa7c538a72d21a6d808a6613ba5d302a55c88a4f190
  | 6, 9 => 0xd5c8a6d57238d4bce3d47df5d44a51d431f6d3b301d34032d2f550d2a5c7d24cd4d249cbd1cf38d1c490d1bd5ed1a5b3d09f54d002e1cff879cfb510cefa2bcea0e4ce8259ce4938ccf319ccb33ecc9485cc260fcb7e4fcb315dcaf99fcaef96ca943bca69c0ca00f9c9c421c9791ac96ca1c880bec82291c7e223c7b1a6c79dacc6c11dc67c40c6483dc5afc0c5a095c59a29c56db3c3cfa0c34556c2f185c2a1a6c1021dbf4775bf44a1beca18be0abebd4a04bd0789bc4ac9bbe2adbb389b
  | 6, 10 => 0xeb0f66ead637eab952eaabefea3d21e9caede99ed4e978cbe92b97e8dd38e8bcf5e8b11fe8af3be83d2ee824e7e810f3e80346e7c77de785c3e6666fe6184de60ecbe5c37ee594f7e54a13e481a0e44568e436fee3c953e3c2b4e36b8de34be3e33e76e25c2ce11a60e0b918e09a39e07ad8e04beee032a9df634adf5398debf67dea247de646ede5768dd77f2dd4fe6dd3f11dcf842dca023dc998bdb89aedb34efdaa66ada8a38da55fbd9fdc8d92117d87e2fd7c08bd75fc1d6ffe5d6a846
  | 6, 11 => 0xfc8e79fc60a9fc45c6fc2951fbf1e8fbf0dbfba618fb9f1dfb58b4fb39adfb155cfa92a1fa7a5ffa58bef9ee18f9a3e0f984adf922a7f91df4f8c5e0f7f8aff7ab2bf6e971f66933f5c3e9f56cddf539f8f535f1f4dc46f489d0f46d01f44933f42c2cf40731f3f252f3dfd4f3bd3bf3a885f3a36cf34a1ef29ce4f258eef24851f18bbdf17cfef11442f0df36f0c198f0aadff09fe7f09409f038cceff64befea9aef38a5ef343deec0e6ecdcb0ec8499ec1b15eb99b4eb6e50eb5835eb2278
  | 6, 12 => 0xffd944ff8370ff4b45ff433cfe43bafe1c9cfdcceffd9996fd754bfd4fd3fd3340fd327ffcd2a5
  | 7, 0 => 0x9b67109945f098afc0980090979bc092d87090b3d08ed1a08b0c6089f10087ac1082f02082658081def07ff79071ca0071b9c0702d00687820685eb0654e9065364064b0d063a620590c4058ccf057bbf0559af05592e0541160529b204291f03ff1503f92c03f0c303e65a03c65f0397d803540c03241b032182031e4d02d5a40295460269220260b902398e0219620216850211a201ea060178bb01755601459a011a6d010dbf00cd8000c56600a1a5007491004fd6003b7300345e000d33
  | 7, 1 => 0x11ac70119bd1119a191174cf116d15116133115a71114e8f11327f112bf410fcdd10f9b610774d10747a10517a10136e10055b0fdd630fd2430fb0120faba00fa4e10f5cfa0f36df0f31ef0f27620f01190f008e0eb01d0e86320e5ca10e587f0e492d0e48500e45c20e21580dc6fa0d8d6d0d3edd0cea4d0ce46f0cde600cc9760cc9530cc5e00ca4c40c8a900c7ae60c50770c398b0c16480c14e00bb9760b15360ab4780a72b90a676c0a539c0a48ea0a2e090a242a0a03790a032709b923
  | 7, 2 => 0x1a6cd11a19d61a0a8619b76419ab0c198946193a7118dd7f18bfef18bfd118bd9318b2b618682d184ab617bdcb17bcd017a3be1795b117943a178a3417732a1761f8174f32172cc6171195170bc516dbc416bb7d169d491694c516489915d72015b0e4158f79158f46156990155889153dc315321d1528e615154914cc8714a62814826d1462fb1458e214353514340e142ac914297114092814031d13fc501377ca135213131c6113022212de9912bf5912b6f011ec4911e21611d35411cf34
  | 7, 3 => 0x2359952353a9232a1e231d8f23137a22ad8622710f22002221a4c6217f2c21622b2153df20e6cb2093c820581920287a1fdd661f9ed91f8d851f61c91f5a0f1f2dfb1f01a01ed65a1ecb201eb7801e8d1e1e7dcd1e5ff11e5a631e48b91e43e31e24311df19a1d9ee81d9df11d7b9b1d304c1d2a431d135e1d0d121cf6461cd5ea1cc9581cbc1f1cb3d91ca0031c9d921c86351c73d11c5d181c01a31bcf471bb8d81b6e7a1b394e1b1d871b06a21aedd51abdf91aaeb01a95241a7bf71a6f43
  | 7, 4 => 0x2d33902d11162d0a102cd1e02cc92f2cb4752c8ba32c4ba92c47132c31342c083f2b9f882b705a2af49b2a71272a5e812a42d42a34b12a006029fe0429fd5429d6b129ba4029442128d3ed28cfb628caa528b95f288b6c282b5728086d27fb1727c4f427a9b72768b3274d8c274bf32727852717bd26e80e26dc1426b45e26a7b72648e226422a2641d7261fd62609d825e0a625ce58257ecf25438b252fc42529e1252178251f392512d125060b24d4e22469012465be240659236dc9235b27
  | 7, 5 => 0x362f9035efda35d1613597e3358013357f2a352e95352b7e351eb3351e7a34e5fc34be4a34941a34881d34778f3418133414d9340f4e33ddfc33d3dd338d5d338405336a6c33351c32fdc132d05c32930232379d31f83d31f80d31e27731a512319fcf31988a3175e0316ab731534e30e2d930df8f30ce2230bf1930a8f5309a803075902fe4d72fdcec2fdaad2fd42c2f2d3f2f2b792edf852ed9aa2ed9742e9c452e95582e6b472e17f92e049c2df4282df22c2de5a32dda752d90a52d8016
  | 7, 6 => 0x3e4da53e4c573e34b93e1b483d7f1f3d79f03d55833d54783d31383d2b303d24343d15163cd6933ca0613c926b3c67303c34fb3c1e783c07333bd9973bce023bb1983b95193b75223b605c3b492f3b20bd3a42ea3a3ff23a25b739e91f39d04a39c39939ac663992f63987b5394845393c8c39292c38ea9c38da2e38c8ab38bcb638b434386d973820c837eaf937d33b37c5e737879a376248373c06373939370bcb37060e36c46b36970d3683fc36818a365fae3656bf365380364f0636469d
  | 7, 7 => 0x47cd2647a04b4782da4761d7475a7b46d7e946d17b46890e465f24463b4345fbd845db5a45b4dc45a8e945347344f67044ee1d44c45944973d4457d244407a443e6143e13943b82743a6a243979f438581437d1843683943361343092542faa442b25f42af5b42a01c429ce54261f9423b6341fb4941d71c41cd40419b654170ff416a514163d44127de41212b410e1940b6f940b21740997b405eb04031804030e4401b814009e53f755d3f74983f58963f1a573f118e3e97643e72d83e54c0
  | 7, 8 => 0x51df9851ce3351c4cd51c27551a92c5183d551689a51344d50eea2509f595099bd5079345063c550610b50592a50233e4fc4894f885f4f4f564efbbe4ee0fa4eb8c54eb5f84ea3104e95f44e94594e91e24e8e3a4e55874e33a94e11614de1464daade4da4ec4d90554d8a5c4d88564d475f4d3a2d4c8f1d4c85cd4c7af04c00594bbde14baecf4b78ca4b421b4b040a4aef1c4ae6b84ac7d94aa3964a8ea84a88b649e42349e34549d3fd49a0fc497b9f493065488ef34884184868674861e9
  | 7, 9 => 0x5ab6b35aa1c75a66cd5a63ed5a41ad59d9a359c62f59c24a59aa3459a55259898f590eee58e94158c49e589f77587c7b5878bc585ee358235d5813cb57ed7b57eb5d57eb0657d53e578c6c5782425771e457219e5716a556e1b756857756730156023155fe2955d7ae5576025571db5568a8552a4654df9954bc1554b33a54a62f5487995465d1542e03542b6e540a6654083853d7dd538373536f0a532c0b52db5c52b107529b6c528f355287d45281cd526aee520a2451f76a51f6ac51f2e9
  | 7, 10 => 0x6452de644b316425a163fa7063c84563c09163bcb063b9e863b203638bb963824263624462ebad629fa6629b6a628b4e62684e6248e1624078622fb06223ca61f34a61c60d61a3cd6191e1612559611855610c0560c86760b1095fd50d5fceab5fcdb85f72a45f5ee85f4e555f40c25ee8db5ee8545eba505e76a25e727a5e2b5e5e20f25dd0385da1b25d7ac25d455b5d1de35d0b255ce8b85ce2705c8ed35c83dd5c7cd45c692e5c27295c146c5bd2565bb2035b9aed5b98565b6b4b5af3d3
  | 7, 11 => 0x6e02f86dbd456d90b06d841b6d5bcf6d58226d54736d38a76cfcee6cf3f56cc0126cbf1e6cbebd6ca8f96c84796c31646c27596c247b6bc64b6ba4e76b74406b6ce46b69816b4a0a6ae89c6ae5c36a99a16a91f46a8de56a6cac69fe9169f8e869f7f469e38569d37e69b173693c4868c52368641768471568222868066d678802677bb26753e5673fdb673779673772671e4666d1f266918966865b66833c661c5365f09a65cd2265966d658b7b658af664f91764c3e464943064766c6459fe
  | 7, 12 => 0x75a5f675934f758368757d9974f5c574c5cc74a8fc74a7ef74526f73dc3b73bdc573872c736beb72fed672c171729bf872961c7281087272a9725860723b08722f7172144271ac5c71aaeb7196437186e0717e4e715fa0714f8f714726712ee8712e4e712a1a71157e71016b70f7eb70f70c70f3fe70ef8270af1370a52a7076a4706c2f7064bd705d7f705b02704e02704ddb7045ea7040e3702c076fd4636fb2026faf3b6f831d6f5bf46eff7f6ebe3a6eac146e9f106e9e216e87b96e33ba
  | 7, 13 => 0x7e32617e10c27df2787dc5167dbd497db4927d95017d7db07d38bd7d383f7d0efa7cd9177cb0ee7c93987c84007bf78d7be8ae7bddc17bcfe77bcae07bc31b7bb30a7b55b37af69d7aef407adc467ad7037a8fc57a2f7279f68d79a01e7987b27986e9796bb07950a8794529791b2979184e78f12778f11a78b77a78a9f878a26478a18978942478915b787eee787531785d3577568577137176e96c76d98a76870f765e757646dd763c277639887625487605a97605a675ecca75d04a75c81a
  | 7, 14 => 0x86e66786dfc786c548869346868b39864e008643468641138639b085f81585f439859eb5859bd48572be85582185317c8524cf85192484f13484b16c84a011849cd3848e45841e73840ad083b9bf83b8c483622e8354b3832e9e831a248304bd8296b98274aa82556d81ec1281e2f181d748818a9281206e81025e80f6808094ab8076ec8034fc7fec857fe4c77fdf817fdd587fd3847fa32f7f6a027f19987f10657efaae7edb577edaa37ebc8a7eb8b07e94e47e89c77e72fa7e686a7e610c
  | 7, 15 => 0x8fba6c8f9b148f866f8f808e8f65af8f4ee98f17d18f17a98efbd08ef0fe8ed9b78eced08ece4a8eba3c8e873d8e792e8e4f6b8e2da38e17f88dff5c8deb0a8d7eca8d79738d6cd28d5f168d4a8c8d36ca8d00d98cb99c8c845e8c54d58c46068c2cba8c1ce38bb0ff8babc38b9a468b67488b42a28b1c088b029b8afc508ae6d88ac00b8abec48a005e89c7ce89a6c989a33b89824d88fd0688e98588c375887407886caa88644187dcfe87c78087b482877820874922873df28711ef870901
  | 7, 16 => 0x98b787987e639859909858d897ede497cf869786c79785c597599297521797452897194396f28296df7196b93096b87e96b32f9688bc967bcb966bb196594f9609ae96014595f90895ac089562f895392f950c4194fee994ee9e94e62694ca2e94b16694a001947caa94486a9437fd943749942218941f8d93f53d93d8ed93d08493c34c93bd8d93b33493a2b792ffdf92b56592b3a092875a9260df92201991b2919184d1916a659151a090e41d90c8549054159050d6902b2e8fe09f8fd2f0
  | 7, 17 => 0xa18ccca174c6a1420ea12110a0fd3ca0fc48a0edc5a0a4dda08b7fa07d65a033dba0316fa0108fa0042b9f6a6e9f602e9f52c89f3b959eee299ecc9c9ec11a9eb9e49eb4a69ea6769e69769e05b09dfecf9dfa689db0e79d68b29d67e59d48b19d0d819cf1709ccda59c9eac9c39d49c36709c27499c10329bb48b9b98959b7af49b74109b4a7b9afeec9af7d09ae8659ad7139a1b2d9a0a1999ed1399db1199cecf99937d99652899648f99533d990b7899097498fe3898ea1498ce0e98b9ed
  | 7, 18 => 0xa881c0a86fbba82552a7d1e6a7cfcea7c09ba7b319a7b1f4a7ace5a79a7da770b8a768f7a7684fa75882a747a3a72c0aa6fa3ba6f466a6d097a6a892a6a11fa698b6a692b1a68761a65dc3a64d30a6479ca61681a6077aa6072fa5e6a6a59c00a59122a57d97a57b08a577baa5626ca53bdaa4ef1ba4ecfca4be0ca44646a43976a43007a40e7ba3d4daa3b69ca3a179a39873a372cfa304a0a2f1a6a2da9ea2c84ea2be5aa2b761a29333a2691ba2404ba23161a22e50a1daaca1bae8a1b533
  | 7, 19 => 0xb11575b11553b0faceb0ef4eb05465aff596afe614afc438afa0aeafa037af9bbbaf969aaf6ecdaf3b05af2d11af28a7af0dbcaeafccaea7f3ae96e0ae91efae8986ae85d0ae4e22ae4490ae23a4ae0b00adfd89addf2fadde0aaddb42add3aaad9f5fad9b8bad6e67ad51bcad12f3ad0207accfe8aca6b3aca3dfac8aecac8943ac70c7ac4067abfcf8abf109abbdc5abbb77ab8e89ab696eab5936ab54f8ab0f40aab100aaae11aa9d46aa3ea9aa0fefa9dba7a9d964a99a2da98699a8d696
  | 7, 20 => 0xba77caba478dba2f9bba1795ba11cbba0789b9f467b9ccfab9c13bb9b339b99779b96527b89ca6b88b46b834d7b802c4b7a89ab77e90b76c7fb6fefcb6eb9ab6d82bb6b393b6abddb668b4b65befb65625b655a5b62f8db612afb60308b5f237b5ecb6b5de35b5d8dcb5b840b5b45eb5868cb56ddbb550d3b519a8b5154bb4fce1b4f70db4d9d9b4984db43425b3e586b3b360b394f7b30bcab2edeab2cd05b29604b2781bb25e8fb1f1c8b1cab4b17dbbb17bcfb1631bb15464b1449cb13e7d
  | 7, 21 => 0xc33239c314ddc2cc66c2bb14c2a587c24e62c22884c227fcc21278c1d5eec1bb6fc1bad4c1b929c1715cc16430c15cd3c14a78c14837c0ebd6c0d08ac0b715c08607c07b0ec061eabff110bfe883bfd7aabfca8cbf8501bf1990bedc28bec325bec015be6911be62a4be549ebe4283bdf217bdee67bdb770bd775cbd4d0bbd1bfcbd027bbce2eabcc41dbcc22fbcbd7bbcb681bca9c3bc7eb7bc1b77bc130ebbddc1bbd37bbb5ed4bb4a76bb3e46bb241cbb1c18bb153dbaf7efbad392ba9f04
  | 7, 22 => 0xcb1e45cb075acb00e4caff9bcaf3aacadef5cad220cad13bcaaeb9ca6485ca49f9ca1965ca1083c9da40c9c6bec9829cc975c4c965bec9213ec8f47bc8ec12c8dca6c8bf2dc88768c87b79c85cbfc7fa97c7e494c7d0f3c7c3efc74b66c74ae1c72d53c70b19c7089fc6f8e1c6e666c6c1cec6a29ec67952c632e7c5f955c5eafbc58a48c555eec5459ec51437c50bcec50757c4e8a4c4c807c4bf4dc4a36dc46e0ac43314c42bc6c423bbc3fe3fc3fd0ec3f0afc3ea7fc3e21dc37b39c347d6
  | 7, 23 => 0xd58360d579e7d5314cd52af0d4f4f4d4e243d4caa0d47b18d45e45d41fe1d412aad3f9a4d3f906d3c816d30a4ad2f99cd2dd77d2c822d2856ad23fbad2080fd162b2d14d3bd10ad8d10748d0f8b1d0a906d09b9bd0809ad05b64d0439dd01883cff0c7cfeaf1cfc34acf2663cee38eced00ace8e23ce8154ce69d3ce47dece42ecce3ad0cdda4acdd51ecdb893cd91b6cd50eccd2bbecca9e7cc9a23cc7abacc15e0cc0c62cbd865cbc8ddcb8ae6cb7139cb6cf7cb4ca3cb4374cb3ddccb2811
  | 7, 24 => 0xddb044dda8cedd835fdd5651dd31b4dcb59bdc8e31dc4c59dc17acdc114fdc0c90dc037adbcff3dbaaf1db9246db6db2db310cdb2105da8923da61ccda5351da224cda0e75d9fe01d9fbadd9f95cd9eda7d9a7cfd981e4d941a5d93cf1d92f93d929bed8a609d89090d88c92d84b8ad835bfd83195d83194d80ac1d7faf0d7e30fd7d9e8d7abdfd7a1d1d78646d772dcd75046d74c09d705abd703f9d6d313d6d24dd6aca8d67bced6662ed65d9cd654d4d64c6bd62891d5e087d5dd0fd5ad27
  | 7, 25 => 0xe5d65be5c502e59097e5882ee580d1e57a03e53a41e52c4fe4f546e4e67ce49bd6e4732ce46d0fe43599e4294ae41de8e3cc62e3bdf5e37cdae33f32e312b1e2f4bde2e5f8e2ad14e2a323e2937fe20ef8e20130e1f3fee1a08de19bd5e1879ee12bd6e10903e0f75be0de26e04b01e04906e02b73e023ffe01146dff239dfecd4dfe6efdfc533df8a27df5eeedf3facdf3f59def904def863dee0c7dedc73dea746de7689de6d40de5ed4de17e8de1510de099eddea58dde1c4ddcddfddbf48
  | 7, 26 => 0xeea425ee945fee7845ee731cee523bee42d3ee2f85ee2419eddf33edd3bfedc178edbee3edad55ed4937ed1064ed016becd4bceca52dec93f8ec7c10ec639eec6176ec5f2cec3f60ec327aec1715eb5767eb2bc2eb2549eaf5c3ead852ea9d45ea8468ea6ae6ea23f3ea0417e9c549e98d02e97206e96c33e92c38e91ff6e91191e8e764e8dcc5e8c6b7e8bc05e8ab93e846a9e81c12e7c00be76902e76024e72ec4e720f8e6cc97e6c1e6e6bf57e6b85fe63565e62d82e60f58e604b2e5f212
  | 7, 27 => 0xf78bcff7890bf76408f744f7f6eaa8f6d4c0f6ba74f66606f66385f626edf61a91f5d517f549d6f53318f52d80f525a3f4dc61f4d37bf4cbc3f4bc78f4bbddf47de6f47604f45027f41ccff3e964f3c8aff3c2abf37dfaf33a11f30d2bf2f9b8f285c2f27b48f2285ef2045df1dc50f1caaef1b84ff189a3f1828df1706cf15455f15284f0c2def0bba2f09f8bf082fcf06feff0609df05f7af051a2f04727efae25ef991def806bef77bdef58b8ef136aeeece4eed2eceed1eceec641eea98f
  | 7, 28 => 0xffa549ff9d63ff89edff6ff6ff6d34ff6587ff654bff6134ff6055ff57ecff54d8ff47a1ff2bd0ff0d70fef100fec4eafe7037fe3ccdfe3b49fe30d2fe25d7fde6bdfdae6dfd9f9dfd9dfefd0b48fcfd09fcdcaffcb1ecfc4cfcfc4246fc3c2ffc3819fbfe6cfbeb0bfbd9f6fb46adfb41cdfb28e3fb10c6fa90b1fa8119fa2bc2fa27d5fa1840f9e040f9b821f9aa26f9a9f2f949f5f92f4cf8d88af8c4bdf8c2b3f8c1d3f8bef5f864e9f85757f833a1f8306bf81a96f7e373f7dfecf7cb08
  | 7, 29 => 0xfffb69fffb06ffde39ffdb4effc1b1
  | 8, 0 => 0x1581d9154f0d152f3a14db5514c8331476711401f513f7c613f30113027a122f7b12092911f22111e9b81187b310e07610ce9910c19510a4ff103e19100d5a0f9ed70f76f80f73920f5fc20ee7e20e68d90e5e050e228b0de1b80d71250b600c0ad7ef0a41610a34420a33670a1c8f09184808a043085614081cf407a3f1078f8a06c49906c43a061ea406181005a95d05908d056adc04dde104dcf504d5fc045c7a03b07902fe1002caa002903a01e14001b64500cc2d00b96a00b1010069e8
  | 8, 1 => 0x2a73122a725a29c94c296d1b28f02e28ea7a28a8ad28804f27ee0d27b6c527ae5c277086270e30266fab25c92325bb482597ab25709f24d1282447042442eb2354dc22cc2d22823a225a3f22065422009721464621342920d78e2079f220205c2017b71feed71f5b421e003a1dff0c1dea361d96c21d45c01d09391d08e21d00d01cf2821bee391bda181a211e19d39f19cce519302119213d1918b918dd2c18d6e3188f44188d8f184fef173fde166bf1163872161c0815ebbb15e35215bd66
  | 8, 2 => 0x4314f542eb9441b0e6417f3f412e1141184b40fcba40fac4409b2640370f40125c3fed653f82423f63ac3f0c273efb9d3e0de83d16753cbf563c67303c62793bf66b3ba1943b7a583b020339958f3977c03944cd392e7e389b52383e08379c3a37445f371e0d36d81c36a7ac369c3235bc26358f38351fe634bf6a341b4434189e33740732df2f32c8bd32781132012131f3bb31a82e31208a30edf93036722e98eb2e7e772e2af52de5a32d26f02ce4142cc8fd2c3cd82bf8fb2beea62be57a
  | 8, 3 => 0x5c0e935bff455b58085b4fbf5b32b85b2d265afeb95a2fcb59b5595856f0584fb75822c958195257562555ba2755b070553b9e55285054703953c1d353bb8d5258bc51cf4e51b5f8517c535118bb50c6a750b23c5001254f86e14f85384f7e294f5c8e4f54874f14e64f0c7d4e20ea4df15e4de9a84c5cc74c096d4bfa0b4a8ea84a7ac449daa649ce2a49cc8c49a1c148632d47c3294735b64728b046d827461d6e46191b458f284555a24528b44527ab44edd04494bd44431b435d46432fc8
  | 8, 4 => 0x7670d675a6bb737a6672c6067204e171b80471a87771a00e7185c27106137084ef7065096fcf9c6fc7336f46876efd486ebe186eac146e766c6e16db6dcc226d93cf6d45026d1b036d1ac96d155a6ce5cb6cd1d16c6b6f6c405d6ba13c6abfe46a7cd26a49b569bd2c695f9d68a86767c2ba66aea4660d3f65c410658b2264b51e644b31643ae46427da6412d0638b4b62c68162b50a6280f6626d3d623a576239f562135a60eeba60a81b5ea5f95dfa535d8ada5cb1565c7e075c56b65c1a07
  | 8, 5 => 0x8c6c9d8bf6d18bf32e8b046b8a990b8a64f78a1a5389ff6289b4548994d1895896892d8988bb7188a0d0887303874d4e874119873f25873732860cfb85de928585f2844495833d9883070a8277538230138213cc81dcbc81cb0681100d8107a480bcb2808de48033b88006ca7fec857f90a47f11987eef7d7eb5097e7db97e50d67d55157d38bd7c86717c5c2c7b3d987b3ab87af5e37a559479e33179d60479cd9b79605478b27c7879ae7824c877828777408f773a4c770a0476d9e476c768
  | 8, 6 => 0xa25c4aa253e1a138c2a0e4679fd7cf9f86509f56d99f1a029f0b8c9ed5549eb5a49e6f819e6a009e5fda9e37a79d6ed39d41279d23ca9c7f9f9c49859c44dc9b63829b5ac49ad25f9ab8599a6640998c7899840f99023c98bae298abfb9886059868f098395b97cf7095b8e0950ad394d29f94c6a39478ea94425d943fc19420bb938a1b92f28b92c59d92595d924bbf91b97a918e7d90cfb490ce5d90ba87903af69034428ff57a8e792e8e54b08e34cd8df1b88dea528d9c9d8d94e38cdd46
  | 8, 7 => 0xb818a8b7dfe2b78119b73913b70c7bb68179b64e08b618ceb533a0b524ffb4e674b4de0bb4c147b499f8b44a84b3d72fb3c2ecb2ce38b2743bb1ac12b141b7b084d1b04bfdb04710b02ae4b0145aafc56baf714bae8198ae4aa9ae3446ae0758adfcddad6eaeac4b4bac42e2ac1cc9abefdbabef31abe8d1ab84c4ab27c3aa0465a9ec6ca98e34a911f4a871e5a8576fa81983a79f97a750cda7478fa6f599a640a8a57d58a56517a55caea5411da39d1da35987a329a0a2e5e6a2ceeea2a764
  | 8, 8 => 0xcfcdd5cf312bcc21c5cc0760cbb3cacb7823cb6c2ccb39facab7a8caad67ca98edca48eaca3328c8d7a1c8c868c863e5c85a4dc7ba30c7849dc7801ac76d4bc6fe03c6e799c69602c67411c6697ec5f5dbc595c8c56d20c4b23dc45201c3cbe1c343a4c32c37c29c5ac284fac26b60c24f95c21532c0cebac099e6c09285c0605dbf3a08bed9b2bd9119bd5bfdbd02b2bca701bba07ebb30b8b9f75fb9b46cb9acb9b99d7bb97e78b9760fb96263b954a3b927b0b91e99b86585b85af0b81ef7
  | 8, 9 => 0xe55deee5377ae42264e4195ce2f3eee2d9c6e2c1d5e2bc57e257ffe2351ae201dfe11b13e0fc02e0aa74e0aa58df7c06df6464def07cded4c9de855fde6d81de340fdd7ed4dcf9e0dcb0dadc6de2dbf819db895bdb873bdaac39da5124da37fbd9bcd6d99abed8ebcfd8ddd8d8d35ed8cd56d8b2b4d85e88d7b74bd78905d67273d5a8cad55b2dd52f44d4fa89d4b347d464eed45af6d44f52d3c92fd3bdb1d3306cd2d6a2d2d148d2b4e7d260b5d1d2f6d1983ad16286d0b2f8d01b43cffd84
  | 8, 10 => 0xfabd50fa7975fa4a78fa1c96fa139af9e127f99f92f89961f86c73f83c5bf802ddf6c8f6f68528f66380f62800f578c6f566e3f50283f4bc78f4b179f42f0df405c6f3f617f3ea97f39fd2f323c3f31f33f2757ef247c4f21729f1af4ff191e9f056e6efef84efb305efa638eed1ecee3807ede505eda17bed4b39ec9854eb9195eb5780eac91bea4f61ea2992ea13cfe9eb6be98255e940bee93114e8ba68e8788ee82959e7cb06e7c7f2e7c04ee760aae72281e6f003e68176e6790de6619c
  | 8, 11 => 0xffde65ffb00ffee27cfe8baafe730ffdd747fd0e34fcd598fca629fc92fbfc660dfb3722fb2eb9fae6fb
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x52105206
  | 4, 0 => 0xa420a40c0042041b10a8903e2151207c42a240f8854481e9082903621052050021020c0042041b1aa2100621512070020a20d4841481a908290362151207a420a40d4d43080a908290362151207c42a240f4841481a908290362151207
  | 5, 0 => 0xc42a240e004144140082883621512070021020c0041441800a28828014d1020021020c0042041b22a210180108106c40824020031441a9a62900635442000020a20d9543480f2a8690180151107800804054d430808006288300151107002882094d3148032882902800c5106c620a4040041041290829036510d205c818a4000031441800a8883800c5106208804020041441b10a8903d350c2020020a20c004004080082082001481010021020c004144140084083000c5106002882080051041000a8883e2151207002a220e0054441f10829028010c102c8a884060031441800a888380108106002a220e0031441800a8883800c5106
  | 5, 1 => 0x2a220e004144172886902e3440201002a220e0054441c00828836550d203a420a40d88414814008408364544203caa1a4070010080b1a20100800c5106ca1824038c41480800a2082000841040021020c00420418822010080151107002a220e0054441ea282901e5105205002a220e0042041b282090080151107a0a1a406411008032882902d350c202002a220e00314418008208200148101a420a40d8851481400a4080801511070018a20d8810480400a8883800c5106c42a240f9430480722a2101e2105205a6a18405951008069082903000c51060020a20c0054441e9082903001081060021020d8854481f10a8903d350c202
  | 5, 2 => 0x314c4200c828a4039151080f202090080151107002a220e0031441a9082903645442030021020c0041441800840836510d2050020a20d9151080c004208200108106002a220f9151080c00a888380108106
  | 6, 0 => 0x2a220f900088069a86101001411030020020a00100404822010000141100c60824018450480d8a6210153500202c81824040050440b2820900e11512030028820800504400006208110440203c8880406c130080a828610163504203c408240390104800822010161151203c4082404003144171020901e5406202002802020054440f102090080141104002822098d41080400a208206904201002a220e005044129a8010100084104caa184054d43080800a0881000c5105002082099001880800860825450d2030018a20d4d43080b1a201018010c1040020a20b9010480b1262100634402000021a2078c104808006288080144104
  | 6, 1 => 0x282209901048072860900e05042010020820800504413126210000084104c80824000043440c004208262041201c229a40000534400006288363440203ca0824020043440c00a6880000c5106c80824014d43080b2020900e50412010001c2020031441b202090180151107000802058453480800a088162041203a6a184044110080f200310100104104ca9884040043441800a0882000c5106002a220f4d31480b102090180040101002822058c10480328821008015110700004202005104132a20100801511030029a204411008072a20101e55002000020820800400408008608100040101caa004079010480a028010180151107
  | 6, 2 => 0x2882094d31480800a20826114d202002822098831480b2220101e34402010018a20a005044131820901e3504203ca182402001044030003100e4040201c40824058001880708a8901e3041200ca1824039510080b1020901e40c9200a6a184040041441400628830010c1040018a20d8d4108072a609015450d203002002050541080c004208265501203001082090c310808822010100141104c22824079031480800a688100040102c6a084079410480400a2082001411030021a20b4140080800a0881801051050020a20a0050440f1a20100d34c0202c88804020053440b2a621016550c202002a220e0030440482201018010c102
  | 6, 3 => 0xc40824040010440c00a8883800841040029a20595430800004208264041203c808240190104807106290100104104a8a0a40795100803222010163041202ca2084020043040800a088262041202c418a4040031441b202090161500202c22824040054441f2a2010190440201002a220e0043040b20a2900800c5106ca80c404c531080b1820900e4002201c6a084038450480b2062900e00c5202c688040600430413206290100084104001082080031441800a888390440200001882050541080c00a8881e5406202c4082403944108072020900000841040018a20c0054440c00a888380040101208804078d10080708a0901000c5106
  | 6, 4 => 0x2082095141480c006288300151103002082080040040800a6882e4041201002822079540480c000b08080040101c028a4024110080f2820900d350c202002a22060010440e9a861016114d202c80824058831480800a8883e5041201a8a1a4064110080f08a090100105106caa004059510080b2a62101634402020018a20c0041440ea280101e40c1201002a22079010480b00629015350c202002a220f8c10480b0a8010100144104c2a184040031441b2020900e2041202c8102400c531080b1082901e00c5202c608240441100808008208210440200000042039531080b000b100801041040020a20c4110080308a0901e1141203
  | 6, 5 => 0x18a20d84504808822010054500203ca9824058d1008069a8610110440202ca1824020031441b2820900d450d20362988400000184071020901c34c52030018a20d881048072062901611412030029a2040054441c00a088180100106002a220e0030440c8220100801051050018a20d4d31480aa28690180145105c418a405901048069a6010165504201c68804020054441f2a03101e34402000020a2078810480b1a20100e2440200ca880404005344161a62901e2440200ca980404c130080b2220101800c51062088040241100807102090180104104002822099010480c00a208200108106c688040600314418004208261141202
  | 6, 6 => 0xa69924000050440f08a8901d4505203002822098c10480b2820900d34c0200c68804058131080000a088200084104002a220f84534808006288365406203a6a0040590104804002008141504203c408240400310408822010000084104002822080042041b08a6901000c5105a098a4000031440000a288290440202c420a40795018808008288180108106caa004059540480f286090090440202c40824039541080ea282901800c5106c8880406005044131a2010180104104c88804020051040b1a2010165040201a8a1a4060031441800a8082e34402010018a20c004144172a20100d34c0202c80824040054441f2a0310150500202
  | 6, 7 => 0x28820800310408008208265504201ca182403901048080001080d450d203000802059510080b08a690100084104208804058d10080ea2801018684120100282209950188000042082001041040018a20c0031441400a688163041202c88804040043440c00820826550c202ca98040441100806a282901e5504203002082098841480c0003080e20412022088040591100807202010080151107c6a08406003144188220100e5440203c808240595304800006288280151107c40824035140080c008608263440201002182080054441c00a088200151107ca988405001008088220101640c5200a6a18404002104132860900e3440201
  | 6, 8 => 0x2a220f8450480e8280101001511030020a20d9010480b222010180151107002882080021041320a690154505203c420a4074d40080b22201005350c202c68804074d43080800a088265501203208804039510080f1020901e5406203c8180404001004080082082654c4200caa00405954308080062882e1141202002822080031441b1020901534c5202002a22060041441400a8883e20c5202c818a4040040040800a888380151107c2282406001044072020901e00c5202c40824059501880e9a8610100151107a08824019510080800a0881d350c202caa024078d10080400628805350c202002a220e41100800008608110440201
  | 6, 9 => 0x2082084110080000a8881e3440201002822080053440b0062900d350c202ca880404005044128286901800c5105002882080043440c004208262041203c60824054d3148032a801016244020020880406005104129a6010163440202c60824058d10080c008408362105203c2282405881048040062883104402020018a20b8454480ea282901800c5106c22a24060031441400a8881e5500203a0a1a406005104069a8610161141202c229a4040041441b206290000151107002802039541080c008008163504201002822040054441f20a6900e3440203c40824040031441b1a209000010c104c229a4044110080b2a20100e1151203
  | 6, 10 => 0x2882084110080b1020901e1151203002822079530080800628806540620300188204005344000062882e30412000018a20c00314419826010100141103a69804040043441708a8901e5500203001802030140080f282090080151107caa18404004344188220100e3041202a8a0a4064110080b2a8010100151107c420a4074d4308088220100e2041202a0a18404004144170282100d34c52000020a20c00504402828610164041201208804040043440f2a20100654c020200288208c130080800a088200002101c82824059510080c0084083001051060010820988104804006288340040202c80824059110080f2a20101e3440202
  | 6, 11 => 0x2088040200430413286090080104104002822080021041308a690000104104002a22079010480400628836304120220880402005044132a2010100151107c6082403903148080020080d0441200002a2206005004071a20101534c020200282209941048071020901e2105203c828a4034d30080b2a801015350c202a0a004040054440c008288365500202a6a184000031441400628830010c1040021820400504413102090190440203c60824050d31480c0042082534c5200000802040041041000a688000104104c22824058810480a186090100141103800804058d41080ea28290180105106c408240190314803202090165500202
  | 6, 12 => 0x6114d202c2282404001044032062900e40412030018a201953008032060101304c0200ca98240400314406828010162041203
  | 7, 0 => 0x50044004110080b1820900e00062000002c20380214803202090000040102a0a184054131080000a088180006101caa024079530480000a088264041200000802059530480800608808014110400004206000384001c0310061402201c22824000001840b1a2010163041202002822078540080b2a0310050504200c40824040041440f206290063440200c2282407950188010a40900324c4200ca1824020010440f2062901624c4200a8a1a4074d32480000200818010010500200203414008031820900000021020018a20c0053440b20649001044020100282208c5310802820710010440201c280440189008802824290032485200
  | 7, 1 => 0xc6a084039501880b2a2010153485200a0880401894308031262100534c9200c21024000041440d8a2090080100106c229a4058c104800008088180141103002a220789104802a286901800c5102001882040043440c00a6881048062000d0824018c104800002088165500200a6a184058931080000600816244020062988400411008069a6010050485200002822080053440000a688106941200c218240195430802a280101e1002201c228240400058407126210064041202002802021a1048031220100650c5201000242060000840800a8881d350c2020029a2000001840c008688180141100c60824038d10080000a088163440202
  | 7, 2 => 0xc229a4000004840c00a688162440200a8a00406003004080001080e4081200002822019530080800a08810004010060980404c5304807202010063440200a0a184000010440f2a6210000141100002002060050440e186090153504200c810a4019530480300031000010c102c800440395430803202090064081200000802079540480f1aa2100d3504200c22824000043440f1a0110080151103a6a00400c53108032a86100654c0202c29804018450480b1020901e150020060980405843248029a6010110440201c6082401854308029a801006344020182a08407903148032a03101e54062000000c2074d0388031a2010000002101
  | 7, 3 => 0x4205410088032020900504c5200c80824034d1008032a80901e5406200ca80c400001004080020881801511030001c204005044128203100654062030008220600018407204090053485200a088040190314803102090090440200a6a184000054440f0a86101000c51060028220988104804000108180105103c018a4038c1048000080081534c9200000802038453480000a0882654402000018a20c41100804344290010440201c0a184000053440800a8881e24c42000901c402000184048220100b14c4202000822018450480000a6880640c9200c808240000504408002088086900200caa004014d30080000868818380a200
  | 7, 4 => 0xc829a400005044132a03101d45002030d102401941008043482100000401020029a205810188032862900e5500202c829a400c5310802820510003806200002082059410480400a68800014d102000242078d1008000020880e34022010002c2020030440c00a688010440200000042060040040b1a2010180002100c200440190104803122010062041201c40824024110080308a090050402200ca880401881048058260100654c4200861824001a10480000a208200006100c6aa04020000840c006088150440200002802039541080f2a6210000151103c80824018810480000a088262402200001882059531080b1220100654c1200
  | 7, 5 => 0x2882034d3148029a6010165501203c488040190104804008008110440202a090240041100803202090080150101a6804401881048041c0510000140101c68824039531080312209001044020200208205891008000086081640c5200c6a004039501880f2a8210180006103c48804018131080000648800014d102c81024014d018800008008100105103090044000050440f2820900e1141200ca880401905348029a2010000041102c60824019540080aa286901e2041202ca8804014130480308a0900000c0100c22824014d3008000080881e14c0200001822078c1048032a0310021481200000042020031040b18201006150c200
  | 7, 6 => 0x21a207951008032a80100314c42000002c2020031040a824290000105103ca8804040050440f2a2010000141102c8880401941048072a03100000061010018a20c1a5048032820900e54402020000c2034d0288032040900650412010d10a40184534808002008162041201c68804060a0188000062881800061030028220190204800006288360085200a08044000031040800a0881028022000029a20400104403128610060006200c6082401941048040062880801411040018a20d941048072a60900534c9200002822078453480b20209006050c200c21024014d1008028209100000c110300282206c5310800822010190440200
  | 7, 7 => 0xa69924018450480c0003080e50c1201c488040000504410344090000141103a69024018c104804006088064440200002a22060043440c822010000041103070044034d3008031a20100800061016298840000008409924290010440203c608240181410802a282901d34c5200c2a00401881048071020900e2105203c2102401954308000080081e2041201a698a404005044132a03100620c5202c2004401891008031220100000c51060001c2018101880400a08820010d103ca182403905048031286100654c4200000802039501880c0020881b14c4200c48804019541080f08a090000002102c4882401953048080060881e5440203
  | 7, 8 => 0x182206c9214803202090141100200a081c40041100803122010065406200a8a0a40784204800822010180006101c420a4078c1048029a42900534c02000028220189100803020310061141200c6082404005044108220100e50c1201a690a400c53108002401100d04402000029a20400504410008608103802201c000c4021a5348000080881e54c1200c8102400411008072a2010000041103c49804000e008803026210065440203002182040043440f1a201008014d100c6a084020050440b2020900630412020000c2014d0088032a031000010010200218205845348028203100654062020008020412028803086090000006103
  | 7, 9 => 0x2088040789430800006288280100102000822034d300800008608100101103a6a18401410288032a20100604c4200ca982400005044132a20101800c510642882401855008072a0310064440200000822040043040a9a60100635042010018a207901048000001081801041020008220200504408000308180104102c8082405911008071a2010086841200c48804001a214800000908180002103c818a4018d10080000a08820580e201ca9884000a018803128010000104100c68824020004840800a0881e3441201a6992400411008071a82100e550420300082205410088000062881534c52000020820794304807222010000100100
  | 7, 10 => 0xa0902400000184071a2010006900200a68044004110080c0062880e54c02000000c2039543080b2a03100304c0200002002059530480000a0880620412010029a2019110080f1a2010000041102c60824020e0088040062883000c5103a68804018d10080b1a20100504c9200c6a084039530480000a088153440200c6880405902048008220100e550c202002002041a1008000060880d34c5200c4880401903148002c0910080141104a8a0a406411008042c07100e2105203002022078941080308a0900534c9200c4082407903148028201100640c92000029a20412038803000310065500202ca9884040041440f10209010014d102
  | 7, 11 => 0xc6a084034d0088032a20100001511030000c2060040040800a0881654062000020a20790504800822010100104101000042074d02880000800810180220000080204c53108032a20101e40c5201000822014d32480308a690065406200a69804014d028800008608162440200ca9884001a104807128010000150105c408240790104804342090090440200c80824020010040e9a60100001001020029a2040000840c002088180002101c82824040054440c00620815350c200002882080001840b086490000041103070044014d43080b2001100644402000018a2074d008800822010000141102002a22061a2048032a0310064041200
  | 7, 12 => 0x42034d20480000a2080800c5105c40824039510080800a8881800401020000c2020003840c00628836204120100280202003144029a6290061141200c2a0040285104800000308000144101c62824019010480400a088180040101c2aa0403901048070286100000c0102a080c4019540080f2a6010064041200c68804019530480000a68816100220080a004075141480f2a80100304c0200c4880401891008000020880e21052030008020594104807204090000104103002822060001840c00a0080e54c0202609804059110080c2407100e34022010018a2020003840800820810000e101a08804001a10480000a8883e2500200
  | 7, 13 => 0xc229a4019501880000200816114120200082207953108000007081e34402000002c2034132480000a08800694d2000018a20d9110080c006208100100101a6a1840584504802a0a210084806200ca80c40041100800002008110440200c0aa0403902048032a8010004802200a09804014d3148083462900e11412020d2084018831480b2820900e5500200c408240395018800342010006940201ca082402005044102407100800021020d082401903148031220100600c52010000c2034d2048031282100000c4102c408240741410800008008164141200002182040053440a9a86100000c51060d10240195310800006288186904200
  | 7, 14 => 0x420394304804008288185802201ca0824021a50480308a69000014010503004401840088069a6010062041201c68804020050440c008608100041100c808240384008803026210000144104002822001a2148000001080d0441200ca80c406411008032a2010002806200002a220600314400140110000041103c28044014d43080000a088100002102c2aa04039010480800a8881801411006490a4018810480c002008090440201ca9804000003840712031005344020060980401842048032a6210064041201c2a18401410188000082080e54402000d080401891008032a801018014d102001822060010440b122010040500203
  | 7, 15 => 0xc8880406005004042c01100801051030700c4039501880322201006544020000004205412048008220100640c5200c0a08401953048021860900000161010029a20195310803202090080144104c80824039010480400a088180006103c6880401803148000042880314c4202a081c4019530080000a088165041201609804018450480282011000000e101caa004078d100806028010180041101000042061a30480400a0881634402010d2884038810480c1c05100654c120020880400005044029a64900534c5200629884058931080000a0881e5500200000242054d410800006208064041200caa0040541038800822010000040103
  | 7, 16 => 0xc800c4014d038800008008103806201000802040000840400a0882000c010200082207954008000086081640412000700c40195100800008608031441201002a22070c4108029a8610000006103001822038d41080f1262100000c5106caa004004110080f2820900e5041201208804018d1008040062081610c1201002a2207941048071820900d34c5200208804040050440e9a6290061002200c28044018454480f08a6900000401020018a2018d10080400a0881e2041202c229a4041202880000208810014d1000001c206005104071a20100640c9200a09824000010440c822010021441200a680c4018141080400a0881e50c1201
  | 7, 17 => 0x208804000010440b08a8901801511030018a207901048031a2010080002101ca9804018c10480d826010053481200c28044014121480320209005050420020880401881048072a0310163550201caa004060054440e9a011000008510080a00406411008029a6290000100102002a22079510080f128010050500200ca1824034d008800006088180100102000802040001840400a6881534c52000018a20d943048040082081e0085200a0824401044008000082082104402000000c2040030440f0801100e2406200c60824000050440c3462900800c01020018a20795018803206490004806201002822040040040b2a2010063440202
  | 7, 18 => 0xc229a4040054440c342010065440200c62824019530080b12201000010c102c68804004110080f2020901b04c0202c6082401951008030064900640c5202c8102401410188029a60101634402010021a20790324800002008100040102002882038c10480b128210000141103c22824040041040b12621000014d102c29804000043040b20a090000151103c080c401854008031262100650c12010018a2060050040400a088000040102ca8804034102880000a0881e55002000b0044038d41080c000708100040102208804019430480708a690000141103a6980404000084032a601006204120200282207891008002401100a1441200
  | 7, 19 => 0x4204001004001c0310000141102c6a08407445008040082080d04c0200000042079510080f1a20100e54c12020008020400100407200110064440200c229a4000031440400608810000210300082207901048032a8610053412200a080c4018454480c00a088261402200c8082401911008081c05100001411020000c20590204803202090100041100002002058d410804822010064041201002a22074d0488029a62900644402010000c2040050440b1020900654c4200ca1824020040040b2062901654c1202c029a4000054440c00010810480220100080206005344080007081001411030029a20584504808000508060504200
  | 7, 20 => 0xc4082404160488072a0310121481200c6a004020010040a9a6490062440200c818a4014110480320409000014110420880403954008029a031005350c200caa004019020480308a690062402200a69804000054440f2a601003144120100080202c130080318209006344020000004206c5104804006208165406202c81024000050440c00a8881801001020001c207903248000c0110000006103002002054d028803106290100151103c8082406000084040040880654062000029a2040043040b1a2010010440200a099240000314418002088163540201208804020000840800a0881e244020064988400160488069a42900624c4200
  | 7, 21 => 0x2088040384534800822010000006102c608240141038803206090063440201ca980401903248032020901b04c0200a6a1840006008804000908164440203c22a24074d018800008608164041200000042020040040b1a20900800c1103c010a400001004072020900d350c200a680c4018d41080708a09001044020009004403901048058260100504c520000218205413148032a6090000002101c80824000003840c342010080141103208804000041040b1a2010000040101002082058d100807006290000151103caa18400005044101c01100624402000018a2058d510807102090080151103000042059543080b1a2010000100102
  | 7, 22 => 0xca082402005404172a861000000e101a6882400003144072a2010062440200000242040600880708a6901534c5200c2282401953008032020900304c0200a681c4000041040b120310063440203c48804000010440f08a0900654062000000c207953108080060881904402010008020589100800822010080141103c22824014140080034a690065041201a09824014110480000a088180040102429024018810480312201006504120100004203893108000060881e40812000900c4019510080000a0882048022000000c20400504408822010000002103ca0044020001840b202090080100102a0a00404000084071a82101e5406200
  | 7, 23 => 0xc2040010440b08a090153500202a0a084019010480f1260100615402010000c204852048000086881e4081200002a22060031441a826210000041103a0a004014d43080000a088100141103002002040001840400a088205806201c480440000008404000908180141102c80824020050440c00a88818014d102002822080031440f086090000140101002822060010440f2860900e4040200c229a4019110080000a88818014d102c40824079021480000a0881028062000002c2020000840c00a0880654c4202001882040050440b004290064041203ca9804000030040982601000480e200c68804001a10080000a08806014d200
  | 7, 24 => 0xc21824000001840800a08810014d102c28044000040040a82071006014d200000802039540080000800810004110300282204003144080001080624c4200002822040050440300a690000012103ca9804019020480000820820580620160980401802148032020900600c9200208804040050441308a69006550020020880402000084048220100d0485200a6a0040194008807102090080040101c0a08400c531080000a8881e2440200ca8804020010440e8220900000c5103caa184018c10480000a088180141104c2282407803148031820900600c9200002a22078d10080f08a0901e1141200a080c401410088000086081000c1101
  | 7, 25 => 0x1c2059510080a0a82101b14c4200c68804034104880308a0900640c9200c21924000050440f08a6900000411036298840590204803122010053500200c40824018450480c0020880e3440203c018a405810188032a80100000c11020000c2020010040a8286100504c9200c800c4019430480400a8881e544020200182207854008072a80100001011030000c2039020480000800810015110300004203951008031a20100838022000020820800314404008008100141103208804000053440800a08825350c202c40824020001840c0c01100e40412000d0804018d0188040007081104402000029a2018c10480b202090010440202
  | 7, 26 => 0x2002040031040800a8881e4040200c229a4000040040800a0881000c1103ca8804014d4308000001080d0402200ca0824039053480800a688160544201c60824000000840f128210006900200c229a400005344028203100000061020900c402411008032a8610000012100c22824014d314808002008062041201000822018831480b0a01100e2041201a08804000054440f102090080002102a680c4018d008804002088150441200c68804014d10480000a088000040103000822000041440c0001081d3406200c818a400000384069a01100624c4200c22a24060001840e9a6290153504200c418a405951008032a0310162440200
  | 7, 27 => 0x6098040000504413206490063504203ca00c4020053440a9a0910063440203c818a4000054440e8260900624412000008220589018803102090004806201a08144014d32480000a088200002101a8288403893108018a6210000100102ca880401413148032a201000000e103002822040010040800a68814150420300182206003144170a01100e3440201001822034d30080308a090061141200002822080050440f182090060085200000802020041040b08a0901e24c4200c81024000031040800030818014d100c68804020a0088031a201018480e200c000c4000000840c006088180012103c4980400000084031a20100000c5105
  | 7, 28 => 0xc22824000600880282409000014d102000822040010040800860816114d200a8a004074d30080320209000480a200002182058931080000a088200141103001822074d3008080060881600c52010000c2001a10080400a688153406200c229a4000000840702031006114d200caa184000050440000030816414d2000021a2060050440a9a209000000e101ca80c400000184040020881d34c5200ca982401951008070a80100534412000000c2060000840400a0881e1500201c420a4060043440c0080081e24c420000082200003144008220100e155020100282206c530480718209006244020020880403953008000020881e3440200
  | 7, 29 => 0x63041200000042040043440e0a82101e2041202
  | 8, 0 => 0x2082060010440000030808000610200004204000484000020880000c11000020a206005044080082080800c1100000802060010040000010808000210100080204001004000001080800811000000c2000021440000200810000a1000001c200003004000064880000c11010018a206000284000007080000c01000000c2060030440000208810010c10000188200004304080082081800021000010220000534400006088080041100000042000004840800030800000e100000142000030440400030800000210000082200001004000007080800c510300080200000184000009081000c51000020a2060031440c00428800000e100
  | 8, 1 => 0x1882000003840c006288080016101001802000010040400820818014d102000822020030440c004088000006100000042020001840400628808000610200282200004304000001080001041010029a2040000840c0020880000c1100000042040041040000030800000e102002a020200100400000b08080006100002082000040040000200818010010000200202000384000020881800c51010001c206000384080005080000c51020010a200000184040040880000021010000c20200214400008608000006102001802000010440000408800000210000208200005044080062080001001000000c2000000840c0001080000c5100
  | 8, 2 => 0x2822040020440000030808000210000080200005004040003081000c51000018820000400400006088000002100002822040010040c00628800000210100208200004004080003081000061010002c2020040040000090808000e100000802020003840400860800004010100082202005344000005080000021000018a2000031440000a68800001610100102200000084040001080800c11030008220000018404008208000006101000822000000840c000108080100100000242040031040800010800008510000004206001044040020080800c5103000042020010040000010808000210100080206003244000005080000c5100
  | 8, 3 => 0x2a0202000184040003080800021000010a2000032440000860800000610000280202005044000003080800061010001c204001004000007080000c4100000822000030440c00a2080800c410000082204005004040009080800c11030010a2000004840000608808004110000208200000484000062880000411020000c202000184000001081800021000020820000008408008008000002102002002000031040000030800000e1030028820200008404006008100006101000802040050040400090800014410100102200002144000007080800c01020002c202000584040001080000061020002420200304404000108180144101
  | 8, 4 => 0x822020005840400a6880000021000018a206003104000003081800061000000c2020010040c000308100002100002822060050440000608800010410200082202005044080001080000411010001420000048400004288000100101001022000031440000800810000610200080200000384000001080801041020008020000008400004288000002103002002040031040000010800000210100182202000184000086080000061010018820000400404000308000141100002182000010040000030800000a10000004202005044000020880000c11020028220000048400000108000012102001822040000840c000708100040101
  | 8, 5 => 0x420000018400000308180141100000802000001840000a0881800411010018a2040002840000a2080800851000001c20000018404002008000085100002802020004840c00010818000a100002a0202000084080020880800401030018a20200008400004088000006100002182040031040000a88818014d10000218200000184000003080800061010029a204001044080003081800021000028220000100400000108000104100002822060000840c0062880801001000002c20200100400008008080012100000242060003840000428800000e10200102200000084040005080000061010010a2000010440400820808010c100
  | 8, 6 => 0x2002060030040000600810000610000004200005104040007080800061030028220000100404002088000040100001882040000840000408800014010100282206001044000001080000c51000029a2000000840400a8881801041020000c2020010040000030818000610000182206004004080007080800401000000c2040000840400648800014d1020001c20000104400006008000002100001022000010040400090818000a10000082202001044040020880801441010000c20600008404008608000012101001022000001840400a00808014d100002a22060003840c0003080800c51020002420000314404002008080006100
  | 8, 7 => 0x42000040040000a6881000121000000c20000214400008008000006101002822000010040800090818000e1000000c200003044040064880000061030001c2040043440c00010800010c102001802000001840400a68800000e1020010220000410400008008180012100002a22060020440000a208080144101002002000043040800208818004110000280202005004040001080000c11000018a2020010440800608808000e10100004200000384000003080000c11000000c204000084000007080000121030000c2060050440800050800010d10300192200005104040005080000c110100280202000484040001080800c4102
  | 8, 8 => 0x2002060004840c000308000150101000042000031440400800808001210000004202002144000007080001411000000c200001044040003080000c110000282200001004000082080000411000018a2020001840c0080881800411030029a20000410408008208080002100002002000010440400800810000e10000082202003144040003080800c51010000c2000004840c004088000141100001922000050440000010818000e10000004204003004000001081001041010020020600008400002088000104100000822060010040000030818010110300182200001004080080080800121000000420400410400006088100006101
  | 8, 9 => 0x18a204001004080007080001441010000c20600038400008208000041102000242060054040400a0080801411030002c2020000840400800800000e10100004200000184000007080801441010018a20200018400004088000006100000802020050040400010808014d1000008220000018400000b080800c9100000822060053440000628800010410000282200003004080062880800021010000420200008400008208000002100000822020004840000a8080800c11000008020200400400000708000101103000802020041040400868818000a100002002000003840000a6880000c0100000042020010440c000708000006102
  | 8, 10 => 0x1c202001004000007080000061000018820400314404000108180040101000802020001840000010810010410000004204005044000064880000121010018a20000038404000108080100100002002020001840000030808010510300004202002144000060080000c110100004204000184000020880000851000001c2000030440800820800004010100004200000184000001080800c41000000c20200534400000b0808000e102001922000001840000608808014d100000802020030440400428800000210200182200000484040003080000401000001c20200300400006288080012100002022060041440c00628800000e100
  | 8, 11 => 0x64880000c110100182200000184040001080000061020008220000300400008608000002101000042020041040c0062080000c0100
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
  | 2 => 2
  | 3 => 30
  | 4 => 220
  | 5 => 786
  | 6 => 1350
  | 7 => 1047
  | 8 => 330
  | 9 => 22
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 1
  | 4 => 24
  | 5 => 149
  | 6 => 781
  | 7 => 1861
  | 8 => 718
  | _ => 0
def facts : List SliceFact := [(Restriction7.dom, Restriction7.roots, Restriction7.goal, 9), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 9), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 8), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 8), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 7), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 7), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 6), (Restriction25.dom, Restriction25.roots, Restriction25.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 632, 10, 128, widthAt, 31, 24, 103079215104,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], true⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction25.lower⟩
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
theorem tagChecked_552 : ∀ i, 552 ≤ i → i < 564 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_564 : ∀ i, 564 ≤ i → i < 576 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 564 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_576 : ∀ i, 576 ≤ i → i < 588 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_588 : ∀ i, 588 ≤ i → i < 600 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 588 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_600 : ∀ i, 600 ≤ i → i < 612 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_612 : ∀ i, 612 ≤ i → i < 624 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 612 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem tagChecked_624 : ∀ i, 624 ≤ i → i < 632 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 8 624 = true)
theorem tagChecked : ∀ i, 0 ≤ i → i < 632 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split tagChecked_36 (range_split tagChecked_48 tagChecked_60))) (range_split (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)) (range_split (range_split tagChecked_108 tagChecked_120) (range_split tagChecked_132 tagChecked_144)))) (range_split (range_split (range_split tagChecked_156 (range_split tagChecked_168 tagChecked_180)) (range_split tagChecked_192 (range_split tagChecked_204 tagChecked_216))) (range_split (range_split tagChecked_228 (range_split tagChecked_240 tagChecked_252)) (range_split (range_split tagChecked_264 tagChecked_276) (range_split tagChecked_288 tagChecked_300))))) (range_split (range_split (range_split (range_split tagChecked_312 (range_split tagChecked_324 tagChecked_336)) (range_split tagChecked_348 (range_split tagChecked_360 tagChecked_372))) (range_split (range_split tagChecked_384 (range_split tagChecked_396 tagChecked_408)) (range_split (range_split tagChecked_420 tagChecked_432) (range_split tagChecked_444 tagChecked_456)))) (range_split (range_split (range_split tagChecked_468 (range_split tagChecked_480 tagChecked_492)) (range_split (range_split tagChecked_504 tagChecked_516) (range_split tagChecked_528 tagChecked_540))) (range_split (range_split tagChecked_552 (range_split tagChecked_564 tagChecked_576)) (range_split (range_split tagChecked_588 tagChecked_600) (range_split tagChecked_612 tagChecked_624))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z2_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 2 0 = true)
theorem z2 : ∀ i, 0 ≤ i → i < 2 → dat.check 2 i = true := z2_0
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
theorem z3_24 : ∀ i, 24 ≤ i → i < 30 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 6 24 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 30 → dat.check 3 i = true := (range_split z3_0 (range_split z3_12 z3_24))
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
theorem z4_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_216 : ∀ i, 216 ≤ i → i < 220 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 4 216 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 220 → dat.check 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36)) (range_split (range_split z4_48 z4_60) (range_split z4_72 (range_split z4_84 z4_96)))) (range_split (range_split (range_split z4_108 z4_120) (range_split z4_132 (range_split z4_144 z4_156))) (range_split (range_split z4_168 z4_180) (range_split z4_192 (range_split z4_204 z4_216)))))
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
theorem z5_672 : ∀ i, 672 ≤ i → i < 684 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_684 : ∀ i, 684 ≤ i → i < 696 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 684 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_696 : ∀ i, 696 ≤ i → i < 708 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_708 : ∀ i, 708 ≤ i → i < 720 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 708 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_720 : ∀ i, 720 ≤ i → i < 732 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_732 : ∀ i, 732 ≤ i → i < 744 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 732 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_744 : ∀ i, 744 ≤ i → i < 756 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_756 : ∀ i, 756 ≤ i → i < 768 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 756 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_768 : ∀ i, 768 ≤ i → i < 780 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_780 : ∀ i, 780 ≤ i → i < 786 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 6 780 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 786 → dat.check 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 z5_84))) (range_split (range_split (range_split z5_96 z5_108) (range_split z5_120 z5_132)) (range_split (range_split z5_144 z5_156) (range_split z5_168 z5_180)))) (range_split (range_split (range_split (range_split z5_192 z5_204) (range_split z5_216 z5_228)) (range_split (range_split z5_240 z5_252) (range_split z5_264 z5_276))) (range_split (range_split (range_split z5_288 z5_300) (range_split z5_312 z5_324)) (range_split (range_split z5_336 z5_348) (range_split z5_360 (range_split z5_372 z5_384)))))) (range_split (range_split (range_split (range_split (range_split z5_396 z5_408) (range_split z5_420 z5_432)) (range_split (range_split z5_444 z5_456) (range_split z5_468 z5_480))) (range_split (range_split (range_split z5_492 z5_504) (range_split z5_516 z5_528)) (range_split (range_split z5_540 z5_552) (range_split z5_564 z5_576)))) (range_split (range_split (range_split (range_split z5_588 z5_600) (range_split z5_612 z5_624)) (range_split (range_split z5_636 z5_648) (range_split z5_660 z5_672))) (range_split (range_split (range_split z5_684 z5_696) (range_split z5_708 z5_720)) (range_split (range_split z5_732 z5_744) (range_split z5_756 (range_split z5_768 z5_780)))))))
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
theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1212 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1212 : ∀ i, 1212 ≤ i → i < 1224 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1212 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1224 : ∀ i, 1224 ≤ i → i < 1236 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1236 : ∀ i, 1236 ≤ i → i < 1248 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1236 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1260 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1260 : ∀ i, 1260 ≤ i → i < 1272 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1260 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1272 : ∀ i, 1272 ≤ i → i < 1284 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1284 : ∀ i, 1284 ≤ i → i < 1296 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1284 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1308 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1308 : ∀ i, 1308 ≤ i → i < 1320 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1308 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1320 : ∀ i, 1320 ≤ i → i < 1332 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1332 : ∀ i, 1332 ≤ i → i < 1344 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1332 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1350 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 6 1344 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 1350 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split (range_split z6_36 z6_48) (range_split z6_60 z6_72))) (range_split (range_split z6_84 (range_split z6_96 z6_108)) (range_split (range_split z6_120 z6_132) (range_split z6_144 z6_156)))) (range_split (range_split (range_split z6_168 (range_split z6_180 z6_192)) (range_split (range_split z6_204 z6_216) (range_split z6_228 z6_240))) (range_split (range_split z6_252 (range_split z6_264 z6_276)) (range_split (range_split z6_288 z6_300) (range_split z6_312 z6_324))))) (range_split (range_split (range_split (range_split z6_336 (range_split z6_348 z6_360)) (range_split (range_split z6_372 z6_384) (range_split z6_396 z6_408))) (range_split (range_split z6_420 (range_split z6_432 z6_444)) (range_split (range_split z6_456 z6_468) (range_split z6_480 z6_492)))) (range_split (range_split (range_split z6_504 (range_split z6_516 z6_528)) (range_split (range_split z6_540 z6_552) (range_split z6_564 z6_576))) (range_split (range_split z6_588 (range_split z6_600 z6_612)) (range_split (range_split z6_624 z6_636) (range_split z6_648 z6_660)))))) (range_split (range_split (range_split (range_split (range_split z6_672 (range_split z6_684 z6_696)) (range_split (range_split z6_708 z6_720) (range_split z6_732 z6_744))) (range_split (range_split z6_756 (range_split z6_768 z6_780)) (range_split (range_split z6_792 z6_804) (range_split z6_816 z6_828)))) (range_split (range_split (range_split z6_840 (range_split z6_852 z6_864)) (range_split (range_split z6_876 z6_888) (range_split z6_900 z6_912))) (range_split (range_split z6_924 (range_split z6_936 z6_948)) (range_split (range_split z6_960 z6_972) (range_split z6_984 z6_996))))) (range_split (range_split (range_split (range_split z6_1008 (range_split z6_1020 z6_1032)) (range_split (range_split z6_1044 z6_1056) (range_split z6_1068 z6_1080))) (range_split (range_split z6_1092 (range_split z6_1104 z6_1116)) (range_split (range_split z6_1128 z6_1140) (range_split z6_1152 z6_1164)))) (range_split (range_split (range_split z6_1176 (range_split z6_1188 z6_1200)) (range_split (range_split z6_1212 z6_1224) (range_split z6_1236 z6_1248))) (range_split (range_split (range_split z6_1260 z6_1272) (range_split z6_1284 z6_1296)) (range_split (range_split z6_1308 z6_1320) (range_split z6_1332 z6_1344)))))))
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
theorem z7_1044 : ∀ i, 1044 ≤ i → i < 1047 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 3 1044 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 1047 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 (range_split z7_36 z7_48))) (range_split (range_split z7_60 (range_split z7_72 z7_84)) (range_split z7_96 (range_split z7_108 z7_120)))) (range_split (range_split (range_split z7_132 z7_144) (range_split z7_156 (range_split z7_168 z7_180))) (range_split (range_split z7_192 (range_split z7_204 z7_216)) (range_split z7_228 (range_split z7_240 z7_252))))) (range_split (range_split (range_split (range_split z7_264 z7_276) (range_split z7_288 (range_split z7_300 z7_312))) (range_split (range_split z7_324 (range_split z7_336 z7_348)) (range_split z7_360 (range_split z7_372 z7_384)))) (range_split (range_split (range_split z7_396 z7_408) (range_split z7_420 (range_split z7_432 z7_444))) (range_split (range_split z7_456 (range_split z7_468 z7_480)) (range_split z7_492 (range_split z7_504 z7_516)))))) (range_split (range_split (range_split (range_split (range_split z7_528 z7_540) (range_split z7_552 (range_split z7_564 z7_576))) (range_split (range_split z7_588 (range_split z7_600 z7_612)) (range_split z7_624 (range_split z7_636 z7_648)))) (range_split (range_split (range_split z7_660 z7_672) (range_split z7_684 (range_split z7_696 z7_708))) (range_split (range_split z7_720 (range_split z7_732 z7_744)) (range_split z7_756 (range_split z7_768 z7_780))))) (range_split (range_split (range_split (range_split z7_792 z7_804) (range_split z7_816 (range_split z7_828 z7_840))) (range_split (range_split z7_852 (range_split z7_864 z7_876)) (range_split z7_888 (range_split z7_900 z7_912)))) (range_split (range_split (range_split z7_924 z7_936) (range_split z7_948 (range_split z7_960 z7_972))) (range_split (range_split z7_984 (range_split z7_996 z7_1008)) (range_split z7_1020 (range_split z7_1032 z7_1044)))))))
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
theorem z8_324 : ∀ i, 324 ≤ i → i < 330 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 6 324 = true)
theorem z8 : ∀ i, 0 ≤ i → i < 330 → dat.check 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_12 z8_24)) (range_split (range_split z8_36 z8_48) (range_split z8_60 z8_72))) (range_split (range_split z8_84 (range_split z8_96 z8_108)) (range_split (range_split z8_120 z8_132) (range_split z8_144 z8_156)))) (range_split (range_split (range_split z8_168 (range_split z8_180 z8_192)) (range_split (range_split z8_204 z8_216) (range_split z8_228 z8_240))) (range_split (range_split z8_252 (range_split z8_264 z8_276)) (range_split (range_split z8_288 z8_300) (range_split z8_312 z8_324)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_12 : ∀ i, 12 ≤ i → i < 22 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 10 12 = true)
theorem z9 : ∀ i, 0 ≤ i → i < 22 → dat.check 9 i = true := (range_split z9_0 z9_12)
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
def target (x : Fin 7 → Bool) : Bool := (312248725886992537815207164848248498824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [12, 0]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114985

theorem PEqualNP.Outside.L_meta_114985 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312248725886992537815207164848248498824 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312248725886992537815207164848248498824 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312248725886992537815207164848248498824 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312248725886992537815207164848248498824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114985.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [12, 0]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
