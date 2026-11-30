import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115018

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
def dom : Nat := 0x40400000404000004040000040400000
def goal : Nat := 0x40400000400000004000000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (30, 62), (30, 94), (54, 62), (54, 118), (86, 94), (86, 118), (22, 62), (22, 94), (22, 118), (30, 126), (54, 126), (86, 126),
  (22, 126)]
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
def dom : Nat := 0x40404040404040404040404040404040
def goal : Nat := 0x40404000400040004000400000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(85402898749065256719720724706594127872, 102, 118)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xc0c00000c0c00000c0c00000c0c00000
def goal : Nat := 0xc0c00000c0800000c080000080800000
def roots : List Nat := [226854911280625642308916404954512140970, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(170805797498130513439441449413188255744, 22, 23)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction2
namespace Restriction3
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
end Restriction3
namespace Restriction4
def dom : Nat := 0xc0c0c0c0c0c0c0c0
def goal : Nat := 0xc080c00080808000
def roots : List Nat := [226854911280625642308916404954512140970, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction4
namespace Restriction5
def dom : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def goal : Nat := 0xc0c0c000c080c000c080c00080808000
def roots : List Nat := [226854911280625642308916404954512140970, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (7, 15), (7, 23), (14, 15), (14, 46), (14, 78), (22, 23), (30, 31), (30, 62), (30, 94), (38, 46), (39, 47), (39, 55),
  (54, 55), (54, 62), (54, 118), (70, 78), (71, 79), (71, 87), (86, 87), (86, 94), (86, 118), (102, 110), (102, 118), (103, 111),
  (103, 119), (6, 15), (6, 23), (6, 31), (6, 46), (6, 47), (6, 55), (6, 62), (6, 78), (6, 79), (6, 87), (6, 94),
  (6, 110), (6, 111), (6, 118), (6, 119), (7, 127), (14, 127), (22, 127), (30, 127), (38, 127), (39, 127), (54, 127), (70, 127),
  (71, 127), (86, 127), (102, 127), (103, 127), (6, 127)]
def dictW : Nat → Nat
  | 0 => 0xc0c0c0c0c0c0c0c00000000000000000c0c0c0c000000000c0c0c0c000000000c0c00000c0c00000c0c00000c0c00000c000c000c000c000c000c000c000c0008080808080808080808080808080808000c000c000c000c000c000c000c000c000c0000000c0000000c0000000c0000000000000c0c0c0c000000000c0c0c0c0
  | 1 => 0xc0c0c0c0c0c0c0c0c0c0c0c000000000c0c0c0c0c0c0c0c0c000c000c000c000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x4908000c18601ffd7fffffff88c488000038e04138ffffe1f81ff
  | 1 => 0x7c00000ffc00031c0000781f800498000038e3c000a00000001dc
  | 2 => 0x1fe00003fffc00f8a0001ff81dc
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffd337c38e3380031115596088001888aacb0440000f0e0f8177
  | 1 => 0xfffff80ffe0887fffc3c7c1fa23fff999abcf3c5fff3bbaa9a7dd
  | 2 => 0x3fffffe3ffff31fffffbbffe7dd
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x764315
  | 5, 0 => 0x7653257654326876543697654360754305
  | 6, 0 => 0x765435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0xf1f15f9e
  | 5, 0 => 0xcb673b0bb035b828a8357e8151d9e90e0aad8415
  | 6, 0 => 0xb1421884
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xb14218847cae5b5835f3f79628db4122
  | 5, 0 => 0xe9054fe5ce9eeb24c2c89f28bee6c84ab5ba9f6bb142188490538bc76a76be54683e2492666972a962e1437d53a946ff519dad9c3f05f8ed3391694029b569b4274caa952517697c1adf66a20e37f50c
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x2e
  | 5, 0 => 0x145901231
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
  ⟨dom, goal, roots, pairs, 10, 4, 128, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffffffff00000000, 32)]], false⟩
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
end Restriction5
namespace Restriction6
def dom : Nat := 0xf0000000f000
def goal : Nat := 0xe00000008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340282366841710300967557013907638845440]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (13, 15), (13, 45), (14, 15), (14, 46), (44, 45), (44, 46), (12, 15), (12, 45), (12, 46), (13, 47), (14, 47), (44, 47),
  (12, 47)]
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
end Restriction6
namespace Restriction7
def dom : Nat := 0xf0000000f0000000f0000000f000
def goal : Nat := 0xe0000000c0000000e00000008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4867778306009768857636055159930880, 14, 78)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xf000f000f000f000
def goal : Nat := 0xe000e000a0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction7.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0xf0f00000f0f0
def goal : Nat := 0xe00000008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(263882790727680, 7, 15)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xf0f0f0f000000000
def goal : Nat := 0xe0a0e00000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f0f0f000000000f0f0f0f0, 28), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction10
namespace Restriction11
def dom : Nat := 0xf0f0f0f0f0f0f0f0
def goal : Nat := 0xe0a0e000a0a08000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (5, 21), (7, 15), (7, 23), (13, 15), (13, 29), (13, 45), (14, 15), (14, 46), (20, 21), (22, 23), (28, 29), (30, 31),
  (30, 62), (37, 45), (37, 53), (38, 46), (39, 47), (39, 55), (44, 45), (44, 46), (52, 53), (54, 55), (54, 62), (60, 61),
  (60, 62), (4, 15), (4, 21), (4, 23), (4, 29), (4, 31), (4, 45), (4, 46), (4, 47), (4, 53), (4, 55), (4, 61),
  (4, 62), (5, 63), (7, 63), (13, 63), (14, 63), (20, 63), (22, 63), (28, 63), (30, 63), (37, 63), (38, 63), (39, 63),
  (44, 63), (52, 63), (54, 63), (60, 63), (4, 63)]
def dictW : Nat → Nat
  | 0 => 0xf0f00000f0f00000f000f000f000f000c0c0c0c0c0c0c0c0c0c0c0c000000000a0a0a0a0a0a0a0a0a0a0a0a000000000505050505050505000000000f0f0f0f0
  | 1 => 0xf0f0f0f000000000f0f05050f0f05050
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x50700001b01f828000000d8003ebe3ffff93f8101ffffe001fff
  | 1 => 0x70f0000f80f80246600063073e09aa8000c7358c4c00000638000
  | 2 => 0x1fc00003ffc001f5f1ffffc9fc0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffff7bf5bb7bfffffbd02dd80800002102912100000003e000f5f
  | 1 => 0xfffff1ef92f8affffe7cf36f3ebfffeb56d7359dffff5816b9080
  | 2 => 0x3fffff83ffe141ffffebdfadf95
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x986535
  | 5, 0 => 0x97654360976515976531607653059765326
  | 6, 0 => 0x976535
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0x1a07e17
  | 5, 0 => 0xfd23a97ff7b5ff19e96cfbb966359a5104bad3f3
  | 6, 0 => 0x26c79dd9
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xcea7f39a2eecd93626c79dd9098e6c44
  | 5, 0 => 0xfba68371f5bae4d6e006cfa3d98e2819c1b755b8b4298564ac4cc052a87802b89ff74fd68739ba528160fed5614b6b2d6002a38d3f511b9037f1ee7d26c79dd91ef0cab018f2b83315280b250c14a43e
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xb3
  | 5, 0 => 0xb414005409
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
def facts : List SliceFact := [(Restriction8.dom, Restriction8.roots, Restriction8.goal, 5), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 4), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 10, 4, 64, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xcccccccc00000000cccccccc, 30)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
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
end Restriction12
namespace Restriction13
def dom : Nat := 0x44444444444444444444444444444444
def goal : Nat := 0x40404000400040004000400000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(85404201893882594751592058335816335424, 42, 46)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0x50505050505050505050505050505050
def goal : Nat := 0x40404000400040004000400000000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction13.lower
end Restriction14
namespace Restriction15
def dom : Nat := 0xf000f000f000f000f000f000f000f000
def goal : Nat := 0xe000e000e000c000e000e000a0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(319014719062656211871330333534359388160, 13, 29)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xf0f00000f0f00000f0f00000f0f0
def goal : Nat := 0xe0000000c0000000e00000008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4867778306009768857899937950658560, 7, 15)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0x44440000444400004444000044440000
def goal : Nat := 0x40400000400000004000000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(85402898749065256719720724706594127872, 58, 62)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def goal : Nat := 0xc8c80000c8880000c888000088880000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(181481159841763670529406540001512521728, 18, 19)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def goal : Nat := 0xe0e00000e0a00000e0a00000a0a00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction18.lower
end Restriction19
namespace Restriction20
def dom : Nat := 0xf0f0f0f000000000f0f0f0f0
def goal : Nat := 0xe0a0c00000000000a0a08000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(59654145879203835124050346176, 13, 15)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0xcccccccc00000000
def goal : Nat := 0xc888c80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xf0f0f0f000000000f0f0f0f0, 28), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction21
namespace Restriction22
def dom : Nat := 0xcccccccc00000000cccccccc00000000
def goal : Nat := 0xc8c8c80000000000c888c80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(272225893473368240759288215870579408896, 54, 118)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction21.lower)
end Restriction22
namespace Restriction23
def dom : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def goal : Nat := 0xe0e0e00000000000e0a0e00000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction22.lower
end Restriction23
namespace Restriction24
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0e000e0a0c000e0a0e000a0a08000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (5, 21), (7, 15), (7, 23), (13, 15), (13, 29), (13, 45), (14, 15), (14, 46), (14, 78), (20, 21), (22, 23), (28, 29),
  (30, 31), (30, 62), (30, 94), (37, 45), (37, 53), (38, 46), (39, 47), (39, 55), (44, 45), (44, 46), (52, 53), (54, 55),
  (54, 62), (54, 118), (60, 61), (60, 62), (69, 85), (70, 78), (71, 79), (71, 87), (76, 78), (77, 79), (77, 93), (77, 109),
  (84, 85), (86, 87), (86, 94), (86, 118), (92, 93), (92, 94), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119),
  (108, 109), (108, 110), (116, 117), (116, 118), (124, 125), (124, 126), (4, 15), (4, 21), (4, 23), (4, 29), (4, 31), (4, 45),
  (4, 46), (4, 47), (4, 53), (4, 55), (4, 61), (4, 62), (4, 78), (4, 79), (4, 85), (4, 87), (4, 93), (4, 94),
  (4, 109), (4, 110), (4, 111), (4, 117), (4, 118), (4, 119), (4, 125), (4, 126), (5, 127), (7, 127), (13, 127), (14, 127),
  (20, 127), (22, 127), (28, 127), (30, 127), (37, 127), (38, 127), (39, 127), (44, 127), (52, 127), (54, 127), (60, 127), (69, 127),
  (70, 127), (71, 127), (76, 127), (77, 127), (84, 127), (86, 127), (92, 127), (101, 127), (102, 127), (103, 127), (108, 127), (116, 127),
  (124, 127), (4, 127)]
def dictW : Nat → Nat
  | 0 => 0xf0f0000000000000f0f0000000000000f000f00000000000f000f00000000000c0c0c0c000000000c0c0c0c000000000a0a0a0a000000000a0a0a0a000000000707070700000000070707070000000005050f0f0000000005050f0f0000000005050505000000000505050500000000000000000f0f0f0f0f0f0f0f0
  | 1 => 0xc000c0c0c0c0c000c000c0c0c0c0c000505050005050500050505000505050005000505050505000500050505050500000f0f00000f0f00000f0f00000f0f000005050505050500000505050505050000000f0f0f0f0f0000000f0f0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f00000000000f0f0f000
  | 2 => 0x1010101010101010505050505050505000f050f000f050f000f050f000f050f000f000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000a000a0a0a0a0a000f000f0f000f00000f000f0f000f00000f000f050f050f000f000f050f050f000f000f000f0f0f000f000f000f0f0f000f000f000f000f000f000f000f000f0
  | 3 => 0x3030303030f030f03030303030f030f0303030303030f0f0303030303030f0f0303030303030303070707070707070703030303030303030303030303030303030003000f000f00030003000f000f000105010501050105010501050105010501010505010105050101050501010505010101010505050501010101050505050
  | 4 => 0x4000400040004000400040004000400030f030f030f030f030f030f030f030f030f0000030f0000030f0000030f000003070307030703070307030703070307030307070303070703030707030307070303030f0303030f0303030f0303030f030303030f0f0f0f030303030f0f0f0f030303030707070703030303070707070
  | 5 => 0x5050505050500000505050505050000050505050500050005050505050005000505050500000000050505050000000005050500050505000505050005050500050500000505000005050000050500000500050005000500050005000500050004040404040404040404040404040404040404040404040400000000000000000
  | 6 => 0x80808080f0f0f0f080808080f0f0f0f080808080c0c0c0c080808080c0c0c0c0808080808080808080808080808080808080808080008000808080808000800080808000808080008080800080808000800080008000800080008000800080005050505050505050505050505050505050505050505050500000000000000000
  | 7 => 0xa0a0a0a000000000a0a0a0a000000000a0a0a000a0a0a000a0a0a000a0a0a000a0a00000f0f0f0f0a0a00000f0f0f0f0a0a00000a0a00000a0a00000a0a00000a000a000f000f000a000a000f000f000a000a000a000a000a000a000a000a00080f080f080f080f080f080f080f080f080c080c080c080c080c080c080c080c0
  | 8 => 0xa0f000f0a0f000f0a0f000f0a0f000f0a0f00000a0f00000a0f00000a0f00000a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000a0a0a0a050505050a0a0a0a050505050
  | 9 => 0xc000c00000000000c000c00000000000c0008000c0008000c0008000c0008000c0000000c0000000c0000000c0000000b0f0b0f0b0f0b0f0b0f0b0f0b0f0b0f0b0b0b0b030303030b0b0b0b030303030b0b03030b0b03030b0b03030b0b03030a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f000f000f0a0f0a0f000f000f0
  | 10 => 0xc0c00000c0000000c0c00000c0000000c080c080c080c080c080c080c080c080c080c08080808080c080c08080808080c0808080c0808080c0808080c0808080c000c000c000c000c000c000c000c000c000c000c000c0008000800080008000c000c000c0000000c000c000c0000000c000c00080008000c000c00080008000
  | 11 => 0xc0c0c000c0c0c000c0c0c000c0c0c000c0c0c000c0c0c0008080800080808000c0c0c000c0c0c0000000000000000000c0c0c00000000000c0c0c00000000000c0c08080c0c08080c0c08080c0c08080c0c0808080808080c0c0808080808080c0c00000c0c00000c0c00000c0c00000c0c00000c0c000008080000080800000
  | 12 => 0xc0c0c0c0c000c0000000000000000000c0c0c0c0c0000000c0c0c0c0c0000000c0c0c0c080808080c0c0c0c080808080c0c0c0c080800000c0c0c0c080800000c0c0c0c080008000c0c0c0c080008000c0c0c0c000c000c0c0c0c0c000c000c0c0c0c0c000000000c0c0c0c000000000c0c0c0c0000000008080808000000000
  | 13 => 0xc0c0c0c0c0c0c0c0c000c00000000000c0c0c0c0c0c0c0c08080808080808080c0c0c0c0c0c0c0c00000000000000000c0c0c0c0c0c00000c0c0c0c0c0c00000c0c0c0c0c000c000c0c0c0c0c000c000c0c0c0c0c000c000c080c08080008000c0c0c0c0c000c000c000c00000000000c0c0c0c0c000c0008080808080008000
  | 14 => 0xe000e000e000e000a000a000a000a000e000e000a000a000e000e000a000a000e000a000e000a000e000a000e000a000c0f0c0f000f000f0c0f0c0f000f000f0c0f000f0c0f000f0c0f000f0c0f000f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c080c08080808080c0c0c0c0c0c0c0c0c000c00080008000
  | 15 => 0xe0e00000a0a00000e0e00000a0a00000e0c0e0c0e0c0e0c0a000a000a000a000e0c0e0c0a000a000e0c0e0c0a000a000e0c0a000e0c0a000e0c0a000e0c0a000e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0c000c000e0a0e0a0c000c000e0a0e0a0a0a0a0a0e0a0e0a0a0a0a0a0e0a0c000e0a0c000e0a0c000e0a0c000
  | 16 => 0xe0e0c000e0e0c000e0a0c000e0a0c000e0e0c000e0e0c000a0a08000a0a08000e0e0c000e0e0c000a0a00000a0a00000e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0c0c00000e0e0a0a0c0c00000e0e00000e0e00000a0a00000a0a00000e0e00000e0a00000e0e00000e0a00000e0e00000e0a00000a0a00000a0a00000
  | 17 => 0xe0e0e0a0e0e0e0a0a0a0a0a0a0a0a0a0e0e0e0a0c0c0c000e0e0e0a0c0c0c000e0e0e0a000000000e0e0e0a000000000e0e0e000e0e0e000a0a0a000a0a0a000e0e0e000a0a00000e0e0e000a0a00000e0e0c0c0e0e0c0c0a0a00000a0a00000e0e0c0c0e0a0c000e0e0c0c0e0a0c000e0e0c0c0a0a00000e0e0c0c0a0a00000
  | 18 => 0xe0e0e0e0e000e000a0a0a0a0a000a000e0e0e0e0c0c0c0c0e0a0e0a080008000e0e0e0e0c0c0c0c0a0a0a0a000000000e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0a0a0a0a0a0a0a0a0e0e0e0e000000000e0e0e0e000000000e0e0e0e000000000a0a0a0a000000000e0e0e0a0e0e0e0a0e0e0e0a0e0e0e0a0
  | 19 => 0xf0000000f0000000f0000000f0000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0e0e0e0e0e0e0a0a0e0e0e0e0e0e0a0a0e0e0e0e0e0a0e0a0e0e0e0e0e0a0e0a0e0e0e0e0e0a0e0a0e0a0e0a0a0a0a0a0e0e0e0e0e0a0e0a0a0a0a0a0a0a0a0a0e0e0e0e0e0a0e0a00000000000000000
  | 20 => 0xf000f000c000c000f000f00080008000f000f000c0000000f000f000c0000000f000f000a000a000f000f000a000a000f000f000a0000000f000f000a0000000f000f00080008000f000f00080008000f000f00000000000f000f00000000000f000a000f000a000f000a000f000a000f000a000a000a000f000a000a000a000
  | 21 => 0xf0a0a0a0f0000000f0a0a0a0f0000000f080f08080808080f080f08080808080f0808080f0808080f0808080f0808080f000f000f0f0f0f0f000f000f0f0f0f0f000f000f000f000f000f000f000f000f000f000f0000000f000f000f0000000f000f000e000e000f000f000a000a000f000f000c000c000f000f000c000c000
  | 22 => 0xf0a0f0a0f0a0a0a0f0a0f0a0f0a0a0a0f0a0f0a0f0a00000f0a0f0a0f0a00000f0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0f0a0f0a000000000f0a0f0a000000000f0a0f000f0a0f000f0a0f000f0a0f000f0a0f000c080c000f0a0f000c080c000f0a0f000a0a00000f0a0f000a0a00000f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0
  | 23 => 0xf0c0f0c0c000c000f0c0f0c0c000c000f0c0f0c0c000c000f000f00000000000f0c0f0c0c000c0000000000000000000f0c0f0c000000000f0c0f0c000000000f0c0f0c000000000f080f08000000000f0c0f000c0c00000f0c0f000c0c00000f0c0c0c0f0000000f0c0c0c0f0000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 24 => 0xf0e00000f0e00000f0a00000f0a00000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f080f080f080f080f0c0f0c0f0c0f0c0a080a080a080a080f0c0f0c0f000f000f0c0f0c0f000f000f0c0f0c0e0c0e0c0f000f000a000a000f0c0f0c0c0c0c0c0f080f08080808080f0c0f0c0c0c0c0c0f000f00000000000
  | 25 => 0xf0f00000a0a00000f0f00000a0a00000f0f0000080800000f0f0000080800000f0f0000000000000f0f0000000000000f0e0f0e0f0e0f0e0f0a0f0a0f0a0f0a0f0e0f0e0e0e0e0e0f0a0f0a0a0a0a0a0f0e0f0e0c0c0c0c0f0a0f0a000000000f0e0f0e000000000f0a0f0a000000000f0e0f000e0a00000f0a0f000a0a00000
  | 26 => 0xf0f01010f0f01010f0f05050f0f05050f0f000f0f0f000f0f0f000f0f0f000f0f0f000f000f000f0f0f000f000f000f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000a0a00000a0a00000f0f00000f0f000000000000000000000f0f00000e0e00000f0f00000a0a00000
  | 27 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f000a000f0f0a0a0f000a000f0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0f0f0a0a000000000f0f0a0a000000000f0f0a000a000a000f0f0a000a000a000f0f0808080808080f0f0808080808080f0f08000f0f08000f0f08000f0f08000f0f05000f0f05000f0f05000f0f05000
  | 28 => 0xf0f0c000f0f0c000f0f0c000f0f0c000f0f0c000f0f0c000f0f08000f0f08000f0f0c000f0f0c000a0a08000a0a08000f0f0c000f0f0c0000000000000000000f0f0c000f0f00000f0f0c000f0f00000f0f0c000e0a0c000f0f0c000e0a0c000f0f0c000c000c000f0f0c000c000c000f0f0c000a0a08000f0f0c000a0a08000
  | 29 => 0xf0f0f000a0a00000f0f0f000a0a00000f0f0f00080808000f0f0f00080808000f0f0f00000000000f0f0f00000000000f0f0e0e0f0f0e0e0f0f0a0a0f0f0a0a0f0f0c0c0f0f0c0c0f0f08080f0f08080f0f0c0c0f0f0c000f0f0c0c0f0f0c000f0f0c0c0f0f0c0000000000000000000f0f0c0c0f0f00000f0f0c0c0f0f00000
  | 30 => 0xf0f0f08080808080f0f0f08080808080f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000a0a0a000a0a0a000f0f0f000f0f08000f0f0f000f0f08000f0f0f000f0f00000f0f0f000f0f00000f0f0f000f0f00000f0a0f000a0a00000f0f0f000f0f00000f000f00000000000f0f0f000a0a0a000f0f0f000a0a0a000
  | 31 => 0xf0f0f0f0a0a00000f0f0f0f0a0a00000f0f0f0f0a000a000f0f0f0f0a000a000f0f0f0f080808080f0f0f0f080808080f0f0f0f080808000f0f0f0f080808000f0f0f0f080008000f0f0f0f080008000f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000000000f0f0f0f000000000f0f0f0a0a0a0a0a0f0f0f0a0a0a0a0a0
  | 32 => 0xf0f0f0f0c0c0c0c0a0a0a0a080808080f0f0f0f0c0c0c000f0f0f0f0c0c0c000f0f0f0f0c0c00000f0f0f0f0c0c00000f0f0f0f0c000c000f0f0f0f0c000c000f0f0f0f0c000c000f0f0f0f080008000f0f0f0f0c000c000a0a0a0a080008000f0f0f0f0c000c0000000000000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 33 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000f000f0a0f0a0a000a000f0f0f0f0f000f000a0a0a0a0a000a000f0f0f0f0f0000000f0f0f0f0f0000000f0f0f0f0e0e0e0e0f0f0f0f0a0a0a0a0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f080808080
  | 34 => 0xf0f0f0f0f0f0f0f0e0a0e0a0a0a0a0a0f0f0f0f0f0f0f0f0c0c0c0c0c000c000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0a0a00000a0a00000f0f0f0f0f0f0f0f08080808080808080f0f0f0f0f0f0f0f08080808080008000f0f0f0f0f0f0f0f03030303030f030f0f0f0f0f0f0f0f0f00000000000000000
  | 35 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0a0f0a0a0a0a0a0f0f0f0f0f0f0f0f0f000f000a000a000f0f0f0f0f0f0f0f0f000f00000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x81f603f7ffffff000ffcc001ffe607f80ffffffffc003fff0007fff81d403e3ffffff000fc48001ff020007fffffffffc000000fffffff
  | 1 => 0x1c003c0000000000fc00001f80004c00cc00000000030f000079f8008c02a80000000003838001d71800a800700000000000ed000003f
  | 2 => 0x95d42be3ffffff0ccfc480c9ff023ff87ffffffffc0fffff00fffff81fe03ffffffff000fffc001fffc07c00fc0000000003ff00007ff8
  | 3 => 0xc8c9aa800000003c3838e39d71ad353a38ffffffcf30f123f207c0a5d4cbe3ffffff30cfc48f09ff0278f8f0fffffffc3fc0ff03f81ff
  | 4 => 0x2f30df3000000033fc3c0f3fe7e2bf7b7fbffffffccfff1f3cfffc7aefedcffffffff33f3ffcf3e1ffebb3b733ffffffccfcf0f3cf8607
  | 5 => 0xf151ebe3fffffffc0c443fc9ff02fb7bf3bffffffcffcf1f3ff87c7affedfffffffff33ffffcf3ffffcbff85070000000cfffff00d803f
  | 6 => 0x51312330000000cc0c3c30c1e7e3d757a70ffffffff33f12ff20e00f5556963fffffffccc44b1c82f03c7558f8ffffffff03f12c707fc0
  | 7 => 0xf3ff65dffffffffc3ffff1c638ffcdfd95fffffffff0f1ffc718bfff373eff7fffffffc3c7c7fcfffe7cdcd955ffffffff0f1f1c718a39
  | 8 => 0xf7776d77fffffffcfc7cf1ce2fe7fdfdf57ffffffffff1ffc7f8a3ff3ff67fffffffffc3ffff1c7ffffcfdd9fdffffffff0fff3c71fff9
  | 9 => 0x2200000000000000001c703fffff77ffffffffffffffff8e3f61c1c1c0000000f00fc03f003803dfdfb75ffffffff3fff3ff38e39
  | 10 => 0x61c1c3c0000000f00fc03f01f80144448c80000003303010c3079c004848aa000000000c3808e09d70012100000000000030e020000000
  | 11 => 0x75c1ebc0000000fccfc03fc9f801d447ac80000003f33010ff279c07401e800000000fcc0003fc80001c7478f80000003f03f10ff07fc0
  | 12 => 0xf5d5ebe3fffffffccfc4bfc9ff01d7500000000003f33f120000000
  | 13 => 0x89fe13ffffffff030fffc031fffc22304aa00000000c0e0e00c75c60808100800000003000300300018200040000000000c000000c0000
  | 14 => 0x1300330000000000c3c0001e7e0008000400000000000e00000038aecedccfffffff33f3c3cf3e181c323262200000000f0e0e38e0406
  | 15 => 0xa00140000000003300000360000008000400000000000e0000003881fe03ffffffff000fffc001fffc000000000000000000000000000
  | 16 => 0xaae16bc0000000333bbc037d7fc28a850700000000cc0ed00d803f0a2a000000000003303b400000022f505f8ffffffc0cff1200dffc0
  | 17 => 0xaecedccfffffff33f3c3cf3e181c83030300000000c00f003c006008bfe17ffffffff033fffc037fffc2ce85cf00000000cf0fd00df9ff
  | 18 => 0xfb737557ffffffff3c7c71f628e7cdcd955ffffffff0f1f1c718a39aeeedcdfffffff33f3fbcf3e18febb3b733ffffffccfcf0f3cf8607
  | 19 => 0x8000000000000000007000000002000000000000000001c003fffff77ffffffffffffffff8e3f
  | 20 => 0x2200000000000000001c700000000000000000000000000000000002000000000000000001c000000000000000000000000000000
  | 21 => 0x82000000000000000e01c000202048a00000000c000c00c71c60808100800000003000300300018202048200000000c000c00c7006
  | 22 => 0x88892880000000303830e31d018202240200000000c000c38c0006008082800000000003800e01d00002000000000000000e000000000
  | 23 => 0x8082a00000000003800e01d70002000000000000000e0000000000080000000000000038000000000000200000000000000003800000
  | 24 => 0xc00980000000003c0000e380000323262200000000f0e0e38e04060c00980000000003c0000e380000300040000000000f000000c0000
  | 25 => 0xc00000000000003c00000000000300268000000000f000038e70000c08980800000003c0030e380018300260000000000f000038e0000
  | 26 => 0xc009a2000000003c0000e39c700300040000000000f000000c00000c00000000000003c00000000000300040000000000f000000c0000
  | 27 => 0xc8c000000000003c38380000000323040200000000f0e0e00c00060c8c000000000003c3838000000032026a000000000f0e0038e7400
  | 28 => 0xaecedecfffffff33f3c3cf3fd81c32326aa00000000f0e0e38e75c60c8c100800000003c38380300018323000000000000f0e0e0000000
  | 29 => 0x200010000000000038000000e0008000400000000000e00000038002002100000000000380001c0e2bb3b733ffffffccfcf0f3cf8607
  | 30 => 0xa2a163c00000003303b4037c7fc280058800000000cc00000df1c00a2a141c00000003303b403600fc0000088000000000000000071c0
  | 31 => 0x80000000000000000e00000032b000400000000f0eee00000380c20981000000003c0380e3800e002820a40000000000ee03807438
  | 32 => 0xa8096800000000333800e37d00002000000000000000e000000000000082000000000000000e01c000000000000000000000000000000
  | 33 => 0x8002200000000003800001c70002000000000000000e00000000000800000000000000380000000002aaa5a700000000cceed38df43f
  | 34 => 0x80000000000000000e000000323000000000000f0e0e00000000c009a2000000003c0000e39c700300260000000000f000038e0000
  | 35 => 0xaaa141c0000000333bb403600fc2a025a800000000cce0038df5c00a0094000000000330000e36000002800040000000000ee00000038
  | 36 => 0xe2a141c00000003f03b403600fc380270000000000fc00038f80000e00140000000003f000003600002aaa5af00000000cceed38df5ff
  | 37 => 0xe20141000000003f038003600e03a3050000000000fce0e00d80000e8c140000000003f3838036000038aa70700000000fc0ed38f803f
  | 38 => 0xe2a9e3c00000003f03b4e3fc7fc38a850700000000fc0ed00d803f0e2a141c00000003f03b403600fc38a800000000000fc0ed0000000
  | 39 => 0x41010300000000c00c003001e0003aba7af00000000fceef38ff5ff0eae141c00000003f3bbc03600fc3aaa7a700000000fceed38ff43f
  | 40 => 0x50012000000000cc000030c0000140048000000003300000c30000041210310000000c00c383001e0e1008400400000030000e0c000038
  | 41 => 0x50012000000000cc000030c0000140048800000003300000c30700050212010000000cc003830c000e140048000000003300000c300000
  | 42 => 0x51312330000000cc0c3c30c1e7e144048c00000003303000c30780050212010000000cc003830c000e140048880000003300000c3071c0
  | 43 => 0x4b011700000000c33c003037e0016024c0200000033c000cc3c000649091308000000c30c033031e01b47fc8fffffffff303fffc307fff
  | 44 => 0x51312330000000cc0c3c30c1e7e140048880000003300000c3071c050012000000000cc000030c000012cac5c700000030cf0edc0df83f
  | 45 => 0x5b2b371c000000cf3c3b70f7e0fd6c04dc000000033cf000c3df8005a2b341c000000cf303b70f600fd6804d0000000033cc000c3d8000
  | 46 => 0x5c013000000000cfc00030f0000142068a00000003300e00fb074004d019b00000000c3cc003e39e0016cecdcf00000033cf0fdc3df9ff
  | 47 => 0x5c01ba20000000cfc0003ef9c701700480000000033f0000c3000005c000000000000cfc000000000017006e0000000033f0000fbe0000
  | 48 => 0x5d31bb30000000cfcc3c3ef9e7e172b480400000033f0eeec3000385c8d3008000000cfc383b0f00019723480000000033f0e0ec300000
  | 49 => 0x41810300000000c00f803001e00176f6eee00000033f3efefbe7dfe5dbd3338000000cfcfbfb0f1e7f976f040600000033f3efe00c003e
  | 50 => 0x5eaf341c000000cff3bbf0f600fd7a34d0000000033fce0ec3d80005e013400000000cff00030f6000140048000000003300000c300000
  | 51 => 0x6001c000000000f000003f00000180070000000003c00000fc000006001c000000000f000003f0000017efcdcf00000033ffeffc3df9ff
  | 52 => 0x61c1c3c0000000f00fc03f01f80187000000000003c03f00000000061c00000000000f00fc00000000182070000000003c00e00fc00000
  | 53 => 0xf1d1ebe3fffffffc0fc43fc9ff03bf3f7f3fffffffcfff0ffcffe07eecfdccffffffff3f3c3ff3e181f87ff0fffffffffc03ffffc07fff
  | 54 => 0x6021c010000000f000383f0000e1a0274020000003cc000cfcc000661c1c3c0000000f00fc03f01f801c7478f80000003f03f10ff07fc0
  | 55 => 0x6bebd7dc000000f33ffb7f37f8fdac875c40000003ccf0e0fcdf8386a2bd41c000000f3303b7f3600fda8075000000003ccc000fcd8000
  | 56 => 0x61c1c3c0000000f00fc03f01f80180070880000003c00000fc071c06001c220000000f000003f01c70180070000000003c00000fc00000
  | 57 => 0x61c1c3e0000000f00fc03f01ff0187070f00000003c03f00fc07e0061c00000000000f00fc00000000187000000000003c03f000000000
  | 58 => 0x6dcdd3c8000000f3cfc3bf31f819b7076f80000003cf3f00fce7fc06dc00000000000f3cfc000000001b7076f00000003cf3f00fce7e00
  | 59 => 0x7001e000000000fc00003fc00001c0078000000003f00000ff000007001e000000000fc00003fc00001bfbf5f70000003cfffeffcdfe3f
  | 60 => 0x71c1e3c0000000fc0fc03fc1f801c7048000000003f03f00c30000071c12000000000fc0fc030c00001c0878040000003f000e0ff00038
  | 61 => 0x7809f008000000ff00033ff00019c7c78fc0000003f03ff0ff07ff871f00010000000fc0ffc000000e1c7078f00000003f03f00ff07e00
  | 62 => 0x7e01fc00000000fff0003ffe0003fb3ff33fffffffffcf0ffff86077e01fc00000000fff0003ffe0001e8afd070000003fcc0edffd803f
  | 63 => 0x7e01fc00000000fff0003ffe0001f887f040000003ffc0e0fff80387e09fc08000000fff0033ffe0019f807f000000003ffc000fff8000
  | 64 => 0x7e01fc00000000fff0003ffe0001f8005000000003ffc00000d80007e000000000000fff00000000001f8aff070000003ffc0edfff803f
  | 65 => 0x7e8c1408000000fff38380360019fa07fa80000003ffce00ffff5c07e81fe80000000fff3803fffd001f807f880000003ffc000ffff1c0
  | 66 => 0x7f01ff00000000fffc003fffe001fabff070000003ffceeffff803f7e8dfea8000000fff383bfffd719fa37f020000003ffce0efff8006
  | 67 => 0x7fc1ffc0000000ffffc03ffff801fcc7fcc0000003fff0f0ffff9f87f313410000000fffc3c30f600e1fcc05040000003fff0f000d8038
  | 68 => 0x7ffe1008000000ffffffc0300019fff84000000003ffffff00c0000ffff65dffffffffffffff1c638fdfff80000000003ffffff0000000
  | 69 => 0x7ffe141c000000ffffffc03600fdfffa6880000003ffffff38e71c07ffe141c000000ffffffc03600fdfff80000000003ffffff0000000
  | 70 => 0x7fffc3c0000000ffffffff01f801fffcd070000003ffffffc3d803f7fff2010000000fffffff0c000e1fffc8000000003ffffffc300000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x3500a000d54c0012c440000000008c004002436000414a000000000210000009048001040000000000003ffc000000dffbeff
  | 1 => 0x3c01e000dd240017854000000000cc064003476000595a0000000002b01500098f800155380000000007807c00136d0001e5f
  | 2 => 0xa104008490480890600000000000fc07c00377f0005f5f0000000003f01f000ddfc0017d7c000000000fc07c00377f0005f5f
  | 3 => 0xc2b215228b8f8a21553800000001204100a30812222018000000000421000208b04880104000000000070c3843540b603681ea
  | 4 => 0xe3331932af1d8b256568000000038b4c18caaf1b2c9470500000000e0f30732a2cfcb241d3c00000003830c18ca8b092c90605
  | 5 => 0x8400000002488820000000003a34d18eb8b1b2eb078500000000e3f31f32afdfcb257d7c000000038fcc7ccabf7f2c95f5f
  | 6 => 0x1073439441d3d904365e80000000100000082080020000000000000008104008400480880600000000000840000024120004100
  | 7 => 0x125c52e5434f2514638d40000000495d4ad50d1f74518b7b00000001254d6a54347075ceaac4000000049514a950d1c14518a31
  | 8 => 0x12d556a5c7474d1ce2ec4000000049514a950d1c14518a310000000127f53f543dffd1477dfc000000049d54a950f5d3451cb31
  | 9 => 0x20a1840884904a489860000000007971cb9dadbc96d98e3500000001e1c70e72a6d25b243854000000059514a9d2d9c16518a31
  | 10 => 0x2420800a08b002c018000000000082861022124129226180000000024a1840a8cb04ac89860000000009284002a32c122004100
  | 11 => 0x24a0840a8cb002c89820000000009286102a32c12b22618000000002480840a8c2002c88820000000009286102a32c12b226180
  | 12 => 0xfffffffc90a29503008b0230513bfffffff0408244040024004104a000000024a1840a8cb04ac89860000000009284002a32c122004100
  | 13 => 0xfffffffc93f29f030ddfc2317d7ffffffff24aca540c263e08c554efffffffc90a29503008b0230513bfffffff2408a440c002408c104a
  | 14 => 0xfffffffd1734b9451d3d905365ebfffffff45492e51450e4414987afffffffcf0e39733a2cb4b34593ffffffff3428a548e0a2c28c144e
  | 15 => 0xfffffffdb407a057302013760083fffffff6d79efd5cd3ed4dd9e7ffffffffda3f71f522ddfd3257d7ffffffff6871c794893494c91e15
  | 16 => 0xfffffffdb7f7bf573dffd3777dfffffffff6d79efd5cd3ed4dd9e7ffffffffdb5e0005734fb40000003fffffff6d85e815ce4924ddc120
  | 17 => 0xfffffffde1c71e72a6d25b247857fffffff7871c79ca9b496c91e15fffffffdb7f7bf573dffd3777dfffffffff6dfdefd5cf7ff4dddf7f
  | 18 => 0xfffffffdb547aa573470537628c7fffffff6971cf958d3c94d99e35fffffffdf5e7bf77b6fb5b7679fffffffff7d31e99decb896dd8625
  | 19 => 0xfffffffe1808c089400024988203fffffff848a246042424904704afffffffe0208108009002401c003fffffff7d79efddedbed6dd9e7f
  | 20 => 0xfffffffe1a38d189490da499c72bfffffff868c246252436004514afffffffe1a08d08949002499c203fffffff860a34625002492630ca
  | 21 => 0xfffffffec20a10a28b002e21c003fffffffa6aeb562d263e9ae75cefffffffe98aad58b408b26b8d33bfffffffa4aaa560c262c98c744e
  | 22 => 0xfffffffed2aa95a38b8b2e31d13bfffffffb42aa568e0a2cb8c344efffffffec28a14a28b822e21d013fffffffb0a08528a2e082885404
  | 23 => 0xfffffffedabad5abcb8faeb9d73bfffffffb6aca56af2e3e28c554efffffffedab000abcb8f88010403fffffffb602b02af0800bae2080
  | 24 => 0xfffffffed82ad1abc2092eb8c32bfffffffb622b12af0a08bae2484fffffffed80ac0abc2002eb88203fffffffb600a02af080028c0000
  | 25 => 0xfffffffeda3000abcb0d88010403fffffffb682b42af2c00bae7080fffffffed8aad5abc28b2eb8d33bfffffffb622b52af0a08bae3484
  | 26 => 0xfffffffeda3ad1abcb0daeb9c72bfffffffb68eb46af2c36bae71cafffffffeda38c0abcb0dac998603fffffffb68ca46af2c3628c514a
  | 27 => 0xfffffffedab8c0abcb8fac998603fffffffb6aca56af2e3e28c554efffffffedab000abcb8f88010403fffffffb6a2b52af2e08bae7484
  | 28 => 0xfffffffee2cb16b2abc26f25d817fffffffb6aeb56af2e3ebae75cefffffffedabad5abcb8faeb9d73bfffffffb6ae346af2e3eb2671ca
  | 29 => 0xffffffff1f34b9cd5d3d905365ebfffffffc74b3e73550e4d36b8faffffffff172cb9c51d393453e1ebfffffffbe32f1aef8b09bef2685
  | 30 => 0xffffffffbfffffdf7dfff7fffffffffffffef8ffc77de4b6dfff1eaffffffffbdefffdf74fb77fefbfffffffffeefff7f6db77fdef7fdf
  | 31 => 0xffffffffe1cf1ef2a6d27f24f857ffffffff7ed2e7bf7efe614d97affffffffdd2ef9efd6393efae3ebffffffff5ebaf79e7eecf9cfc7e
  | 32 => 0xfffffffff68fb4f7bba23f77d093ffffffff8f1c7bcabf496c95e15ffffffffe3cf1ef2afd27f25f857ffffffff8f1c7bcabf496c95e15
  | 33 => 0xfffffffffbffdffbefdfffbdff7fffffffffefde7fefbf7f6cd5f5ffffffffffbf71efbefdfdb257c57ffffffffdfbeffdeffedfddfe7f
  | 34 => 0xfffffffffdcffefff6f27ffefad7ffffffffefdc7befbf7f6c95f15fffffffffbffdffbefdfffbdff7fffffffffe73f7bef9b49fef3e95
  | 35 => 0xfffffffffff7bfffffffdb777dfffffffffffaffd7ffeebeffff5eefffffffffc0fe0fff2203ffe8283ffffffffffdeffffffff6dddf7f
  | 36 => 0xfffffffffde7bffff6fb5b7679fffffffffff03f83ffc880fffa0a0fffffffffc07a0fff2201b760083fffffffffffffffffffffffffff
  | 37 => 0xffffffffff37b9ffff3d9b7765ebfffffffffaffc7ffeebeffff1eafffffffffeb7a0fffbaf9b770483fffffffff7bfffffdbedfffbeff
  | 38 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7bfffffffdb777dffffffffffffc003ffffff2004100
  | 39 => 0xffffffff030c18c00d103401e043ffffffffffffffffffffffffffffffffffffff7bfffffffdb777dffffffffffffbfffffffedffffeff
  | 40 => 0xffffffff1c2cf1cd502934dac3abfffffffc703383354080d36a0a0ffffffff172cb9c51d393453e1ebfffffffc54b2e71450e4d14b87a
  | 41 => 0xffffffff1e3cf1cd592db4dbc7abfffffffc7833c3356480d36f0a0ffffffff1d2cf9cd543934dae3ebfffffffc7433e33550c0d36b8b0
  | 42 => 0xffffffff1f3cf9cd5d3db4dbe7ebfffffffc7c33e33574c0d36f8b0ffffffff1f3cf9cd5d3db4dbe7ebfffffffc78f3c73564b6d36f1ea
  | 43 => 0xffffffffb70fb8d73d303777e0c3fffffffe72bbd73d42acdbeb4eeffffffff93ae9dc30d9b3631f17bfffffffc7ff3ff3577ffd36ffff
  | 44 => 0xffffffffbfffffdf7dfff7fffffffffffffefaffd77de6bedfff5eeffffffffbdcffedf74f277fefad7fffffffedfbeff5cf7eddddfe7f
  | 45 => 0xffffffffbfefffdf7dfb77fffbfffffffffeff3ffb7df7c9dfffeb5ffffffffbdefffdf74fb77fefbfffffffffef03f837dc080dffa0a0
  | 46 => 0xffffffffdc0ee0efd2203efa8283ffffffff7a3bd3bf6e88fbef4a4ffffffffdb0ed8ebcf103eb9e243fffffffeffffff7df7ffdffffff
  | 47 => 0xffffffffde3ef1efdb2dbefbc7abffffffff78f383bf6cb6f36e1a0ffffffffde3000efdb2d88010403ffffffff703b83bf4880fbea0a0
  | 48 => 0xffffffffdf3ef9efdf3dbefbe7ebffffffff7ef3e7bf7efef36f9faffffffffdebef5efdbafbefbd7bbffffffff7af383bf6ebef36e1a0
  | 49 => 0xffffffffe3cf1ef2afd27f25f857ffffffff7efbf7bf7efefbefdfeffffffffdfbefdefdfbfbefbf7fbffffffff7edaf7bf7efe69cdd7e
  | 50 => 0xfffffffffffffffffffffffffffffffffffffaff83ffeebefffe1a0fffffffffc0fe0fff2203ffe8283ffffffffff3ffbffffc9ffffeb5
  | 51 => 0xffffffffe1cf1ef2a6d27f24f857ffffffff823c53ca8a08fc93404ffffffffe00f00f2a2003f248003fffffffffffffffffffffffffff
  | 52 => 0xffffffffe3cf1ef2afd27f25f857ffffffff8f1c7bcabf496c95e15ffffffffe3c000f2afd248010003ffffffff8f3c7bcabf49fc97e15
  | 53 => 0xffffffffe3cf5ef2afd27fadfa57ffffffff8f3c7bcabf49fc97e15ffffffffe0cf06f2a2c27f249817ffffffff8ffc7fcabf7ffc97f5f
  | 54 => 0xfffffffff52fb9f7b6393f76e1ebffffffffc2be57ce8a2cfcd344efffffffff3ef9ff3afdb7f35f97fffffffffaf7d7bebbf5bfeb7f95
  | 55 => 0xfffffffff7efbff7bffb7f77f9ffffffffffdcbee7defce4fddf87afffffffff5efbff7b6fb7f76f9ffffffffffd03e83dec880fdda020
  | 56 => 0xfffffffffbcfdefbefd27fbdfa57ffffffffefff7fefbf7ffef7fdffffffffffa3fd1fbeb0dbfbdc72bffffffffe7bf7fef9b6dfef3edf
  | 57 => 0xfffffffffbffdffbefdfffbdff7fffffffffeffe7fefbf7ffcd7f5ffffffffffbf79ffbefdfdb357d7fffffffffefc003efbf7f2004100
  | 58 => 0xfffffffffbff9ffbefdfff35fd7fffffffffefff7fefbf7ffef7fdffffffffffbf000fbefdfc8010403ffffffffef3f7befbf49fef7e95
  | 59 => 0xfffffffffdcffefff6f27ffefad7fffffffff2bfd7ffcaacfffb4eefffffffffc0fe0fff2203ffe8283fffffffffffefffffffffddff7f
  | 60 => 0xffffffffffcffefffff27ffffad7ffffffffff3ffbffffc9ffffeb5ffffffffffcce0fffff27cdb8283fffffffff7bfffffdbedfffbeff
  | 61 => 0xfffffffffcaff5fff2ab3ffed3bbffffffffffffffffffffffffffffffffffffff7bfffffffdb777dffffffffffffbfffffffedffffeff
  | 62 => 0xfffffffffc2ff1fff2293ffec3abfffffffff33f9bffcb89fffa6a5fffffffffc0fe0fff2203ffe8283fffffffff7bfffffdbedfffbeff
  | 63 => 0xfffffffffdcffefff6f27ffefad7fffffffff4bfe7ffd8e4fffb8fafffffffffcaff5fff2ab3ffed3bbfffffffff2bfd7ffcaacfffb4ee
  | 64 => 0xfffffffffe3ff1fffb2dbfffc7abfffffffff8dec7ffecb66ddd16afffffffffe3000fffb2d88010403fffffffff7bfffffdbedfffbeff
  | 65 => 0xfffffffffeb7b5fffbaf9b7755bbfffffffffaffd7ffeebeffff5eefffffffffe8ff4fffba23fffd293fffffffff8ffc7ffecb6ffff1ea
  | 66 => 0xffffffffff0ff8ffff303fffe2c3ffffffffffffffffffffffffffffffffffffebff5fffbafbfffd7bbfffffffffaffd7ffeebeffff5ee
  | 67 => 0xffffffffffcffefffff27ffffad7fffffffffcffe7fffcf6ffff9faffffffffff3ff9ffff3dbfffe7ebfffffffffcdee7fffcf66ddd97a
  | 68 => 0xfffffffffff295ffffffca31553bffffffffffca47ffffff28c514afffffffffff52effffffd9473cd7ffffffffffc003ffffff2004100
  | 69 => 0xffffffffffffffffffffffffffffffffffffffeb47ffffffbae71cafffffffffff7bfffffffdb777dffffffffffffdc7bffffff6c95f15
  | 70 => 0xffffffffffff1effffffff25fc57ffffffffffffffffffffffffffffffffffffffcf9fffffffcdbe7ebfffffffffff383fffffff36e1a0
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0xc84c9acd568b371c551653379a68d66ed4e9e0d9eab4b1be51878372af0f66f335108dfe8c299bbd3a533
  | 3, 0 => 0x8dbc4d6424799acd242479af8d64247cbd93a784823ccde4248d3ccd6424779b4a642486bcce442467b00a64248abc8d64247fbd93a53469a893668479aad3a65479aad286e48134d569448822ca64248834d649447ca1cee42455a48fe6e476a74a63c4873cce242469a89346b47cb9d887b48abcd285347faad1872477aad3a724799bcd6424769e0da4248aaa1287f4803cd3a5347ca08ee56451265006b4
  | 3, 1 => 0x7caad0c7b479b00d642469a9d286e469a9d267247ca30a63c47cb958c7b479a89326b467aad2a65467aace03f48ab9d787b4883c8d642483aad287f469b055694472af0a642467aad246e48aaad167247cb9cfc7b469a88d442467a893a534
  | 4, 0 => 0x8d34d446b212b4d446b210c15f2a9411c884b1967aace43f57caad0a5f212c55a6a235905600f355a74e4ad360aacc24258aaad247f392c05cea239109600d355a54a6af973aacf66e5883cd6a6b212b4d449d359095f2f63c1b484b1a873cce44258ac11a6ab4a2be5569d439095f2ab4ca00d6b1169a88d64258234d567936ac5612ab4a1fd5a6ab51274caaed69a74a642569aad4494372be5a6ab4d9b9620e2511c884af955a30e43c57db4d567b36ab4d9ac0299095f2ab4a1fcdcb1b68a88d6425
  | 4, 1 => 0x7cbccde53212c41a6a2449095f2ab4e97c78b0c79a88e442576aad3a721e2be5a6ab3c9c56210969acd28b0869aad286e57cb9d569d3dabe5ce7e299095a6a73718484b1669a88ce42569a88d669212b4d766e299095a6ab4ea44cab1069288d642569a88d668212be5caab3d9c963110799ac84af97b274a63c58abcd5694392b4d7ca2359095f2e73d9b474af979b00a642588289026b212c61deab391095f2ab4797c78b0469a88de42500461e66b2123e5ecd33d9b9620d355a50f4acf511b4a6425
  | 4, 2 => 0x8ab3d5692392b4d80a23590961cf3391bc84b0f69aad3a65577aace46d212c55f2e7631ed61ed355a50dcaff69aad3a5357caad0c53212b4d5291391095f2d3559e4dcacf602ace44258abccc253212c09a6a239109600f33694c84af972b18a64257fbd9569d392b4d4e72301095f2cf55a74cab0e79b00e442569a88e468212be5e66e29909630f3699ac84b1055a2ce44258c3cce46b212c41a6a24c9ad5a6bb3914884af969aad366858034d8053212801a6a24c9ad220ef3914c84ae969a88d6425
  | 4, 3 => 0x7cbd91453212c41a6a24d8d15dad33714c84af95c208ee7257cb4d3a772b2b4d4499359095f2ab4ea08acaf969aad3a7857ca08ee53212b4d4498359095e6ab3718484b0269aacc24257cb3d569d29abb4da53210f15a6a2379ac84af973b00a64257cb3d569e372be5e69d299095e6a2369ac84af969a30a6425883ccca53212b4d4499391ad600d351274a6af3511acce4257cb4d8453212be5a67e3d94d5a6c93b9c884b1569a89366b58838156721fac41a6b135909600cf55a54e4af97ab4cf6725
  | 4, 4 => 0x441d4a22b90963104799c884b10769e0e442569a892e72212c55e6a235909628d3511ac84b1079a50a64257cb9d567936abfdec6d299095f2ab4ea08cab1569288d642579aacda65212be5568a2f909608d36014c84b106fa88d63c5883c5a66b212be5a6c129909600d355a54caaf969a89326b589b4d446b212b4d446e3590959eab369947eaf972aad3c4257cb4d569d2aab4d44993599d600d3559e8daad35ea88d64258934d446b212c55a6a24a14d5a6c05599484acf55a893a725
  | 5, 0 => 0x88411e6a239109a2af97b34cf67267cb4d56a538109a20f969aad20356003e5a66d298f9600d3559b4a63f67cb41569d39109a20f9712ace44267cb4d565f2f10980110699ac841557cb5d569d39109a20ff76aace44260034d446b210015f2f669a74a6426883c1a6ab390fda210073aace43f68b441a6a235909a08d3559b49e426883e5ceab210a5a00d355a75227267cb4d567b3714da20f9752acae426883cd569439109a371069a88d64267cb4d568f2f9099f2d3511bca64267cb4d569739109a1ecd55a74e44267fbd9567236909a310e79b4ce4426003e5caab391095f2cf559b4ca426
  | 5, 1 => 0x883e5a6b34a1c99f2d33d9b4a63a6883b9a6ab39109a20f9699f0a64268ab4d446129909a20d368a88d64268034d446d29909800ed699b4a6425883e5ce7b390e9a210e69ac4e44267cb4d569d35909a20f9699b4a63e67cb4d4e72371099f2d355a74be42600441446b21031400f969aacf66e58734d80a2391099dad355a74e4426883f9e6ab391099f2d3511b8a64268834d446b21001800f967aad3a7258c34d4472359099f2df559b4a63c67cb4d96ab391099f2e3559b4a642669b3580ab39109a1ed3559b4ca426883e5bcab390f1a20cf511c8a64267cb4d567e299099fed3559b4a6426
  | 5, 2 => 0x88419a6ab2e10999eab511c8da4268834d446d35909a20d355a34be4267cb4d56722f1098011069a88841f58834d446b210c5a20fd7a2ace44267cb4d5678369099f2d355a74f65368c401e6ab39109a20fd69aacbe426883e5a67d29909a20d3511acce4268734d4472379099f2cf559b4a64267cb3d5672371098011077aace4425803e59eab4e9c9800f969aad3a565883b5a66d299099f2d355a50dc6160034d446d35909614f955a08e44267cbd5a67229909a1cf3511c8da4268ac11a6a2391099f2d9559b4a64268843d9ab8390e9a20f969aad203367cb4d987739109800d3511acce425
  | 5, 3 => 0x7cb4d60ab4e9c9a20f969aad124267fbe5a6ab4e9c9a20d35126cd64268834d446b210319a6bb559c8dc42669aad446e309099a6c955a74e442688439bea2390f19f2d3559b4a04267cbd9569d390f1a20ea69a88d64268734d447237109a20f969aad1c4268abe5e672299099f2d351274a6426883bd56a239109800f9699f8a6425003e5a6ab4e9956210077aace44267cb4d566e2b1099f2f3602ace4426003e5a6ab4a1b961f0069aad3a7268834d446b2107d8011079a88d64257cb4d566b34109a20cf55a94e43f68834d4465299099f2d3559b4aa426863e5a6a239109a20f955a04d6426
  | 5, 4 => 0x7cb4d709d3b9c99f2b855a75047267cb4d3a77299099f2ab4ea08a64268834d5461299099f2d3602aca6426883e5a6ba299099f2d3559e8da4267cb4d567b371099f2d35aaace242600401a6ab4a9c9620ab4a1fce43f67cb3d569d391099f2d3559b8ca4268ac3da6ab4a1c9a20ef76aace442688385a6a2391099f2f3559c8de426803e5a6ab4e995800f969aad326b58834d5694298fd8011569a88d64258ac39e6a2391099f2e7511b4a64267cb4d569d298f19a6a2391acce4268abe5a6ab3c9c99f2d3551b4a64268ac11a6ab30909a2100799c8a6426883dda6ab39109a20cd5b2ace4426
  | 5, 5 => 0x883cda6a2359099f6d3559b4a642688439e6b539109a1cd351274e4426883cd447235909a2af967aad3c7268c411a6a239109a08d3511b4a64267cb4d4a6d29909a20f969984a63e67cbcd566d299099f2d355a74ac4267cbcd567237109a04f969aace44267cb4d426d29909a00cf559c8da3f6883edceab39109a210473a88e44267cbd93e7237109a20d3559e8c24267cb4d566e27909a20d351250a64268834d446b2c909a21007b27ce43f6003e5a6b34e9c962ef969aacf27267cb4d567234109a00d3602ace44268ab3d56a239109a20e751184a64268ac41a6a2359099a6ab511b4ca426
  | 5, 6 => 0x7cb4d5699391ad9a6cd511b4a64268ab4d447235909a20d35aa88d6426803e5a6ab4e94da06d3559c8dc4267cb4d569d329099f2d355a50dc42688401a6ab3d1c9a10d3559b8c24268834d446b210f19f2e7559b8a64268abe5a6ab4d9ada20f977aace44267cb75a6ab4e9c9a20d3511ac843468abb5a672299099f2d3511b4d64268834d446b210d5a20ff77aace44267cb4d8a6e29909a20f355984a64268843db6ab39109a20df69a88d6426883b4e453210f1a00f955a75047268abcd5672309099f2d3511acce426803cd5672369098011069aace44058534d5691391099f2ed699b4a6426
  | 5, 7 => 0x7cb4d8a72291099f2eb559c8b0426883e5a6ab4d8d59f2d3559e4da5367cb9d567b369099f2d355a64d64267cbcd569d39109a210469aad284268034d566d328fd9f2f6699b8a64267cbd93e9d391099f2d355a54a6426883e5ceab3c9c9a20ff7b1c8a64267cb4d568c39109a3110873cce442688411ceab30909a20d3511acae426883e5c0ab39109a20f3559c8ca426883e5a6ab3d995a00d355a893a72687b35566d29909800f969b00a642587b355672371099f2f63694c843c67cb4d84ab39109a20f97b2bce44267cb4d567221051a30f9799c8a64268833d5672328fd80118873cce4425
  | 5, 8 => 0x883e5a6b83b1c9a20fb69aacf67268ab4d56a24a1c99f2e7559b49a4268abe5a6ab4d9c99f2f655a28e44268434d5672301099f2d3559b8be426883e5a6a53d9c9a20d3511ac844167cb9d566d279099dad3559c8dc4267cb4d80a2299099f2e5559c8a64268834d7ea235909a2af955a50fe72688401a6ab2f8fda2b0079aace4426883e5a6ab4a1598010c69a88e44257caad0477391099f2ab2f974843c600441a6722104d5f2ab3694c84256003e5e66d2990962af969aad2853600461a6a2359095f2e73694c843a67cb4d6aab4e9c9a20f969aad363467caacda5f210f19daab391b4843c6
  | 5, 9 => 0x1f2d355a28a64267cbb1568239109a20f97b1e0e44267cbcd446d29909a20f97b2b4e44267cb4d566e36109a2af973aacf672687b4d566e309099f2d3559ecda326003fda6ab4e9c95f2d360aace44268833d68ab391099f2d3652ace4426883f5e6ab39109a210469aacf27267cb9d569d299099f2d354a74e4426883f1a6ab2f909a20fd7b27ce4426803e5a6ab4a9c98011079984a64257cb995672371099f2d3559b4c64268c33d56a239109a20f96faacd63c6883e5e66d29909a311069a88d64267cb1d569d391098011069a88d63158abe5a6a2359099f2d3559b8d6426
  | 6, 0 => 0x3e5a6b3391b484c00882ace44206025a1ef969aad3a72213c41f2d3559c88439700441e6ab3918484d107cb4d567539109e21007cb4d565f213be5a6cd55a74e4427883e5beab3914c78f10803b5a6ab39109c01107cb3ce442083001f2d3559c87c0060034d56721882400c008abe5a6ab3d9c9a20f969ac55672213c41f2f3559c884317883f5a6ab3910818e007cb4d567221075a20f971aace453213c421ed3559c8ca4278abe5a6a23914c84e00883e5a6ab390b1a20f96faace4611e3c41f2d35597c84097883e5a6ab3b1c884f107cb4d56722a109df2d355a7d3a72213c41f2d355a8ce44270034d569d3910812d107fb4d567229909e20f97b27ce44218bbe5a6c055a88e4427
  | 6, 1 => 0x3e5a6ab2f90800c007cb4d3a72210419f2d35c2ace46e213c55f2d355a50e4617003b5a6ab3910800c00803e5a6ab4e9c980110559c8620c04b4561f0069aace4427883fdf2f6559c884e00883e5a6310e041a20f9699ece4531d3c41f2d3559c8840d77cbcd56a2391b484e008834d587221019a20f969aace442123c55a6cd55a88e4427883e5a6b8390e818e007cb9d566d29909a20f969aace443213c4200d3511c8a642788439a6a23916484e00883b5a67229909800f97ab4d56722133e5a6ab391b8841d700441dad35590838d107cb4d56592b109e2af969aace4420abc4200cf55a88e44278abe5a6ab3912484e008abe5567218831a2af969aacb253213c41f2d3559c8840b7
  | 6, 2 => 0x8abe5a6b0559c884e007cb4d5672370c59f2d3559b4a642133be5ecd355a74e442700441f2722104018cf969aad3a8239109e20f967aace4532138022af955908380c6883f5a6cd559c884e0087b35567236909800d3559c8623004b441f2d35aaace43a77cb7da6ab4e9c884f107cb3d567230909c01107cb9d567218b0022ad33910820096883e5a6ab4e1c884e007cb4ce431080018011069a88e46b213441f2e7559c88426788439e6d3511c884f107cbd9a672210a9e210f69aace44216bc41fad355a7ce44270034d56420e02400c008834d5672210dd800f969aacd642003441f2d355a80e4427883e5b2ab3914c84f107cbcd5672210e9df2d355a88e46f213c41f2d3559c8b4427
  | 6, 3 => 0x883e5a6ab3910834f107cb4d9ab8390e9df2d3559b4a64204bc41f2d3559e4e442700441f2721884018c008abe5e6ab39109a20f973aad4472213be5a6ab391b884097883e5e0d3559c884f107fb4d56a439109e21007cb9d5672213c41f2d3559c8843870044156420e03012c00883e5566b21031a210f66aace44218b80220f9699ece43a6003e5ecd33694c84d0e7cb4d447236909e210e69a88e4421ab8022af97b27ce442600441a6b8390e812c007cb4d5672368f99f2dd69aace46d213801a6ab391b462096003e5a6ab4a9c884d107cb9d567221025e2af969aace44200bc41f2d3559c8842e7883e5a6ab3c1c884f108737da6a239109e20f969ab55672213801f2d3559b4a6316
  | 6, 4 => 0x441e6ab3910812d108734d6aa239109e20f96faad44721e3c41f2d355984ac427883e5a6ab3910822e00559c8840c04801801108034d563f0e3441f2f64f9c8843f78843da6ab4a1c884ef969aace46d210b5e2af969aace456213be5a6ab511b4a6427003e5a6420e04000c00883d93e7221025a210f7cb4d70721d380220fd699c8841068abe5a6ab3094c84ef969aad447237109c01157cb4d5694393441f2d35c1c8b23a788419f2d35597c84e008834d567221009a00f969aacda53213c421cd3511c8843c7803e5a6ab391b884f107cb4d56722a909c01108033d56721fb441f2d32c94c843a7883fda6ab511c884ef969aace46d22909e20f96faace43c04bc41f2d355a90e4427
  | 6, 5 => 0x88401a6ab529c87ef107cb4d56722106de20d355a88c253213801fed3559c884006003e5a672368c420d1087b355672210e9c00f969aacbe5d213441f2d3559c890427883e5a6ab3914084e008034d56721f801800f969aacda6b213441f2d3559c884207883e5a6ab3e1c884e007cb9d567221001801107cb7d563c0e3441faf669aace4427883e5a6ab441c884f1569aad447230909c01107c9c88c420834421ecd559c884107003e5a6ab3697c84d0069aad447236909e2b047cb4d5672213802210079aace4426003b5a6ab391b484c007cb4d566d210998011069aace442043441f2cf5c2ace4427003e5a672188c020c00883fda6ab21071a20f969aace4421db801f2d3559acce426
  | 6, 6 => 0x883e5a6ab3919084f107cb4d5672210b1e20f973a88e45321380220f9799c884106883e5a6ab3e9c884e007cb4d568a39109a2af969aace4652138022100559c87e0c6883e5a6c33094c84e007c9c88410060019f2d35aaace46d213c41fed3559c8c84277cb4d70ab4e9c884f108234d56a239109e20fd69aad4672213c41f2d355a94e442700441f2d3559083ecf973b4d566d29909e20f969aa8e453213be5a6ab3910852287883e5a6ab3590862e008834d667221025800f96faace43c003455f2f355a88e4427883e5a6ab2f90862f107cb4d5cab39109e20f969aace444213c69f2d35aaace4427883b5a6ab3910862e00883e59eab390c5801107cb4d446b21300220f921070200c6
  | 6, 7 => 0x883e5d4d3559ac84f0e7cb4d567237109e2af96eb4d56722138022ad3559c86209600441a6ab390fc02d107cb4d568429909e32f969aad4a72213c41f2d35c1c8c23a700441f2cf5590838cf969aace46d210a9e20f969984a6421d3c41f2f3559c884357883e5a6ab359083ee00559c8da4206025a20f973aacb253213c41f2d3559e8e4427003e5a6ab4e9c862d187cb4d447229909e2af969aad0872213c4200f355a88e4427883e5ec9f391086af157cb4d567221085c00f9559b4a642063441f2d355994a6427883e5b0ab3910854e008ac3d9aab39109800f9559c8dc42063441f2d3559c8841e7883e59eab511c884e008c439a6a239109a2af969aacf672213c41f0ed69aace4427
  | 6, 8 => 0x88401a6cf559c87ef107cb4d427229909c011076aace4421e3441f2d35597cb8427883e59eab529c884f107cb4d6eab39109e20f969aad28721e3be5a6ab391b48406700441a6ab390f812d107cbcd6aab39109df2d355a893a72213801f2d3559f8e4426003fda6ab391b484d007cb4d569d39109e20f969ad95672213c41f2f64f9c8c242700441a8ab391080ed157cb4d567222909e20f969aad366b213bf9f2d3559c8da427883e5a6ab3590818e007cb3d5672210018010069aace46d1fb00220f9559c8620c688439f2df559c878f157cb4d567227909df2d355a74e44204bc41f4d366aace4427883e5aad3559c884f1069aad447232909c01108734d447218b4561cf969a88e4427
  | 6, 9 => 0x883e5ceab3910864f107cb4d567221049df2d355aa8e46d213802210f669c884106843e5a6ab391b884e008abe5a67218841801108734d44420e300220f969aac9442600441a6722104012d107cb85a6ab39109c011569aac841c04b3e5a6ab3694c8431788401f2d3559ece4e008abe5a6ab35909800f969aac621c003001f27236908200c600455f2d35597c84d158034d56a239109df2d3559c8d66721380220d3559c884036883e5dad33914c84f107db4d567229909c011576b4d567221300220f96c2ace431688411a6a23914c84f107cb4d4a7229909c00f969a88da53213441bad355a88e4427883e5e6ab3914c84f107cb9d5672210c5c00f96faace46d1e300220f95597c843c6
  | 6, 10 => 0x883e5a6ab3911c84f107cb9d5672210e9c011069aace44502300230f979aace4426883fda6ab3910820f157cb4d6aab39109e20f969ae14272213c55f2d355a50e4427883f5a6ab511c884f107cb9d566129909e20f969aace466213802210e699c8841567cb4d56723716084f107cbe1a6ab39109e1ef966aace46d213c421ecd559c8843578abe5ceab3914c84e008834ce431080258010e69a88e44200344200d3559c87e1077cb4d566d2990864f107cb4d566b210fdc011069a88c253213441f2d3511c8d642700441a6ab3590812d107cb4d565f210fddf4f969aace46d21380220d35597c84096883e5a6b33918484e008834d5672210f59f2d3559c8be5d213c41f2d355a98e4427
  | 6, 11 => 0x883e5a6ab3914484e007caace43106001801157cb4c841c083441f2ab4a1fce4427883e9a6ab3918484f1069b35447229909c01107cbd93e7218b3e5a6b4559c8da42788411f2e7559c884f107cb4d70721d025df2d3559b4a6421d3c41f2d3559c88423788401a6ab390fc18f107cb4d70ab4a1c9df2d355a74ee72213801f2cf559c8da426883e5beab390f020e007caad3a7221031a20f969aace4420c3c41f2d355a50a6427003e5a6ab391082ed1069aad547230909c01108234d44722133e5b8d3559c8da427883e5a6ab3596484f107cb4d70a539109e16f969aace46d213c41f2d3559c8841f7883e5a6ba559c884ef969aace46e21041c01107caac621c063441f2d366aacd6427
  | 6, 12 => 0x883e5ecd33094c84e00883e5a6ab21089a21007cbd93e72213c41f2d3559c8c23e78abe5ecd33914c84f107cb4d56902f909c01107cb4d703a0e33e5a6ab509c8da42700455f2e7559c884cf975b4d567237109c011069908381004b44216d3559c8c24278843d9aab3914c84f107cbd93e7221025e20f96db4d5672213c41f2f63914c843c7003f5a6ab3910800d107cb4d568339109e1cf969aad3a72213c41a6ab51250e4427823e5a6ab3694c84f107cb4d569b39109e20f969aace44e213802210e511c8840c67cb4d566d2990818f107cb4d5672210bdc01107cbcd567218b3e5a6ab391b8840c7003e5a6ab188c038d107caacfe7230909c0115559c8840c04b00220ff7b2ace4426
  | 6, 13 => 0x3e556420e03000c008734d447236909801107eaace442063001f2d3559b8a6426883e5a6ab3c9c8a6f107cb9d5672210fde210069aad3e721fb80220f97b27c841c6883e5b4d3559c884ef97634d569d39109e20f969aacd6421a3801f2d35c1c874006803e59eab391b484f107cb9d567b39109c011073aace44204b44208d355984a6427003e5a6ab3695884c00699c8841004801a2b057cb4d5672213be5a6ab4ea44e4427883e5a6ab359086ae007cb4d566e30909a210069aace4651fbc41f2d35597c84357883e5a6ab391081ef10803e5e6ab39109df2ed69aace46d213c41dad3559c8843578abe5a6ab391080cf107cb4d60ab390e9e20f96fb4d566b213be5a6ab529c8da427
  | 6, 14 => 0x7cb4d9aab3694c84f157cb4d567235909e20f969aacc25f213be5a6cd559c8dc4278abe5a6ab551c884e007cbd93e7221001a210f66ae15672213c55f2d3559c8be42788401a6ab391647ee008837d56721e025a20fe69aad4472213c41f2d3599c8840978abe5a6ab391084cef969aacda53210fde20f969aace872213c41f2e75597ca6427003e55672188c018cf969b15567237109df2d355a7cda53213be5a6ab3d9b4a6427883e5a6ab3590878f107caace45321095c01107cbcce453213001a6ab3694c840967cb4d569f391b884e0069aace46e21025801157c9c88410063441f2e73914c843a7883e5a6ab2f90844e00883e5e6ab21071a20f9559c8be421e3c41f2cf559c884107
  | 6, 15 => 0x883e556722491884e008834d5694390fd9f2d3559b4a64d213802210469aacc242669b3556a2391b484e00883e5a6b3210718011087b35567218b001f2d355a74e43c6883e5a6ab3918c84f107cb4d445929909e20f969aacbe4219bbe5a6ab3694c9e4278ac3df2cd559c884f107cb4d565b29909e20f969aace67221380220d3559c862096883e5a6ab391082cef969aace46d21055c01107cae0e43a06343df2d3559b4a6427883e5ceab3913484ef969aace46d24909e20f969ae55672213801f2ab391b4620c68abe9f2d3559c884f0f7cb4d567237109c011039108200c04b441f2e7559c89e427003e5e6ab3910800d107cb4d566b30909e2af969aace45b213c421cd3511c884317
  | 6, 16 => 0x883e5a6ab3614c84f107cbcd447229909c00f969acce4420034421ed355984a6427003e5a66d2990820c007cb4d80ab39109a2af969ad15672213c41f2d3559ece4327003e5a6723710820cf97b2ace46d210f1e20f969aace44c213800011069a88d642500441f2d33911c84c008abe59eab39109801107fb4ce442083002210e79a88e44268c3e5e6d3559c884f157cb4d567236109c00f969aacda65213455f2dc69aace4427883e5a6ab3595c84f1587b4d567230909e210069aad5472213c41f2f6699ece44278ac2df2d3559c884f0f8034d567236909c01108034ce43f08300220d3559c8840a600441f2e73910820c00883e5a6ab3c9c99f2d355a74e442083c41a6ab3094c843f7
  | 6, 17 => 0x883e5a6ab3918884f107cb4d567b390e9e210b69aad4472213c421cd3511c8840c77cb4d60ab391b484ef97b34d567237109e21006e34d5672213c41f2d3559c8840e7883e55672210984af107cb4d56721f025e20f969aace4421b3c4200d355a88e44278abe5a6ab3d9c8a6e008833d5672210259fef969aace46d213be5a6ab4e9c8841778c401a6ab511c884f107eb4d9cab39109df2df69aacda53213c41f2d355a40e4427003e5a6b8391b474cf96fb4d567237109e21007b34d56721fb801f2d33694c843a6883e59eab3919484e00699c8da4208025a00f969aace46d1fb801f2ab4ea08e442600441f2df390f020d107cb79a6ab39109df2d355a74e442063c41f2d3559c884277
  | 6, 18 => 0x7cb4d56723714884e008834d56310e025a20f969aace4420cbbe5a6ab391b8c042700441f2d3559ac62d107cb4d5653210a5e00f969aacda65213c41f2d3559c884227883f5a6ab3910820e007cbcd567236909801107cb4d565f18b3e5a6ab3694c843c700441dad3559c862d157cbb5a6ab39109e2af969aace44202bc41f2d357aace44278abe5a6ab529c884e007cbd93e72369099f2d3662ad3a72213be5cee4559c8a642788411a6ab3913c84f108034d68ab39109c011067aad4472213002210f66aac841c600441f2d35592c84c00883e5a672188419f2d3559c8da4200bc55f2d355a84e442700431f2d3559c884d107cbb55672210f1c01157cb4d56310e3441f2d3559c8923c7
  | 6, 19 => 0x883e5a6b5559c884e008ac39a6a239109800f969ae1569d39300220f9699c8a63e68c3e5a6b5559c884f108034d5672298fdc010f66aace442003001f2d355a74a6426883fda6ab3918484f0a7cb4d569d39109e2b007cb3d567221380220f969aac7c1c6
  | 7, 0 => 0x220f973aace442600441f2f669aac841c700001f2d33910820006883e5a6ab39108620c800441f2d3559c8a631700441f2df69aac841c7883e5a6ab3914c84268883e5a6ab391087809800441f2ab391087e0c700441f2d3559c8c231700441f2d3559c8842a7883e5a6ab511c88435888401f2f669aace44280000220ab3910818096004561cf969aace44270000220f96990838106883e5bed355a88e4428883e5a6ab391086210888401f2df69aace4428003e5a6ab391b4840c7883e5ecd3559c884098883e5a6ab391086a0980043df2d3559c884007003e5a6ab391648400700441f2d3511c884107883e5bed3559c884098000022af9559c8840c6003e5a6ab391b4843a70044200f9699c884107883e5a6b8559c8c242800441a6ab3910812057003e5a6cd559c884007
  | 7, 1 => 0x441f2d3559c884267003e5a6ab3910878007003e5a6cd559c8da4270000220f939108200c6883e5a6ab39108200c8003e5a6ab391b4843f7003e5a6ab4f9c8da427883e5a6ab511c8a642800001a6ab391b48409688401f2d3559c8a6428003e5ecd3559c88400788439f2d3559c8b24280000220f96faace43c6003e5a6ab391086a007004420af969aace442700441f2d355908781c700001f2d3559b4a642688439f2d366aace442800001f2d3559c8dc42688401f2d3559c8c2428003e5bed3559c884007883e5a6b555a88e442800441f2d3559c884067883e5a6ab3914c840980000220ff69aace442600441fcf969aace442700441f2d3559c8622a788439f2d3559c8843f800441f2f6699c8a6427004421cd3559c88409700002210069aace43f6883e5a6ab511c8843c8
  | 7, 2 => 0x1f2d3391b4841060044216f969aace4427883e5ced3559c8a642888439f2d3559c88435800441f2d355a88e442700461f2d355a88e44270044200f969aace442788401f2d35c2ace442888439f2df69aace44288843df2d3559c884318004421ef966aace4427883e5a6ab391648431800455f2d3559c884107003e5a6ab3914c8400700441f2d3559c884097883e5a6b8559c88409800441a6ab39184843f7883e5a6cd559c88431800441f2d3391248410700441f4f969aace442700441f2ab391086a0c7003e5a6ab391848400700441f2d3559c8b642700441f2d3559c8d6427883e5a6ab4f9c88431800441f2d355aa8e442700441a6ab39108620970043df2d3559c8da42700441f2d3559c8be427883e5a6ab39108740c80000220f969aace431600441f2d35c2ace4317
  | 7, 3 => 0x220f969aac621c6883e5a6ab39164843a8003e5a6b8559c884007883e5a6ab391087e0c888439f2d3559c8c242800441a6ab3910812047883e5a6cd559c8843a88843df2d3559c88410800441a6ab3910818097883e5a6ab3916484108883e5d0d3559c8c2428003e5ecd3559c8da42700441f2d3391086210700441f2d355a88e4317883e5a6cd559c88410800441f2ab3914c840c7883e5a6ab4f9c8843a80044200f969aace431700441a6ab391087409788439f2d3559c8843c8003e5bed3559c8da42700441f2d35c2ac841c700441f2ab39184840c700441f2d35a2ace4427883e5a6ab391087e10800455f2d3559c8840c700441a6ab391082009700441f2d3559c8620970000220f967aace442600441f2d3559c8d842700441f2dc69aace4427004421ed3559c8c2427
  | 7, 4 => 0x441a6ab4f9c88409700441f2d339108200c7883e5a6ab391086a108004561ef969aace442700455f2d3559c8b2427003e5a6ab3910812007883e5a6ab3918484318883e5bed3559c88410800441f2d3511c8a642700455f2d366aace442700441f2d3391087410700441f2d355a88841c70000220f9559c8840c600441f2b8559c8840c700441f2d3559c8622970044200f969aac841c700002210e69a88e442600455f2d355a7ce4427000022ad3559c8840960044200f967aace442700001f2d3559c86200600441f2d3559083809788401f2d355a88e442800441f2ed69aace442700001f2d355a74e442600441f2d3559c88405700441f2d355a94e4427883e5ecd3559c88431800441f2d3559c884297003e5a6ab391b4843c78843df2d3559c8843a800441f2d355a84e4427
  | 7, 5 => 0x44200f9559c8840c700441a6ab391148409700001f2d3559c862306883e5a6ab3918484108004421cf969aace4317000022af9699c88410600441f2ab3910818097004421f0069aace4427003e5a6b8559c8da427883e5a6ab3914c8432800441a6cd55a88e442700001f2d355908380060000220fd69aace44268843df2d3559c8843f8883e5a6ab39164843f8883e5a6ab391086a0c8004421ed3559c88409700441a6ab3916484097883e5a6ab391087810888401f2d355a94e4428883e5a6c3559c8c242800441f2d3559c88415700441a6cd559c88409700441f2d3559c8924270000220f9559c8620c600441f2d355964a6427003e5a6ab511c88400700401f2d3559c88400700441f2d6699c884107883e5a6ab4f9c8843f8883e5a6ab3914c8431800441a6ab391087e097
  | 7, 6 => 0x1f2ab3910818006004421cf969aac841c7883e5ecd3559c8843f80000220f97b27ce442600441ecd3559c884097883e5a6ab4f9c884358004421ef9699c884107003e5a6ab391b48409700441a6ab391086a09700441f2d3391648410700441f2d3559c8622b700441f2d3559c88401788411f2d3559c8a642800441bed3559c88409700441f2d3582ace442700441f2d3669c884107883e5a6ab3914c840c80000220f955908380c600441fef969aace44270000220f969ae0e43a600441f2d3391087e107883e5a6ab39184840c800441f2d34f9c88410700455f2f669aace442700001f2d3559c8da3160000220d339108200960044200f969aace43f7883e5a6ab3914c843a800441f2ab511c8840c700455f2df69aace4427883e5a6ab39184843a800441f2f6559c8843c7
  | 7, 7 => 0x8843df2d3559c8a6428883e5a6ab3910820098883e5a6cd559c8a64288843df2d3559c8c242800441f2d3391086a10700441f2d355908621c70000220f969acce442600441a6ab511c8c242700441f2df699c884107883e5a6ab3914c843f80044208f969aace4427883e5a6ab4f9c8a6428883e5a6ab3d9c8a642800441f2d3559c86210700441a6ab3914c84097883e5a6b8559c8840c8883e5a6ab511c884318883e5a6ab4f9c8c242800441a6ab391848409788401f2d367aace442800439f2d3559c88400700441f2d3559c8ac42700441f2d355984a6427883e5a6ab39108620988843df2d3559c88435800455f2d3559c8a642700441a6ab3910878097003e5a6ab511c8da427883e5a6cd559c8843580000220f979aace442600455f2d3559c8c242700401f2d3559c8da427
  | 7, 8 => 0x883e5a6cd5c2ace442800441f2d355a10e442700441f2d355908741c7883e5bed3559c8c242800441f2d3559c88421700002210f66aace4426883e5a6ab511c8840c800441f2d33914c84107000022af969aace431600441a8d3559c88409788401f2d3559c8840c800441f2d3559ece44270000220d3559c88409600441f2d3559083810700441a6b8559c88409700441f2d3391848410700001f2ab391b4840c600441f2d3559c8ca42700441a6ab3910812067883e5a6ab511c8843a8883e5a6ab3910818098883e5a6ab3914c9a428883e5ecd3559c884358883e5a6ab3914c9e428003e5a6ab391086200788401f2d3559c88410800441f2d33910878107883e5a6ab391087409800455f2d35c2ace442700441f2f355a88e4427004421cf9559c8840c700441f2d3559c8620c7
  | 7, 9 => 0x441f2d3559c8842d788401f2d3559c8ca428004421ef969aace4317883e5a6ab4f9c884098883e5a6ab4a1c8c242800441f2d3559c8b2317883e5a6ab3914c843c8003e5a6ab391081800700441f2d3559c88a42788439f2d3559c88431800441f2d366aace431700455f2d355a88e4427883e5a6ab39184843c80045600f969aace442700441f2d3559c89e427003e5a6ab3910874007004421cf969a88e442700441f2d355a7ce43170000220f969aace43e600441f2dd69aace44270000220d3559c86209600455f2d3559c88409700441f2d355908380c7003e5a6ab39108200078843df2d35c2ace442800441a6ab3910812077883e5a6b8559c8b2428883e5ecd3559c8c2428883e5bed3559c8a642800441f2ab39108620c700439f2d3559c8da42700441f2d33914c843a7
  | 7, 10 => 0x3e5a6ab4f9c884007004421ef969aac841c700001a6ab391081200600441f4f9699c88410700441f2df69aace431700441f2d366aac841c78843df2d355a88e44280000220f9699c862106883e5a6ab511c8b242800441f2d3559087e1c700441f2d355a7c841c788401f2d3559c8b24280000220d3559083809600441f2d3559c8622d70000220f969aacd642600441a6ac559c88409700441faf969aace44270000220f969aacbe4260044200d355a88e442788401f2d366aace4428883e5bed35c2ace44280000220ed69aace442600441f2ab39108740c7883e5a6ab3916484098003e5a6ab391b484317883e5a6ab5127ce442800441a6ab511c88409700441f2ab39108200c788401f2d355a7ce44280044200d3559c8840970000220f9699c884106000022af969aac841c6
  | 7, 11 => 0x441f2d35aaace442700441f2d355a50e4427883e5e6d355a88e442800441f2f669aace431700441f2e7559c8a6427003e5a6ab391b48410788439f2d3559c8840c8003e5a6ab391087e00700441f2d33910820097
  | 8, 0 => 0x441f2d3559c8843c7883e5ecd3559c884f107cb4d5672210d5e20f96fb4d567221380220f9699c8841068843df2d3559c884f107cb4d56722c909e20f969b355672213c41f2d3559c8843f7883e5a6ab4f9c884e008834d567221025801157cb4d5672213441f2d3559c8840c7883e5a6ab3910874f107cb4d567221041e20f969aace44218b801f2d3559c8da42688439f2d3559c884e00883e5567221031800f969aace44200300220f969aac841c6883e5a6ab511c884f10803e5a6ab39109e20f969aace44204b80220f969aace431600441f2d3559c884d107cb4d70ab39109e20f969aace453213c41f2d3559c8c2427
  | 9, 0 => 0x220f969aace4426
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xf9050061db442b40a1e1369f9612253c91b0758f3ecea4b93d12e0fa2a7fb9f1113a6edb0ff0f08904810c2c
  | 3, 0 => 0xfeeee072fc1ae42bf31f535bedbd68abed2771d1ecc66708e7106995e460ba04dc4aa4f0db4dfd09d4423f2dd0950befc55d8567c531d734c01d397dbc0a3ababa82b96db525e16eb51e4ea3b20ae6e7ab494777a1aa309697a6f0d89663b91d8ff3906a839c079a7aca49bc794386926ead86bd6a85006769920931673cff876598183264ec8b1163abee4b63356311538f8ab74327528141c50666416c26d539fd97cf2dd14f432c3523912a19f4a41eaa10471a93e8a910cb70fd0bb8c4400b0ded2f0888ac6303a6b866
  | 4, 0 => 0x60ccff485ee1d5945cf902a05c2a4bc35bee0a815bb5cfeb59ceb337589fe779582e3c365534d6b052016dfd504a25994f34ba0a4eb8a9654d6fa98d4c42dcf84bebe7714b6699e24aadb75647bb81af465e27ac4595a32942ad6b9e4253faca425248183f5028d23e24575a3a4f2bb039fe296838bbc82b34b73b7a34394a1133df02fd3253af2b3227ff353110d3a02f5ba47c267cf77f2536f14a243fa00923ed61fb226d954720a319c51b6ecd801987bf92197982ac16c1ec461460bc031405d6ed1343899011f53f5a0e8a3ba00e173b340b4746a80b28721a0a36d8db09838ac508aebcaa07a244f2075075ec03a1636a0319af74026ab8a4013a32ab
  | 4, 1 => 0xcf3d279dce156f70cd776a25c8f77390c8b78968c8944005c83cab3cc826316ec73dd800c62a5247c47a32d4c3cea5b3c36cd597c0e001d4be7f5b3cbded890bbc6dba3dbbc726b8b710a7aab5994446b2e553dcafd61d81aef95fc2ae61f107aafc41f1a9057f7da7bc1d54a7b04cc9a758d82fa4de5c82a25aabc7a0ea8929a0e348f7a00656be9f0114429e0686399dc50bb59d94aa209c619ee49b0440fd99a0fdb597431fc7940d995a936c8aad8b173e338a36a8088a28e89d8778844b84ae048283acbd6b810586f580880fc47f61dfd87f07b8027e161bb67dd4f2667d7606207d0dceb77c7d1dc077e09025731e97b16c5e40c96a52649c68e9d22c
  | 4, 2 => 0xfb73fbd9f945d694f781cdfff64b9917f4ba6f84eee9b849edffdb3de9fdbb4fe99ffbd5e85488fbe6ae2488e657faf5e47aa88ee20708f0e111a25fdf3fc50ddecd2537de3bcb23ddcabe9cddc65355dcba13f6d9fc5aa0d8612dc9d58bbc16d12097cad0e048dad0b06538d0691a10d0209624cf4daa09cf4752be
  | 5, 0 => 0x31b834ad313031ae306a6fca3028d8212f02b0c62e6f10d12e145b302d1bd50d2963c8a0294b881b27c809a0278b4edc26b7f746256ad5152553f5ae2523167324738257245fdcf6244803c622f32a9522db3b0922163532216178b320ee41d51ecb43d01d57af991d42b38f1d2181a71ce7cc101aefa7131a68c4231a1f3c6b1996d5201981d7a5180b887b17ce69a016dbc0ee163eba611630f45c15f0cbe615df3c9c14bf5c4413ff4310127d82c4122bad1b102d54240f4585890e7251530c3940d70c0c64810bf890390b699b5009f1939009c282cd0828df58072fa13e069629cf04b871db049a200b04199cad03c8fff00283474f014a3a0800208263
  | 5, 1 => 0x6eb559c46d305c886b1a1e6b697b0475696be7fc68e1ad806865a56767701c2d657ecdf865123e5e61e485ca6137965061273f8f609d54005fcdc77c5fb2994b5fa1275e5ee91fa35df7548e5deccf855d5607555c7cfee55c526d395c0077fc5ba812055a4f27f45a3a6e6556f6775656d0c66f54a6b78452e4a0ca50a0cf0c4fc5338e4e624e2c4d0e0ccc4c5ae14b4bb2698e4ba62db4488d91a047efb2f947412cdc46b1024645dd09d544c4136a446a0630445f562942ec86d54287d105418cc5b841038bff3eff78b83ddf76cf3dcb62fb3c803e7b3c5e7ede3bdb529a3b9ca66c3b7dd343394ff3e438a7213034e788543495274433c1dd5833afc83b
  | 5, 2 => 0x9e671a429e5380ad9df4eb2b9de6ae459dc704ac9d33c9b79d3149279cfccc6f9ca4e84d9a48127a9a2bc76a9a15760b9930bc1d98852efc983ede1c97f64c639687179f9530636194cbaac69399561c9202c2a791eb4dd0904bd2668e73b1bb8e1302558db26fb78db066cc8d479bcc8c0c16068ae320438ab7d4a68a436d888926509588ab7269876cb50586f1d6d9850d80cd8321767e8321759e81998263815915af808520277f4c79607ed758077e4c346e7d6de5147d27ae5e7b91e4c17afad3f17af603637ae098147aacc7bd7a15ad017a0846b879279b1d78e34c8a783ac2457727a4f374d3a8d4730dad1472e7f18f70df459f7059e31d6f44fb87
  | 5, 3 => 0xda05086dd9c9c2b0d9b7911fd880815fd74937a4d6e2c6f9d5f02ad3d5d08e99d3d76bbfd36de56ed18b197cd15c534ed0b41851d05658d7cfc24861cf1ae2efcec8610ccdf33b50cd7cfff2cd0e57f7ca6d3020c92263ddc8553944c7a1d1fec75a2df7c6d67d1dc525460cc4b749afc3b3f84ec3af1cbfc0b2b7a2be6b5501be24a475be0f72f3bd802370bd733225bd47e6b6bb6181e7ba2d53cab8886c75b796a5dcb782021bb7791e3db620eac3b5fed3bdb27009d2b1b7a7e8b06f4db0ae3d799fadcafcb1adc2e86bad15a79fac409412ac2b9b23aa27957fa98374d4a7965ed6a64e7abea540424ea51c460ea451ecb8a206d5ffa0f6732c9e8852e0
  | 5, 4 => 0xffbc6833fe905272fd784948fd49be49fcc07f1efc98614afc34dcfafb43b986fad2136cf9ada098f8f62952f8da43c0f79abc36f5496928f4cd9836f2e05979f256dc3af1b37730f0e457d1f0b8f733f0abf6a3f08150e6f019d599efed6b49ef602953ef5bb0d8ee9929e9ee140948ec579264eb74c48beb089aeaea64eb82ea57c06cea499a3fea2b7e5ee974cc24e9662bb8e92d5189e8ab665fe8a9280ce847af2be7f2e49ce7a06e40e63f6d5de618b725e4f93fa2e330c81ee2536d54e1fbb492e184a927e17822f7e166dc1be076fa18dff6c864ded8e438deac22eade6f1d18dde99bfbdd5f88e1dcde35c8dc63f664dc13fe0edb0905ef
  | 6, 0 => 0x1e1cff841dfd4d571dc4ce821d464df51d1207651bf1465119ad002918c53b441873fe0d180729b617e68eb0177a34d71772c2641757774a172a2cc315e23ee815dad68215c555ab15692f6314cab83214b8fdff13d2320f124dcdcf1203e8d311af261910e7c5c50f8cbe8e0e8a11fc0e7007c40e3e4fd50dd239b60d7a5c800d2dfdc30cf26ced0cb9b1850b3c67130ad4fabe0957c0ba0877951708225d5007a49ed7076c9cf8072efc3a06d1f3460684b79605e925ed0540773c050439c70466293004374617040e0c9b03d7dea903b93a0f036fd0870303f2fc02d4c74802d4540d027ebda1020a5a120129b9d10117f9eb00d5996d009f287000687178
  | 6, 1 => 0x396dc68938f048f736c01455369e608036925395367eeedf364ad0ef35c509083569ad4c34addd85349679163482d357341e399433a27ca2332daba133181193331250563238284a323014043219dd8831e5e5923104c50930d2a35630b789593005b2e92ef3ab472e7fd39a2e315ce62df789de2df0a06d2d3fbfb42c3431da2b7a1d0c2b39268d2ab2472e2a56583f29d7c05929b328c2293e2e0728af8940277b9ba526fe98df26acb9a6261b89fa252477b3249d822c2467c8cc24660947245b2b11236a0b022314dbe022e5de2022d445db21c48355219fb60f2163986720f5f10120ee624f207a340f1f8ba43c1f5d7e321f2d7f051ee175f61e4812ce
  | 6, 2 => 0x50d1887550450abb50170db64e95ca434d9cdcc54d56f0df4cb2cd514c14d1a24bc89b604ab548394aad05d24a5b271a4a51dc3c4a3be3834a01ee6149af969449468449492bb4e148ed1f48487c08f9484fd147483d5f4b479e7ad847906d024744d92845e3ca1144dee79c43b5ec1b43920d124332e8f74297344141fe4f2f41ed9f3341e05dbe4173bd194066c3c9400158123f811ae03f5266ed3f2ceb443ef2660a3e52041a3e1c16cf3e1739fd3ddb446d3d888ddc3d879d2c3d568bac3d5137ba3d1c2eb03d187cb33cbac0ec3c9fe2453c7592ac3c62e2243be649d63b67d6d73b5d14863b34ccad3b01255c3aa4b7af3a2148b63a1c97713a083fb8
  | 6, 3 => 0x6f861d446f75c6836e7c6b306e6151336df064476d7b2e596cd1b72b6c39bef06b9b7d916aed51536a8023606a39909269f698f969b3eca369b2a933684fdf6567f89543679a8f52668fd584662e086165d47f3b65846b3965309524651f4d6364e9d1a664a860b9643589d763f28951630d4c496256c794621f2529620f9013612883545fa5cfc35f99a98c5ed2f29f5e930a4b5e65c7ce5e33f48e5ddd90cc5c90fddf5c666e4c5bf931365bce21215a843d385a6450d45a5f7baa5a0c6cb259f4b4a859dd47f959c40a165723914656dc1894564675f15564cfad551c8a3e547ee4095477cf5053c1f48d5379b5555373ebea512a442651097cfb51038d00
  | 6, 4 => 0x8db7c7a18d3741b38d36b12f8cfc64798c388b648b46a49f8b35f7688b1f5b0189fac1b789495ae588d28a9e886a3116886721e38856cdac87d68c598699400f85f9992185e7272585762be78541c10a853eafe28509ddaf84eea10284da11c883b32971835b454f8297957d8142412c80e2246c809dc8087f97a1707f527e587f4cbefb7ef53b1e7e4786397dc4d0737d1a9f197c0a2f9c7a8954387a78e07b7a1d3d3779e9da4c79db9d66791223be78c89c067827458d77e5105f77dc673a77d7c31777cb109077c98b6977c3d88377ba6ef076fe5edd74e819fc73d3084573cd54ec72c8d221728477be719c5f51710ac3b770f9ca8a70c4bdfd6fe1f024
  | 6, 5 => 0xa678bbc5a661b638a5b7de0aa4fb7fcaa4e5d54aa4c5cff5a4692934a3fa0ee2a37eea55a3526365a2937654a24f4408a1f5831aa1f37054a195b920a13130a0a115118aa0f4f88da0812f0aa039d4c49f4a89b99f3684e89ee4ac549ea518de9e9a595a9dd303639d754f299d6c91609d4a79b99cbd83219afed4ec9acfe1659accaa609ac70d469a8314919a6044229a460c2099a2f910996cf932994e7bef9934dbbb9931a737992fa04d992c87dd98f2adf298edb524986b16b29863026c96e6fa3d96b554f39698d8b496658a16958430af9569db6894976936948159b393c57e00930ca6dd92e6019191684975909a4f4f9065ca99902aaa098f2b0fe2
  | 6, 6 => 0xc0d2efa3c0cbaa77c04e36e2bfd533b6bf36de61bf2b8adcbef2f251beda629fbed50a2fbebf2f77bebdd4a4be9a9ba1be1a7426bdff94a6bd872d74bd4b271cbcfa723dbc896faabc63b805bc22d4d9bc116f5fbb3487dbba8dc8c1b9b43ad4b968da57b8fcead5b8b156fbb8a942b5b822a855b7f2adf6b7d1fbc8b6cdec68b67ea1e2b60dbfcbb497d97eb4711695b433f4e8b3832f5fb337ba55b267e237b2187d20b13a3d19b1268e5eaf7522e2af0b9646aef50bafae305622ad8cda1fad25ee4fac824530ac353539ac1451ebab4b5363ab3f83d0ab2787eea9c12147a9488772a91a0682a8ce3a8ba84d7c25a7fe8e69a7a79b30a75db47da707803a
  | 6, 7 => 0xd8d115a9d8bf0c9cd8ae446ed87ca9ffd838770ed7984ab4d6f7ac65d6e421e0d6d0329bd684e905d67af878d675aaacd614de8cd43ea58cd3f81fd6d3f609a3d2ad2046d1e2f6b4d1c2e434d0f54e1cd0e1db60d0c63fead09ba963d09487fbd08fc96bcffa42cfcfb1b83dcea9419ecea25542ce19575ecd534cb7ccfabd39cc5df9e7cbceaa64cbbc22d3cb62ee9acae07909ca3d43ebc983545ac97175d9c8d56d84c8b0199ec8337659c7b2f3c4c7056ea3c6f7f3eac6af700bc6a885bbc689b848c669982dc645f6a9c5cbfdb4c5c7a531c58f413ac5627fecc5539682c54aeb5cc4588b35c44307e9c415e5e3c3b26f91c33f73f6c2ca5b10c2aea0ba
  | 6, 8 => 0xef5eb03bee97b613ede4ecffedd91395edd05532ed96e989ed605edbed47cdd8ebf96cadeb89bb0aeb8622f2eb7bdf95eab7a30aea49a8ceea3519d9e9d69b2be9c87c68e989f5fee960144ae9565c51e8cd6d64e86508fde73ef07ee713d1d4e6d6df65e6bc416de65497cfe59b3674e5956d0ae5599e85e50ceadbe45600c8e449c999e4001b4be2fb2c00e2f521d5e238e9eee1cad619e1a3d6bce188706ee13ddea1e0ff8138e0d65000df9cff28df4d05e0dedaf87adec667a0debc538dde783670dd5e70c4dd124ffcdc4ee0b8dc41c244dc09c900dbf1f72cdb4c8f51db1f1703db1b736adae5e596daab04d4da6c80e0da686144d97cf1d7d8f7c7a3
  | 6, 9 => 0xff37b180fe757251fe4e3dfcfd921df0fd844e53fcf51763fccbc71cfc94a26cfc34ed92fc0a2f9ffbc43c00fb6f11fafb664acdfb21d64afaff5739faac7a05faa61958fa7b5649f9fb9382f9859c83f8d6302cf8d52705f848e4cdf755bdb3f73decaef65b1ed5f56602e6f5368a45f477b442f47015aef375dc31f32a70ecf2c2c183f2b554dff1a0ce76f168e5d0f0f5448df0db5d0ff0d60bc0f011aa11efc6a9ebefb4040cefb325f6efaae00d
  | 7, 0 => 0x2c9a27132bcc4b8b2b07598229d7c059296f572725a1538524ef564424cd96ff23fcf61d23193f26230882ae230784f322d621ba221615b921f8707520696a3f1f799e9e1f3d0cfe1e7e93511e78934b1dd6a2221dd54cdf1db760c51d7671571c071c501b0258cd1ae664d919d7070119c8ad581832a99918269a4617db38f717ad359017a5a16216af77c61420f9cf12ea8edc1273c0d61168a4301084134f0e96ca550e49e3010e2bd19d0e2503250d6318410cf26ced0cc3f9450b4c967a09e58f8e089100cb083137b507f1e70d07c04a7206cddd7d056bdbf4049effb402be6532028e69e60183bc99013cd5ef010a0d5900d58af600d4b33a00d487bf
  | 7, 1 => 0x5547de66552a2977533667a752aebca3528682f752013f07515fb182511c1dd1510a5f3b504f41914ebbbb274d3b54714d115c4b4cb9ad1e4c84c99c4be6f2264b47ae444b0555454a554e1d4a34d0ca480973e547d3865b4746464b47388f2c471ec39f459baee7457a663745628776446fb0ea42f3293441e39928419e817040e2498940b3cf734093a4fb407e9af83fff19e23e4bb6b53e4ac2093d90fd3a3c3f27613bcdc0793ba996fc3b00e4393a0bb5e338bea99338a7f43a37ee2f6b37a1273e37366c4436c40b84362481db353e5e4c341dfdb832e80527316362d4311e690630753179302c08df2f9eadb72f062e492e4a3f0d2e1c11bf2d624cf0
  | 7, 2 => 0x8401b88f8339c0e480d2c1c27fce3f957f1344f17e8c11637e5eeac07e59f3b47d69396a7c3a8db17b76f7587b1bf91d7a97405c7a5b834d798ea70d7956509a78b725e577ea49a5777c8d6876f5b03876ba01fa752176fe741fd1b07404c03473d308457366f226728dc7d570d96ffc6fb1b02f6fac2bda6f208e186eb9cbb36e07ce726defb2a76dc657966d4875916c7b99516b36a22d6a7fe23d6986e3ff694df27f68b1215c673aa189672ae68967187509665eb03a65df492065768eb0640a2ac162991e1e61a6bdf76158f47060aabfb25fd3c0e15ce85d685befd7455b3e02075afabb565a0c6cb2596a67335924b5e455ff1d4e55f705b755a66281
  | 7, 3 => 0xb7abab1eb6e6e40ab31456e9b30aff43b246b316b17ddda2b06c7e0daec06d51ae073f7fadae50ecad333348acfc53abac825ab6ac5b018fac09f384aa76a288a8efac5aa85ba7d0a76947a9a570e6bea4e75fa8a3b0cf3fa2e5f02aa19886b2a1031744a09b43309f17957c9cc099989c6bc30f9c13a74f9bfa97559b0c41bf99a722fc99847e5c97f82a0797ae95f89653cc9f9653bfd1959c7951956973f095615faa94cf9d11943f680694148c0a9201b0659121ec13910ed57c9105251c8ffee4748e4441b08d739a238c0bedae8b9f1f1f8b5e38998aed21de8ae51c4b8add917589fac1b7899318198949d35685b6106885b33bbf84a9277b843e0182
  | 7, 4 => 0xe1908464e0b1f084df97c13ddf744c45df1105a1decae4fdde0c1ab5ddbf154add5fc900db49442ddb006d08da6a6172d96b6edad8b60999d85d8a91d70a042cd576a894d4e869cad4434553d41123a0d3f609a3d3133bcad25c33fed22f1c46d2236932d20c2d42d1568cf2d0a7a5fdd016714cd0090781cf1a316bcdca2ed6cd8c14fdcc248df4cba722e0cb75c571cb1923a9ca3d1929c9ce02b6c8ef46f0c887594fc8657441c819aaddc7b3dd99c73b7667c6cc3afac681b198c44e9b15c3d9f4bfc3c8acfec39158a9c318f198c276dd0ebf64a170be9fbdfebd2c07aebce0beeebc89b1d9bbfce8e8bbc1cbf0bb130144bab142aeb80fa83bb7eafa93
  | 7, 5 => 0xff37b180fee3345ffec934fcfd3467f7fc7bb2adfc61ee09fc279a89fb6e81c2fb673f8afabc8481fa08faa8f9ca245af8e3cd2bf802876bf571a673f17ac960f0db5d0ff0aded20f00ba076ef59a335eef99547ee67430eee4b17a0edeb861cedc7af3fec03be2feb8e5191eb7bdf95eb2f1d52ea8e2f60ea835972ea324cbfe956c778e71390b1e6cb71ede5d911c6e55764d9e5171a14e424b9ede420c9d3e2f892ba
  | 8, 0 => 0xf93d9d98f079d4bbef8767c6eb47f42fe420c9d3d2dd2e01d21051c1ce45d9ccc8dfd3cfc82dd68ec73b7667bbccc613ab306757a47b56399fa06e538a5210fb7e22fe397258b1b56718750953f02c76488d4b2a3fff19e23e4ac20938a7f43a2e1c11bf21617e8320a7b9b4062ffba0018f4fc5
  | 9, 0 => 0x21617e83
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xfbc4a096ed104f12d1148246b3bf57226c5e40c965a078d539fe2968
  | 4, 0 => 0xa2b4a443a2aeed2aa26ec690a159b86f9d98a26b9cf6bc659a7f923d9a38548c994b389a98f9131394092c07926444b28dda82d58af55c9a883b3f7f87ec665b840ad5057fb4633f7aacc7bd7a90bcf27a0846b8763b6bc674558eb96d55cc0067b705ac652ed16e627a0993622566dd60f3ce765df7548e5c526d395a81e35f5a4f27f4589bc4c754f045dd533dfcc9517828874f7960893ddf76cf33afc83b30e434f92f69a2ba2d1bd50d29b7f6bf29667edc294bc59627dde549276b30812523167323678c1a22163532206302f41eb5bc4f1cbbd2ff1a240060187036c214ef443a0d2777fb087c61070789e72205d18bcd0579aa05047418be01f95b98
  | 4, 1 => 0xf9ada098f9450652f6ac380ef3f6c4bcf2ad98a3f0abf6a3eef89376ecbd49a9ec50a920df9cff28df609a4cdeac22eadde99bfbdc1ff987db94d2bcdb6ed38fdb583109da8f3f7cd73134d1d72d939fd5e8b635ce9a7ed6cdd65e8cc97b10e1c7a1d1fec57acdf6c4829377bc9aab1dbb2900bbb752dfd6b7375606b72d1667b6e3f06bb317b4ecb2a560d6b1da91c0ae22c024ab102e50a8aeaecba7cdfdd9a72c875da2ed3745
  | 5, 0 => 0x195c815c18dfab1418d03d0818b2cdc9186f380918269a4618115bc417ad359016ce742d16cae7fb1661ba21164a270a15f9d2631543af14150287ec14ca4a5e13dd0e4313d2320f1343f6f113242775125873da1252d35d1233eedb11f2382511e6efb410f05b57101be2370f4992020eed5def0ee5c9040ea977260ea2a0fa0e9c83f80e5d7de20e3c736b0e1fc8d70d918bd90d5285c30c29d5d50b5bd4aa0b19aeb60ad4fabe0ac852e30a1de91c0921979107eed1a20788fb99076d42b706be167a0676117a05e925ed05a97f66058df3ed04bbd42303e6b70e03bb283c020b5807012270b8010940c700da5d6200cc7c0c009e6b43009e25740043da97
  | 5, 1 => 0x2fd7d2d42f4b52382f1848552ee0cf2d2d79072c2cdce9242ba33eee2b1a71862aebe4bf2adf27052a9ab6052a234e8a2a174be729f6e47029944a29295e076328a02e3027ea3e8b27a4e168272d01ce26caceac267d5de62669aad5262209af25de34df2534cab024ee8c662485635524000a4623dc9aa82370d5112314dbe022d621ba22c4153822a8f1542241f1922223ffa2222390cd217ab7b321617e832144ef202122be8d20991b881ff81bbb1ff336881f799e9e1f53975b1f4f73a61f3f8f7e1f02b4731eea2a251e7e93511e109c1c1d1c91411cf3c92c1cd8c2941cbb56d21c225fb31c071c501bff63bc1bf146511a53b9231a2851b519bdc5e8
  | 5, 2 => 0x4765cfc94744d928472147f5455ccc7f446fb0ea437b02d0431563f642fe845e42bc4dbd4282dd08421a135741fe4f2f41b9ddf041ab17cb4172c7ca40a2361f40353caf403180223fb08adb3f9fce3c3f2b73f03ead31b53e9b88543e54422e3e4501943d3a09753d25b2003d187cb33c1634e63bade3633ba22a3a3b6e6fb73a9955613a8f01153a35b2343a13524839720af239005bfa38ee2af33846c76337bee7ad379a4c8a37754c603729e0fa367eeedf364811d5363fd532363749803587eb3835808c523512dfa234c3e8f1344d047b3426c8fc3423d35b33a2f02b338a373a335cf7a33312505632d8a34632997672326f56293160eca930bc1c3b
  | 5, 3 => 0x63d1d68863821f116307091b62b9f1ad629da3956290d4396239832062337eee62224adc6218747661e5117e61d7dd0a6141564d6096ab8760741d335fda6b055f5f61cc5f23e2435e1350975cf1c8c85cc0b5295cb770995cb2a53e5b6552ec5b56cc6c5b3e02075a55e1ce5a539da659e9470a58ada379578b207b5734fb635717c7f957168e1656488f0d5614648055e39fd4548929c4544ff487531c8db153123b7252031dca51e76ee35120658c50931af8508c2988506b636c504ebafb4f8d93414f5619ce4dd9ec754dd075fd4d721fd84cb400b64cb2cd514ac0e1704a53d4c94a40a88749f7873a4992a6d548b4e746481b436047e9534147906d02
  | 5, 4 => 0x79f81c2579eaf981797ffdfc7935201d7922f27e78e3dd2f78d1b15078c89c06781f7e8c77385920771ac43c75fba01575cf63f875a38258758e79257502338c74c31cfc74aae77a749cfa63741c5da073d89df973a5496c7356e3e2732a542c7311c02a72c98d6172aee3aa728f52e7728f03bd7241a88671f6cc55717b696e715d02d3713453487093b1c570826b206eb744526ea320506e4a9cb26e01c1e36cf51a126cc5682b6c2894746b6eb3ed6b4144066b1b50216ac914766a63e59368d06a53689af32b6862ada46860d0e1685a0ea2679e4c5267967a74678b75b8671eae3c66ef0e60662e278065ef216a657c10b0652efb3d64bd2545640a2ac1
  | 5, 5 => 0x8e9f37798e845adb8e0f21868d943f5a8d55b2108c92f8758c815a718c1770308c0bedae8bd63dca8b47a9d68a8632f68a240dc989cdcb6b899e68da893f01de892f70e18929027c889ae5448856cdac884d11f9877fa193876f66ec875e7c2c871b547487185d2886a988d5868f34ca86530305864a7318862dd3f885f9992185829fc784eea1028494a573848e90c68416c77383ad1967832a89fb82e83d948257a4bb822e0e3d81e009c7815753878135ef3f8109289580c5896a7fd65b967fca979e7fb18aff7f3cb28b7ef868497ef3ab9f7cf685a67cb6321a7c4fe8477c45502e7c10174d7b2c0bad7b1963a77acba4c67a97405c7a3d3f3d7a114814
  | 5, 6 => 0xa17da764a17c93fba16f3146a13130a0a0f84a0fa0c8c02fa083a910a0760d86a03b60929ff2e5c49fca49f19fa4de619f552f299ee4ac549ecd512a9ec706589e64abce9e54e4899e1e030f9dbc85ee9da572c39d9a4d6d9d7179449d6fcacf9cf7c7779c7973ad9c2a36a69c13a74f9bd6ce6d9b1ca3a89b0c309d9b0142379ab607389a97aaa19a6138739a3cfb7c99dd675a995bbdd899391cc098a5c30797fd658097ae95f8977078e996f3490596c720c296b9451c96990b3695d7ea2595c6b613948a3e1294503d7a94228ea992e4060992d8c31292a3b5b991ea442a9118aea690aaa40b9072750e9032bd608fd991498fc64f9b8fa116388f8742d6
  | 5, 7 => 0xb720c761b717a561b6ccba58b6c0dac4b67263e0b648cb5cb63e090bb5e900acb556e31db4badac8b4a89658b42b8f4bb38d0602b322172eb275e13fb2187d20b1f9ee44b0a72dc4b0882699b06c7e0daf1a2015ae849e28ae352a0cae2b8161add3aa75ad110889acb452c8ac650f86abf4648cab72b696ab508473ab465b26aaf044ceaac13099aa4a9ae3a9be5a83a9046bfda8dbc7bea8aa076ca8a6d7f5a85f8b51a829b0b4a7dab8bfa7d0680aa751dc7ea74e9660a6d9c082a6cb7841a63656d2a6344446a611fa96a60a98bba5a216cfa56dd9c1a566b67ba52b5eb3a5095be4a351081fa29fd2c2a260fc5ba2356693a233601da1df5dbda19a7afc
  | 5, 8 => 0xcd835923cd14dbb6cd11fe54cc5a2d47cc1b19e3cbccfbe2cbbba5c7cb686232caff79eacafca8beca9dfb2dca5f1722ca3d1929ca09eedec8faa83ec8d3241cc8666d56c781696fc779c9eec663e67ac5e87132c576ecf1c5627fecc52f949fc46b7c45c45b093ac449d211c42f6240c42ed5a2c2799e26c218b2efc1f701f4c1ada973c1948859c164fa79c1558b78c0bd4b58c0b6fa4ac0a80740c00fc493bfcad06abf15ffe9be9ce8bcbde29f53bd96c607bd91f09dbd65ac69bd163b60bcdda85ebc97d83dba4596c1b9aad70eb8fd0b54b8f1ff24b8d06eb7b8b0cdd9b84c2e96b81cf3d4b804fbf0b7f392ffb7c1a686b7b3f142b7a27f55b7946544
  | 5, 9 => 0xe5b819a7e5a04a0ce596f067e5491bafe51a8517e4fba458e4b0a1dfe4373d29e4187fd3e3bc92e9e2ef53aee2596cd4e216e60de202f759e1da089ee1cad619e1950501e175fd68e140624be0f66ea1e0c0c41de0b573c0e03e7da8e026a99bdf9cff28df6f1ebededaf87adeb7a104dd56ce99dd08f060dcf9e51edc87951fdc68e95cdbd19a75db82789cda713048da686144da0b15ccd9809647d914e913d8a9d4aed87ca9ffd7a30ee8d6e421e0d69b7910d5d82198d5a0143dd4e0fe42d4ab8cf6d478d93bd4434553d437d8c0d3c3481bd25b656ed189bfadd1605a21d09323f5d03debf1cfbe19bacf721041cf58c3d5cf575704cf0b8717cd93ee73
  | 5, 10 => 0xf8d52705f8d311b8f7de235ef6e6d88af6e374dff657d168f5c70389f58ad1f2f5813524f5198c3df4fcab7cf4b84397f4a2caa5f3ddd4fdf37ced06f325d7f6f2aeeca5f29f76f1f2525e32f1a0ce76f1947ed2f18b90aaf1465f54f1145284f055ab24ef2f6cbbeeca5752eec4edeaeec42951eeb9f120ee04c837edeb861cedd828e2ecbd8704ecbd35faec44ccf3ec14da49eba9f44ceb8e5191eae925d0ead62f5deace16ebeaa096f8ea835972ea6545fbea490191ea24f920e9b7a5bee9835b42e96c628ce8cff645e8c2fc3be8acad9fe89b798de89123e9e86527a4e8501fb2e8384847e7c6366fe7b3cf07e7a182bae5f41726e5be83ade5bbdf7c
  | 5, 11 => 0xffcda719ffa0c9ceff2d08abfee6b125fe5492d8fe4e3dfcfd383f3dfd1a7203fd037417fce5f54bfca06264fc94a26cfc8642aefc46b096fc342b45fbb358e0fba62c0afb840ff9fb3bb877fa2bcfa1f933bfb5
  | 6, 0 => 0x8f9317508e8c6d908c86f0e08c5a16a08a07525087a5695082865d508224f7e07f1e70d07af2ada0788f297076f1056075becf107519041072b1eed0727842b06b750ae069a9d01067502a8062ffba0061d220a0609f45d0603e70905d4c7410531fbd3051fa39c051c91ff051229eb04e0360e04c99b1304bd7d3e04a859a1047c987303f18df103e129d203b2bb7f03513493034d106e03246c0202bc575302974ac402523f5702167fbf01de266e01d2486c01cc408a01c9cf2901a9d4290194fa72018f4fc50183bc990181ed640163b13f01595b98013c318300cfbf21009040e50077e96100724ef5004082e5003fc61800229331001d1b410012de5e
  | 6, 1 => 0x10512a271042542f10146465100405680fdd1bcc0fb7baab0fb3d60d0f8fce6a0f7de9e70f3b241f0f25003f0f1a574f0eecf2370edb04920ec7e1120e891acb0e5bf3cf0e5b3e6a0e5626960e38be640e2bd19d0e21f1f40daf01fe0da50cbf0d7b550a0d6f712f0d57de400d4121000cd281350cba3d920cb4f5550c8c18d00c89217b0c7f282a0c4e256a0becd5450bd96d6d0bc53b7b0b9f512b0b91bc3c0b88800d0b81ed070b7bd0110b7213e40b4ff4a50b4c967a0b4a8d6c0ad682cc0ad4c9a20aa43ec50a9988930a5cb2590a2becf00a27321309fef8e809f4b2fe09e48a0909cfdadf09b3e4950984b4f3097a723a095a579e095644d30920f4d1
  | 6, 2 => 0x19f2266a19f1113219eecfce19c8ad5819bd5494199a78ea1992ecf919776886195d1085193322051927b163190e44fb18553b8c184fcb0e18269a4617ad359017a25bdd17818134176cd5771768277f174cb7941714fc2916f370c116af77c61698b3db166d049b165d2f60165ad86315af373a1585da3f157e2832157cb4c115589734154925ad153c4a3615395d9615244ba0150287ec14dc668914c8374c149e547f145277861420554b13f8a36a138807221360175f1349010c1320f3a712bf98db1296660312959a2d124459e81215fb8811891cfc11872ee51183f2681134b45610ee860a10dc08e610bf3a491097706b1088dd7910805b3e1053f78f
  | 6, 3 => 0x1fd477e81fcd9f7e1fae1b561f8bedfd1f89cf411f6059e51f5979b01f3f8f7e1f3ee24b1f0b81bd1f04d63a1f01cef91eef2bd11ecde95d1ebfd9cf1ea949121e7e93511e34f2b91e0fbb291ddd8bb11dd66c141db760c51d9a5ad71d9330f91d7bbf871d6b708f1d2e80781d25b41a1d2184181d0c40fa1cfe6ed71cf96de11cd1bd8d1cc42f141ca6c9d91c9992c51c8392071c6172c81c4bcfff1c071c501bf486b71be40bc91ba377131b61a1181b4d57811b344c5b1b10276c1b0636cf1b0258cd1aee8eba1aeb9b8d1ae5e4ec1ae486911ac86dae1ac7298f1ac52ff91ab2bbdd1a87c7cb1a6a7ac41a5efafb1a52971f1a4489c71a2f15de19fa3bd9
  | 6, 4 => 0x27daa35f27c1001327b8df142798754a26f9b2e926e6517d26d3110a26c3448b2677353e2674e39926706f722643751726149e7f260a128825f1faec25e2902325c2bf6b25b215da25aaf4d625a0638d2593de04257ab9022551e556253a788524eccf7a24d8b66b24d7ac4124c701c424bd588b24bd123d24b1cc53249ef02724755d4f23fe5fa923fcf61d23ee3cf923e1ba5723b85ced23a075fb231556fc230430f022fc5a3422f2eac822e9d82122e0415c228b7c5d2262f30d221c5ceb221595a8220c39eb21f8707521e98e5721a6aae521709510216a89ff21617e832143e14d20fc89cf20be57d620af8ab420a7b9b4208a2cb42057e59320551e27
  | 6, 5 => 0x31773e72316362d4315eb19a314548173143aef33129c1fd311e77b230f778483094325a30753179305da94430456acb303a4ff8300fe7d32fe36b962fceb7142fc229322f9e58e72f833a482f6d0ffd2f5708402ed6c3412ecc8d722eab6ddd2e1c11bf2dc195532da6a2252d2a26d12d27a79b2d127a812cf4ea7e2c68ae922c56098d2c3d93a32c32355e2c1aed212c1884f82c12efda2bf0701e2bb5607c2b61a6bc2b55b02b2b46139a2aa9a07c2a8bae8c2a686e162a6139712a37baea2a13d54f29dc2c0729cdb51429b651a529a2a4bb297d225e2972961d2963eb4a293c50cd28ec098028e60daa28c1af8c288e7b982886d286281da12027dee1b3
  | 6, 6 => 0x391da9b2390d63ca39099b5138f05fd638dc0b4f38d2e4c338a7f43a388807fc38456b643838db1c37f3f63f37e2d11d37ae26cd37aa836537a60d033764d8683757a409371fc85236d779d636d1486736c435a53695ecc93684afc33667b20f3660618b364f98d73641e6e33640e0b4362867d7362481db35e7154c35b8c0c4357d93b2354327d5352d371f351f0a4734f50bd834e0c288345ca85e3426c8fc33fe9578338585773374fa6633617d8b3350dd12334d9207334a585e332982ad331c67cb331a211c32eb093132e8052732d845b932af5e6d32a601b232a2f45d3298acfa326eab00323c06093222dadb3211af1731ee10a031d75824319e877e
  | 6, 7 => 0x40e2498940bddd1d40b3cf7340a662014064e640400c7f243fff19e23fbf65403fbb5bdc3fb93c5c3fb9199a3f9fce3c3f5a45283f3ec24c3f154eb73f0a96583f06ad983ee6eeb23ee2b94e3edf83bf3ed902373e7986fb3e4bb6b53e4ac2093e286e0f3e1477fb3dc8a8593dc6e31b3d99d92c3d9078703d59fc3c3d43f4ac3d33d7cb3cfeec0f3ced19533cd6713e3cbd97c53c975edc3c8db5a83c8584c33c6af5ad3c54b29e3c34aed53bf04efc3befb11c3bdbffc03bcef8253b7a8ca43b6bd3493b636df33b56c59c3b2b70183ae886c63a8e4f513a70652e3a60633a3a3ef9023a3b66e13a21ae673a0bb5e339a3c7a0399054583980b28339556b1b
  | 6, 8 => 0x47b8819d47a3406047a02cda475dac6f474ee2ee47468cdd4746519c47388f2c472e7ccd47103f424705ed3f46e3b32f46d9e7fd46928eb3468f11d545e23dc745e1a14c45bd43c345aa5ff8459baee745603d37455be7694526dc36451532d945036ca044f9d5fe44f1ae6344d656ea44c3ba2044a7490e448acb04447db60844725cc3446fb0ea44552f84444464db4437fc03440de33143e6b64443c1de4443bd4e4443b9cf47439e6ad84399be664391fc9b43583c5f4353226a434dbd7a433084be42f3293442dfff5a42d268c942c96b764289fde842784aa2426bfcd14252217b41fb105641e3992841b452f7419e817041247431410f96bb410503d6
  | 6, 9 => 0x4f4bd3034f3be3bd4f3202b64f146e134f0e1e124eeced0c4edcb5aa4ecec3bf4ecdb1464eb17ae14eac09b14e6fffd64e6ad4904e5c20d14e3c16a64e0677874dfdc0324df41dea4de227dc4dc80aa14db3f0bd4db01e064da0f5764d8f56cd4d69c0aa4d5fdc714d53e9a44d1edfa64d1a60ed4ce9da114cc27a8d4ca24d094c4aeb704c421a154c1782a74b80a0524b374b2a4b35bde94b28c2c44b1ff31c4ad7c59d4ad112134a905cc84a8007904a2b8a6f4a0bebb249e927d249704eaf493d7a504925f75448d8a7de48ca311748c53de548bd299f489eff2e488d4b2a488c97c24818e5d047f4ad5b47edb75b47d73d1247d2acd547caadcd47c488ad
  | 6, 10 => 0x57f4671657ead35957e716a257da044b57921971575d1d09571b05b8570e52c856dd42ae564da2ae5631faf0561fd7e15607f31155f2635a55a6628155a10f4a559be4b65547de66552702d1552702165511ef595474240f5445ffc8540ca5895406f73a53f02c7653df3bda530fb35d52ffda4652e2c57352b412e252addd1d52a941715282352352735f7152549c9851ae341d51aca08e519e507b512ad428512929e35114304651100c82510cc68f50fa9a8f50fa50fe50e33bc850db560250bc493050ab685650a4bb1b507bff515068d94d5028d160500b652450099252500402874fe400b64fd7c18e4fc780c44fb743794f9e708a4f904c294f5bfb4d
  | 6, 11 => 0x60b30da760aabfb25fe8babb5f9be80f5f65bd795f4558315f3a98e15f3071515f11c56d5f038ddb5efe81635e9b8a365e8bd4d45e6378455e122e275df895bc5dc7cac15dc7a8c45dc45bd55d704deb5d625b3f5d50d9565d4ba95b5c85a6695c6714955c347c425bfe923d5bd2df475bc527de5bb626a15ba4b4155ba248745b87538b5b64d6275b5c93c05b3fb8295b3e02075b118a785afabb565aeb71715ac5119e5a94edc15a5c169f5a5a843d5a23832e59c81d2c59afd43c597c1efa595b2453595af508593d32635924b5e4590ce6b3590b784458ff5f3558e6aba358be175758aff8fb588f2f7b5870f1695868c69c58610695585c83b7582ac467
  | 6, 12 => 0x68c2494268a468c268906714686b7b066851c008684d7d9c68357666680e163067d5506767cdf6eb6785f3e1676619b1671fc1976718750967155e4f66fe866e66fc2a6d66f8abef66d1c9d1669ef8e9664f5d596633ac4766145d9b65fa1cfb65ed5f1665e6069065741451656511dc654915776541c9366535823e64e9e58b649ef5e2647cd8e4642a689c640a2ac163cfb6e963cf0bef6393fdc3635781cc634e44dd633381fe6316385162e564b962db29bb62ce3ae0628d96916266da1761f9621e61e82d8b61db690661be12d661a946bf61a6bdf761a5a095618c9c7a616224c76160c2666158f470611b514b61153fe160d070e760c5f55560c46e96
  | 6, 13 => 0x70d31e6670bda3c270b7f6cc70a37235708205e27070d1d07044ff2c701512986fa63cc26f5cc4d56eb4280e6eae8ce36ea829476e9e2e1b6e8de9e56e43de5e6e1986a16dd107156d9d31286d6bf10c6d680c466d60c5c46d4591cc6d16f5c66cfe4f826ce7caf16cb4dac46c2a75ec6c0658506bef46176bedcc136bed0eef6bbf4ba06bbc3d7c6b6831b96b5f0bfb6b4b02756b2bfd876b19a23e6b168b2d6af009346ae913296ad92df96ad0361e6aa229886a9467876a718fa16a621b276a52624f6a5235ae6a1beb4d6a05b01069ffd16769ed4c8f69e0427869cd4161694df27f694d9886693f143969349526691dcd78690aa4c36906c6c369022665
  | 6, 14 => 0x77f8275177db908177d9125877b257aa77b236f177448d4f76e9b94476d239b176c7718c768a2d0e766326177631cfd675f646f775da3c5675ccd28075a38258758e570775744796756a7922755d3a657557eea7752cb013752176fe751959bc7516bb42750fe92575016be374ff4c4e74b4b30d74a96f0d749a93b1748e8c8a746eb546745c998274524246741dd33b74182e86740c0f127404c03473efc66473a171fc736e13d17332d7af7306558272f51de072f088c672d2d500729953ed72730f37726fbf5b7258b1b571bb6e7571a6f3c67189f71871763e72713c8ff871109262710a95cb71055dd27103e9eb70f4203870f218fd70dd129870da6acb
  | 6, 15 => 0x7f1903297f152dd87efb226c7efae8317ee39f4f7eb9f02b7e98fb3a7e9267507e8c11637e59f3b47e22fe397e0e0b0a7e062c097de7df677dbc924c7d48ab607d3f35687d1eaf677d169ddd7cecbe467ce2f5c87cb9d8547c9d5a017c989e6d7c7d13157c7bcf207c632c9d7c54b4d47c4f85b47c4b4ef77c4178917c397e8c7c2bace97bfbcbf47bc19a9f7b8fef0b7b76f7587b50a0787b4b96787b43a1067b3a404a7b0f9d5e7afbb3e77ad8ca7c7ac7c3007a9d01817a97405c7a96e12d7a821e537a52f3b979f71c5279dd7b8d79c3942b79bd3ae1796bd2817969d715793146597928b9dd790e806478fa819878e73ce378b99e1078977204781f7e8c
  | 6, 16 => 0x86ffa3de86b59ec886aac5af8697fb178690b40f866f05bf86531046862dd3f88623d58485bef4d185acc7f88597a7ea8572ed0e85480a068537c4a2851e433484f7aec884f2189184e42c1684d3992384d3854b84cc953284976895847ee295844a2709842627d183d31d9d83ab05ea839f9f16839bce478341f05f832d410582da8ea182ca43a582b06ca282ad347a8285fa438269ceae8250deef8212153281f2cad381b79f3981aed20281a5cb5181a56ad681858ed2817637b48127a09c8126f87880f36e4780ea241b80d557a480d2c1c280b50a557fe51d1b7fc5b0a67fa53c377f94042d7f84d4457f6e2dcb7f6be7db7f4cfc137f27a5697f1a3a36
  | 6, 17 => 0x8d6757228d59a83c8d3ac4458d05c3278cf7cf148cd5d3de8cd167898cb857028cb6f17c8ca0d4328c9434c48c4f5af58c4bbe6d8c23bada8c1d137d8be59fef8bdc03bf8bc7adff8ba85f508b9cccd78b9bd6908b5ea43d8b2271da8b004c6c8add91758adaa7d08ad9a7cd8a9f89f58a9959cc8a5210fb8a48d9188a2dd0be89d1c7a689c8999689b3f41c89aa936089931819898ef6ad897b2a7b897829f4896253f5895ba6c989223cb0892215768905f7aa88f3b51488eddf0d88e1130488acc27588a67039889eadce889927948887a3388884d6008850ec5d88489d2288438f4b883da9c4882abbba87adeccb8784d4ca876f25c98751d398872c6a88
  | 6, 18 => 0x95ec256095cb1b07959e2ef095782406956973f09566e41c956469f09547ddde953afb2a952610d5951e408a9517c0a194b7de2794b1ec2294870a889462a6f494411db79418b73394148c0a938abaa39347236b9335883192b5c9e5929660c7928c8a61925ae022925aa99c920898469201aebe91f3cf9b91ddb61391c6105f919502fe9177862591646d52914fb17d9141d4c991373e9791286420910ed57c9101eb2290e5f04790dbcedc90bdd9e190b9c3e49054342590472f5e8fa984dd8f8a93278f7c589a8f4e10cf8ee83d5a8ec1a1f08eab93b78e8c47328e6864ea8e4441b08e42d47a8e3c25dc8e24e28a8e0977028dd7f5398daea01b8d79cb19
  | 6, 19 => 0x9e67a5259e6001269e5cd5819e130d4a9ddb7fd39dd30dbc9dc9c2809db88e6e9d98a7ff9d76c08d9d4d30e69d30342f9d0a010f9cf70a3e9ce88b419cc099989c78f8e39c3d24cf9c396fc59c24bea39c1bc4de9c1704bc9c13a74f9bff08f09be6c60b9bd8e34d9ba439049b59e2809b43fb2d9b322cb09b1ca3a89b18f1829b0c41bf9aee8d859ae744bf9ae5521a9ae17f699adfa0bf9ad35b2e9a3bf80d99db699299d06f2a99a722fc99a653609924f7dc99065b9a98b47d8f9872acda9866c65b986630bc984d0a9a97faacc797ecefce978083e297737726976c1094976acbe99767b4bb970edad6970290a396ecc73d96a9270f968c30b8961699c5
  | 6, 20 => 0xa8640675a85f2ffba803731fa7e4be1fa7952b10a75a8e85a74e9660a74866a2a737f23ea6c65c04a6b193b3a6a9c5aea6500016a5d60524a582e2a2a55345bea5482e56a50fe18ba4e12297a4be5752a4af3711a4a78734a493d1d9a47b5639a472964fa461ac90a44d11e4a43e5025a40e3f6ba3c76cf5a3c20758a3c16ac7a3b0cf3fa35b9b8ba3010faaa2fc15aba2f75d9ea2c7f30ca2b8a6a4a293ad65a2692e96a22d2cc9a229e272a200b02da1c30d03a1a4289ca1986b07a17c1e64a168261ba1375be9a099afffa05fea8ea05945fba041f461a007a53b9fb4a8ea9fab0b699fa06e539f67359a9f5b79ca9f250cc89f20f4069f1317299ed08084
  | 6, 21 => 0xb0aafc80b0aad16cb0a4ec97b09b78ffb081cc8ab0813a0cb05259b8b0354bc8b01f52d1afefba2eafe88d39afc904ddafb2b93eafa9b462af91cde8af135a49aeed2774aee098d9aec06d51ae4d9ce1ae48da03ade2107fada44da8ad604362ad42a4c2ad3d7f07ad333348ad0d0a24acf264dfacbfa605aca14a80ac994144ac6ad3d3ac274723ac1f6468abecac21abd8b51fabb14bdeaba1a874ab482141ab37e728ab306757ab275a45ab21d9fcab0fd210aad67499aaa9890daa6aea6baa5b91e1a9fa3465a9d91d4ba9b460b3a97d042aa959bb84a94d748ca8f53134a8ce9718a8c920f9a8c2008ca8c05307a8b2073ba8a2a00ca897192da887ae4c
  | 6, 22 => 0xb7a16d9ab7a0e42cb74980f7b7329948b722be71b7092a82b700e6e8b6a277c8b67a93d0b67263e0b660d352b64fa924b64c3157b64b656fb62221c7b613c6e1b5f9e29bb5e6359ab5a75c9db574c73db56da05db54e4d6bb52a4652b4ec441db479b493b46dc9eeb469cf1eb463b826b44a5c02b3ec4af2b3a52b88b39e8fc4b397fd65b396dbe6b374b723b35a1d06b33d1601b331eb1fb2dc3c6ab2caa91bb2c87156b2c0831cb2ae563fb291e1d6b27f6ebcb2418cb7b23d6671b2097b55b2095e1cb1e2fe57b1e12144b1e0be8eb1dfa3e0b182236db1622509b16107e5b13e1e68b11c4d20b1102198b10c4c0fb0fc13dcb0f9c963b0bc3ca0b0ab48cc
  | 6, 23 => 0xc1ff4a7dc1abbe8cc0f47c5cc0d51054c0259eedbffa07f2bf844419bf7eb994bf2fec3abed63e7dbed5e1afbecb8649bec0ae4abe798d9bbe1e446dbdd57c3dbd9082bdbd80553bbd6f7880bd6d8793bd6aec89bd68a34dbd41694abd3bfa36bd2a5bd1bd271149bd06a8fbbd03dc54bcf6c3edbccd5329bccba423bc5e6aaebc40ad6ebc3770dabbccc613bb91a741bb759563bb5f8f7dbb1d2c59bb0b1fcfbac065b7bab142aebaa6a7c9baa22e9bba9f11a1ba4d79b0ba426647b9f516d1b9dc110eb9cf250cb9ba8c87b99bafaab9172e10b911c270b90a18e1b906c611b8fddf81b8ecdddeb8829256b87de8a4b80483eeb7ca233cb7bc3b0cb7ac46c8
  | 6, 24 => 0xc8ada243c896d4e3c8892aa6c85e2e27c82dd68ec8049833c7fb9287c7c04a1ec7b3dd99c78988a0c77e3287c779c9eec7506aeec73b7667c721f1cec71c71d2c6f2e56cc6ac31eec69d7ceec67a7361c66b7ac8c6572abbc64219f3c62d6425c624d903c60f7235c5fce89dc5ecc02bc5e1ab66c5cc83ccc5c82b8cc5a753f8c588133ac564ca94c50f61b8c50af58fc4f27575c49190d9c4790c4cc44a7ea2c42e947fc41115dfc3ee0afec3d9f4bfc3c8acfec3af93bec385719cc37259d5c36a70a6c32d7018c31ab1f0c31335c7c2fd04c8c2f284f1c2ed2864c2ebcb5bc2d53392c2d3745bc2c80b0ec295fe3ec29217a5c25f7887c255692cc203bcda
  | 6, 25 => 0xcf2d668fcf1f5ecfcf0a196ccef68e34ceb33e51ceadd420ceabb2fcce96ded5ce862898ce4c9bc7ce45d9ccce3e99bece0f522dce0e9cf9ce0c3231cdf9f439cde041f6cddd2246cdcd8e93cdc84c0acdaa002bcd82cbcecd753628cd55c193cd2dec0ecd1aac51cce74fb2ccb5ef8eccaa7428cc9ee55acc9959a9cc7f4c28cc6f2df9cc668241cc248df4cbd6d572cbc32b3bcbb4335dcb8e738ecb8e618acb546b10cb511dabcb3b497fcafdf459cafb4e86cae65f31cae48c1fcab12ab4cab05241ca45c646ca3e3813ca1e026dca119154ca01fa57c9a249c4c98f3772c96cee36c9695205c9539475c928e50ec8fc1e64c8ef15afc8eb7799c8dfd3cf
  | 6, 26 => 0xd6c85229d6b33a53d6aa2764d6a20011d6882f88d63b9b8cd62c9779d6172390d5c604d3d5ad2b4ad5a7c5efd576a894d556ff2cd53c34bcd517adbcd47971f0d4754cb3d437d8c0d41123a0d3fa9d2ed3c34567d3bc2b2ed392a66ed36aeff5d3574e75d31e4d31d3133bcad30e31cad2e7c92cd2dd2e01d2ba0339d2a96a62d289d282d23ceebad22402d9d21051c1d20c6eced2005ee0d1c3e9cfd1a8fa15d17b3865d15bff1dd14f58f8d14c825ad129cad4d11e1938d11c2dced1092d0ed106822ed0df52f1d0c70a7fd0866231d072265ad05cee94d05cceaed036523bd0336ac8d00cd0e4cfdb669ccfae1666cf9489d7cf51d68fcf4a298fcf3efbee
  | 6, 27 => 0xe1535c8be1445afae0d85976e0c0c41de08ea324e02b999de011e1b1dfc81fc3df9ff10cdf8d9ccddf51e330deabddf5dea6a551de948060de7f9e1ade58665bde57d9bdde09b268dd5fc900dd46ef61dd1acf12dd08c0fedcbcdf03dcb073a0dc935a64dc762591dc728712dc5c29fcdc305d15dbe9251fdbcda0acdb93616cdb6459a1db217dcddaecd1d9dadf028bdaddff57dada4de0daa8c6cfda962453da6a6172da1e76b9d9f26277d9ee5361d9c58cb8d950cc1fd94e00ded9217721d915c6fcd8b60999d89e39dcd85d8a91d8308ea6d80f45eed80ba36ed7ff2023d7fa6282d7ef2f93d78b84c5d7840835d77f670bd758c012d7501b3ad721ab10
  | 6, 28 => 0xea2d0593e9c994a3e99d4a46e9949102e8e01c94e8ddddd2e8dab488e8a74c1be818f791e8084e00e7b685c5e76db3f8e76b9faae7548276e7265cafe7240277e71e2388e71390b1e6fc750de6f377c9e6c58bc8e6ad8849e6833162e6478f09e5ed91fce5d31ed3e5851ccee56f4a80e54922eee53ae9bbe50a1cd8e4cbe9a2e4c6ff48e4529535e44bf4a3e4465480e420c9d3e3f58066e3d2c26fe3cddb1fe3b9d119e39f412ce39c524de387d2d4e34c2057e2fc2837e2ea8847e2e5553ae26d66a6e258feebe24a1e00e20d0ff2e20ca49de20b746ae1f6d9bee1f37221e1da089ee1a42ba9e1a1478ee193ab3ce1908464e1838ee0e17316d0e1662407
  | 6, 29 => 0xf1c54858f17bae20f1540c33f140103df12c88d9f111f2caf0dfa119f0aab745f0846cf8f079d4bbeff707e7eff000bcefd39fcaefc4845cef8a8668ef8954a5ef8767c6ef83fb64ef5b6be3ef44736bef14b6b4ef0278deeef7db6eeee71f2beec42951eea328e8ee91f4d6ee75cb74ee67430eee2ed60bee0c7ca6ee097ea9edeb861cedd40499edc1ddeaedbefff9eda0de5bed998208ed46bf4ced31c14ded0ada81ecc9f989eca47c94ec9a16aaec65199fec5a882cec309526ec27a940ec03be2febee0636ebdf2b88ebcec3daeb8e5191eb47f42feb3c08f5eb31ef33eb1f7288eb09c4eeeb05c166eadef20fead48cc2ea89261fea835972ea43091e
  | 6, 30 => 0xf7db06d2f7d1e236f7c4574ef7c35fc2f7b0afe0f7ab3966f78afa1bf78a3a6bf755084ff71f5607f70c82cbf6d3d079f6af970df6ae3eddf697610af696361ff65ab266f640031ef63140fcf6306f6ef6292024f6237493f5caaa58f5958712f5770421f5729ff1f55b080bf529efbcf5284611f521735bf51e8428f4bfb239f4b2f25cf4a80ea5f4390194f437451ff42d904af42a6035f419d64cf3fe84cbf3f760c6f3e33b65f3d0de4cf3aab9eef3a7e4adf399e719f38ffd74f38c43fbf36d82f4f36069f1f349e56ef32fa233f32e0975f318ba09f2e0e0b2f2cdc665f2a7b241f29a7b97f259198ff2571e56f239a3bcf233cd0bf22fe81af1fef822
  | 6, 31 => 0xfff5f0e3ffd0facfff8129f8ff77a274ff721fcaff3e8fb6feed8198fee3345ffecdd530feac6493fe5f5a71fe5c5798fe5ba9d5fe4037ccfe1b8a5cfde7175afde21f8bfdd9a0c4fdd4183bfdb11812fd7ab4d6fd620378fd122468fcdeb9dffcba9f44fc7bb2adfc754e23fc61ee09fc3f5ce1fc2f652efc2bfb74fc22f347fc21ed86fbfc97a1fbe68c7efbd7064cfbd5e769fbcf9a3cfb955065fb8ed0e0fb796c66fa831b1cfa34586cfa1bc2f8f9da8477f9ca245af9af8bb6f9ad246bf98e4dcff97cfb52f966336bf957da7ef93d9d98f931a25ef901f565f8d901d8f8be2487f8b83da8f8687030f8546b88f848d97bf82fa3f7f827dee3
  | 7, 0 => 0x124459e812334a8711ec63dd118415ad106c54670f44d89a0f2719d70f1eff980f17701a0f0ead360edaaba30e8d9c1b0e550b770de4cd140d6be8b10d117bf70ce43a660c8c18d00c70ab4c0c2ba1bc0c1e0fb00bfd29e20be6dea20bcba88c0bca0ed40bb36be90b6c126f0b16ead40b08a5340aa499fb0a79b2480a4417b20a39ffc80a16383f0a08b38608f1043b088a56b9082865d507c55030076fc367070b8b61062ffba005f830d405e3634d05d6c4a8057636d10510e2c30493c42903f7bcf303f18df103bca05f03a832ad0379f65f0362b54c02e808a8026c869b020db15301e84d9b01c6001801b2c1cc018f4fc5016d9bbd015f8259014f851f
  | 7, 1 => 0x20becc1920a7b9b4209ed33920551e27202ceb24202176121fd71eb71fae1b561f8cd82d1f8ad2b01f89cf411f55ca211ef017c61ea5a3a11e7a4c971e174ac61ddcc2931dbcaf0a1d8bfa8a1d7387331d359c9c1d17eb751cf9f2f71c3fcf2e1c1e203e1b71acbb1b459b1e1b3803a81a85e84a19b2fc521939e4a7192509c018f2c5b918d5c57c18b112a418a174fb1894248718553b8c180c76d117f0928317c7484717b1e578175955b2171e6d4c171a09dc16ffe83716b3346d163fb4f01626e11e161b69e2161a6021160d881015f8dbed15d410b615a2cd4f1585f021154e8da2152660af13fcd05213cc6e11139796961315aa9d12da964512b00013
  | 7, 2 => 0x32f2db7c32d17fed32c5a3a731df1fc631d0664731b5c2bf30feeab530eb058b30b798ad30ae37a43079448f305da944303a609e30292c8c3007c8a22f66044a2f42025d2ed1d1772e8630102dc29db62d5bc8472cde9d762c408ad32c32355e2b9dd74a2b73ae932b7091a82b3154af2b082d7d2ae4127b2aa95f592a7742462a0c2e8629a5ce4f29985342295269b72921f1db28bb1c6c2872a3e3286d940f27a9369e2798754a275f05b426c6013426706f7225afffdd24bd588b24410ba823d46133230430f022ba4609228b7c5d2280090f224a6c21224330a121e2452b21af3faa2191336021617e8321265fb1210a21fa21022e8420e2636a20d03fae
  | 7, 3 => 0x42452c1041f0782041e6f0b941bb1616417809a1417107ed415dc5924152a43d413e7adf404e3ba5404c1ab83ff7bcb13fb498393f815f653f6cfea63f5a45283f4be6643f4555133f3ee80c3ef4941e3ee69dc93ee2b94e3ebe51233ebb18ef3e59796f3d8426a53d80d7603ce4d3aa3cb3fb203c7bd9793c5510193bfb10a73bf04efc3bb6e7703ba312d83b8df5893b368a2d3ab0b2b13a757c0e3a1a05d839d1f21439099b5138e9832b38a2ea3a38586a86380607d137db2d8737771cb836c6c1c236988f2e3650e1733630cb4135cb0aab35ca3ba9359ee432356ce679353e7f123517fd0534fdd67c34ac840b34406b6c33b8109c33837d2e332b1feb
  | 7, 4 => 0x52ae618d52a0fa6a51fcbf625191d777518b370f5174c3e15137fb2d5061616e4fd7c18e4fab78154f962bb74f538aca4efb44a34ec473324e6984f84ccc30344cb2de444c48e77c4bf9ab854bedd2524b87b5b54b20f6124b125ce84abb43d14a8116dc4a3b72a949dd318d496e378148f4209948eac49848bd299f48aae23848a9c9e5488d4b2a48871ad0483a5bca4826aaa648237d21480faf4147edb75b47d492ad47c024fb47a3406047a02cda478b922e47567e1d46f5720c467eca5d466cc65e46526a4b45c6c5f645a7291645858e0b44d2a49744cd8ba644ab510144134e1e43c841a2439e6ad84391aec94378ab1542e4a60942e44d0142519773
  | 7, 5 => 0x63e5f59563e146f7634b1b5f630f6d46630453b562fca41062f17b5662eba986622e3010620a069361d08b6460bedd0f6057c17c603a96505fd4322a5f9358725f5e99b25f342d125ebd30795e50cf7b5e21020f5deae25f5ddd91eb5d316e245cf8756a5cac16d55c6a85675c2414715bdf3a955bc527de5bb888265b1dd74e5b1d7e1a5af2ac975ac627ff5a8dea5b5a47aacc5a2b112559c8e7f358d9928258b901d35877fa3e5868c69c582ac4675814c2a05796061d57458f9957272ed2564b3cd555eb9d8e55aeb3d5559137c05589eee9550311a155020d495490a167543886a753f02c76538f08b65363b9cd5336c4b3532e3a785312c5f152c9a3f1
  | 7, 6 => 0x7348ac0c73347c5f732a39be72ec96b072a13f7c7267a01f7258b1b572564be5724e41e97241310d721d92e3719eece6715a4da07154cdd07106cc5470d3a4ff7073f9227042e5707033902c701fed406fc3250c6fa3e4d76f79cb5d6f005d696eb8c48b6e9d282a6e8de9e56e7efcef6e61cbe56e3bb3b66df4b5176dc335426d861f7b6d680c466d1dab076cb2d9e26c8a96316c32f9246bec228d6b5d19136b522dfe6aa0eefd6a685c4b698a790c6937222d690b827468980c17688524ec685ec6806792c4c56791bbf8674cea1066ee140866aeab3c6667df9965dd641f65d47e88659b03596591f9d7654fb938649fba6464907a3e6458988063ef1105
  | 7, 7 => 0x8404865383af7cba838c013f833d55c3832882078312195e830c866c825a960681c552ef81a745828188fdea81858ed281762f4e81627c5e80f57ee980ab766b7fcd76b57fc1894a7f409ff17f27a5697f0c20f67ef4ad0a7ed2a5c77e965bcf7e7223f37e35ad697e22fe397df8037f7d2b273f7cee23687cd361327c9b47687c950a7c7c57754e7be6301b7b0361b87ac4db557a9ff4167a48bd8f7a0b16867a02a0f579a9860c79a537ea7960af4a790e546e78dca9cc77d9125877ab7b6b771c641576a9703f7660e1e275c42f187516dd03751231d775048c0f74eb3815745c9982741dd33b74182e8673faa94d73a10944739b37747393ac71734b512e
  | 7, 8 => 0x9662c9ad95782406952eb89c951a015d9517f2b894d6bacd94c255de94be5f37948e69c294594ff1941cf5fe93bf125d93a8e52892fcc0fe92c6497b924aa83892144c3a920b510c91824fb090f64d1490d1231990cfbd669075a0f38fdeb6248f41f53b8f3b9f518ed28c278ed12b8b8eab171f8e18c7588dbcb4bf8d1cd3b28ce7822e8cc84f308c3b6f6f8c0527e28bcb870b8b9f428d8b5777db8b4b63138b44f7918b423d8b8a5210fb8a2dd0be89f2af56899f276c899a1d6c89984c2c8940854588e389cb8887a33888489d22882b406c8784d4ca877f6e91877a05e386ad418285865e5184c7bc7484b372238487418d84781831846eeb70844e8c2b
  | 7, 9 => 0xa47b5639a4587316a4364f7ca419b5eda411e386a40e3f6ba4099cd2a3e1ce29a3c1916aa35b9b8ba34b9d99a2f70a70a247a7a9a1f58439a1e69e23a1914e09a17dfb94a1744675a128a7f9a12692bfa1252ee1a118210ea0bbf2e4a0363b04a009f5a39fa06e539f250cc89ee6a9849ecd512a9e940df79e1c30839d5e30049d5350339cc3a3ad9bf6c76d9b982b989b94aa399b8d1f639b7fd0d99b748c6c9b124c229aa23d449a7222d499eb53cb99d4cfb399baad3899b85e059994ebf6996276b498c79f2898bfbb1e98b1ceb298b1203b9897600c9866c65b982c4f7897ae1edb9770cbd3976c1094975f5cd397462cc69705bd1296d86763968c30b8
  | 7, 10 => 0xb339200bb31b59d9b23e2303b2097b55b1e4b311b1bffe53b1b8988bb14ad11eb135e975b0fdcf90b0aafc80afd80716afa6bb21af50e1e4af255eecaf0b2ad6aeb7af00ae73ab0eade03903add2b44aad79798cad702786ad26063cacf264dfacaa2543ac274723ac1d3084abbbcfadab977276ab46f4ebab40b2e1ab306757aadcc891aab94d16aaa2c341aa665df4aa56b0eaa9ec70d6a9eadbe7a9dcc71aa9d91d4ba9cb85d5a938dea6a90da511a8ee6b68a89c927ca84b1e56a8467e7fa81eb658a7e6d9eba78fc8c6a770a8eca73b5481a72cb610a68749fea640fa7fa621f8e1a61901dea5daace4a5971b76a54ecae0a528afa3a4e0e174a4d37abc
  | 7, 11 => 0xc7f88532c7c57d6ec77411bfc76568c0c76386dbc741cdb8c7331069c6f6dd37c69e5b87c5bf37d0c595a012c52bd1ebc3ee0afec3d496f2c36dbcdac3241344c215485cc1b8cce1c1a6c357c19def7bc16499bfc12ac35ec11ba2e8c0ff0812c0f782f1c0908743c07bd1dbbf278803bf0a26b2be93d5d5be3e09b2be05a9d9bdf5bf05bdf13c27bd2a5bd1bbccc613bb15ebe2baa6a7c9ba604a67ba2f3eccba29a772ba214cf7b9b39c35b99bafaab96ddd72b90fbe33b8a38d36b88b5bd3b82973f6b75b665ab6decedeb6c32de6b6bdc2dab5ea86b2b596ed96b56fff38b56cc01eb4ec301bb46371abb4326b4cb40a6e1cb3e83619b3db175ab374562c
  | 7, 12 => 0xd92422a4d8ff4298d8d9ab71d8823293d8474888d6f089cfd6c405c1d688d8a8d65b968cd63876add59a670bd54851d8d4e0f7a6d48982add470d188d455e4e3d389cb7ad3574e75d31c2c96d300a97cd2dd2e01d2c3096dd2a743b3d2a20f2fd26a2f55d21051c1d1d573a1d1bc1e68d18a83d2d184dcd3d177cf2ed10e6e61d0d88691d0a89e3ad0926fdecfe6266acfb53908cf9489d7cef2bedbce73601dce45d9cccd904cdccd74add0cd63e54bcd1aac51cc8240dbcc7c5401cc52fc47cc32a5d2cc0df84fcbccfbe2cbc28f32cbbc0e87cafba60fca119154c99968cfc8dfd3cfc8af0fabc89a1ccac855f3d0c842cd44c82dd68ec8260f00c7fb9287
  | 7, 13 => 0xe8d4aa45e8c6a798e8af2cb3e841eceae8385648e7b9921ae780277ee77d6f2ee73b03b8e679dde9e65dcce2e62dff76e6269d33e5cdedffe5c91755e58c4f83e4e4d60de3c2c9b8e3b56dcde37e98fde37576fbe36ea448e3670504e32ad4b5e3146977e2deaa34e2bca707e2af65f4e29a57dde2452de2e1f0e0f7e1d77d20e1ca46e0e16cd425e0d85976e0cef8bae087f09de0566840e02b999de029195ae0264986dff4e7ecdfc9bf59dea21067de8a28dade6816c1dd46ef61dd1986c8dd08c0fedcfc5b14dcb073a0dc5c29fcdc4caa88dc17fcc2dbc68846db87de04db829e52db449c1ddafe146fdabb01c4da962453da8db153da48a5b0d936e73d
  | 7, 14 => 0xf9c3c08df9a2f3d7f93d9d98f93c1e68f92484bef903cb25f8efb676f883d8c9f83217c9f7c31e9ff6fb25f0f6dcc6b5f6964f69f5f369dbf5d87be2f5d4fae7f5844cf6f572896bf4f5ba5af4a63eb7f46ed8b2f4477ad4f419d64cf3f2a432f3e33b65f3a820a8f34d67e2f29a7b97f243b004f21c6213f1983a83f09ff731f097a185f080d66ff079d4bbf0756742f07275e5f03eb5e9eff000bcefc67187efc078a4efc00fecef8767c6eece187deecda2f7ee75cb74ee727ffcee6ea338ee5d229aedb84eecedb0bbf3ed9dd071ed6bfe7aece3752beccb79d6ec9f223aeb695606eb4e11fceb47f42feb19ef60eb07a57eea23a3b8ea223379e9659787
  | 7, 15 => 0xff919ac7feaf9a4cfe6049e1fe5c5798fe1e8481fddeb30bfdc74d45fda292c9fd669539fce59ee2fcce7ad3fcbb7f84fc41fb02fc27d2cffbb83733fb26f5befaf9c55bfad5b528fac09c7ffab62d82faa326a1fa6fd017fa1bc2f8fa027900
  | 8, 0 => 0xfe5c5798cc7c5401c1b8cce1b4ec301b9a7222d494d6bacd8ed28c278c0527e27ac4db557033902c649fba6448f420993bf04efc2b9dd74a2a0c2e86026c869b
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x1082108060020101c00c02038098240141410812026090000084107
  | 4, 0 => 0x10820e0000000a98209015408520084108402002144020842103544c420080180406000000020060101c00c02030010820f0d3248100042880000c0101a8980402004044028884900c04c120000202208002144029a821020008410740080406003004068282102d05042050020220101304802026090032084205001922080021041c0080081d4440201a0a084080021040602209000010410480982401414108100082082001001030010820e000000128282102000c1100808824014c21480298809008008510084a10405414108160842103524c02010000000940214800008208254041202a09084050010080e1a6490250504204
  | 4, 1 => 0x80081801011000010820f0010080c0042083800841070010820f0010080c00000040000000400000005493108000086882000841070010a2014c21480e0020101c0040203a890840541410810004288200000000000802060021041ea262100000c010100202200000000020060101d05042048008040701304800004288053484202800804060030040c0000000c0441200a40824050421081a9a82102000c1100
  | 5, 0 => 0x20820800320416828210153085203629884000000000c00420828000000600202208002104061a86101000c0101a69084040040040c0000001c048520000190206000000119264100400c02030000000200304418006088300000003a0a084090821080400608830008410700000010000000000060080801001030010820a002004100000001001001030019020a00200410006288000040101a89884000000001c0082083000841060000000e000000040000002d050420200192208000000120220900001011000000000600000018000000200085100000000020040441800808800008410600000002c5310802084210300000002
  | 5, 1 => 0xe0041041000000020010d104000000060021041c00000012048020080a004040000000a9262100000c81030000000000000010000000200085100208804014d210804008208200000006002002060010040e9a20100000000060000000400000020006408180104106000000100021040400820820000000400000007042108180080882000c9104a498840000000008000000400000000a0a0840ac130080800808828010010300200206000000000080081801011060000000c000000200080882800000020010a2000000001e1a86100d11092020019020741410810000000180000004002022035130080a9a42100d0085203
  | 5, 2 => 0x192208004104100000004404c12000000000b01200800000000100104106a62024040010040d0a421000010410400202200004044180042881d11092010010a20000000002828210280000000000000100000000c004288000000002a2192403503248068282102404c1200a090840400404418000000380000007a6a104040000000e8880900d4484202a2192404c53108000000000c04852000000000c000000100082082504c42000020220c0030440000000005244020000202208c13008021042100b10842060020820c0000000a926210000000006a610a4000021041c0042880001041060010820c00404410006088353484201
  | 5, 3 => 0xa69084040000001e908090040040203000822040021041e9a4210142508202002082080021041c008088280000002001802034131080000000008010010342882401014008040000004000851000010820e004104180080081800c110080982400000000040042882500852000010a2060021041e9080900531012020000000e002104140082082001011040020020600000004008008180085100629884000040040c000000080000008a0a0840b51310801926410000000002a88804040021041c0042880000c91040000000a0000002000820824004020300202200c531080000000025050420400188200000000040000004000c1106
  | 5, 4 => 0x10820b0d3248129262100324c820200200207511008080082083001001030000000d444248040000003b14c42000000000c0000000800000000010110400000010003204140000001800c81030018a2000030040e1284101000c0103800804060000001c004288220040203a090840485210800008088300085100a69004000030441a9842900001011060018820c0040440000820828010010300202208000000200000002000000080000000d094208080042083534842010010820b011048000020881001041050010a20144324806926210000000003a898040348018802828210280100103a898840101304800002008080000004
  | 5, 5 => 0x10820a0021041a8864900800c810500208209094208080042083c04412000000000701104800000000100104104002082080040040e1042100800000088090a4000040040c00808820010110462988401013048020020101800000010010820e000000229a2010000085100a89084050130480000000028010110400000004004044120020101800401030000000a002144000000003904402000010a2080000001c0040081c04412000010820c002104180042083314c4200000000060040441800200818004110600192204000000100062880000000000020220c004104180080882800000070000000c0000000c0080081800c0103
  | 5, 6 => 0x60000000602609000010410500000010000000000042081410842060000000685210802026090050504204a6908404000000200000000544c02000010a200c1300800004008180000008000000100021440000000008000000000202209493108000020883000000060020820a00000010004288041084206000000100021041c008088353508202002022000010040c008088040441200000802060000001000000020010410400000010003044180042083b24c820200208209502148008220100314c42000010820e0000001c0000001304c0201000000100000000000000030000000420880400004044000020081d3101201
  | 5, 7 => 0xa6908402000000080000001c250820100000007013048028262100000000080020220cc13008000082083001011060000000000000001884210300101106a0a084040040040c0042083800000030019020600410412a262100000841070000000ec53108000000001d34842020020220a0030441a8840900800c9104000000080040040c00000045050420240900401484048000000000c04c12000021a2080032041400808825110920100208208000000000000002000000040010020800214402a042901800c8103a0a08409493108000000000000801040010820a00000001824010054440200a690040000304418006008180084102
  | 5, 8 => 0x802074432480a9060900210802010000000c000000000042083d110120100202208004104169060900000000040000000ac110480000428800008410786a184040000001000000028008410700200206000000000042083001011040000000800214400008088000000004800804060000000c0042880001041060000000151100806026090053504204a4880400002104040000004001001030010820e0010040c00820820000000400202200004104100064882000c11000000000e0000002000000038010110680882400000000200064082d148020084a1040400410412886490100000008002102020000000e8242101000c1100
  | 5, 9 => 0xa41824000032040c000000000000000a4988400004044100000004000851040000000c0040040c0082082d44c02020019020b0010080c0000003001081010020820ac53108000082082800000000000000a8521080000000000000000300000009444248040064081d11092020018220c0000001c0060081d0085200000000080040040c0080081801001030000000e004044000064081c04c120000202200000000200000002800c0101809824000000001c00640818010410600000005444248040000001800000000000000a00410410008008180100103002082094121080a906090051109202a0988401452008000000000d44c8202
  | 5, 10 => 0x20820c00410410008208200000002000000100000000800000033248420100200206002144028884901001001030000000c0021041800000035048420200182201443248080080883000c8105a819240400000022006010180000008a6a10404004104129a84100800000030010a200000000180060883000000040000000501400804000000080000002a2212404003204140000002530852000000000e0021440c000000000000004649904020040040c0000001510c92020019020a000000180000003800c0101a819240400410410000000451109201000000014d4208080000004000000020021020200410410006408180000006
  | 5, 11 => 0xc11060020220c00000008000000453101201001022034442480aa26210000100103000000000032041400808800000000800202208004104100064082b14c4200a4980402004044118a6210053484202
  | 6, 0 => 0x20220c0040040c00000040000e100002082040031440000000018000000500014200000000140080880000000010000000a000000080042082800c1100a4988400003044000000003800000000010a2000000000c00420838000000800000010c93208050240100d308520000000000000000000000001000000000010820400000001826010100000005000000060040440000000020010010300000008852108000000001800000030000000e002044180000003800000050000000000000000000708100080100000000080000000c000000180104106000000080000000c0020880000000010010020600000010008208200000004
  | 6, 1 => 0x1000038400004288000000003002002020000001400648808000000300000008003204161284101000000080018a200000000140000001801011050000000c00000010000000280012101000000075110080800000035348420286a184020000001000808828008410200180202c5310800000000280000003000000080000000800000018010110000000004000000100000002800000050000000e003104000000002801011060000000600018400000000180000004000000100000001000000028000000300000008000000100040880000c51000000000d452008000082083535082010010820c00304418000000000000004
  | 6, 2 => 0x242020000001c0020081800000040000000c0000000c008088200000003000000060000001800000038000e10200000000000000000000001800000060000000740324804000000180104104001902000000001000428820000a101a090840400210404008208200081101000000080000002288849010008410200000000000000040000000800000070000000e0000000c0000001801081020000000c003204080000002800000070000000a0004840800000028000000600000008000000080064081800000020000000c0000001400000000000a100001082000000001c0082081324c8201002102040000001c000108000000003
  | 6, 3 => 0x6000000000000001000000030000000800000004000000380000006001082020000001800000038010d102002022020000000c00820820008510300000004003104080000002524c02010021a208000000200020080000000050000000600310400000000380000002001822000001840000608800000000500000010003144000000002800000080018220c0000000c0000002800000030018a2000032440000000030000000700000006000000228a40100000000070000000600304400000000300000005001902020000001000820830001210100200207444248080086081000000040019220800038404000000300000006
  | 6, 4 => 0x1c2000000001c0040881000000040018220000008400000000000000004000000074d2108040080880544c02010000000600210404000000300000006002022080000000c0003080000000000021a202000000200000003000000040000000c000000140000000000c41010000000600410410000000180000004000822000000000c0007080000000000000000a0000000192641000000000600000008000000180080882800000070000000c0000001a02801008000000300000006000000080000002d34842010000000e00000014000000400000000000000060043040400000010010010300000006003044029a4210080000004
  | 6, 5 => 0x80206000000100005080000000060020220144424804000000200101104000000080000001800000010000a1020000000c000000040080882000000030010020000324410008088280000007001822000000001a88649008000000400000007503248068042900000000060000c200c130080400000008000210200200206004244040000002800021010000000c000000200000003000000010000000000320404006088000000004000802000010040000090810010d1020000c2040040040c00428800000000200000003493008040000003801011000000000c001044000040880000000030000000000000014000000180000003
  | 6, 6 => 0x20820a004044000000001800000030000000400000000000000380104105000000080040440000800808000000486a184020002840400000030000000200108200000000180005080800121020000000e0000000c00200808000000300004200000484040080081800c410200000008000000100064081800c810500202200000000100001081000c410000180206c9320800000000300000002000000060040040c0000001000c510000000002000000200005080000000040020220a0040040c000000400000006000000080030040c0000002000000030000000e000000040042880000000030001c20000000004000000180000002
  | 6, 7 => 0xc20000404410000000280000003001882000040440000000020000000300000007014008080009081000000000000000a0040440000000028000000300000001402148000000002000000070010a200004044180000003800000030021020400204402a2051008010110400208208000000000086080800000050000000600000010008208300084101a221240200404408000000280000004001922080000001c000308000000000000000020030040c00090808000000400202200000000200086081000841010000000c00000000000000080000006000000060000001400000028000a1020008220000404418004288000000006
  | 6, 8 => 0xc0000001c0000002001011060018a20000028408000000300000004a6a10404004204080000003800000000000c2040000000c0000004000c81050000000a0000000400808800000e10200108202004044080000004000000080020020600000000004288000000002a49884000003840000000020000000300000010000000140060080c04c12000000000e0000001a98429003248420100000008000000180000002000000050000000e000000180001080800000070019220200000018000000300000003649904040040440000000040000000500202200004044000000003500c92010019220000310404002008000000008
  | 6, 9 => 0x21020400420404000000100000007001802000031041800000038000000300000002000000169880900800000070000000c00000010006488200000005000000040000001c00208805050420200208204000000000020880000000060001c2000000001a8064900d30022000019020600000018000000300000004000000040000001c0000003800000040020020600000008000708000000001000000060000001c0000002000000070000000e000184000000004000401030000000000214400000000200000008001822000000000c00070810000000000208202000000100009081000000040000001000000008000000280000005
  | 6, 10 => 0xa81924020000000c000000300006102000000100000000c0000003000000070020820c0000000c004288000000004002082020000000c0000003000000050001420000008402984290000000002002022080032040000820808000000100202208000000040084881000000070000000c0000000c0000002511092010000000a000000100000001800841020000000600000018006488080000007000802000000000c0080881000000030000000000000014000000280104106001082040000000c008008180084101000000000000001c0000000800000080000000a000000200000002000000000000000a00018408000000000104104
  | 6, 11 => 0x84040000002800000050018220151300804008408080000000000000100000001a906090000040101001882000000001800000030000000686a184040000000c000908000000005a21924020000001400000040000000300000010000484000000004000000030000000c00000020006088000000008000000070140080688849008000000300000002000000200000004534842010018220000000014006088080000000000000020010040c0000002000000010010a200000000140042880000000030000000c0032440288649008008410100000002000000200062880001011060000000600404400000000180000003
  | 6, 12 => 0x80021441000000038000000700180202000000000020081800061000000000a000000100000001800000000021a20200000016886490100000004a22124030140080400000010010c1010020820400000001826010080000006000000000000001400600800000e1020000000e00038408000000300100103a2192402004044000000003000000040001c2000000001000000038000000600000006000000180000002000000060018820c000000000000004001011040000000c000000140000002000000050000000c0004840800000030000610000202200003144000000004000000050000000e00000010000000200084100
  | 6, 13 => 0x182200000000000000001801041010021220400410410000000000000005000042000002840000000030000000300000008000000200000003000000060000000800000014000000200000003000000060000000c004288020480202000000100000001a128410080000004000000000000000c00000010000000600102202000000080000000000000040008020600000018000000180104105001082040000000c00000028000a1020000000ec932080000608800000000100000006000000080000001800841010000000600000004000000380000004001882000040040c0000003000000000000001000404400822010000000002
  | 6, 14 => 0xc0000000000000010010410200202200000000200000003800c91000020220a002144000000002801011050000000c0000001400808800000000200182200000000069a401000000000686a184040000001000000038000210100000000000000040080882800000010000000a852108000000002000000030010a2000000000c0000003000000050000000200000010000000200000006000000100000001c0000001c2508202000000080000001800000018008410000000010000000100000002000000070001c200c13008000040880000000040010a2000000000c0000002000000030020220d08210804000000080000004
  | 6, 15 => 0x8000000000000000000000050000000a003244018a6210000000003000142040000002000000000000000400000000004104100000002800c9100000000094d420808000308000000005002002060000001c00000010008510000000008000000000000002000841010001c202004104100000003a04802000000000a0000000c0000001800000010000000e0000001c000000200101104002022000000001000090810010010300082200000000200000001801011060000000c0000000c0082082000000030000000e0000002202209000010910200024204000000129262100000000080000000ac9320808000000180000006
  | 6, 16 => 0x10820a000000069a4010000000007000000100000000c00000010000000500000002000000180000001c0500201002022000040440400000028008510000000006000000180000003544402010000000a000484080000001800000050018a2000000000000000038000000800000008000000000000001800000050000000ec130080000000038000000300000002004044000042880000000070000000c00210418000708000002101002122040000000c00000020000000600014204000000200000002000000070000000600018400000000400104104000242020000000c0000002000000070010020000410418000000200000006
  | 6, 17 => 0xa29004000000002000800818010110400000000000000080000000800801030001c2040000000698429000000000400000010004204080000000000000040019020400214400006088342508202609804000004840400000030000000300004200000000100000004000000080000000a0000000c000000200000002000000080000001c00000028000000600000006000000000000000d44c02010020220200018400008088000002100001882000041041400640818000000300000000000384000001081000000020000000a0000000800010808000000300000000000000100086080d3101201000000060040040c000000180084106
  | 6, 18 => 0x10a20800410412a064901000000040001c20000000020000000000000004000000080000000c0000002544c020100000008000184080080883000c010000210204000000100000004000000058410840200000004008408080002100001902000000001c0000002000000070000000e004044000000004000000080000000349300808000000380000004000042040000001c000000300000005002082080000000c00000045348420100192200000000158260100800811000000c202000000140020081800000030000000e0000000000030800000000400014200000000100000001000c51000000000800210408000000220480200
  | 6, 19 => 0xa8980402003244000080880000000070010a2014830480000050810010410400000008004004040000003800021010000000c000484000000001000c410000202200000000180000001000121010020820a0001840400000030000000660980402004044000082082000c91040000c20200000018000000200000006001822000000001800000040008510000212204003044000000004000c910400000006002004140007080800000000000000d444248080042081000000060000000600304400000000300104102001082020000000c000000200000003001902060000001a0260900000000040000000d4432480800000020000a102
  | 6, 20 => 0xaa2201008000610000000002000000000000000425082010000001000000010000508100000003a6a10402000000140000003000000040000000000404400002008053508201002082080000001400000028000000300000006004104140082082000000030000000c0042040400000008000000600000008000000100000000800000060000000c002004080000002800000030000000600018402a2201010000000400182200003244100080081800000060000001000000008000000300104105649904020000000c0005080800c910000180202000000100000004000000040000000c0000000c0080081800c5100
  | 6, 21 => 0x4000000100000003800000000000000a0040440000000040000000500014200004104100000000000000050000000600000012a260101520c1200000142040000000800000038000000400000008000000200000002000c8103000000080021040400000040000000700000008001004000000004001041040000000a0000000c00000018000000300000007014008080000001000000080010a20800000014000000300085103a6a104040000000c00000020000000700000002000000100000004000c81020001c2040003840800000030000000380a00403484048040009081001011050000000a00028400000000180000008
  | 6, 22 => 0xc2020040441000000020000000500000010003004000000002d24c4200000000060000000d826010100000006000000080000002000840810000e1000000000e000084000000002800000060000000740324808008208300100103000242040040440800000030010d10200004200000000140000001a04802020000000e003104080005080000000070001c204000000121284100800000020000c200004044000000002000000030001c204000384090a421000000000100004200000000100000001d31012010000000550304808000000100000001a010a40000324404000000200000000000000020000001400000010000e101
  | 6, 23 => 0x6000000100000002000841010000000600000018000000180000003000000060003840000808800010410500000010000000180042082d4440201a09884014c4048040080882314c42000018820000324408000000180041100000000020000000c0000000000000040020220c0000001c00808835348020000208208000000180000000801011040000000c00314400000000300000001002022080000001c00000020000e1010020820c000000000080883001011040000000c0003840400000008000000400000006000000100000000800000000000000e0000001c0000001b04c02000010a2000000001c000708000000008
  | 6, 24 => 0x208208000000140042880544c4200000000080021440c000000200000003000822000032040e98429000000000500000008000384000000001800000080000000a0020040c0080882800c810200212202003204080000004000000040000000800310400008008180000008002022000000001800000008000a10200024204000484080084880800000070000000e00000018006088000000002002002060040440000000018000a10000182200004104140000001800000000000000c81200800000000180000003000000020000000800000030000000200000006000000169a42101000801000000000600000018000000380101104
  | 6, 25 => 0x2022000042440400000020000000800202200c5310800008088200000002001882000004840800000028000000500000000000000200000003000061000000000400000020000000080104106a210240200000014000000400000003002022000000000c000000400000005000000080031041a88649010000000700218204000000080000002800c010100000010003244100000004540c920200000000000000040000003000000030000000600000020000000180000007000042000000001400070810000000500000000000000180000004000000050000000b511008040000003000000060000000c00000010000000280000003
  | 6, 26 => 0x10820400000018000000380000006000242040000001c000708080000006000000060000000400640818000000400218204000384029880900c350c20100000006000000000000002800c11000000000e00000008004288000080100000000040000001000090810010110086a18402000000140000002000000040000000800000010000000080000000001802060032440800000000000000284a10402000484000001080800000060021a2040040040c0000002800000030021a204004104140000003000000060010820000310408000000200101105000000020030040000000008010410500000006000000110240100800c8102
  | 6, 27 => 0x10a200000000100000002000000050000001000000018000108100000007000000000000001e9a84100800000040000000a0000001000000020000000400200206004044140000003800000000000000e0000000c000000180000002001882000000002000090808000000500000008004104100080081800000070000000a000000219264100800c11004090040200000010000000380000005002102040004840000000008010d1020020220a000000180080882000c4102000042020000000c0000003000000070000000600310400000000200000005a6202404002104040000003001001036298840000304400008088000084105
  | 6, 28 => 0x6000000100000001000c11020000000600000014000000380006100002082080030440000420810000000600000002002104180000004000000040000000e000084000000000800000060000000c000184000040080d40c920200000006002144000000004104402000020820a003044000080081b24c8200a41824000000001000000020010410500000008000000100000001800000040000000600000010000000000000003000000060000001c00000020000000100014204004044100005081000000030000000e004044140000001800851000000000c00304404000000400000006000000060000001c000000080101104
  | 6, 29 => 0x800000018000000280081102000000068521080000428800000000600024200000000100000000800000010000000e0031440298809010000000600000000000000200000002000000080000000e000000140000001800000010010a200003244080082082000000030001c20000000014006088000084101000000080010040a8880900800000080000000c0040441000050800000000400192208000000140080880000000030000c20000000000000000400000007000000060032040c006088000000006000000080000000c00000028000a1020000000a000000200005080000000030000000800000018000000200101104
  | 6, 30 => 0x10a200000000140000001a10802010000000f4d2108040064881000c01020001c20400000014000000200000002208804000000002000070815110920100200206000000140000004001011060000000e00000014000000200101100a4988400004104140000000000000010020020600000020000000280000004000000060021440288649008000a1000008020000000014000000180000003000000020000000c0000001524c0201a888040200000000000000180081100000142040000000000000008000e100a819240200000010000000200000006000042000000001000608810000a101002082080000000c000000280000006
  | 6, 31 => 0x190240100104402000010820200000000000000280000003001822000000000000808800000000200000000000484000000003800000070001c20200000018008008180000000000000060040440000000008000000800108202000000040042880000c81030000c200000000140000003001001030018020200000014000000080104106000000080000001800000010010110000000000004044000003081000000040000000c0030040c0009080800000030000000600000019024010080002101000142020000000c0000004000000080000000a002144029a42101000000060000000e00404418008088080000004
  | 7, 0 => 0x40003840800400808010c101001082020000000000010810004010000000008000000100042080800000070000000a0000001400000018000a101000000060000000c00000018000000600200202000000100000000801041010000000c000284080064080800021000010a200000000000009080800061000020820200000000000000180000002000000060000000c00000008000a1000000000800000000000000180000004001022000000001000000020000a1000000000a000000000000003000000060018020200008404000000100000001000000000000000c0000001800811020000000000000000000000080000003
  | 7, 1 => 0x100007080000000040000000e0000000c0000003000000020000000c0000000800000020000000800000008000000140000000000000030000420400000008004008080109102000000080000001400620800000000600000000000000180000004000000070000000600000020000000180000004000000080000001c00050808000e1010000000c000000000000003000401000000000a00400404000000100000001000802040000001400000000000000200000006004344040000000800121010000000e0002840000000040000000400188202000000140000002800000030000000400018400000000300000004
  | 7, 2 => 0x142020021040000200808000e1000000000600000014000000300012100000000040000000800000018000000200000004002104040009081000000050020220000000000006088080084102000000000000000c00648800000000500000002000000000000000800000040000000800000010000108000000003000000020000000000030810000000300208204000000000000001000000030019020000000010000508080000007002022000000000400000018000e10100000010000000100000002000000060000000a000000100060080000000000000000a002104000000000000000040021020400000014000000280000005
  | 7, 3 => 0x40000001c0000002000000050000000800000010000000100012101001902020043440400090808000000400000006000000000000002000000050000000a00000010000000280000005000000060000001000000008000e10200080202000184000064880000000000000000000300404006008000000005000000000043040400000028000000300082200000384000000003800000050000000e00000010006408000000000000042020000001000000028000000400000006000000040080080800000060000000a0000001800640808000000300000010000000100000004000121010000000800324404006008000000004
  | 7, 4 => 0x60020040000000028000a1010000000200000004000308080104101000000080000000c0000001800000080021020400018400008208100000000000000020000000000000018010d101000142000031040400000018000a10200000006004204040042880000841010000000200000000000000180002100002102020000000000808808008110200000008000384080000002800000040000000a00000014008408080000005000000080000001c00000018000000400000008000000180000002800000010000000000000010008208080081100000142000000000c0000002800000040000001000000010000908080000003
  | 7, 5 => 0x10220200200400000000180000000000242020000000000000000000000000000006000000140086081000000060000000a000484080000002800000000000000c0000001c000000300000000000000020032440400000030000a10100000000000000140080081001011000000000a000000180000002000000000010a200000000000009081000c410000000006000000000000000800c1100001822020000000c0000003000000030000000a000184000000003800000040001c204002044000001081000000080000000c0000001400420808000000500000006000000040005081000000080001c20000000010000000180006101
  | 7, 6 => 0x19020400324400000000200000005000000060000000000000020001210200180202000000200000002000000040000420200038404000000300000000000000000000000c0000000800061020001c2020000000c004088080000000000000080032040000000030001210000000006000000080000003000000050000000400000018000000000000005000000040000000000000020000210200000006000000140000000000c9101001802000000001800200808000000400000002000384000084081000021000000000a003004040086881001011020000000a003104080000001800000030000000200000010006088080000006
  | 7, 7 => 0x8000000140000002801081010000000a001004080000002800000040000000a00028400008088080000004000802000000001400000028000a10200000002000000140042080800000040000000600000014006088100000006000000040000000800000000010d1020018820400008404000000280006100000000080000000c000908080109101000000000000001c0000002800411000000000e0000001400000000010c1020000000200000014000000100000004000000060000000c0000002800000070000000a0000001400000000000000100000006000000140000000800000030000000000000000000000200000003
  | 7, 8 => 0x182204000000100000001001041020000000a000000000000004000000040000420200000010002088000000007000000060000000c0000001800000060000000a00038400000108080000004000000080000000800000008000000000000010000284080000000001081010000000c002044040000002801011010018a200003004080007081000000000000c202002044000000002000411000000000a0000000c00000018000000200000006000000200000002000000030000000a00000010000000280000003000142000000001400010800001210100000006002004080000000800000010000000400000010000000200000002
  | 7, 9 => 0x60000000c000708000000004000000040000001800000008000000200000006000000100007080000000040000000200000018000000000002100000000060000001c000000280000003000000020000000c0000001800000000000000a00000010000000300000004000000000000001000000018000000500000006000000180000002800000030019220400008404000000080000004000000000000000c000000080109102000000020000001000408808008010000188200004044000001080000000000000000a000000100000001800000050018220000000000000000180006101000000080000000c000000000000004
  | 7, 10 => 0x800310408000000000000001000042040030440000000038008410200000006000000200000001000000080000000600430408000000080000000001002020000001c0000000000000030000000400420404000000180000006002082040000000c0007080001011010000000c0000001c00640800000000500000006000000140062080000000030001c2020000001400800810000000400182200000384000064081000000070018220000000014000508080012102000000000000000000000000000000300000006000084040000000000000000000000a000484040060080000000020000000000210400000000180000000
  | 7, 11 => 0x2000000040000002000121000000000600000010000508100000000000000000002840000000018000a10200000006000000040000004000000030000000600000000000108100006101000000060042440400030800000000400000010000000100005080000000000000000600048400000000200000006000000000000000c0000000800000020000000600000010000000300006100000000060000000c000000180000004000000060000001c00000028000000700000002004044040000000000000030000000c000000140084880800000010001c2020000000400000020000000400000006000000200007080800c4100
  | 7, 12 => 0x42020003840000000020010c1010000000a004304040000001800000060020220000200400000000180000004000000020003840400000040000000000000008000000080080080800000030000000c00000014000000280000006001902020000000000808810000a1000000000600324408000908080000005001902020000000c002008100012101000000000000000c0080880800021000000000a0000840400428800000610000000006000000000000000800c110200024204002004080000000000811020018a2000000001400000000000000200000006000000040000003000000050010220000000014000000180000004
  | 7, 13 => 0x19020000000000006208000000003000000000020040400000028000000700108204000000140000000000841010000000a003144000000001800000070000001000048408000108000000003000000020000000c000000200000000000000080002840400420800000000500208204000000000000003000000010001c20000000010000000200000000000000060000001000000030000e1010000000e000000100084880800c1100000000000000001400000000010d1010000000600314400000000100000005001882020001840800000028010d101000000060000000c0000000800c41010000000a00000018006008100002102
  | 7, 14 => 0x802020000001400000018000000000192202000184000000000000000030000000600008404000000380000003000000020000000c00000028000000100182202000000100001080000000070000000c0004840000000030000000300000006000184080040080800000040000000800000010000000000000003000000080000000800000020000000300200204000000100000000800000080000000a00000010000000000012102000000060000000c00050808000e101000142020000000c000000180000005001922000000001c00050808000000000212202000000140000003001081020000000000000020000000000101102
  | 7, 15 => 0x8000184000000001800000000000000800100400000108000041100000000080000000000000030000000500000006002104080000001000000060000000e000000140000000000000040001c20400000018000000300000005
  | 8, 0 => 0x8000000000000002000000020000000000000008000000000000000000000040000000800000020000000000000004000000080000002
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 31
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def NN : Nat → Nat
  | 2 => 11
  | 3 => 51
  | 4 => 159
  | 5 => 319
  | 6 => 620
  | 7 => 361
  | 8 => 29
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 7
  | 4 => 106
  | 5 => 725
  | 6 => 2047
  | 7 => 984
  | 8 => 16
  | _ => 0
def facts : List SliceFact := [(Restriction5.dom, Restriction5.roots, Restriction5.goal, 7), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 7), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 7), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 6), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 6), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 6), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 6), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 5), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 284, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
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
private theorem tagChecked_276 : ∀ i, 276 ≤ i → i < 284 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 8 276 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 284 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split tagChecked_36 (range_split tagChecked_48 tagChecked_60))) (range_split (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)) (range_split tagChecked_108 (range_split tagChecked_120 tagChecked_132)))) (range_split (range_split (range_split tagChecked_144 (range_split tagChecked_156 tagChecked_168)) (range_split tagChecked_180 (range_split tagChecked_192 tagChecked_204))) (range_split (range_split tagChecked_216 (range_split tagChecked_228 tagChecked_240)) (range_split tagChecked_252 (range_split tagChecked_264 tagChecked_276)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 11 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 11 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 11 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_48 : ∀ i, 48 ≤ i → i < 51 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 3 48 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 51 → dat.check 3 i = true := (range_split (range_split z3_0 z3_12) (range_split z3_24 (range_split z3_36 z3_48)))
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
private theorem z4_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_156 : ∀ i, 156 ≤ i → i < 159 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 3 156 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 159 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_12 z4_24)) (range_split (range_split z4_36 z4_48) (range_split z4_60 z4_72))) (range_split (range_split z4_84 (range_split z4_96 z4_108)) (range_split (range_split z4_120 z4_132) (range_split z4_144 z4_156))))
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
private theorem z5_312 : ∀ i, 312 ≤ i → i < 319 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 7 312 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 319 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split z5_36 (range_split z5_48 z5_60))) (range_split (range_split z5_72 (range_split z5_84 z5_96)) (range_split (range_split z5_108 z5_120) (range_split z5_132 z5_144)))) (range_split (range_split (range_split z5_156 (range_split z5_168 z5_180)) (range_split (range_split z5_192 z5_204) (range_split z5_216 z5_228))) (range_split (range_split z5_240 (range_split z5_252 z5_264)) (range_split (range_split z5_276 z5_288) (range_split z5_300 z5_312)))))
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
private theorem z6_408 : ∀ i, 408 ≤ i → i < 420 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_420 : ∀ i, 420 ≤ i → i < 432 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 444 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_444 : ∀ i, 444 ≤ i → i < 456 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_456 : ∀ i, 456 ≤ i → i < 468 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_468 : ∀ i, 468 ≤ i → i < 480 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 492 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_492 : ∀ i, 492 ≤ i → i < 504 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_504 : ∀ i, 504 ≤ i → i < 516 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_516 : ∀ i, 516 ≤ i → i < 528 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 540 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_540 : ∀ i, 540 ≤ i → i < 552 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 540 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_552 : ∀ i, 552 ≤ i → i < 564 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_564 : ∀ i, 564 ≤ i → i < 576 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 564 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 588 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_588 : ∀ i, 588 ≤ i → i < 600 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 588 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_600 : ∀ i, 600 ≤ i → i < 612 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_612 : ∀ i, 612 ≤ i → i < 620 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 8 612 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 620 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split z6_36 (range_split z6_48 z6_60))) (range_split (range_split z6_72 (range_split z6_84 z6_96)) (range_split (range_split z6_108 z6_120) (range_split z6_132 z6_144)))) (range_split (range_split (range_split z6_156 (range_split z6_168 z6_180)) (range_split z6_192 (range_split z6_204 z6_216))) (range_split (range_split z6_228 (range_split z6_240 z6_252)) (range_split (range_split z6_264 z6_276) (range_split z6_288 z6_300))))) (range_split (range_split (range_split (range_split z6_312 (range_split z6_324 z6_336)) (range_split z6_348 (range_split z6_360 z6_372))) (range_split (range_split z6_384 (range_split z6_396 z6_408)) (range_split (range_split z6_420 z6_432) (range_split z6_444 z6_456)))) (range_split (range_split (range_split z6_468 (range_split z6_480 z6_492)) (range_split z6_504 (range_split z6_516 z6_528))) (range_split (range_split z6_540 (range_split z6_552 z6_564)) (range_split (range_split z6_576 z6_588) (range_split z6_600 z6_612))))))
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
private theorem z7_360 : ∀ i, 360 ≤ i → i < 361 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 1 360 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 361 → dat.check 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split (range_split z7_36 z7_48) (range_split z7_60 z7_72))) (range_split (range_split (range_split z7_84 z7_96) (range_split z7_108 z7_120)) (range_split (range_split z7_132 z7_144) (range_split z7_156 z7_168)))) (range_split (range_split (range_split (range_split z7_180 z7_192) (range_split z7_204 z7_216)) (range_split (range_split z7_228 z7_240) (range_split z7_252 z7_264))) (range_split (range_split (range_split z7_276 z7_288) (range_split z7_300 z7_312)) (range_split (range_split z7_324 z7_336) (range_split z7_348 z7_360)))))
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
private theorem z8_24 : ∀ i, 24 ≤ i → i < 29 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 5 24 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 29 → dat.check 8 i = true := (range_split z8_0 (range_split z8_12 z8_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 1 0 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → dat.check 9 i = true := z9_0
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, dat.check s i = true := by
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
end Restriction24
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaeaea00eaaac800eaaaea00aaaa8800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320265757102059730318470218759311257840, 42, 46)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction24.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (312259094635040672593181583913280768000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115018

theorem PEqualNP.Outside.L_meta_115018 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312259094635040672593181583913280768000 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312259094635040672593181583913280768000 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312259094635040672593181583913280768000 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312259094635040672593181583913280768000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115018.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [16, 15]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
