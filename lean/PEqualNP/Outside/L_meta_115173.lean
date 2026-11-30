import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115173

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
def dom : Nat := 0xf0000000f000000
def goal : Nat := 0xe00000008000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340282366841710300967557013907638845440]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (25, 27), (25, 57), (26, 27), (26, 58), (56, 57), (56, 58), (24, 27), (24, 57), (24, 58), (25, 59), (26, 59), (56, 59),
  (24, 59)]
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
def dom : Nat := 0xf000f000f000f00
def goal : Nat := 0xe000a0008000800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(1080863910820577280, 42, 58)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xff000000ff000000
def goal : Nat := 0xee000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17293822573129236480, 25, 29)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xff00ff00
def goal : Nat := 0xe800c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xf0f0f0f000000000f0f0f0f0, 28)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xaaaa0000aaaa
def goal : Nat := 0xaa8000008880
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (3, 7), (3, 11), (5, 7), (9, 11), (9, 41), (13, 15), (13, 45), (33, 41), (35, 39), (35, 43), (37, 39), (37, 45),
  (1, 7), (1, 11), (1, 15), (1, 39), (1, 41), (1, 43), (1, 45), (3, 47), (5, 47), (9, 47), (13, 47), (33, 47),
  (35, 47), (37, 47), (1, 47)]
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
def dom : Nat := 0xff000000ff00
def goal : Nat := 0xea000000c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction5
namespace Restriction6
def dom : Nat := 0xff00ff00ff00ff00
def goal : Nat := 0xee00ea00e800c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (9, 11), (9, 41), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (13, 45), (25, 27), (25, 29), (25, 57), (26, 27),
  (26, 30), (26, 58), (28, 29), (28, 30), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (56, 57), (56, 58),
  (60, 61), (60, 62), (8, 11), (8, 14), (8, 15), (8, 27), (8, 29), (8, 30), (8, 41), (8, 43), (8, 45), (8, 46),
  (8, 57), (8, 58), (8, 61), (8, 62), (9, 63), (10, 63), (12, 63), (13, 63), (25, 63), (26, 63), (28, 63), (40, 63),
  (42, 63), (44, 63), (56, 63), (60, 63), (8, 63)]
def dictW : Nat → Nat
  | 0 => 0xf000f000f000f00050005000500050003000300030003000000ff000000ff0000000000ff00ff0000000000550055000000000033003300000000000f000f00
  | 1 => 0xa800a800a800a8008800880088008800770077007700770055005500550055004400440044004400330033003300330022002200220022001100110011001100
  | 2 => 0xcc000000cc000000c800c800c800c800bb00bb00bb00bb00aa00aa00aa00aa00aa00aa00a800a800aa00aa00a000a000aa00aa0088008800aa000000aa000000
  | 3 => 0xee00aa00ee00aa00ee000000ee000000e000e000e000e000dd00dd00dd00dd00cc00cc00cc00cc00cc00cc00c800c800cc00cc00c000c000cc00cc0088008800
  | 4 => 0xf800f800f800f800f500f500f500f500f300f300f300f300f100f100f100f100f000f000f000f000ee00ee00ee00ee00ee00ee0000000000ee00cc00ee00cc00
  | 5 => 0xff000000aa000000fe00fe00fe00fe00fc00fc00fc00fc00fc00f000fc00f000fc000000fc000000fa00fa00fa00fa00fa00fa00f800f800fa00f000fa00f000
  | 6 => 0xff00ff0088008800ff00ff0055005500ff00ff0033003300ff00ff0011001100ff00ff0000000000ff008800ff008800ff000000ff000000ff000000f0000000
  | 7 => 0xff00ff00fa00fa00ff00ff00f000f000ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00cc000000ff00ff00c800c800ff00ff00aa00aa00ff00ff00aa000000
  | 8 => 0xff00ff00fc00fc00
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x83ffffe007fffc19bfff003e0720bbfff8018fe7033fffc003f0f
  | 1 => 0xad9fffe679f87d68bfff33ce032923fff9820e0738ffffc3f00ff
  | 2 => 0x910000071c067b77ffffc71fcc0320000000fc7ec4fffff1c010
  | 3 => 0x4000000007000000000000003ffffffffffffffe6fffffff81c
  | 4 => 0x400000000700020000000038000000000000000100000000700
  | 5 => 0x100000001c0000000000000003dbbffffe38fe601900000007e3
  | 6 => 0x910000071c060400000038000020000001c000010000000e0000
  | 7 => 0x1c8000001ff180c0000000fc0001000000001c1fe6fffffff81c
  | 8 => 0x526000198607804ec000038ffbc20000001c000013200000e3f0c
  | 9 => 0x52600019860787fbbffffffe3f3dbbffffe38fe7eccfffff1c0f0
  | 10 => 0x4300001807c002974000cc31fcd49800066181e0a5c000330c7f0
  | 11 => 0x6080001e003802dfc000cfbfffd6dc00067df1f8a6c000330f8f0
  | 12 => 0x7c00001ff800031c0000f03fc018e0000781fe00c400003c0c000
  | 13 => 0x7c00001ff80007f9bffffffe073fbbffffff8fe7fc4ffffffc010
  | 14 => 0x7d00001ff9c003e00000ffc0001f320007fe0fc6f900003ff0700
  | 15 => 0x7ee8001ffe3f9bf30000fff03c1f760007fe7fdefa20003ff380c
  | 16 => 0xfee0003fff8fc
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x7e006dbe8000022002406000000800084800000024000905
  | 1 => 0x19926596838000800220800000022008208040000f1c3700bf
  | 2 => 0x544556580c00015505451b08000aa82a28d840000000000000
  | 3 => 0xfffa33a8925f2fffc08d0082494001fb97fbedb4000a88aacb018
  | 4 => 0xfffabbaa9a7f3fffd5d454d1b8bffeae6aa61b4ffff5061404f40
  | 5 => 0xfffd051445c807ffe2af89a64f7ffeaeeaa69fcffff5775534fe7
  | 6 => 0xfffd55f575c9efffeaafabae4f7fff55355d6071fffaa36ae2925
  | 7 => 0xffffbfbedfff3ffffc38f23fd03fff99b669a5f1fffaabeaeb93d
  | 8 => 0xfffe66d9a697c7fffffffffffffffffe07fe4905ffffaffeeff7d
  | 9 => 0xfffe77f9b6dfeffffb36ef3cbe3fffbbb6ebadf5fffccdb34d2f8
  | 10 => 0xffff071c47da07fff7ffddf7ffffffbffeefbffffffdcfb74dff8
  | 11 => 0xffff831e437a07ffffffffffffffffddff7df7fbfffecfbbcfbf8
  | 12 => 0xfffff81ff92417fffcbdf2bfd97fffe1c791fe81ffff0c3c8f640
  | 13 => 0xfffff9bff96d3fffffe2ffed26bffffe87fecd85fffff03ff2482
  | 14 => 0xfffffd1ffdec17ffffefffef6ffffffeeffedfcffffff63ff6fc2
  | 15 => 0xfffffffffffffffffff6fffdbebffffffffffffffffffbfffbdbf
  | 16 => 0x1fffffffffffff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x6ec53a246ec91a2466acb1445e8cd9146284e8e466c93a24
  | 4, 0 => 0x6ec919b28af18a330515e30466ca2b362a4d94572c519b22acd8a3444558a13a6ca2bc628cc94566c519a28acd8a7443959b1546c7ab7628cd94566c91a21cacd82a365159b14e88dab36288e8e578bd19b28ac51a2423959b1468872b4628cd9456ec51a21cacd8a34459599e3a6ca2b3649cd9454684f1b28add8a344515d31466ca2b3628cd93566c521b28acd8ad2c5159b1546c92b3629cd945
  | 4, 1 => 0xcd5aa36515bb14e6ca2b34688f0e5
  | 5, 0 => 0xcd8a318294033628d10e566c519b2c519f3362a8d94600cd89b181d5ab3628cd94666c56aa365180233650203566c519b280599b1466ca126668d11e365199b14680d94672cd7a336519b33628cd94600cd82336514033628cd8c57acd8a3365199b14c8cd94600c519b180d40334678d94500cd894141d59b14670d94666c519b281999b1466ca0d666c519f365199b14688d8e666c51a2283999b1588cd94666c53a336518033629cd94566c519b282da033628cd946
  | 5, 1 => 0x628d121365199b14688d94666c519b305199b1466ca00600cd7a3365159b1466ca0c666c539b283999b15c8cd94666c519b325199b14a8cd94666c5423365199b1466ca09678e58a336519db3628cd94666c919b28399e33628d114670cd8a336519f3c628cd94600dd8a3365140334650504566c5523446d80333650384566c519b28298033568cd9457ccd823365199b1466ca0e66ecd8a3365199b1466ca08666c519b2a5199b1466ca0566ec519b28399fb3628cd946
  | 5, 2 => 0x19b1466ca0f600cd8a3282959b1466ca02666c511d365199ad568cd94666c519b284580314650503500cd19b1811403136503835
  | 6, 0 => 0x33628ca0a500cd89b281d59b14688d94666c519b28318033628cd94566c519b2e518031466ca03566c519b282999b1466ca0e600cd19b28115e33628cd94600cd8a3363159b1466ca10672cd8a3365199b1548cd9467ccd8a3365199b15a8cd946
  | 7, 0 => 0x33628cd945
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xc8832aacafcd934e9a8d3a0880da8cde5253e6920de4a079
  | 4, 0 => 0xf073c39bea9ab693d908b6dfd1e51f35d106843fd0c5925ace7587f4ce7551e4c9139fadc8336a87c14fbe1ac02b8682b362ba6caddf7fa8a504ed669aad230e91daecc487cb5d0f7869debc714f3bc46ddd3ce56dccf13f56f89325554bad4148ec1629335ee4812ffc2c6028d242aa246442d11c95b9271c6e1f69182e735a128f99d610e60761031bfa91
  | 5, 0 => 0xe3bcc0dae3ac7534e21e7cb1e00c0372dba045d1d91e95f4d57a4653d54a6bd3d267b68cc717eb15c63c73cdc57a8813beea00cabd4c9541bcc4aef5b9884e93abef1ef0a8adffdda504ed66a24408d09ed29fbc9cf11c0c9bb71ad099af733e908f74ed8fe47d268bf8bf378bcd838d82c3251c79632db87763392875279ed66f11afa96dccf13f6b03a21069c35a4769bec2e56953f305687623695fa7ae9a5bab4ce75b9898564ee83ad44b2a7a5847551f44416c159e3b169c6737a7b4a2344a3609308db8362c75557328c1f70427073aae1f02b5a11b0e158019e2971e16514aa81493dfa40f43d2910b7b2ec308f4b60e031bfa910269233d01d66a9f
  | 5, 1 => 0xf892109df4f02c6beeedef59ee4962b1eddb14e6eb2b2b94e9bdcd3ce4fb9107e46ae078
  | 6, 0 => 0xf4f02c6bef9d3fa7e3ac7534d91e95f4bd863164ba2c3cebb253d2359bb71ad08fe47d266ada0dc93a28f92837a7b4a22fbb9926293b0ad71a233d3e12ff09ea11b1d30c
  | 7, 0 => 0xbd863164
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xf96a4d84f65650e4f49941b1ea666333dba045d1d8494dcecdc69b84c8231ee1c8054d96c1c9116abd967d0abd863164bba2ba59b0dea4c7a5a7a3b0a53527c699af733e99a2015f986b33c2937256698ea2abf988a1add2834949697c38441d7435aaa970fa2e8a6bb6774960b7028e5e93fcb950aa539c4fb9eebc4bd44b2132fa19f42f2c556328c1f70426c4994825734c7e23ad3db02061e8411cc4716119a05fe9188dc31b156f13511519ae52116c759909a3f1c90888b36d
  | 5, 0 => 0xadbb9cf8aae01a89a9cae1e6a7e848aea7e2e17ba48a4edba3e5d04ea24f5f70a21008fca0f7a6919f571d5d9d55722d99b17eed9947a4069864480f8ed6b34c8d7a33be89433141846a6ee8821ba33c7cc71a697c7672c97bc1a29e73a9440172e2379270d588c36b7f903c6afccd466ada0dc968145245668b197c641c1a305f745f5453694d344a2151c84a1161e449ecf19b49164dd53f3696433b667cd83a28f9283981f4343708b71936b5e36135e847da3150b81f2fbee88a2fbb99262b315d4d293b0ad72782e076263be06a252f5a19222b479d20104bf71a233d3e12ff09ea11b1d30c0ff573cd0df16c140ce643470c73ae980b269b2306838cbd
  | 5, 1 => 0xf80612c7f7761527f575fb24f4e02e86f355e228f19d59aaf054430fef9d3fa7ebc65fcfea666333e4454994dd4f7287dbe52193db503917dabe3319d7470c7fd57ff332cdfbda5ec8231ee1c39270c6c383982bc2440ae8bd967d0abd863164bbead65dbb991e9cba2c3cebb7072625b5af5e3bb36757e2b253d235b13dcb63
  | 6, 0 => 0xf80612c7f575fb24f355e228ebc65fcfb7072625b5af5e3bb36757e29947a4064a1161e43f36964336b5e361263be06a0df16c140b269b23
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xc01020000300001000010000300003841000000000000c810000002000000000000002000010000300003000030000200002c8102000030000000003000010000300002000010000300003000020000200000c01020000300003c810000001841000000000002000030000000003000010000000003
  | 5, 0 => 0x300001000000000000002000030000200002000000000300000000000000200000000000000000002000010000100002c91010000300002000010000000003000000000100001000020000300002000010000000000000020000200000c9101000020000300000000000000000001000020000100001000020000200001000010000300003000000000000000000030000100001000000000100002
  | 5, 1 => 0x200000000000000100001000000000100000000000000100003000010000100002000000000100001000000000000003000010000200002000000000200003000010000100000000020000200003
  | 6, 0 => 0x200000000010000100001000000000200002000000000000000000020000100001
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
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 5), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 65, 7, 64, widthAt, 20, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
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
end Restriction6
namespace Restriction7
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeee0eac000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (33, 41), (34, 38), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (37, 53), (40, 41), (42, 43), (42, 46), (42, 58),
  (44, 45), (44, 46), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59), (52, 53), (52, 54), (56, 57), (56, 58),
  (60, 61), (60, 62), (32, 38), (32, 39), (32, 41), (32, 43), (32, 45), (32, 46), (32, 53), (32, 54), (32, 55), (32, 57),
  (32, 58), (32, 59), (32, 61), (32, 62), (33, 63), (34, 63), (35, 63), (36, 63), (37, 63), (40, 63), (42, 63), (44, 63),
  (49, 63), (50, 63), (51, 63), (52, 63), (56, 63), (60, 63), (32, 63)]
def dictW : Nat → Nat
  | 0 => 0xaa00aa0000000000a0a0a0a0000000008888888800000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff00000000
  | 1 => 0xcccc000000000000ccc0ccc000000000cc00cc0000000000c0c0c0c000000000aaaaaaaa00000000aaaaaa0000000000aaaa000000000000aaa0aaa000000000
  | 2 => 0xeeeeaaaa00000000eeee000000000000eecceecc00000000ee00ee0000000000eaeaeaea00000000e0e0e0e000000000cccccccc00000000ccccc0c000000000
  | 3 => 0xfafafafa00000000faf0faf000000000f0f0f0f000000000f0f0c0c000000000f0f0000000000000f000f00000000000eeeeeeee00000000eeeecccc00000000
  | 4 => 0xffc0ffc000000000ffaaffaa00000000ffaa000000000000ff00ff0000000000ff00aa0000000000ff00000000000000fcfcfcfc00000000fcfc000000000000
  | 5 => 0xffffaa0000000000ffff888800000000ffff000000000000fff0fff000000000fff0ff0000000000fff0f0f000000000fff0000000000000ffccffcc00000000
  | 6 => 0xffffff0000000000fffff0f000000000fffff00000000000ffffcccc00000000ffffc0c000000000ffffaaaa00000000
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
  | 2, 0 => 0xa9128eb40b391c5ce37583
  | 3, 0 => 0x91b40b4cec44b492030b491c3cb4c247584ca47574ba47594d6a44b495d44748dd449489d44a4d2b44b4
  | 4, 0 => 0xd627512d6475644b5b5d5112d6d91d44b5b64757456daa444b5b6b7512d6d91d60b5b667511d7391d44b5b64751296db1a44b5b64753456d91c44b5b647d1196d91e44b5b64751216d91244b5d246d12d6d92130b5c647512d6da1d34b5b6474e2d6d8dd44b5ba47512d6591d44b5be47512d7291d3cb5b677512d6d91d40b5c24751256d91d54b5
  | 4, 1 => 0x2481d44b5a647512d6d91d6455
  | 5, 0 => 0xb647512c06b647512c16c2d91d44b6cad91d44b6b647512c9602d91d44b5b647512c36b6475134b6b6891d44b6b647512c66b6475130b6b6475944b6b647512c56d2d91d44b6b6c91d44b6b6485d44b602d9112c25b6691d44b602d91d2c35b647dd44b6b6475a44b6b647512c46b647513cb6d6d91d44b6b6489d44b60247512c0502d91d444502d7512c15b647512c26b647512c76b6475b44b6
  | 6, 0 => 0x2d91d44b5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xd995db1d97f0a2105fc3b98e3280242b
  | 3, 0 => 0xe9b64548e88ec763e29efcedd9d74f87d82ef25db0f97eefa38b471b76d5f1066b8f100d681d020d43a8fbd21de19820
  | 4, 0 => 0xfaaef4edf89dd762f4b35d49e0e911bbd8337799cb60a481cb5058dbc9f94488c9f2e72cb2c5bb57a64bc2479fc999109f8f249e979236e69600607f95f17cf895ac9f4b9474b50a9438bb648b50a49a8b04351c6fa73b586a07a6dc62e641fe5fb4155f4dc774f54d753e234ce1221838486b9633cd1e8c2b0d14e829e023fd15aba2620dcbd03f0a511639
  | 5, 0 => 0xfdcbb879fd6dbe1ff3240c55e6e264acdbe8a029cb5058dbc7a95918c1317f59afad79d3a9438ef5a1ac6481a126a21a9e0938469b9c98728ac917f682179edc7b4160df6c82f49968c29ff7664c34904d00bdba466a38fd440cda8134d24ccf340607e12820a0302624cde21679ec4e0ac6ab6405d03a3e048b5e8f
  | 6, 0 => 0xcb5058db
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
end Restriction7
namespace Restriction8
def dom : Nat := 0xf0f0f0f0f0f0f0f
def goal : Nat := 0xe000a0008000800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(1080880403494997760, 3, 11)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xf0f00000f0f0000
def goal : Nat := 0xe00000008000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(1080863910820577280, 19, 27)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xffff0000ffff0000
def goal : Nat := 0xeee00000e8e00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17361376567555522560, 17, 21)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xffffffff
def goal : Nat := 0xe8e0c8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(4278255360, 3, 11)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0xaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaa0aa80a8a08880
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(12297641735351828480, 5, 21)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xffff0000ffff
def goal : Nat := 0xeac00000c8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(187647121205930, 10, 11)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeee0eac0e8e0c8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (2, 6), (3, 7), (3, 11), (4, 6), (5, 7), (5, 21), (9, 11), (9, 41), (10, 11), (10, 14), (12, 14), (13, 15),
  (13, 29), (13, 45), (17, 21), (18, 22), (19, 23), (19, 27), (20, 21), (20, 22), (25, 27), (25, 29), (25, 57), (26, 27),
  (26, 30), (26, 58), (28, 29), (28, 30), (33, 41), (34, 38), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (37, 53),
  (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59),
  (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62), (0, 6), (0, 7), (0, 11), (0, 14), (0, 15), (0, 21),
  (0, 22), (0, 23), (0, 27), (0, 29), (0, 30), (0, 38), (0, 39), (0, 41), (0, 43), (0, 45), (0, 46), (0, 53),
  (0, 54), (0, 55), (0, 57), (0, 58), (0, 59), (0, 61), (0, 62), (2, 63), (3, 63), (4, 63), (5, 63), (9, 63),
  (10, 63), (12, 63), (13, 63), (17, 63), (18, 63), (19, 63), (20, 63), (25, 63), (26, 63), (28, 63), (33, 63), (34, 63),
  (35, 63), (36, 63), (37, 63), (40, 63), (42, 63), (44, 63), (49, 63), (50, 63), (51, 63), (52, 63), (56, 63), (60, 63),
  (0, 63)]
def dictW : Nat → Nat
  | 0 => 0x30303030f0f0f0f0303030303030303020202020202020200ff55ff00ff55ff0000ffff0000ffff000033333333333300000f0f0f0f0f0f00000000ffffffff
  | 1 => 0x70707070707070705050f0f05050f0f050505050f0f0f0f05050505050505050303ffff0303ffff030333330303333303030f0f03030f0f0303030333333333
  | 2 => 0xf0f0f0f000000000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00000f0f00000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0808080808080808
  | 3 => 0x1515151515151515131313131313131311ff11ff11ff11ff1111ffff1111ffff1111333311113333111111113333333311111111111111110f0f0f0f0f0f0f0f
  | 4 => 0x3333333300000000333330303333303033332222333322223333000033330000323232323232323230303030303030302222aaaa2222aaaa2222222222222222
  | 5 => 0x4444cccc4444cccc444444444444444437373737373737373333ffff3333ffff3333cccc3333cccc333377773333777733333f3f33333f3f3333333333333333
  | 6 => 0x5555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f5555555555555555555555550000000055550000555500005050505050505050
  | 7 => 0x88880000888800008800880088008800808080808080808077777777777777777777777700000000777700007777000066666666666666665757575757575757
  | 8 => 0xa0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a08888ffff8888ffff8888cccc8888cccc8888aaaa8888aaaa888888888888888888888888000000008888808088888080
  | 9 => 0xaa00aa00aa00aa00a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a8a8a888888888a8a8a0a0a8a8a0a0a8a88888a8a88888a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2
  | 10 => 0xaaaaaaaaaaaaaaaaaaaaaaaaa8a8a8a8aaaaaaaa00000000aaaaa0a0aaaaa0a0aaaaa0a0a0a0a0a0aaaa8888aaaa8888aaaa888888888888aaaa0000aaaa0000
  | 11 => 0xc0c0ffffc0c0ffffc0c0ccccc0c0ccccc0c0c0c0c0c0c0c0bbbbbbbbbbbbbbbbbbbbbbbb33333333bbbb3333bbbb3333b3b3b3b3b3b3b3b3aaaaffffaaaaffff
  | 12 => 0xcc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0c8c8c8c888888888c8c8c0c0c8c8c0c0c8c88888c8c88888c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3
  | 13 => 0xccccc0c0ccccc0c0ccccc0c0c0c0c0c0cccc8888cccc8888cccc888888888888cccc0000cccc0000ccc0c8c0ccc0c8c0cc00cc00cc00cc00cc008800cc008800
  | 14 => 0xdddd5555dddd5555d5d5d5d5d5d5d5d5cfcfcccccfcfcccccececececececececdcdcdcdcdcdcdcdccccffffccccffffcccccccccccccccccccccccc00000000
  | 15 => 0xeaeac0c0eaeac0c0eaea0000eaea0000e0e0e0e0e0e0e0e0e0e0c0c0e0e0c0c0e000e000e000e000dddddddddddddddddddddddd55555555ddddccccddddcccc
  | 16 => 0xee000000ee000000ececececececececececececa0a0a0a0ececa0a0ececa0a0ecec0000ecec0000eaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0eaeaeaea00000000
  | 17 => 0xeecceeccccccccccee00ee00ee00ee00ee00ee00cc00cc00ee00ee00aa00aa00ee00ee0088008800ee00ee0000000000ee00aa00ee00aa00ee00aa0000000000
  | 18 => 0xeeeeccccaaaa0000eeeec0c0eeeec0c0eeeeaaaaeeeeaaaaeeeeaaaacccc0000eeeeaaaa00000000eeee8888eeee8888eeee0000eeee0000eeee0000aaaa0000
  | 19 => 0xeeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee88888888eeeeeeee00000000eeeeececeeeeececeeeee0e0eeeee0e0eeeecccceeeecccc
  | 20 => 0xf1f1f3f3f1f1f3f3f1f1f1f1f1f1f1f1f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f000000000f0f0c0c0f0f0c0c0f0f00000f0f00000f000a000f000a000
  | 21 => 0xf5f55555f5f55555f5f50000f5f50000f4f4f4f4f4f4f4f4f3f3f3f3f3f3f3f3f3f3f3f333333333f3f3f0f0f3f3f0f0f3f33333f3f33333f2f2f2f2f2f2f2f2
  | 22 => 0xf8f8f8f888888888f8f8f0f0f8f8f0f0f8f88888f8f88888f8f0f8f0f8f0f8f0f7f7f7f7f7f7f7f7f5f5f5f5f5f5f5f5f5f5f5f555555555f5f5f0f0f5f5f0f0
  | 23 => 0xfafaf8f8fafaf8f8fafaf0f0fafaf0f0fafaf0f0aaaa0000fafac8c8fafac8c8fafaaaaafafaaaaafafaaaaaf0f00000fafa0000fafa0000f8f8f8f8f8f8f8f8
  | 24 => 0xfcfc8888fcfc8888fcfc0000fcfc0000fcfc0000f0f00000fc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000
  | 25 => 0xfcfcfcfcccccccccfcfcfcfc00000000fcfcf8f8fcfcf8f8fcfcf0f0fcfcf0f0fcfcf0f0cccc0000fcfcccccfcfcccccfcfcccccf0f00000fcfca8a8fcfca8a8
  | 26 => 0xfef00000fef00000fe00fe00fe00fe00fe00fe00fc00fc00fe00fe0000000000fe00aa00fe00aa00fdfdfdfdfdfdfdfdfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0
  | 27 => 0xfefeeeeef0f00000fefeccccfefeccccfefeaaaafefeaaaafefeaaaa00000000fefe0000fefe0000fef0fef0fef0fef0fef0fef000000000fef0ee00fef0ee00
  | 28 => 0xff00aa00aa00aa00ff00aa0088008800ff00aa0000000000fefefefefefefefefefefefefcfcfcfcfefefefe00000000fefefcfcfefefcfcfefef0f0fefef0f0
  | 29 => 0xff00ff00ff00ff00ff00ff00fc00fc00ff00ff00cc00cc00ff00ff00c800c800ff00ff0088008800ff00ff0000000000ff00aa00ff00aa00ff00aa00cc008800
  | 30 => 0xfff0faf0fff0faf0fff0faf0f0f0f0f0fff0faf000000000fff0aa00f0f00000ffcceeccffcceeccffcceecc00000000ffc0eac0ffc0eac0ff88ff8888888888
  | 31 => 0xffff333300000000ffff0a0affff0a0affff0303ffff0303ffff0000ffff0000ffff000000000000fff0ff00fcf0cc00fff0ff00f8f08800fff0ff00f0f00000
  | 32 => 0xffff8888ffff0000ffff888888888888ffff8080ffff8080ffff5555ffff5555ffff555555555555ffff5050ffff5050ffff3333ffff3333ffff333333333333
  | 33 => 0xffffc0c0ffffc0c0ffffc0c0c0c0c0c0ffffaaaaffffaaaaffffaaaaaaaaaaaaffffaaaa88888888ffffaaaa00000000ffffa0a0a0a0a0a0ffff8888ffff8888
  | 34 => 0xfffff0f0fffff0f0fffff0f0f0f0f0f0ffffee00ffffee00ffffee0000000000ffffeaeac0c0c0c0ffffccccffffccccffffccccccccccccffffc8c8ffffc8c8
  | 35 => 0xffffffffaaaa0000ffffffff88888888ffffffff88880000ffffffff88008800ffffffff00ff55ffffffffff00000000fffffcfcfffffcfcfffffcfcfcfcfcfc
  | 36 => 0xffffffffffff0000ffffffffff00aa00fffffffffcfcfcfcfffffffff0f0f0f0ffffffffccccccccffffffffc8c8c8c8ffffffffc0c0c0c0ffffffffaaaaaaaa
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x81fe03fffffffe001fff8001fffc0b9b3b9ffffff000c7c71f1f3e2033b733ffffff8001e1e7e7878f0003fffffffffc000000fffffff
  | 1 => 0xa242dccffffffe6060809f9e1e3d1212221ffffff30304041c10300080911000000000180020e081813ffc7b7ffffffc3fffff00fc73f
  | 2 => 0xa3fe47fffffffe607fff8383fffd1b923b9ffffff303c7c41c1f3e28b39133ffffff9819e1e0e0878f4486cee7fffffcc0c101c7c7cf8
  | 3 => 0xa6c6ccc7fffffe61e7819f861e0d2674467ffffff30c3c3ce020f1e9313733ffffff9861e047e7878f4989110ffffffcc30f023808301
  | 4 => 0xe8edccc00000007e7079f9e1e386464c4600000003c3838e0e0c1c2829512000000019801a0e6818c101020100000000c000c0030006
  | 5 => 0x2ece000000000067e787800000017466e4600000033f3838fcf0c1cb82b71200000019f801a7e7818c5c01b800000000cfc0003f3c000
  | 6 => 0xf1732373fffffff818f8e061e7c78a8b3b9fffffffc0c4431f1f3e3c544844fffffffe0622181808115d9db99ffffffccfcf0f3f3c3c7
  | 7 => 0xf5d5a997fffffff99f897c64384f9a9b2a9fffffffc3c4471f11323fdfcf4ffffffffffe3ff81f887fe3fe47fffffffff03fffc0c3fff
  | 8 => 0x53336770000001987878e3e3e7c28989198000000cc0c3c3030f0e008a919a00000000181da0e0f1ec04448cc000000000c0e107078f0
  | 9 => 0x73720000000001f878f880000003998b398000000fc3c3c31f1f0e1c88d9980000007e181c38f8f1e0e402c800000003f0c000c7c4000
  | 10 => 0x728d648c000001f8670763e2183f9fbb3fbfffffffc3ffcf1f1ffe7cffd9fffffffffe1ffff8f8ffffe6e6cee7fffffff0f1f1c7c7cf8
  | 11 => 0x48c888c0000000187071c041838242444200000000c3808e020c07dfdfbfdfffffffe7ffe7ff9fff3e7fecffffffffff0ffffc7c7fff
  | 12 => 0xf5d5a997fffffff99f897c64384baea0000000000fccfc480000001d006a000000007e60001f190000a2224220000003303010c0c0408
  | 13 => 0xf5ffabfffffffff99ffffc65fffba15d534000000fcc03b7e32e3dbd7deafdfffffffe67fe7f197ff3ebbf53bffffffff33f1ff8c87cf
  | 14 => 0x77f60000000001f9fff980000003b00f600000000fcf0003ff300001a9b3b90000000079dc67e1f7e3efafdbaffffffff3ff13ffcc7c9
  | 15 => 0x800100000000006000000180000000000000000000000000000000000000000000000000000000001efefdfeffffffff3fff3ffcfff9
  | 16 => 0x82a12680000000600768019c7b04040804000000030003000c0018202000000000001800180000000100020000000000c00000030000
  | 17 => 0x2a02680000000000768001c7b001001100000000000380000e0c227f84ffffffff8187ffe0067ffe111821180000000c0e0e0030307
  | 18 => 0x82012200000000600700019c1804040804000000030003000c001a93922a9ffffff9861fc4701766204448cc000000000c0e107078f0
  | 19 => 0x42400000000000000381c600414091400000003003b000ce0d820a008800000001801d80007060105020100000000c00ec0030006
  | 20 => 0xa2002200000000660700001c1805042a0400000003300301cd001828204020000000198018006000c1400a8000000000cc0000734000
  | 21 => 0xa2a5668000000066076839bc7b0515091400000003303b400ce0d828a800000000001981da00000001440ac400000000cc0e00737830
  | 22 => 0xfb7b6773fffffffe78fee3e3e7c7db9bbb9ffffffff3c7c71fdf3e3cdcd9dcfffffffe1e3e38f8f9f117fcaffffffffc0cffff0737fff
  | 23 => 0x81fe03fffffffe001fff8001fff8046004600000000038380000c1c000000000000000000000000001f6f6eef7fffffffcf1fdc7f7cfe
  | 24 => 0x8001000000000060000001800004040804000000030003000c001812122210000000061c04701060344848887fffffcc0c10107040c0
  | 25 => 0x80000000000000001c0000004040804000000030003000c0018202000000000001800180000000101020100000000c000c0030006
  | 26 => 0xc0098000000000780001c1c000000040000000000000000e00000002020200000000001c007000600000100000000000000003800000
  | 27 => 0xc0098000000000780001c1c0000600000000000003c00000000000302260200000001e0018707000c181020100000000f000c0030006
  | 28 => 0xaccc988ffffffe6787871c1c183c6ff4dffffffff03cfffce0efffc323262300000001e1c1c707060e191800000000000f0e0e0000000
  | 29 => 0xfdd5b997ffffffff9f897c7c384faead4cbfffffffccfc4be321c24ba3372300000019f9c1c7e7860e1d1db9980000000fce0f3f3c3c7
  | 30 => 0x2000000000000000001c007eeedccfffffffffcfc7be3e1c3ff776a65ffffffffe7e3df190e12f91b7118000003ff0e0ef8f8307
  | 31 => 0xa005400000000066000039a00005002a0000000003300001cd0000008008800000000001c00007060000000000000000000000000000
  | 32 => 0xc0098000000000780001c1c00005152b3400000003303b41cde3d828a800000000001981da0000000145400000000000cc0ed0000000
  | 33 => 0xc0000000000000001f8000006564d5600000003c3bb8e0eecdc32b008800000001e1ddc0007060184134400000000f00e0383b830
  | 34 => 0x80000000000000070000000000040000000000000038000000000000309000000000000007e07180000000000000000000000000000
  | 35 => 0xc8c988c0000000787071c1c183804061600000000003800fc0ef0002020200000000001c00700060001008480000000000e0007038c0
  | 36 => 0xe2a000000000007e076800000007046e0400000003f0030fcf0018380370000000001f80007e780001c00a8000000000fc0000734000
  | 37 => 0xe8c540000000007e707039a00007006e0000000003f0000fcf000038ab79a00000001f81da7e7f1ec1c5530000000000fc0ed3838000
  | 38 => 0xeae000000000007e777800000007566f5600000003f3bb8fcfecdc388378800000001f81c07e7f0601d19b9180000000fce0e3f3c307
  | 39 => 0xeaedeec00000007e7779f9fdfb87574c4600000003f3bbce0e0c1c3ab959a00000001f9dde0e6f1ec1d5c20100000000fceef0030006
  | 40 => 0x51300000000001981878000000028009000000000cc00003030000140048000000006600001818000080020400000003000000c003800
  | 41 => 0xf1732373fffffff818f8e061e7c78b89199fffffffc0c7c3030f0e347fc8ffffffffe607fff8187ffea26246600000033030f0c0c3c38
  | 42 => 0xf3736773fffffff878f8e3e3e7c3998b398000000fc3c3c31f1f0e3cdcd9dcfffffffe1e3e38f8f9f0a666cee000000330f0f1c7c7cf8
  | 43 => 0xf5d5a997fffffff99f897c64384ba00d400000000fcc0003e32000156d6aed0000006667de5f197e73e6e6cee7fffffff0f1f1c7c7cf8
  | 44 => 0xf7f7eff7fffffff9fff9ffe7ffcfafad5dbfffffffccffcbe32fce7d7d6a65fffffffe67fe5f190e12ea635660000003f330f0f8cbc38
  | 45 => 0x593810080000019e187e00180032c989998000000cf0c3c303cf0e16024c02000000678001981e000ca26246600000033030f0c0c3c38
  | 46 => 0x5a2b76680000019e6076e3fbc7b2d159000000000cf303b703000016805d0000000067980018fe8000b27266700000033c30fcc0f3c3e
  | 47 => 0x5b3977380000019e787e63fbe1f2d98bb98000000cf3c3c31fdf0e16cc1500000000679e1e00e68000b412e8100000033cc00cc7f4006
  | 48 => 0x5b3b77780000019e787ee3fbe7f2d9d9198000000cf3c3f7030f0e16ce959a000000679e1fa0e6f1ecb67400000000033cf0fd0000000
  | 49 => 0x5c09b8080000019f80067c7c0032e00dc00000000cfc0003e3e0001700480000000067e0001818000083030700000003003e00f803f00
  | 50 => 0x5d3098000000019f98781c1c0002e46dc46000000cfc383be3e0c1d723480000000067e1c1d8180000b85374500000033f00ecf8fb836
  | 51 => 0x5dbc988c0000019f9f7f1c1c183aede0000000000cfcfbf8000000174e6ece00000067e61f9f1f787cba6376600000033f30f0f8fbc38
  | 52 => 0x4001c2400000018000007f81c607efedddfffffffffcfffbe3efcfd76f6eef00000067e7dfdf1f7e7ebb7a46600000033f3efec0c3c38
  | 53 => 0x5001e0000000019800007fe000020c0e1e0000000c00f803fc0ff0106060e00000006007c01f007e0083000000000003003e000000000
  | 54 => 0x5e01fc000000019fe0007ffe00028d8f1f8000000cc0fbc3ff0ffe146c00000000006607de00000000a103c580000003300e00ffc3bc0
  | 55 => 0x5eaf20000000019fe777e0600002f46fe46000000cff383bfff0c1d78aff9a00000067f81dbffff1ecbc5400000000033fc0ed0000000
  | 56 => 0x5fbfbbbc0000019fff7ffc7df9fafdf0000000000cfffbfc00000017ef7fef00000067ffdfdffffe7ebe63fe600000033ff0f0ffffc38
  | 57 => 0x60004240000001e000000381c6030000000000000f0000000000001800000000000078000000000000bf7ffff80000033ffefffffffff
  | 58 => 0x61c00000000001e01f80000000030e00000000000f00fc00000000180070900000007800001fe07180c0010000000003c000003800000
  | 59 => 0x61c1c3c0000001e01f807f81fe030e0c1c0000000f00fc03e00fc0187020200000007807e007000600c3800000000003c03f000000000
  | 60 => 0x6c8ddacc000001e787077f9dde3b6460000000000f3c3838000000180070900000007800001fe07180d3902010000003cc3f0c0030006
  | 61 => 0x7131e370000001f818787fe1e7c38989198000000fc0c3c3030f0e1c4c00000000007e061e00000000e0024000000003f00000c0c0000
  | 62 => 0x7e000000000001ffe000000000038e0d040000000fc0fc03e300c01c7048000000007e07e018180000e3824000000003f03f00c0c0000
  | 63 => 0x7f720000000001fff8f880000003f05fe24000000fff0037fff031bf90ff10fffffffff8203fff8180fc03f800000003ffc000fffc000
  | 64 => 0xffd5a997ffffffffff897c64384bf88fe88000000fffc043fff1023fdcffdcfffffffffe3e3ffff9f1fee6cee7fffffffff1f1c7c7cf8
  | 65 => 0x7e09fc00000001ffe0067ffe0003f040804000000fff003000c0019f807f000000007ff8001fff8001ffabfb2fffffffffff12fffc709
  | 66 => 0x7e2a1008000001ffe07680180033f150000000000fff03b40000001f8800880000007ff81c00007060fc13f810000003ffc00cfffc006
  | 67 => 0x7e01fc00000001ffe0007ffe0003f000000000000fff00000000001f8aff9a0000007ff81dbffff1ecfc54acd0000003ffc0ed07378f6
  | 68 => 0x7e2a0000000001ffe07680000003f46fe46000000fff383bfff0c1dfa326230000007ff9c1c707060efc13f810000003ffc00cfffc006
  | 69 => 0x7f31ff30000001fff8787fffe1c3f989198000000fffc3c3030f0e1fa07fb00000007ff9c01ffff780fd000000000003ffce000000000
  | 70 => 0xfffe3dbfffffffffffff807e39fbfff0000000000ffffffc0000001fef7fef0000007fffdfdffffe7eff7b7778000003fffefef8fbf3f
  | 71 => 0x7ffe5400000001ffffff839a0003fff0804000000ffffffc00c0019fff84000000007fffffe0060000fffc0000000003ffffff0000000
  | 72 => 0x7ffe988c000001ffffff9c1c183bfff0804000000ffffffc00c0019fff80000000007fffffe0000000fffcacd0000003ffffff07378f6
  | 73 => 0x7ffffc00000001fffffffffe0003fffe120000000ffffffffc0e301fffeeef0000007fffffff1f7e7efffe4660000003ffffffc0c3c38
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x3f03e001bbf80017ef8000000000a2200004505091c28000000000030820000612124038800000000001ffc000000dbfdf7f
  | 1 => 0x20420820408086900e20000000010200010204041000200000000008100008102020800100000000003c63ac3564b600dc63b
  | 2 => 0x23f03e205bbf82017ef8000000010a000102450410082000000000083002081061208003880000000040888040810146450a0
  | 3 => 0x6040006144809200040000000002060042082c248000710000000010008210410005240288000000008000008208002000000
  | 4 => 0xe0c20865458496900e2000000006041042282820a480510000000028308209106121a40388000000010104100802080920144
  | 5 => 0xe0c00065458492000400000000070410432a2820b480510000000038308219516125a4038800000001c00400ca88002d20000
  | 6 => 0x140000008a08001040000000000002200000001091408000000000000000000000000000000000001c18410ca8b092d201c4
  | 7 => 0x400000410400100000000000000102000102040410002000000000070c7186a816c01b80760000000007e07c00377f0002fdf
  | 8 => 0x1254440a868e0a323850000000008282204414301091c080000000049791b2a1a7da8c8f3ec000000024a888150d1c146470a0
  | 9 => 0x1254000a868e08201040000000009282205434301191c08000000004951102a1a3828c8e1400000000248088150c0804645020
  | 10 => 0x126b47ea8735f2322fbf8000000093aa29543d74d191daa400000004971122a1a7928c8e3c8000000024a888150d1c146470a0
  | 11 => 0x24ab8bf51971f58447af80000001250c49a8cb04ac22182400000005951103a5b382cc8e140000000024fe8fd50f7ff4647fff
  | 12 => 0x24a1893519609584430480000001250800a8cb0488000000000000092022054610016110000000000041431262124129088609
  | 13 => 0x24bf8bf519fbfd8457ef8000000124f456a8c6db6c22a758000000092d624d467aa76114d120000000495b136a32f1bb0887cd
  | 14 => 0x36f5001f9fee9920104000000001b60660fcf2203db340800000000dbd734fe7fba7ed9ed5200000004d4b126e3ad13b488689
  | 15 => 0xfffffffc90030006000004980007ffffffe40411402008202482513fffffff0408490080048002102400000006deb9a7f3fdd3f6cf6a9
  | 16 => 0xfffffffc91e32c0609b684994eb7ffffffe48519603008b024c255bfffffff24280001804580000001fffffff92046480c00240930812
  | 17 => 0xfffffffd15e56c8a29f6a12bcfb7ffffffe8a92b24514391095e0cbfffffff24fccf8186efe1265fbffffffff925667c0c263e0930f5f
  | 18 => 0xfffffffd9527648e287225bbc197ffffffeca53b64710ab12dd65dbfffffff55495932cb1c8c4af065fffffffa6acac954d1e546578b2
  | 19 => 0xfffffffda1c628a449a4a791ce27ffffffecad3b64714bb12dde5dbfffffff656959238a5d884af065fffffffb2b46591c52ec0932956
  | 20 => 0xfffffffdb52564ae6872232bc197ffffffeda53b65730ab13dd65dbfffffff6d28cb2b985581a612adfffffffb680e815cc0804f75020
  | 21 => 0xfffffffdb5e76cae69f6a7bbcfb7ffffffedaf3b65734fb53dde7dbfffffff6d78002b9a7da0804101fffffffb6a4ec95cd0e44f77832
  | 22 => 0xfffffffdb5e440ae69f6a3238507ffffffedaa3a057347053ddc283fffffff4d59592a9a3ca8caf165fffffffb6feefd5cf7ff4f77fff
  | 23 => 0xfffffffe1bf9bf129bbfc84d7efffffffff0d5cdf89498fa4263d7ffffffff868e6dc4a486d2131c37fffffffb6bced95cd3ed4f779f6
  | 24 => 0xfffffffe9a3bb716921b4cdc70dffffffff4c55d68b408b266e255bfffffff968e6dd4e586d6131c37fffffffc74f36e65a5379498e9b
  | 25 => 0xfffffffec00a014504005c900007fffffff4d5ddf8b498fa66e3d7ffffffffa6ae6dc5a4c7d2131c37fffffffd35665a2d263e0930956
  | 26 => 0xfffffffed80b815784005cdc0007fffffff6d5ddfabcb8fae6e3d7ffffffffb0a28e5145c117241e89fffffffd8114528a0a08b920944
  | 27 => 0xfffffffeda3bb757961b5cdc70dffffffff6d1cdbabcb0dac26386ffffffffb62aeb55e145973712adfffffffdb1465aaf0a2c2930956
  | 28 => 0xfffffffedabbbf57971f5cdc7afffffffff6dfddfabcfdfee6ebf7ffffffffb6aeefd5e5c7d7371ebffffffffdb56002af2e3e2000000
  | 29 => 0xfffffffeda1b935796095cdc304ffffffff2d1cdba9cb0dac26386ffffffffbeaeefddf5c7d7b71ebffffffffdf5f77eefaf3fbdb8fdf
  | 30 => 0xffffffff030c31801a206901f007fffffff6d5ddfabcb8fae6e3d7ffffffffb6ae24d5e5c7d6110c13fffffffdb5777eaf2e3eb9b8f5f
  | 31 => 0xffffffffbe3ff7bef25b6ffef1dffffffffde07e0df702037ff4083fffffffc7cf7de6ae9eda5bfc77fffffffe3c7bef3564b6d2dde3b
  | 32 => 0xffffffffdc0fc1dfa4407dfe8107fffffffdfffffdf7dfff7fffffffffffffeffe6defbefff2935d37ffffffff7fe0037df7ff0402080
  | 33 => 0xffffffffe00e01e544007f908007fffffffefdfffefdfbfbefffdffffffffff7ed5977efdfcc4af065ffffffffba5fcbbf58e4fbff832
  | 34 => 0xffffffffe3c229e55fa496914e27ffffffff1e000f2afd249008203ffffffff8738a7953693fe47389ffffffffc38003ca9b492402080
  | 35 => 0xfffffffffbfbbff7dfbfdedd7effffffffff1e71cf2afd27fc8ff13ffffffff8f28e7957e937a45f89ffffffffc78c53cabf496f239c4
  | 36 => 0xfffffffffde001ffedf692010407ffffffffe57f6fff2ab3fff65dbfffffffff03f07ff9101fffa041fffffffff80e83ffc8806f75020
  | 37 => 0xfffffffffeb741fff75f37ba8107fffffffff1ffbfffb2dbfff78effffffffff7bfb7ffb7dbffff3edfffffffffbd703ffdbedbdba080
  | 38 => 0xfffffffffff001ffffff92010407fffffffffdfffffffbfbffffdfffffffffffcffdffff9edffffc77fffffffffd7fffffeebefffdf7f
  | 39 => 0xffffffffffffffffffffffffffffffffffffffddfffffffef6ebf7fffffffffffddb7fffffedeef3edffffffffffe65bffffff2d329d6
  | 40 => 0xffffffff1f30019aba7b00010007fffffff8f1efbcd592db4b778effffffffc7037066a8101a5ba041fffffffe021843001040d203800
  | 41 => 0xffffffff1f7df79abafbe96ff5dffffffff8f9efbcd5d3db4b7f8effffffffc7ff7fe6aefffa5bfffffffffffe3e7bef3574f6d2dfe3b
  | 42 => 0xffffffff3f7441bafafba3238507fffffff9f9efbdd7d3db5b7f8effffffffcf53706eba383adbe141fffffffe7efbef75f5f7d6dfebb
  | 43 => 0xffffffff5e1dd3dbb649796eb14ffffffffae06e0edd2203cb74083fffffffd7cf7df6ef9ede5bfc77fffffffe7efbef75f5f7d6dfebb
  | 44 => 0xffffffff7f7df7fbfefbfb6ff5dffffffffaf9efbeddf3dbcb7f8effffffffd7ce24f6ef9ed6114c13fffffffebe7befb77cf6f2dfe3b
  | 45 => 0xffffffff9fb32d9ebb7f04994ab7fffffffcf9ffbcf5d3db6fff8effffffffe72bfb67a8559b7fb2edffffffff3f7fff3d76fedbfff7f
  | 46 => 0xffffffffbdefedbee9f6efffcfb7fffffffdef6e0df74fb75b7c283fffffffef03f06fb8101bffa041ffffffff3f7fff3d76fedbfff7f
  | 47 => 0xffffffffbfbfffbefb7f6ffffbfffffffffdf9ffbdf7d3db7fff8effffffffefcdd06fbe9ec9eee041ffffffff7d7fff7de6bedffdf7f
  | 48 => 0xffffffffbfffffbefbffeffffffffffffffdffefbdf7dfff5b7faeffffffffeffddb6fbeffe9eef3edffffffff7fe0037df7ff0402080
  | 49 => 0xffffffffdcafeddfa5567dfecbb7fffffffee07e0efd2203eff4083ffffffff7037077e9101e5ba041ffffffff871c738a3e48fb23f44
  | 50 => 0xffffffffdf3b81dfbe7b5cdd0007fffffffef5fffefdbafbeff7dffffffffff7af7077edd7de5ba041ffffffffbb5fdbbf5aecfbff976
  | 51 => 0xffffffffdfbbbfdfbf7f5cdd7afffffffffefd800efdfbf88008003ffffffff7effff7efdfdf7ffeffffffffffbe7fefbf7cf6fbffe3b
  | 52 => 0xffffffffe1ce29e54da4ff91ce27fffffffefdfffefdfbfbefffdffffffffff7effff7efdfdf7ffeffffffffffbf7befbf7efef2dfe3b
  | 53 => 0xfffffffffc0fc1ffe4407ffe8107ffffffff1e71cf2afd27fc8ff13ffffffff8f38e7957e93fe47f89ffffffffc78003cabf492402080
  | 54 => 0xfffffffffc0fc1ffe4407ffe8107fffffffffffffffffffffffffffffffffffffc007fffffe4804101ffffffffff9ff3ffffc9fffffe4
  | 55 => 0xfffffffffffdc1fffffffb6f8507fffffffff5ffffffbafbfff7dfffffffffff7bfb7ffb7dbffff3edfffffffffbc003ffdbed2402080
  | 56 => 0xffffffffffffffffffffffffffffffffffffff800ffffffc9008203fffffffffefffffffdfdffffefffffffffffe7feffffcf6ffffe3b
  | 57 => 0xffffffffe1c629e54da4b791ce27ffffffff0e114f2a6d24b48a713ffffffff8700079536924804101fffffffffffffffffffffffffff
  | 58 => 0xffffffffe3c229e55fa496914e27ffffffff1e000f2afd249008203ffffffff8738a7953693fe47389ffffffffc39453ca9b49bd229c4
  | 59 => 0xffffffffe3ce39e55fa4ff91fe27ffffffff1e71cf2afd27fc8ff13ffffffff8f28e7957e937a45f89ffffffffc79473cabf49bd22fc4
  | 60 => 0xfffffffffbffbff7dfbfffddfeffffffffffdf800fbefdfc9008203ffffffffeffeffdf7effff77fbfffffffffe7c65bcebf6d2d329d6
  | 61 => 0xffffffffffffffffffffffffffffffffffffffefbfffffffdb7faefffffffffffc007fffffe4804101fffffffffb9b83ffdbc9f6df0a0
  | 62 => 0xfffffffffc0001ffe44012000007fffffffffe7fcfffff27fffff93ffffffffff3fa7ffff93ffff3c9ffffffffff9b83ffffc9f6df0a0
  | 63 => 0xfffffffffd4001ffece092010407ffffffffe67e4fff2e27fff4793fffffffff13f07ff9303fffa141fffffffff81f83ffc880fffd020
  | 64 => 0xfffffffffe1893fff6495a44304ffffffffff0fe9fffb24bfff58a7fffffffff53f07ffb383fffe141fffffffffa8883ffd9c166470a0
  | 65 => 0xfffffffffcafc1ffe5567ffe8107ffffffffe5196fff2ab0b4c255bfffffffff0bf97ff9149fffb065fffffffffc3fa7ffec92fffd629
  | 66 => 0xfffffffffde32dffedf696994eb7ffffffffef000fff6fb49008203fffffffff49597ffb1c8ccaf065fffffffff95fdbffcaacfffd976
  | 67 => 0xfffffffffe3ff7fff65b7ffef1dffffffffff1cdbfffb2dad26386ffffffffff7bfb7ffb7dbffff3edfffffffffbcedbffdbed6f779f6
  | 68 => 0xfffffffffff9b7ffffffda4d74dffffffffff5ffffffbafbfff7dfffffffffffaeeffffdd7d7b71ebffffffffffd7fffffeebefffdf7f
  | 69 => 0xffffffffff3ff7fffe7b7ffff1dffffffffff9efbffff3dbdb7f8efffffffffff3fe7ffff93fffffc9ffffffffff8003ffffc92402080
  | 70 => 0xfffffffffff1d7ffffff926f35dfffffffffff800ffffffc9008203fffffffffefffffffdfdffffeffffffffffff7ffffffefefffff7f
  | 71 => 0xfffffffffff741ffffffb7bb8507ffffffffff996ffffffcb4ca75bffffffffffcc07fffffe5a64101ffffffffffe453ffffff2d229c4
  | 72 => 0xfffffffffffbbfffffffdedd7effffffffffffddfffffffef6ebf7fffffffffffe6dfffffff6935d37ffffffffffeedbffffff6f779f6
  | 73 => 0xffffffffffffc1ffffffffff8507fffffffffff14ffffffffc8e713ffffffffffffffffffffffffffffffffffffffbeffffffff6dfebb
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x1e86a2b9be4de5738422cfa6eb51254dcca44c1be8dc573
  | 3, 0 => 0x8f3a5489847c1bcd2574843a9689f4863b5489848f4211c7d485bbd48984893ad48954883b1489f476a84dc57491b9d4898475a84de5747bbd0e2574843ad489f4843bd387d486bad4898472a90d45048f3bd449547e22cfa42475b18ba57476b14ba57472a84d4574842913e8b473290e250475a88d657475a913e924843ad3e7d491ba548974
  | 4, 0 => 0x8f435dea44c2c99caa4389415e4e9521c4a0b08783bd489f58d3f11c5d272c69cea23895d6451077a913eb1a7e358ba4e58d3bd4495212c69cea43894963cef63174aeb23863bd489858f421d6a44fac69e6a434141614ef5226084afc762913e6658f3bd446b2bac69d2a44b9c5634f6749c4a0afc77a70fa4258f3bd489f492c21f8eb5227d610ef5227d38b1a843ad489f5752911271282c6dd2a43894163d0877a7cfaaf877b30e257590ba54871282c8dd2a43814154891451c49eb2377a84dc575
  | 4, 1 => 0x8d28912712bac69d27c38941646e7521c4a0b1a76b18ba5757e3bd147d212c79dea13795d6411277a9128b1a52224e252591bbd8a5d2bac79f88e3e90963d085227d1caf8779c4de5758d3b5446b2bac21d6a44f909634f7501c4a0b27833bd489f57aba54871282c69d2a43f9c5610ef75a913eaeb5227d2242500421d6a44fa3a948983593d6470d77a912eb1e843bd489f57e3bd365d272bf1147d3893d60aeb521c4aeb2474a8ce250575284de692bac69dcc62e95d610ea5227c7caf474a90e2575
  | 4, 2 => 0x75288d6692babf1489f45909634e968974a0b1a74290e25058d3a54898212c8210ef5227963b0877a913eaf674b94e250572a90e268282c21de9b3e9095d4a4419c49eb1e74a90e25058d3a5486a282bf1dee22e9395eee5509c4aeb1a84238fa42575a90e2571d2c69cea44c1c55f8eb4f9f484b1a74a84d4575843ad489f2bac7a24ef52255634f1521c4a0afc47228fa4257e3a91c7d212ba9227d3893d5d4c662174aeb0875a913e71591c21dea44eac6a10ef5a27d54889441c4a0b1a77b18ba565
  | 4, 3 => 0x3a98c692e95d5f8e5521a8aeb1c843bd489f58f41ddea44fac41d8a43895d5eee5521c4a0b1a76a84de575
  | 5, 0 => 0x8d3f1dea44f9459f8a447a39145767e3bd489f210eda351277a9108576003f1d6a44f909634ef509bcd25768d3bd42713715da34ef63a90e25768d421dea44f8f99deea52260d657600469dea42b8ad634e965290e25768d3f1448e3895da34e9521c4a00067e3bd489b38949a34ef52260da5768d44948893895da34ef511acae4267e3bd147d3895da34f374a90e25068d43ddea44f15da3d087e3bd489f68d421dec338919a350577a913e426853bd487128109a34ef5227d244268d3a57ca438941a351277b0cd64668d3f1deb55227da3d1a843bd489f68d3f1488e38949a34fc77b90ba4e6
  | 5, 1 => 0x8d34d8ca43895d8011a74a90a02858d3f5ded12e95da351777a853e42687bbd489b3895da34fc6aa90e257691c69dea13795da34fc77ae13e3d67e3bd489f45109a34d663290e25768d3a548712e941a3cfc5227d1c4268d3bd48923895da34ef52260de5767e239147d3895da350f52238e257600469f8ef389255f8eb521c4ae3d6853bd48712b891a34e972a90e25068d421de7d3895d9deea52254e25067e3bd449b3895da34ef63174ae4268d3bd48983593da351277a91285768d3f1de9b3e909a3512779f4d65768d3f1eea03895d9f8ef75a913e4267e3d5d2a43895da34e9521c4e0506
  | 5, 2 => 0x8d449dec62e95da34f774a84e25767e2913e8e45109a34fc6b344ba5767e3ad489f389099f8ec521c4cc5768d3f1488e389399dec65226ce25768d291228e38909a350877a913e4268d45548873895da34e952280e2506853bd94a43895da3d0577a90e25768d3a548a3389419f8ef4d9f4e24f68d3f1b0a43895da350877a910c576843f1d6a43895da34ef489f0e25768d431dea44c1c59f8a444a20e25768d3f1aca438939a34ef51244e25768d435ded12e941a34ef511c4ce5768d319488e3895da34fc77a90843968d419f8ef5227da34ef511c4ae3168d435dea44c109a34ef5227cd6526
  | 5, 3 => 0x8d3a54871280a19f8ef68a6cba5768d3bd489f210e9a34f774a90e25068d3bdcea438941a451077a90e25768d421489f471098011a73a90e2505003a5487128001634fc77a38fa4268d3bd48963895da34ef50a64e25768d3bd227d3893da3d0877a913e42600469f88e3e909634e963290e25768d3bd8cc42e95d9f8eb5227cae4267e359a8a43895da34fc68a38ba5768d3a54871341419f8ef5226ce24e67e3ad48712b8fda350877a913e3f68d3bd8cac3895da34e952260e25068f3bd489f489099dea44da44e24268d3a548983895da34fc78a90e257677ba9227d3895d8011e843bd489f5
  | 5, 4 => 0x8d449488e3595d9deea631c4ba576843bdd4a44f9098011a749c4a01858fc69d2a438941a34ef6db44ba5768d3f1d2d12e95d9deea68b18ba5768d449decc2e95d9deea5227d2242677ba948833895d8011a521c4a00458d45d428e3895d9f8f674b94e25767e39548713415d800e972a90e250591c69d2a438941a10ef5227d364268d3bd78a43595d9f8ef75298e257677ba944713595da34fc74a90d457677b718ca43895da34ef63290cc5768d3bd426f2b909a34fc6d1ece2576003f1de9b3e909634ef63174ae4e677ba998a13895da34fc77a7cba4e68d421dea44f15da350d77a912e716
  | 5, 5 => 0x8d3a54871281199deea6da90e257692469d2a4389419d2e552284e25768f421dea44f95da10ef5226ce25768d3bd307c3595da351277a912a4268d3f11c7d38909a24ef5226cd65768d3bd446b3495da14ef63290e2576843bdd6a43895da34fc52234ba5768d421ded12e95da10ef521c4ae3b600421d6a43895d634ef52254e25268d3bd8a712e95da34ef52240e24f6913f1dea44f999a14ef52260e25767e3bdbea43895da350852238e25768d39d48a13895da3d0877a913e716853bd48712813da34ef5220ce24f68bbbd429b3895da34ef68a44ba5767e3ad48712b8f19f8f772a90e2576
  | 5, 6 => 0x8d44948893595da34fc77a913e4a6004694889389416350c77a88e25768d3f1dea24f909a471a77a88d657677ba994a43595da34fc77ae13e5d67e3bdd4a44f999a34ef65290da5767e3bd489f4e109a34fc7b3a4e25768d35d488e3895d9f8ef5226cfa4268f3bd48712b8e9a34ef631a4ba5768d421dea44e9c5a351077a91047168f3f1de9f3e9099f8ef4d9f4e24268d3bd5c712e95da351273a90e25768d441dea44f999a34ef66291305768d431dea4389499dea448a28e257600469d2a4388dd626fc77a90e25768d3bd44953895d8011a77a90e2365843ad48712b909a34fc52238fa426
  | 5, 7 => 0x8d3a548712b891a350777a913e42677ba948712b8e99f8ef71290e24e68d441dec3389199f8ef7527cfa4268d3f1ded13015da350877a91047168d43ddea44f909a34fc77a913c5268d3a548712a941a471a77b18ba5768d3f1dec82e95da351277a91046b67e365488e3895da34e9521c4a01868d3a5487128011a4d1a74a90e25068d3f1dea73895d9489147228e25768d3f1488f4715d9d2e5521c4ae50677b898ca43895da350d77a90fe7168d3f1e6a43415da34fc77b34ba5768d3bd4889389419deea57290e25768a3f1488e3895da34e9521c4a0426853f1ded12e95d9dea43895c763a6
  | 5, 8 => 0x7fbbd48712b891a350877a7cfa4268d465dec62e95da4b1a77b18ba5768d3bd94a44a95da34ef632913e4268d435de7c389419f8ef71344ba57677a9136913893d9f8f274a90e25767e369488a3895d9f8eb5c290e25768d29142893895da350877ae1489f68d3a5a2a4389419deea509c4de5768d3f1dea24f15da24ef5224cd6576
  | 6, 0 => 0x8d3f1debe3895c8cf1a893f1de7d3895de34fc77b2d48712bb8023cfc77a913e4268d3f1d2a4389a0aef1a86bbd487128119e34fc77a913e420c380234e9521c4ae5068d3bd4898389acaef1a7e3bd48712b911c011a7e29118712bb469f8ef72290e24e78d3bd48a14a9c4aeefc77a9136712b8a1e350877a9146712bb80234ef3e9c4ae0368d3f1dec35c9c48cf1a7e3bd867138119c011a77a90e25705b46a06fc77a90e25778d465dec6521c4aef1a7e3bd48713115de34fc77a90e25706bc6a24ef5228cd65777e3bdc4d1521c4aee008d3f1dea4410a1a34fc77a90e25725380234ef63290e23368d3f1ded12e95c50f1a77a9146913895de34fc77a90e255293c69f8ef54290e2577
  | 6, 1 => 0x8d3f1eee9521c4aef1a7e3bda4a43895de34fc77b91a25d2bb80234fb77a88e257600469f8a4471c466d1a7e3bd488238999c011a77a44fa712bb469f8fb77b44ba5778d3f1dea43895c36e008bbbd42712b8018011a7e39d48712bb001f8e9521c4ae0068d3f1dea43890840f1a7e3bd7aa43895de35117e3bd489f2bbc69f8ef3e9c4ae5078d43ddea43895c84f1a7e3bd48712e081c011a7e238e2570c3469dea44c244e257700469de711986006d0a7e3bd48712e95de34fc77a90e25b2bbc69dea4389bcae50700469f8a44fa3884d1a7e291368e3895de34fc7da911c712bbc69f8ef5227c843f78d3f1deba521c4aef1a7e3bd489f2a909c011a86bbd48711bb469f8ef511c4ae557
  | 6, 2 => 0x8d43ddea43895caae008d3f1dec3230a1a34fc77a913c57213c69f8ef521c4ae0978d435dea43894084f1a7e3bd98712e95de351277a912a712bb80224ef521acae006003f1de9b3895c30d1a7e3bda2a44f909e34fc77b2548712bbc69f8ef3e9c4e0577003f1dea44fa6c84c007e3bcae280c001a34fc77a90e257043c69f8ef58290e25778d3f1488e451c4aee008d3f1ded12e8cd8010a77a9142712bb001dea4489c4ae0068d45ddea44c1c4aef1a7e3bd487f3895de351777a84e257143c69f8e9521c4ae2878d3f1dea438984aee00853f1dea42b8a18011a77a90e2570e346a18ef52284e25778d3f1dea23895c66f1e7e3bd48712b8f5e34fc77a91429f213c6a0eef521c4ae427
  | 6, 3 => 0x469dea44f90806c007e3bd4882388018011a7e290e2570eb469f8ef521e4e25778d3f1deac3895c44e008d3f148712b811a34fc52238e26b2bbc69f8ef5227ce25278d3bd64ae521c4aef1a7e2911c873895ddfefc77a90e257143c69f8ef68974ae0378d3f1488e3895c8ce008d3f1aca43895da351277a90d657143c69f8ef52264e25778d3bd8ca43895c84e007e3bd489b388cd8011a7e3bce24606300210ef521c4ae006003f1dea4198a000d1a7e3bd48712b91de35157e2911c712bbc69f8a4471f4e2577003f1d2e5521c4aed1a8bbbd8ca43895de34ef52244e257143c69f8ef5ba90e25778d465f8ef68974aef1a7e2911c712b80de34fc77abd48712bbc6a10ef5c290e2577
  | 6, 4 => 0x7e3bd489b389acaef1a7e3bd489f28109e34ef63290e2572abc69f8ef70a90e25777e3bd489b3895c8cf1a7e3bd48712b931e34fc77a90de57213c7a10fc77a90e25778d415dea43895c84efc77a91367d3895dc011a7e3a4e2570c3469f8ef521c4ae0a700469f8ef531c4aed1a7e3bd4882388a1c011a77a88e26b2bb46a250c77a90e25778d3f14891471c4aef1a86bbd48712a941e35127e3bd489f213c69f8ef521c4b45777e3bd489b3895c06e008d3f1dea44f8f1a34fc77b44d65d2bbc69f8ef5aa90e25778d3f1dec3521c440f1a893f1dea44315de350f77a90e25719b80234ef66284e25768d435dea43894030f1a873f1dea43895de350877a90e257143c69f8ef681c4ba577
  | 6, 5 => 0x8d3f1488e3d9c4aef1a843bd48712b905df8ef5226d22712bb80234ef52240e25760046a24ef3595c30d1a7e2911c712b909e34fc77a90e2571ab80234ef68b18ba5768d435dea43895c48e008d405dea42b891a3cfc77a913e71213c6a2efc52238e257700429dea43895ca0d1a7ebbda2a43895dc011a893bd485716300234ef489c4ae18600469f8ef3895c2cd1a7e3bd489f210f1e34fc779f0e25728380234ef5227d2242600469dea4419c4aed1a7e3bd489538909c011a7e3bcfa57143469dea44da44e25778d3f1dee0521c4aee008d45ddea1388cd8011a77a90e25722b469f8ef521c4ae2f78d3f1dec3601c48ce008d3f1d2a4388cda34fc77a893e712bbc69f8ef619c4cc467
  | 6, 6 => 0x8d449dea43895c28f1a7e2911c712b875e2efc77a9136712bbc69f6ef521c4ae5270046a10ef521c466d1a77b418aa43895de34fc52238e2570c3c79f8ef521c4ae3f78d3f1d2a43895c8cf1a7e3eddea4411c5e34fc77a90e25729bc69dea44320ce25770046a24ef521ac66d1a7e3bd48712b945e34fc77a90e255273c69f8ef68974ae4277e3bd48712b90876e008d421de712b8618011a7e3bc66280c300234ef631c4ba576003f1d6a43895c84d1a7e3bd489f38109c011a843bd489f213469f8a44fa38e24278d3f1dea2389c0aef1a7e3bd58712b919e34fc77a90e257133c6a24ef66290d65778d435ded1521c4a0f1a77b1986a43895dc011a77a91227119b469dec6521c4ae337
  | 6, 7 => 0x8d449dec6521c4aef1a7e3bd48823f1c5e34fc522851c712bbbf1dea44d9c4ae1878d3f1dea44f9c422f1a87bbd48713815dc011a77ab9487119b469f8ef56a90e25778d3f1ded1521bcaef1a7e3bd489f2e909e351277a90d657233c69f8ef521c4ae3878d3f14889389acaef1a7e3bda25d2b955e34fc77b0ce246143c6a24fc77a913c5778d3f1de713315c8cf1a7e3bdbca43895de34fc6b34548712bbc69dea4489c4ae4678d435debe521c4a0efc77a913e9b38909e350877a90e2571ebc69f8ef61a90e24e78d425f8ef521c4aef1a77a91227d3895de34fc52238e2572abc79f8ef5227cae4278d43ddea44f9c4aee007e3bd8671230019f8ef5226ce257213c29f8ef521c4ae287
  | 6, 8 => 0x8d3f1deb83895c8ce008d3f9de712b861800fc779f4e257003469dea4389acae52700429f8ef3895c30d1a77b298ca43895de34fc77a90e25712bc69f8ef521c4ae4878d3f1dea4411c4d6f1a77b19489f3895de34fc77af148712bbc6a2eef509c4ae4278d3f1d2a43895c84f1a7e3bd48712b92de34fc77b44ba5719bc69f8d152238e25778d3f1dea43895c04e007e291368e3895da350d77b2948712bb80234fc52224e257600469f8ef5115c50c008d3bd8aa43895da34fc77aa548712bbc69f8ef5c1c4ae3d78d3f1dea435998aef1a7e3bd48823880dc011a7e2911a712bb469f8ef52209007178d421dea43895c8cf1a8c3f1dea43895dc011a77b6d48712bb469f8ef52274e2427
  | 6, 9 => 0x8d449f8a4471c4aee008d3f1dea43b1c5a34fc77b0d48712a3c6a2eef509c4ae5578d3bd8ca43895c9cf1a7e3a548712b955e34ef68b18e25d2bbc6a02ef521c4ae2478d3f1dea44f9c49cf1a7e3bd48713295dc00fc779c466180033f1ded15226ce25778d441dec3521c4aee008d3bd94a43595d800fc5223914712bb469dea44fa44e24278d3f1de7d3895c50f1a893bd486b2b909e34fc77a91469f21380234a4471c4ae0368d3f1d2a43895c30f1a7e3a548712b811c010a7e3bd487119b469f8ef53290e25778d3bd8ca4389c0aef1a7e3eddec338919c011a7e3bd489f333469dea4489c4ae4278d45ddea4489c4aeefc77a91429b3895de350d77a90e270283c6a0cfc77a90e2577
  | 6, 10 => 0x8d421dea43895c30f1a7e3bda25d2b941e351277a90d6572abc6a2eef509c4ae3378d3f1dea43898caef1a7e3bd48982b909e14fc77a90e25723380234a448a38e25768d3f1ded1561c4aee0077a9136712b80da34fd77a90e257033801dea42b8a0060068d3bd48913895caae008d459dea13895da34fc77a913c5d2bbc6a1aef521c4ba5078d449dea43595c30f1a7e3bd488238909c011a7e3bcba57033469f8a4471c4ae5078d449f8ef68974aef1e7e3bd48712b8f1df8ef5224ce26b2bbc6a10ef5227ce24278d3bd48913895c30f1a7e3bd48712b859e34fc77b29489f2bbc69f8ef56284e25778d3f1dea436974aee008d43ddea42b8a18011a77ab948712bb00234ef68974ae036
  | 6, 11 => 0x3bd489b489c4aed1a893bd86a43595de351277a90d65719bc69f8ef5c2913e4278d3f1dea4411c4aae008d3bd48712b8e98011a77b19485714346a10ef5227cae4278d3eddeca521c4aeefc77a9136712b941e34ef6db4548712bbc69dec6521c4ae0678d3f1dec3389ac8cf1a77b3148712b941e34fc77a90e25700b80234fc77a7cfa4268d3f1488e389c0aef1a7e3bd367d3895de34fc77a60f8712bbc69f8fb779f4e25778d421dea43895c7ee008d435dea4280a1a350877a90e2572abc69dee052244e25777e3bd48712b8f076f1a7e3a5a2a43895de34fc77b453e5d2bbc49f8ef5226ce257700469f8ef3895c26d1a893bd98a43895dc011e843bd48712bb469f8ef619c48c037
  | 6, 12 => 0x853f1dea43895c84f1a77a90e257210e9e350877b4548712bbc69f8ef68a90cc5778d45ddea43895c48f1a7e3bd489f210a1c011a77a84e26f2bb469f8ef52214e25778d3f1dea43a1c4aef1a803f1dea43895de34fc77a88e257143c69f8ef521c4ae4078d3f1deaa521c4aef1a86bbd48a338941e34fc77a90ea712bbc69f8ef68974ae4e78d3f1dea43b9c4aef1a843bd86a43895de351277b45486b2bbc69f8a44f234e25778d3f1dea43895c9af1a843bd48712b8cdc011a7e3bcfa7119b001f8ef5227c840068d3f1dea438964aee008d3bd48712f95da34fc77a90e257073c69ded152244e257700469f8ef521c43ec007e3bd44712b801a34fc77b44e05d2bbc7a10ef521c4ae427
  | 6, 13 => 0x8d3f1dea43895c42f1a7e3bda25d2b819e34fc77a90e2570d3c69f8ef521c4ae0578d3f1dec23895c8cf1a86bbd489838941e350d77a9130712bbc69deca521c4d65778d3f1dea4399c4aee0000469d2a4389414011a7e2911c57143469f8ef52250e257700469dea4198a006c0087bbd48712b801a14fc77a90e2570c3c69f8ef3e9c4d65778d3f1dea43895c52f1a7e3bd489f38999e351777a853e712bbc69f8ef521c4ae4378d3f1ded152260aef1a893bd48913895de34fc77b0ce246213802350277a90e23368d3f1dea4421c4aef1a893bd48712b8c5e34ef57290e25719b80234ef2b8a0300368d3f1de7d3895c06f1a7e3cdd2a43895de34fc52238e25d2bbc69f8ef38974ae4e7
  | 6, 14 => 0x8d3f1debf521c4aef1a7e3bd48712b879e34fc77a910471283c69f8ef52268e257700469dea44c1acaed1a7e3bd70a44f9c5c011a7e3bd447119b46a10ef521c4ae3c78d3bd4891389c0aef1a7e3a5caa43895dc00fc77a9136571430021aef521c4a00068d421dea44f9c4aef1a7e291468e3895de34fc77a90e25e2bb80234fc77a90841968d449f8ef52208e2f1a7e3bd48973895de34fc77b0ce25523380234fc77a7c841868d435dec6521c4aef1a7e3bd489f4d909e34fc7dbbd489f213c6a24ef5227cd65778d3f1dea44f90882f1a8bbbd42713815de34fc77a44fa712bbc69f8e9521c4e05778d3f1deb6521c4aee008d3bd48823880da350f77a90e257143bf1dea44d9c4ba577
  | 6, 15 => 0x8d3f1dea44f9f484f1a7e3bd4882389c1e351277a912a6b2bb80234ef52254e25068d3f1dea43c1c4aef1a7e3bd48713215de34fc77a913e4201bc6a2eef5ca90e25778d3bd8ca43895c50f1a7e3bd56a43895de34fc77a90e25709bc69f8e9521c4ba5778d3f1dea43895c20f1a843bd48713815de34fc77a7cfa71213c69f8ef66a90e25778d3f1dea44f9087af1a7e3bd48703315de34fc77a90e25711bc69f8ef521c4dc5778d3bd9cc6521c4aef1a7e369488e3895de350d77a90e250143bf1489f47228e25778d3f1dea43895c1ef227e3bd48713315de34fc77a90ec712bbc29f8ef68a90e25778d3f1de7d3895c84e0077b1948712b801a351277a90e06b2bbc69dea4509c4da577
  | 6, 16 => 0x8d449f8ef619c48cf1a7e3bd48712b8a9c00fc52238e25700346a2d1277a90e25778d3f1dea538974aee0077a90e23301801a34fc77a913e9121380234ef52244ae2868d441dea438998aef1a843bd48712e95de34ef6eb1948712bbc69f6ef52260e25778d3f1dea43895c2ae008d3bd86712300da34fc77b8d48712bbc6a1afc77b44ba5778d3f9dea43895c22f1a7e3bd48713615dc011a7e238fa712bb001de712b860060068d449dea435974aee008d3a548a13895d8011a87bbd487119b479f8ef5c290e25778d3f1de7d3895caaf1a7e3bd489f35909e34fc77b2148712bb802351777a84ae28600469f8e95215c50d1a7e3bd489f23109e34ef52244e25d2bb802350477a90e2316
  | 6, 17 => 0x8d3f1dea23895c84f1a7e3bd48712b8d1e35177e3bd489f213c69decc63290e25778d3f1dea43895c0ef1a7e3bd70712e95de34fc77b459c5d2bbc69f8ef52218ae4278d3f1dec638974aef1a843f1dea44f909c00fc77a6cfa712bb469f8ef619c4a04678d3f1dea4409c4aee008d421dea42b8a1a34ef7231948712bbc69f8a4471c4ae28700469dec63895c30d1a7e3bd62a43895de351677a90e257283c69f8e952280e2577003f1ded12e95c00d1a77a90e26d2b941e34ef521c4ae3c1d380234fc77ac8e23068d3f1deb238974aee007fbf1dea42b8a1a34fc74a9146712bbc69f8ef521c4ae2d70046a18ef521c4a0d1a7e3bd66a43895de34fc77b458c5d2bb802350d779c4a0186
  | 7, 0 => 0x469dea43895c5003700469f8ef52244e257700449f8ef521c4ae00700469f8ef521c4ae31700469f8ef521c4661878d3f1dea43895c840388d3f1dea43895c5020800469f8ef3895caa18700469f8ef61290e257700001dea43895c060068d3f1dea44c1c4ae5088d3f1dea43895c843d800469f8ef52174ae2878d411f8ef521c4ae3388d3f1f6ef521c4ae1888d3f1ded1521c4ae28800002350f77a90e257600469f8ef521c4843378d3f1dea43895c502488d3f1ded167290e25780046a2efc77a90e23378d3f1dec3521c4ae28800469f8ef68290e25778d3f1dea43895c66288003f1ded1521c4ae0078d3f1dea4509c4ae28800469dea5521c4ae0378d3f1dea4389acae46800469f8ef3895c841870046a22fc77a90e25778d3f1f6ef521c4ae4288d3f1dea451a7ce2578
  | 7, 1 => 0x8d3f1dea43895caa46800469f8ef521c4ae5278d3f1dea4389acae18800469f8ef5228cae2878d3f1dea44f9c4ae28800469f8ef52218e257700469f8ef61a90e23378d3f1dee468a90e257800469f8ef521c4b85778d3f1dea43895caa03800469f8ef689c4ae1878d3f1dea43895ca028800469f8ef52284e233700469f8ef67a90e25778d3f1f6ef68a90e25788d3f1dea43895c30038003f1dea44f9c4ae0078d435f8ef521c4e057800469f8ef619c4ae1870000234ef63290e257600469f8ef3895c6618700469f8ef56290ae2878d449f8ef521c4ae2888d3f1f6ef61a90e25788d3f1f6ef521c4ae338003f1dea43895ca00078d3f1dea4389acae42800002350d77a90e250600469f8ef521c4ae12700469f8ef521c4aa3378d3f1dea43895c8c42800469f8ef4f9f4e2577
  | 7, 2 => 0x8d3f1f6ef5227ce25780000234fc77b44ba5768d3f1ded1521c4d65788d3f1dea43895c841880046a24fc77a90e233700469f8ef3895ca01870046a1afc77a90ae287003f1dea438974ae00700469f8ef5227cae42700469dea4391c4ae0378d3f1dec3521c4d65780000234fc52238e25768d3f1dea4389acae3380000234ef521c46603600469f8ef521c4ae3f70046a24fc779c4ae18700469f8ef3895c301178d3f1ded1521c4ae0388d3f1dea43895c8c3388d435f8ef521c4ba5780000234ef3895c300368d3f1dec3521c4ae0388d3f1dea4389c0ae2888d3f1dea43895c660388d465f8ef68a90e25788d45df8ef521c4ae42800469f6ef521c4ae03700469f8ef3895c301778d421f8ef521c4ae4288d3f1dea4389acae55800469f8ef68a90e233700469f8ef5227ce2427
  | 7, 3 => 0x469f8ef521c4e033700469f8ef521c4ae2078d3f1dec3521c4ae42800469f8ef52278e25778d3f1dea43895c843388d3f1dea43895caa1888d449f8ef521c4ae46800469ded163290e25778d3f1dea4509c4ae4288d45df8ef61a90e25788d45df8ef521c4ae33800469dea4389acae0378d435f8ef5228ce257800469f8ef389c0ae1870046a2cfc77a90e257700469f8ef521c4da57700469dea43895c8c03700001f8ef5226ce257600469f8ef61a913e71700469f8ef5227ce233700001f8ef5215c5000600469f8ef521c4ae24700469f8ef521c4a03378d3f1dea438974ae2888d3f1dea43895c843f88d3f1dea43895caa42800469f8ef521c4ae1978d45df8ef521c4ae55800469f8ef4f9c4ae1870046a1aef52284e257700479f8ef521c4ae4278d3f1dea44fa6ce2578
  | 7, 4 => 0x469f8ef5215c502270000234ef52244e25768d3f1ded1521c4ae5588d3f1dea4389c0d657800469f8ef521c4ba33700469f8ef521c4de5778d3f1dea44fa44e25788d3f1dea4389c0ae46800469dea43895c840378d3f1dec3521c4ae5580046a1aef521c4ae5078d3f1dea43895caa3388d3f1dea4509c4ae5588d3f1dea4389c0ae0388d3f1dea4519c4ae28800002351777a84e257600469f8ef5da90e25770000234fc74a90e25768d3f1f6ef521c4ba57800469f8ef521c4ae1178d3f1dea43895c661888d3f1dea44f9c4d657800469f8ef521c4ae37700469f8ef5f290e25778d3f1dea44f9c4ae46800469f8ef521e8e23378d3f1dea43895ca04688d3f1dea44f9f4e25788d3f1ded1521c4ae4288d3f1deac521c4ae2888d3f1dea44f9c4ae0388d45df8ef68a90e2578
  | 7, 5 => 0x8d3f1dea4389acba5780000234fc77a910471600469f8ef521c4ae4e700469f8ef689c4ba5778d449f8ef521c4ae18800469f8ef521e8e257700469dea43895caa0378d3f1dea43895c843c88d435f8ef521c4ae2880046a02fc77a90ae2878d3f1ded161a90e25788d3f1ded1521c4ae3388d3f1dea44f9c4ae4288d3f1dea44a9c4d65788d3f1dea438974ae03800469f8ef521c4b057700469f8ef5ca90e25778d45df8ef5227ce257800002350877a90e25760000234fc77a90662868d3f1dea43895ca042800469dea43895c3003700435f8ef521c4ae00700469f8ef521c4663278d3f1dea4509c4ae33800002351277a90d657600469f6ef52284e257700469f8ef65290e25770000234fc7795c501868d449f8ef521c4ae42800469f8ef521c4ae3c700469f8fb77a90ae287
  | 7, 6 => 0x8d3f1dec3521c4ae5088d3f1dea43895ca033800469f8ef521c4ae0678d449f8ef68a90e257800469f6ef521c4ae50700469f8ef5215c502778d3f1dea4519c4ae0388d3f1dea4389c0ae18800469f8ef3895c301478d449f8ef61a90e257800469dea4509c4d657700469ded1521c4ae0378d449f8ef521c4ae33800469f8a44fa38e25770046a24fb77a90e257700469f8ef521acae2878d3f1dea44f9c4ae55800469f8ef5215c8c28700469dec3521c4ae0378d3f1dea43895caa50800469dea43895c6603700469dea4509c4ae03700469f8ef5228ce23378d3f1dea44f9c4ae188003f1dea43895c500078d3f1dea4389c0ae4280046a10ef521c4ae42700469f8ef52254e257700469f8ef5215c500378d3f1dea43895ca01888d45df8ef521c4e05788d449f8ef521c4ae558
  | 7, 7 => 0x46a24ef521c4d65778d3f1dea438974ae5588d3f1ded1521c4e057800469dea43895ca003700469f8ef3895c5018700001f8ef521c4660068d3f1dea43d1c4ae3388d3f1f6ef521c4ae2888d3f1dea43895c5022800469f8ef52274e25770000234fc77b0ce24668d3f1dec35ca90e25788d3f1dec3521c4e057800469f8ef5215c842878d3f1dea4389c0ae33800469f8ef52170ae28700469f8ef521c4ae5478d3f1dea4509c4e05780046a2efc77a90ae28700001f8ef3895c3000600469f8ef59290e23378d3f1ded15227ce2578003f1dea44fa6ce25770046a1afc77a90e233700469f8ef56290e25770000214fc77a90e25768d3f1ded1521c4ae5088d3f1dea4519c4d65788d3f1dea438974ae4280046a18fc77a90e25778d3f1dea450a7ce25780046a1afc779c4ae187
  | 7, 8 => 0x8d3f1dea43895c8c28800469f8ef52284ae2870000234fc779f4e257600469f8ef59290e257700469dea44fa44e25778d449f8ef521c4e0578003f1dea4389acae0078d3f1dea43895c5003800469f8ef52260e2577003f1dea43895c8c00700469f8ef52a90e25770046a08fc77a90e23378d3f1dea44f9c4ae50800469dea438960ae03700469dea4389c0ae03700469f8ef521c4663078d3f1dea438974ae33800469f8ef60a90e257700469f8ef521c4ae14700469f8ef5215caa287003f1dea43895c060078d405f8ef521c4ae2888d3f1dea4519c4ae4288d449f8ef5227ce257800469dea4389acae50700469f8ef5215c5018700469f8ef521c46628700469f8ef521c4cc5778d3f1ded1521c4ae4e88d435f8ef521c4ae4688d3f1debe521c4ae50800469dea44f9c4ae037
  | 7, 9 => 0x8d3f1dea44f9c4ba5788d45df8ef521c4ae2888d3f1dea438974ae50800469f8ef3895c300378d435f8ef521c4ae1880000234ef5215c50036003f1dea43895c840070045df8ef521c4ae0078d3f1dea4519c4ae3388d3f1deb8521c4ae4288d449f8ef521c4ba57800469f8ef5215c502078d3f1dea43895c5027800469dea438974ae0370000234fc779c4661868d435f8ef521c4ae42800469f8fb77a90e233700469f8ef52208e257700469f8ef68a90ae2878d3f1dea44f9c4e05780046a2eef521c4ae5078d3f1ded1521c4ae06800469f8ef521c4ae0c700469f8ef521c4662e78d3f1dea4389acae28800469f8ef5215c5024700469f8ef5c290e25778d3f1dea4389c0ae50800469f8ef63290e257700469f8ef61a90ae28700469f8fb779c4ae18700469f8ef5215c66287
  | 7, 10 => 0x8d3f1dea43895c8c03800469f8ef619c4ae4678d435f8ef68a90e25788d3f1dea43895caa28800469f8ef66290e257700469f8ef521c46631700469f8ef72290e25778d449f8ef5228ce25788d3f1deb2521c4ae33800469f8ef3895c301270000234fc77a913e4268d3f1dea43895c501880000234fc77a88e257600469f8ef521c4d633700469f8ef5227cae2878d3f1dea4389c0ba57800469f8ef521c4ae2e700469dea4519c4ae03700469f8ef521c48c3378d3f1decc521c4d657800469f8ef5215ca0287003f1dea43895c3000700469f8ef389acae18700469f8ef521c4660378d3f1dec360290e25788d3f1dea43895c842880046a24fc77a90ae2878d3f1dec3521c4cc57800469f8ef521c4ae2c78d435f8ef521c4ae5588d3f1dea438970ae2888d3f1f6ef521c4ae468
  | 7, 11 => 0x8d3f1ded163290e25780046a2efc779c4ae187003f1dec3521c4ae00700469f8ef521c8e2577003f1dea43895c660078d3f1dea43895c844188d3f1dea4519c4ae508003f1dea4509c4ae00700469f8ef521c0ae287
  | 8, 0 => 0x234fc77a90e233600469f8ef3895c30d1a7e3eddea43895de34fc77a90e257143801f8ef521c4ae0068d435f8ef521c4aef1a7e3bd48a33895dc011a7e3bd4857143469f8ef521c4ba5778d3f1dea4389c0aef1a7e3bd489f3895de34fc77a90e257283c6a24fc77a90e257700469dea43895c06d1a7e3bda2a43895de34fc77b0d48712bbc69f8ef521c4ae3378d3f1dea4509c4aef1a7e3bd48712b955e34fc77a90e2570c3c69f8ef521c4ae4278d45df8ef521c4aef1a7e3bd48713595de34fc77a90e257233c69f8ef521c4ae037
  | 9, 0 => 0x234fc77a90e2576
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xe175e4bddacc40b59147dafa52f676524976171e25a4c7f9
  | 3, 0 => 0xf48644f0e785509fe5ed55a6e59b7834dab634e0da270ef1c6acb906bf2ef0bdb387bd1cb01030a49b133f147ed362866d0b5d1d6c3058bd5e6d4cd853483d4046a7ffea402f67023f9335563ceaa86e3a5d96a739ad32f03010fd752a4427f222e03556182d8e880618c4c1
  | 4, 0 => 0x9e2d6d3b9ac80fe396ab16fb903fee938fe6be828ec4c8ac8bfb647a8bf1062c8a8ec9c2899dc0e8831b8cd6802ab7947af0e12f7a8d059b792fcd7d77c79a95778541ee753f13c270d2facc70695fb06d0b5d1d658491b763b1564160bce6b55bc3e1cb5bb911525b2ed6fc5a9508a25a5b717757ed600a57eaecdd57494c02521ed67052196b934f4f76b14bbcc1bf4ac8bdf94669d7bd3f7663983c66b4983849adf8342d70ae3344beee333f99882b67d6d92b0886b021a65b1c1ffda4481df5b18a1dbab04f1b801b211b17e4c51691beee16444aaf1495b0b30f87dc690ee332e10d15625a0bdf18200966d78b06d8d1e20685fe6a050d5672012bde70
  | 4, 1 => 0xfedb67b9faf775dbf9dc204df70ffd4ff603be50f0a5bb09ebbff851e98c5a55e894bef8e85ae314e769f202e627f2fee4e69664e2de92b8e21c52eee0772bdddd5306c0dba7b23adb212b47da4c6f32da30da4fd7bb1470cc57e2eeca884b71c7b21c32c7151a90c161c899bbc2fc66ba5e429eb99df725b24564a3b23518fdb01f3c37ac401afca8b014c8a5720eb9a53da0d0a116f039a010f994
  | 5, 0 => 0x3f403f203eb3de4c3e4c7d6b3e3eed323de816753c61769a396419a5394fe551384c1678366f03d2331681cf320318de318692112f90e5722f2013192cecf2a32c4a10782bf7da6a2969f92a2859e7f026d3eb4325da221425bca92b24e66cfc24d4dce122b821332135699620ee2b3920df06181fba86d41f347a891e27e9f81d680de51cdac4c71c8843d31c0377891bf2e92519abbca118cdc9fe17d651b8173b3807168ced5d1634853514faa2c914c18559149867bd1380421c125483cf11e3afef0f975f980cc16cf80c137b220a7fe5c709f5d44709b773e909ad410f0841417308336cfc054f71c803d1b3df036fdf180339660102851e4a01129dc3
  | 5, 1 => 0x7a5895f7798b19927906b58477a9ecfb766fe88d764b312b74bd3ae472a84ade721be8717185642770cfc97c6f835a886f6f87616e3e8f336dbdc6786c4b33226b9066266aaa886e68e4000a688ff5c0677b5dcf66d1845f664e2d0c65e50b1764d12394648c566b641ae94863b1e7156302a174614d2fc0612797dd60bce6b5606649085ebf46625aaabc995a2dec5f5797a0d056d271db55d6608d55cc310552b6c343525e94c3523a274751a5b6f950790ae74ee060944ec67b5c4e52dac94e4164584df7f1454d1918424d14f2f94ae1851648c628d44774572c46d955c345f3749445cffd2d44d10d3344bf5c83445f97ea44145c1143c0847e4360d96c
  | 5, 2 => 0xb0f82d77b0db06bcb0ca794ab030fdecaf7485feaf0b83cbad9c79e4abfff0aca9627e23a925c3c1a8dca57fa7c99b40a7a7c85fa677cd4aa4cb6c15a475855ea3e02ab0a2e7f55fa230b550a0473bdca04517239e8109929e49bb439e105ff99cfbe0269c619e609c367a479af7fd649aebdc3a9aa7c62a9a8622029854f3a4982a9fef9780ceae96d5e74896cd394a965e5e17957d6674900a1baf90036bd48d1a79768cb2415d8cb00de08c6a44b889f0b86889cb8b898826647885dd68a485c07c4085b85eb685106422829e58158231c14a81fba7cd816790f780c94747806676ba7f64554b7eb8ea4a7c7c80d17c3cf8637bf1a1397ba3531d7b5341cf
  | 5, 3 => 0xedeb910ce8b1ab5de6d12d1ee53e7ce3e44a3bc8e35dfc3de1da0404e18c85aae13b276de018116edf869bf2dde40fe7dcfabc05dba6c5a0db955b63da0b752bda0aae77d91d9d85d8d5f814d8745839d853269cd49507edd4392989d2d7a542d2b7bf4bcf70c732ce337e0bce3082bccddbeff2ccc2d955cb8883cdcb1da61fcacf7563caa0668bca6be05cc99940a1c90fba23c8950283c884eeb2c6736a19c4b5ba34c44c8524c37d3cbbc32f53bcc2c9ab76c1f7262bbe39d509be2bb2e3bd13fa47bc1f4d89bac6a428ba5da1f5ba50454eba201a71b96b4c04b8cd0569b75cd992b615b218b5f008e8b5dbc9e3b5245c6eb50a9270b161d32eb0fc0259
  | 5, 4 => 0xfe59ddd4fd80c62efcbddb69fc39a44ffb7789d6f91f41fdf860a163f7f81216f7a71fe9f6feaf4cf6b4865df4df936df4bf75a4f4767178f36885a8f300d86cf254787df23dd14a
  | 6, 0 => 0x1f5925961f2a2d1a1ed9d58a1ed509ef1e77e7981cee01141cb045581bdc67e81b7f7a681a6cc9e11a57837919cb210c1932e173191cc31918ba4b45187b230d180ff5001800310a17024bf616d9398116665a55164422881633d23f162bcbc916231e6e154c8cc215215bcc14cc971f143a82f21409e36813889a6812a84a53119e9f12113b53571029a5340fa472bd0f2a966a0e90bef70e8ebca10df8d0200dba52830d53fb440cfe14160c2040570bb664d70b88cc750b37045d0afadf380a3a60820a04109408af0c0f08a1077907cb7dfd06cbf41005a19fcf055144530305b4aa026516a90175341e01740b270148b4bf01135e72006be34400324c56
  | 6, 1 => 0x368588b835cd20ce35b61bbd3551127a34bc802d34197d533406c0a233ae018a3375150f332ddd8232761b5a322b4d9c312d402331143a2230e35eee301d39bc2ff40f902f730b6a2ec95e382e8c71722e66a6862e1960362de1beaa2dd6b0cf2d8ca13f2d86bb2b2ca5790d2bce073a2b8a668a2b7041802b5b83632b4b3f0b2ad3b79d2a9004e82a8adf252a7e4b022a5b6ad528f69a2928da9f2228a6b16827fd6fc827ebcd1e275aadff272087ee271e424026f10ae426df2acd2697c70c267a60fa2532f3b425132e3d2468cb87243e297d2356d48d22a977672207ce9221ede16a21e17f052112a0d5202b490a201c22961fa964021fa1c28c1f8678f0
  | 6, 2 => 0x4febec7d4e6a99434e20cb724d87f9d34d5802414cf7ec014bf831744b8c194f4b84228c4b70295f4b492a684a8a979c4977383e495a1fff491efa7e491a1c604916f2e149048c1548dfd0ae483aeed84838bb5b47dc115f47ac7c4247645d2c472139a04693b65c4645e001462459b64619332845f20d8745ea68994518ef534501e4744405cc8d42b7d22d427c3d96422863f54202386d410055ee40caa1da40820ea23ed1d4a13e7c71e53e6fd2953e2705903e09ce543dba6ec53d4f83553d25a7a03d1f2d723cc5fcd73c93ff3e3c6b65523b82e3973ac1ccbe3a44acab39f5d190385f595938478fe037c5a5de37a406ab36f5696536c91ef83699a955
  | 6, 3 => 0x6b73eb9c6b6eee226b538dc26b3baba96a9e0b72697505a368bad44c689c4f2a67a602416799c9456782f66e66b8c54966ab96166676baba6634bc93660abb31658bf6016546d495653b8ef36345108d62e8034862c2f9eb6263860861bc5307619c28ab5fee81395fbbae9e5e5c12065e15d5e35df80f0d5df30fd35d8636b05d371c095bdc5f8d5b85bb6e5b5042295ab35ded5a8497155a4087d759ffb6a458a76612589d817d583a6bcb5623aa7354cd9de3543cdb7853bd258753b2f81d535d1166533dc24b5317f75f53097c2952c7b6b852ab316e525e94c351c7d61951499859512d56845122cd8c5113e17e5101172850b6ffad508fb802502baa70
  | 6, 4 => 0x8877c80d88283e788800c6f887d77d62878a23658735d48d8730d0fa8714e10a86ff43cd86883598868001848498bc2684891a52840d9c2d83fde1ae83dfa683835133ed834da24c8349c2d2823753ee81baadc681b9e712817075a5816541718159203380c86fbc803e67af7f0fbc6b7ca268067c4eb1947bc07b787b34657d7b29e3547b1557a47b1486677a35a6ff79fada0379b58dfb789eb81277cb749f7782e65375f9f073755d8c407513bac5747211f07406015c73ea92fd739d985472eea22172d00d7672933449721b18f771d58cad7199a0397194cae37024b2e46ffefab66eec67316e4733fd6dd8f86c6d68b6786c8366af6c63b4376bfb864f
  | 6, 5 => 0xa4e7dde0a4109269a3853d2ca35dfd80a337d44fa259da99a1e51487a116340ca0ccef02a0b2bb95a08b0908a0455c399fadd4929f67ebc09f3e709a9ee6a9b89e5cfca49e10180c9de9a2029de4e7169cb9d8aa9c4c6fcc9bf724f39b97b02b9b1b7cb09b17be4399b8d9009972ebdf9863d15b98281c0a9791b44897175570967bfe2c9672a3df961164e9954b55a594c9f220943fb3c99425ce3093ecba0e939daeb5933277c09305c055922612dc91d37f0891ba6d4e90de879f90af134f90963e22907411b28fdceff58fb797c38f32d4298e37ab9a8e19f1fd8e034c6e8c5858418c552ec28c3d96018b53a4238a179cc58a00f9f789b9303788f2600a
  | 6, 6 => 0xc407199cc40444c6c385877ec2e1d7c3c26dbd12c224e7ebc09b32f4bfb253d8bf953ae1bf4130d7bee8f0f8be9441e6be4cff57bd69041cbd3915e4bcca4becbc8098e4bbe31f5abb199ba8bb07cdc1bae5601cba8f9877b89efff1b8067d6cb7df983cb7ca9ec5b7727395b6d763b5b433cccab3c2b3bdb34b947bb2c66eccaff07a0eafdb8317afd90ea9af95d268af271915aedbdd6dae8985e7ae3912d7ae308493adbccc62ad7a4458ad2d77dcacad345fac5f0cdcac0ed971ab490bf2aa6c85b0a9f65273a9f34e9fa9dd84eda9808e01a96afd36a73b72e2a69f2fe7a68dc8a4a62ec849a5ce6c23a5b568bea551b587a53d96d2a51808c0a5135cc6
  | 6, 7 => 0xe224e599e1d92255e1c66496e162cf8fe082381cdfd98ba7dfbe764ade100cf8dd89cc32dbb3907cdba20d3cdac5ba6adaa4d0f2da9872f9da8b6163da7e69c6da76447dda5536b8d9dc6dc2d967a932d939ad13d8532c02d7f12777d7856b0fd773bc22d719e4b6d6dfddc1d6962661d5bb774bd54d1eacd4b2b2efd48b6025d3c1fa5ad3792f3dd333bd74d297148dd2159ad8d1810cadd164834dd0f1cda0d074cd0ed009208bcfe414cacfb479f1cf394339cefb8e08cdd5aaabcc329e1ccbf3edbecbd2711acb62c28ecb5080c0c9e3c4a2c99ac18cc96f9096c953832fc67d57b8c678cb68c5e932eac5d72293c5c7e3aac5b3799fc5a5b1a2c446b84d
  | 6, 8 => 0xffe487b6feedfb65fed8cc66fdba4ec2fd60aa63fd4837acfcf895a0fcdf7d4dfc4269bbfb978255fb9398c0fb5eabb3fb57dcb8fb24674dfb1aecfdfa8da8a3f9fe6f85f9885e49f95cb330f954ef94f90c0739f8ef6a26f799ee61f78304f0f76a9751f6d163aff675b3f7f64ae50df5d7b3c2f5977cccf4c506e1f465cacaf41edbfdf2e69d86f250fb1df21ce37af1c3e083f1b5097cf173dc6af100c162f0401997ef870ad0eeea17dfeed4edadee30d682edde67deedd6f6ceeda2ad2fec3fd329ebd0fe57ea9874eeea3f6ddae9a14ac6e994c61fe98ff097e8911d05e87f39e8e854f56ce8085e99e704bfbce66316e7e57b74ede56364e5e4ef8584
  | 7, 0 => 0x2f14051d2ede17722c725ed52c0f955c2bb68be32b028c7a2a5dda1229e7781e296695772957067a28cafaa6287056c227f68bb6271500b326ea0a7c23dbdfb32379de5d236fb41322e83e7022726712225ce9332227433a2130870c21074e46207bf9092033a93c1f29c2ff1cd9c2571ca72cae1c5eac921c5042801bc1582e1af012ed1ac7017f18f3d986180207cd16e385cb169343dd15803d5e14e910f013f4fc5312b3656712a41736114b1210105f9bcf0faeeb520d8cf9ff0c5657530a8e4c82099ae9f5086317ae08063834072d959006739b1d0602943e05e845e00419a9cd040c4cc103eddbd7035f172102254e5300d7798f00445e2900247148
  | 7, 1 => 0x5afffa985a68d83e58ddde7b58adee525852893e58274cd157d01e8c5699bbe35676901f56708a1655e534d954692aec540e4577538a5ef652544c8251e70378518faa6d50716755502c20154fa0cad84f6502714d4bb28e4c5a95b74c04537a4ba164b24adeb0fb490d4c9248715c96482b2f36472d579f4679405046757002464a3f0c46314f9f45cf6f5245638a34451ac60144e4fa1543fba86743c7a5f4427c179640c6f6b93fecb31c3f7643833f615ddf3eda51e23e1fbc343da52a5f3d5a29cd3d38f0303c87dd60385e4bea3764b640375633fa3715bba336cadebd3698091e35ad99f93583c6163419f85e326c4fe831ed859c304096482f692ff8
  | 7, 2 => 0x857d6b7982f26934822f59b581d6074a80e366408080b267801e18e87fd959a87fa060127f8c66e57f838ace7ef835917e20cf417da285497ce6ec577c571ac67c34a6717bb37adc7bb1b9d87b8beeec7ada9a207aa2f2217763b28c7733219976ae2aff75cbf9ce75671258745ac44b7416534a739aca6a7257b12a7235632071d07120718e13ed71845d4e708ed3a26fee926f6f23651b6e4e8ae06db553236d5a564b6ba1a1186b9161a06b164bdb693a52bc67f8548067b44d0767921247670f7cb966f06972669806a365ce215a659b2514652fa3e26407c9b36325de53625623635f82567c5f0fee425eff940f5ec09ab15dcbfae55c9924c05c53464c
  | 7, 3 => 0xb170b179b1325975b025ab54b01a020dafbb0af5aef3f911ae39f5c5adda1acbad7528cbad317d1aab1d5773aa793f0caa42ef1eaa0bf355a9b799e1a8d942eca873cda6a7dba0c2a79e9ef0a77e5d6fa5d5264fa4c67b94a3f8f0b6a38a9f07a2b495c5a26ed190a1804673a12d65069e6e96d89d86ec5d9c7c71029c1503659b9d8a3d9b1235009aea92899a4076bd99cb1c5998e34b149896e5e496c89ad794fa8d84945dba87944c772e9400029e93d2654a92fdcce4928b4ca3911ac7f690e491de8e4147778e1d46688d9e5cbd8d91f12b8bb5f80c8b9e8bfc8b696b178b09ba1c897fff01893362568912082a888448d4882335f68712aa9c865e8d07
  | 7, 4 => 0xe47477bbe343569be12e429ae09da3d2df533f46df4b5b42dd73fd7adb06a915da562b45da32cb13d9ee72e4d9db85b3d48802bfd3adfec5d3a549ead20aa370d1c459c0d1aa087dd0b19fa8cf85dfe4cf345829cf11e75acf083cc2cebec51dccbf7fa1ccbe6003ccb12295cc3faac3cbab54a4cacee372ca4ebe1eca438e35c9e5ff22c8679516c839cecdc6d3823ac5159d4ec4ffdb0dc482d21bc429007fc262c2f6c1a9519cc12ccb6cc0f74c09c0e07b03bf182b31bebf66eebebe9f57bea631b8bd7b3a11bd6e8511bccfb5f2bbec52f9bb311e90ba1e9065b9a0ab4db8b0812fb7548f2bb730a697b7133542b656ae86b63ff792b3673293b360372e
  | 7, 5 => 0xffd2a975ffb7f9eefe36ed97fe05e64efdab985afd52254bfcde3c27fbcf9f3bfb7103f8fac897fff9d4f6bcf8b04fc3f8746d9df85f8512f703abe2f5c0234df59e6c71f48cc598f4333521f3c4784df2f946d6f262df38f0a9be96f011d438efd3a77befbd2108ef5df852edd03e17ecf00231eccb9f17eabc9950e93422f4e8133f74e65811b2e5b0ab00e58bcf61e557cddde4fb1b31e4ce660de47dfa97e479b24b
  | 8, 0 => 0xfc194177f4a3a5d5f2c2b5abd82f0282cff254fcc488faf2ac9ce7e79c8a4ad790ecee5a7bfe5683709f26c36d58f1a2661921ec5fd8adcd513ef2334b5c35fd4ad0e0c048f4e7a13d5d087d37e1e1b62a9945e0282bf17b11a81a810ece9a0209119b5f
  | 9, 0 => 0x1d179d62
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0x9adbef52
  | 4, 0 => 0xfde35370f9ae6952f8aa8d27f86a2811e11e3057e0f6f0b2d9b3e037d58be08dd4bcc30acff503fdce8125d4c59bc922c0c1f548bf4130d7bc44bec5b71f9d63b438d1d9b35f6213aa4487bea0b3508c993e5aec9302bdb68d578f1582fa324b8202c3a180c656a77c4a23e876558e6f6a0dbcd948903d47456b68534254a011394482ab2922cd9a22b1a5cd1e143e540cc8af2409ed0035
  | 5, 0 => 0x271e4240266e46f22642168d25f7b09025418d1225132e3d2510a7252471d9562407a6422384d831234150b0227267122136ea7b1ff4e9e61f276d911f1f04ea1ef7bdc71ed509ef1e4274e91d179d621cd9c2571c2dd18b1be138701b2364bf1acecba71a2bdb3619da7fdf19b892b319b3604b19a9386f19237fa517a459fc170591a316231e6e15d717ce154ed1e81532cb2e13a9629312c8ba38111fd1990f83591d0f7e9c600f30472b0e42d9a80ce1ebb80b29a1540a8e4c820a6034a208499d62073fb7e00724171606bcf54e064db688063dd53106315d28053a683a049e8c430424e07a041e694803b8faed0277a3480244413d0108ee0600f16a52
  | 5, 1 => 0x48895e77483aeed84838bb5b46314f9f45db68e8459e2c6b4556470343f60bfb42fb5d0442d7d60c42376888401c4f513f7643833f6f0e2a3f3868783e5a4f963e5261823e2705903dba6ec53d9d445d3d57b6f73d265fd93b5c19583a4f064739a7accb398ec2f539520bd638f797d238be7a1238b9bcc73835bdef37f9e94e37e191e037c5a5de36e754533670f20836664b24363d0beb356628593300662431769899316b29f33100e0333085204a30748ba12f6532fd2f1656362f0de0732eb7286e2ead48102e93d4342de4cae22c2c0db42bb6f3662b60991a2ac636ab2ab16dd22aa307172a53d5d629e162af297f72f32904319027d7852d278b4d5f
  | 5, 2 => 0x6b653eab6a9994f96a5d6c106a591aa569b734a5694d21b76945ddf168712de367921247678591b566f06972665831dc662c251465fde7d8657dcf6264af3e6d649b1fff647163626443811f641e8fea634c5c7462716f9a623ca46c62114a0f616e649260ebd13660b8122960604e4c5e7486815dd4a70b5c6c6ab85c3294a35b563df35a79e2f55958de03583dab0a57f434145746fad256d6da05564481b7563a635156224ab555aa43545595883a5467189254599ac153097c2951d31a1551c27d2f5185b24150fcfbae507340c05071675550338c4a4f8f615b4f5ea7e04f446a934f3c95904ea4f8354d87f9d34ce28f7d4bb55dbc4b1607df497ce861
  | 5, 3 => 0x93ce226c9323ba5a9218c9e691ff4c5891c61ec091abf43e90c809168fe580b08f1850188d6e0e5d8d5d335c8d2ebbb38d2c832b8c1e74a28c18d4fb8c0584288be09c328ac6ffe58abc3bdd8a79e7ba8a618eaf89b93037899c41b887b53464870de48e86bb111686875a6c847e0b7d8474d732840d9c2d83fde1ae83720cb782f2693482d063e2828b112a816318d2803e67af7f6e5a037e66a0c67cdc52607c7bf5997c2136537c1d179f7beb8d9a7bb1b9d87b94b8cb7b2ee7f0793b8351791bac7b78cfd0727867fc82775eb63a765b8a3175cbf9ce74f9ac7773a4cdee7379b3607199a039718e13ed718ac5f0709f48216ea7eb676c63b4376c60cfdb
  | 5, 4 => 0xb60ae2c5b5d267a6b5bd396bb5b07dedb4fc30c4b4c49af5b4a4b144b430858cb4307267b3d824f8b39831a2b2ced228b1dfa0acb166e521b0782123aed6dfdaae9c6828ae8985e7ae880a7dae353705ae1fd30eabfb1574ab9c9b60ab1d5773aac00a10a904be14a852a9e1a79d1392a777f172a7490053a70c230da5c3d278a5510f55a3894f31a3637053a303cd8ea2f918a8a29e05bba29d0dd0a26ed190a259da99a1a0fdf0a1792b7aa175ccfa9ee6a9b89ed263a49e302e5d9c9df5be9be36bff9aa11d349a315be49993a80f998974de98f2bf7898b1491698206f4897b0fcc1978ec3a296d89116961ec32c95bf4c6e959c6c5694da96369416fae4
  | 5, 5 => 0xd4b4de3ad3952417d389d43bd3474468d2f7a4ded24073abd2159ad8d14ce9c1d0bcafccd08d3b7cd08561aad06b817bcffaeabbcff7267dcfd97825cfb9fe01cee1cc84cede5fd9cd94987dcd7bfd94cd708993cd553837cccb3544cb50e5a2cb2406e7ca3736c7ca27f525ca256e40c97dbd91c8fef1e5c8cb7a26c839cecdc7fbf3c2c6fd51e3c58a85e8c4a916a5c431d54fc3495ae3c2f6876bc238b37cc21a9c93c1e6734cc1c5bda4c15fea27c1454fd9c13f7815bf866700bf2959b5befc5d7bbe7675b7bd639ad9bd53fd24bd01e3edbcd0be06bc7565c1b925b4f8b8e447fbb8d2e180b8b8a51fb82d9a22b69a899bb669c787b64c3327b610f2be
  | 5, 6 => 0xffb2e3f9ff93cdfeff54a830ff4e7f30ff3f9274fcd79341fc3d3eaafb16c24ffb076d91f9c8a42ef89e7c6ef88c8bd7f88c89acf7bda8e8f6d6ec6cf4f62383f4a19f68f3d71e5df3c4784df3803850f35d2043f35aecc6f31799d9f262df38f2622506f1211994f11ac0a9f09b4f36f07917d4f000669cefc52ba7ef628c08eea26300ee8d362bed85c972ecfa7435ecd061d0ec83f2b9e9fde3dae980d955e970122be92ac62de8174994e6abfc17e419c93de3d83e0be254408be162cf8fe0f3bb46e092c3cbe0494fa9de772166de5ee827db209212daca1b4eda4f62e1da2b2940d904d957d7e9df8cd768dfbfd733021fd631bfd3d5839d33d4dba9aa
  | 6, 0 => 0xb4ad4bf0b1bb9290a8f85cc0a8e4c820a33658c0a0eda1009f836ad09e393d109bcc00d098cefd3096638e309119b5f0908f39908cd7eb108bce11008acc96d0871a91508674ac4085ef5da085a0d1c084772a0080f05e707fe2c9a07ba634d078739270764b2f8074746e30714966106ea45b206da157b06d2481d06b9006a064d285205f58eec05eb3b6105a41df10594b94f059422500583dfa6055cd66c055757b30554b6d3052c5c6b04da03c304b1db77048b994303cd942803c96992037b832b0353ca6d031b013302ce0bff02744d120270b44d026d3346020fd8bd020845c701f28c9601e5d796016cf9b701558ab1012d8bed00748e590019b970
  | 6, 1 => 0x1476a6fd1430c7d5142963b213fbaf8513abaaae139d0ad7138c26f2137f8f471304f53f1277b3b912253c0c11df550911c06dcf11a81a81119984891186169b1139e1e61128751a112430741123938110ebd6d610cf376110c5b1c510a8d0e21083a045106707ff105438721040992f1022a7290fad6d400f9abc780f7bdf850f6769030f0bbc5f0eebfc130ece9a020ea2b01b0ea0e5d50e6c650f0e67d2ab0e630aca0e61c7020e5900ac0e20fe3f0d9137a70d2d238c0cbf177e0cb121520cb09b080c4407600c209bfd0bf2fe8e0bcdc8850bb75d260bb0773d0b8788a90b780aae0b74e8780b6fc3380b6e3d930b62b32d0b5b7a7e0b569f0c0b55e394
  | 6, 2 => 0x1d55b3f81d289b2a1d179d621ccb34301cae4de71ca72cae1c92e8331c8d5b451c2e1ea41bc1582e1b8218411b665e2e1b4fd82c1b2a8a9a1af910d61ad28dcb1ac7017f1a759cbc1a52b13d1a50535519eabc1d19cc9b11199a5cb919709d9f1944673a18ff717d18787bb51873adc01870bcd1185c32c118550252181ec96e181c9c6f180207cd17fb821217f93be717e1b4f617d4df57179408281781b9f317817e621772f593174f01fa1742db201702e43116d1d7d516c40463163743e81636692616215b02161b39f815fa695315a2a09b159ca1c9159b363e1582de2a154db44a15426ac61532cb2e15269818152204ff1518282714d4dcd614838b1c
  | 6, 3 => 0x27912b56277c1b6d26c5719c26c1c8ee26a95713268a340926791d8e261c7f9e2612f93925cddfcb25a5be2c2595e360257ff340255890d6250bf41124f195cf24eaa76a24694a8624529fe824197b0523ce675323c2adc723b2211e23879bd1236d97c22358c04c232317682317ca3922f4d8c222de208b22b27dd422b130a92278a83d22726712225f2fab2256ef1822356bfc222151bd220910e821f39a3221d615c221b0a72a21a84fcb21a55d6b217dbbab216b4034211c0edb210c6ac721043ec320a777d320a6f5591ff4e9e61fc6a38d1fbffe221fba277d1f73d0151f49b5f01ec204f21e4029771e1f21281e0a579e1d9529b01d9105b31d90d854
  | 6, 4 => 0x301a6ed83009f16b2fb1cfa82fa0f44b2f3e264a2f1724d42ef53cbf2ede17722e7dfbbd2e41ee062e372f4b2e367f8f2e149a9f2e115db02e0412fb2de8992b2dafe4b02d8814f12d84f9b02d7209a52d6fb4db2d4d37812d4689bf2d2521702d1687702ce66d882ce31bcf2ce116382cd5b3162cc298f32c8e995b2c7a5e042c70b6eb2c5622fd2c36d4b12bef65142bcf11372b4445682b062f702b028c7a2b0040692afa68e92aeaa5ef2aae94722a9ec77b2a9945e02a8aab372a63c6c42a5f252d2a3ac6fc2a05605b29b957992977885229726db6296d5bdb296695772919ed402915e57828e45bed284b228f28383083282bf17b27f43d7c2794036f
  | 6, 5 => 0x3be873683be7ecf03bdcb84f3b71f41d3b6463c23b51242d3af35ae03a82ca793a5a56b63a3775d23a0e339439d1397638f5809d38e580a538d2e51d38a9a933389be719388b6f69383bcad2382cf509380d5f5637e1e1b637de51de37de22a2377584cc370fde063703c9dd36da31bd36b6d413361c82e9360bad6035a11b19359cb600359353953589806f355e34cd3523efa33523e6543514242134dbd7d134cda4263434738d34332b6c341224183402674433ac60d433a7febf33a724cd33992bd23387b63e3360231432ff9e5c32f21dc93245996c32440fb131f41c1531b4d141316b29f33111f316310dc00630ff8bf630f1051530ae0b3730456ff6
  | 6, 6 => 0x48f4e7a1485ac5cc47f93ef347ba161e47573e5647392c3646b053ed4653adba463aa43945db68e845653f19454ecc1445112479450c3a2244eb50dc44e8ff4644c6bbfa44ad75d1448f530b440bebeb43e5b2e243d6b59243d10e7b43b0e28243905b2c435e0f0a42a43378427d38d34249428542376888423105414222b32b41e2166641b9b19f40fcb7ef40f4fcaa404d79ee40190fc24012e1be3fecd20b3f9da9903f9725863f0007bd3eb5a1533e4c49413e406d6e3e1ffe4f3e1fbc343e17da693de1e1293daf779d3d5d087d3d3cab663d1e4cd63cdc85b63cd6d7973cc2e27e3ca2da8a3c9b81bb3c6495b03c4b45373c0f1fc53c05f42a3c017c90
  | 6, 7 => 0x526140ee5249a2e251e7037851e445d851c5de6551a9286d51a7cf32517261c3515cd2215150ca9b5145a3b8513ef233510a934250b5a32c50a93c6a50716755505668f2504a5caa503dc3fc502a73934fcc48fb4f67b5db4f1b22214f059f074e85e4184e4fb1514e3bda294e11a9544e10059a4df42f814d4bb28e4d3d56b44ceb29324cda41144cc23cc34cb0cc144c9f369c4c9438c54c62d5e44c44702d4bc4ecb14b92c82b4b8faf424b5c35fd4b1e5af24b173ba44b109b1b4ad2c0104ad0e0c04a9ff0804a9305b54a79e6c34a5702294a3699d84a2185aa49e02f2049b20bd049a60621498a02d14971b49d4935bff54930120c491baf33490d4c92
  | 6, 8 => 0x5d0df6d35d00c5d65cbfcb9f5c9a143b5c8defeb5c795a525be0fe0c5b99a1915b80e6915b778d3e5b6287b35b2510b95b04b93d5ad492345acfa0c25ab418bd5a7e71a75a73aaed5a68d83e5a520d275a1c931c59e420a259993184593fbb8c593d02ed58ece81458ea7b5858e7fd6558d8f97658d3eb0258c3e368589828395881e5be5879b1e5586c4ed858559bbd58237c9b580be0c657c2737957bf195256f9bfef5699bbe3568f5467564a22d2564481b75613679555b87fd05533ff3755115bc754d7c5fb54d67b3e5493f6b1546f50f1541c4af4541903be5417038253e3fbb453c2da0353c1dc26539dab18539d4001538fd10c52ea676f528eb503
  | 6, 9 => 0x6800f1a467f72bc067d68e7967abb7d56765859767554241673c4841673c306d670f7cb966e9b99766d8925066b28e6766b0db30665e3b1c66383030661e910c661921ec65ce215a659baade658215a36545adec65073ee56505ae5e64dabdb764d4e211648f83ef6476ebbf6422a4396407c9b363c9eea8633325c76325de5363175c6062a58ba962417d93621345d0620d399161fa8f3b61b7b0e4619f3b8d615114dc61206edc611e7f3360dfe47e607a976860518cb360418f34603c0af76038aab35fe583685fdcd2bd5fd8adcd5f9ccd985f459a005f43d0575f3e54045f351ac25efe74985ed9031d5e1900225d95c3215d8811ea5d8375e65d5f13b6
  | 6, 10 => 0x71804ec1715adf257152d680712955d670b6d270709f26c370614bb8704236f77037ceb97031fc576fbb311b6fab2c5d6f79deff6f7274616f70bf0e6f4cee8f6f4cb66a6f23651b6f14b82f6f00bd326ed22b146e809a376e268cc46de02d916ddde7fc6ddb50836dbaddc56dbadc1e6d8643886d58f1a26d3b024b6d2f86e16d1eeca36c50c4286be10dea6bdf66d16b8c53386b7232746b6bf2b36b62e5716b2cc8c86b0c9ac16afd15826abe25106a8cae386a8cabe46a838aac6a7a2c166a1cb4c06a0faa0869fe99f869e63b0569e172f269c9d52e69b0b01f6976be1c695ea12f694d21b7694d0947689f017c689a233d689931b06886220c687a1e69
  | 6, 11 => 0x7b4e886a7b20f5007b03e1bf7adeb3977a9f817e7a6d166f7a47bf9a79bddd4579bbe8fb79b241b779997d937974031c7950f54578d9952678bc62eb78b153cf783c74177828be167819e9d977cf4dee77c99df877c46cb6778eff3e7766cf6a775fa79a7751243376f92e57769e08ba7697ab257657189f7621c9da75f570d075e2b6a675d5e18974dab24a74bdd0ef74a965d4747db2ec747bb1a77475e83a745ac44b7415471773e0827d7382da4d735569f77336836872eff82572e1e7d672d0057e72b3bb52728ac6367284f115727205557257b12a7230f93d7230e6eb722dd321720ed1ac7204bd8b71fdb67171de137371abebd2719ca2dc718e13ed
  | 6, 12 => 0x85264abf84f4a9888492e26583cb800d83c5dd5e83a5ce218385ea088351a46783307fca82f2693482d93f1382be161d82970eb98270c8c8822f59b581f91c5c81e829bd81d1610781ce5d7081bcb39b81abfb49819d597b819c2400818a7555811e4e6780f8aaa680ccd62080b82cfe8080b267806ccb918022c93c7fa1b7f57f26af497ebf48ec7eb5fff07e94219f7e8493547e639d7a7e4564817e3ce6367e2c54377e2aaab37e2a760d7dc8b7127dc1ce837d994e3e7d07985d7ce9c8ee7cd8240d7ccc39e87c8031fa7c72a99c7c6aad327c6716857c571ac67c404cac7c34a6717bfe56837befefc87bdc08c57bb8a83d7bb1b9d87ba4b54b7b958d81
  | 6, 13 => 0x926881cb922e2b8f9215ae539211294491cf23a391c30513915e059f914b6e06910623af90ef6c5890ecee5a90b97df990b05fbf9039b534901f2434901d548d9009414b8feed7ac8feb36988f4297f98f1501b78f0f2a198f0905e38eca55308eb91a368e86e3178e68cf8d8e5577858e35bc018e06bd4d8df4d3c38dc8f0aa8d849f178d7833e88d0bf19a8cbe766c8c7f21338c3f0e758c07b8458be27ba78bdc874f8bd559da8bd2b21b8ba4aa248b63d2928aa8a2248a9bbd21894fdc7a893f5f968938ec128933625689127bea8912082a89108d8d8902e3a488cb24b187f594898797d5b9879273de87374de387177d4b86f36a1b86c60df186bbf34f
  | 6, 14 => 0x9aea92899ac6d2749aa6647a9aa452669a8b66b29a5cf1479a1397079a01c5479a00094e99eda55f99dd331699d89eea99d43cc8998974de9969de759929cd9d991da12399136032990411b398dcea1498a3421b9883bfc69868539b9863841d98574864983262cb98317d84981b2e0f97de50f397b457bd976d19429753ccd997369fc696ff4eaf96f28e2196d61af296d418a096cb9f079678e0f99668f86c965e55fd9647b80a95d6aae295d41f0895d240b295c71a2b95816f939562727d9549c543953b599f9535020d94d1cabd94cd7a6994a9acd094a3729a946c43a793d9c08a939b78c293184c3592fdcce492cdb3b192b3905a92a10390929a49c1
  | 6, 15 => 0xa57a28b7a4f1d962a4a296a0a465732aa4107aaba3f8f0b6a3daeae1a3894f31a3616280a346844aa32e652ba3277cd8a318cc09a3024226a2e0ffeca2b495c5a29cbfdba26ed190a25ee4d0a256d675a230f685a1d95a31a1a5a9c3a18fd69ba1801a50a160f490a0e254b8a0cd17fba0a8b17ba0a871c0a055cddda01fa3bba01e813b9fe250689fd2ac889faa8e1b9fa34c499f47574b9f10a1549ee02ac39e9d438c9e9b5b269e919f199dbcad889db87ca19da1166a9d83c31d9d6b5e2c9d2540d79d17f3ce9cd7e0899cb612119c8a4ad79c6205969c56e38c9bbe63e59bb967189b89a0759b8886859b6ca14d9b35d5dd9b30c8e39b191b499b110e68
  | 6, 16 => 0xb0aa914db0811feeb073812eb06fc90bb04cc1ccb008b425aff1edfcafeae66cafccba9caf582076af381649af2da09eaf1aba56aecfb373ae83004aadbc5f97adb0c2f7ad8325a9ad5def7fad36a4c9ad281a47acfeb4c9acfbf24caccce8caac9ce7e7ac8b5d98ac0c1b71ac0964ccac052dd4abd50bb4aba84c16ab86cf3eab4e98ceab183e95aaee3b71aabbe656aa730590aa4573dfa9c78fb6a9b179dda982159ba8a6d128a87f1c38a873cda6a865f6a1a8478d0da7c6c81fa7c62a1da7bab779a79d30d8a78f0417a786e5c4a77415b4a7704ed8a7554027a722201ea71d7b60a6b7924fa6762ed0a62fb155a5fe276fa5d8d565a5c31ffca59d65cb
  | 6, 17 => 0xbc40e524bbd20b0fbb36f6b5bb1943d5ba77f2d3ba43c3b6ba434c53b9f0cb6db9de64ddb9cb2623b9c33f03b99dda00b9863fe1b908468bb905b199b8e22aa1b8d216d0b88da5cfb86a4547b849ee85b836c7ceb8137917b7e3f456b7c9b7f5b742c351b731bdb2b719be05b7133542b6cf03afb6cae218b68e18c0b6729502b631ab8cb60ae2c5b6056672b56a2db0b5623950b526c4eeb4f092adb4ae54e5b49dbf35b48250d6b4790eddb42229c8b421f442b3c73a14b39ab7a0b39004cdb36c531eb3149822b2660213b24853e4b220f209b1ffaa12b1f7b197b1efa08fb1e7f9a1b1d9def4b1b49fddb189f19eb1553ae7b13e729cb13701cfb0abac92
  | 6, 18 => 0xc5ed1dabc5e05db2c55b93a6c551ca5ac54ebf28c5159d4ec4f804ecc4e38c45c4b33e62c49d327ec488faf2c46698a5c44d55f6c40078fec3f3cbf4c3e94864c3a0b0bcc395f78ec308ce86c2b43cabc2b2f664c2a75462c27b5b3ec262c2f6c24b2429c244a299c21a4238c2097423c206c78ec1cf682dc1c71041c19baed4c19a11dbc189b87ac16a9018c167cb4ec12ccb6cc12795c6c0ce6d4bc0c60f97c0abf8f6c09163ebc0290c5dc0034171bf0a6e7bbef6bbdebeee6c9bbed53930bed0e5d2be93b30cbe6bb8c0be50a3a9be1f0121be1cc437bdcde876bd6e8511bd03c7aebce9492dbcc51484bca769bbbc5bf401bc49bca0bc47a817bc47a058
  | 6, 19 => 0xd0b36a2bd0435baad02f2a9ad02e0915d02814eed01d3851d01807b3cff254fccfba93a6cf9a7bf1cf345829cf165ccfcf083cc2cef606f8cede5fd9cead23fece6bca4dce4c1bcfcdaab4dbcd895aafcd85e131ccb12295cc9838e3cc848bcdcc6cfe38cc666b66cc0575c9cbf30e18cbab54a4cb82cc0bcb2330b4cb10fc3acaf107eecab93b56ca9a52d3ca95645aca950e0eca627070ca4b8e67ca42ef42c9d89cdac99f5e16c96da855c9395577c935f814c8d3b478c89aec53c87ce257c86a6c4dc839cecdc80df781c79073fdc78fad89c78c35fec769bbb9c6e54ad3c6d3823ac6cdc6abc6cb3ee1c6a6ac3ac659a00ac65796d7c64d59cfc622c40f
  | 6, 20 => 0xda554914da459bd5da136c43d9fb1b7fd9f4b44ad9ecd473d9895017d973707cd956b109d9287b16d91cf544d8f499b6d8ed3bb4d8d69ad1d8c3c9b3d8af77c7d8757e7bd849a01ad84834fdd831bbedd82f0282d8207546d7029f28d679f295d64beed3d6362ad2d6291bb4d624bde5d5f34caed5dad774d5cf3e2dd5ca5b84d5c42a5bd52852a6d510d90dd4f8a92fd4ee9bbed4e4e45fd4598f22d446e716d3dee363d3cf7964d38dcda1d3558511d3554766d34e22e6d3474468d333d4f2d2ed9b5ed2dcd9c0d2bc801fd27d9603d278b846d1d149a2d1aa087dd1a5c605d19f926ad18c75a3d1865c6ad1344937d10d97ebd108f0bed0ee7ceed0cb550f
  | 6, 21 => 0xe3590dc0e333ffc1e3041321e2f0caeae2ec1f60e28d5352e254911ae21a54f5e1fe3ee2e1f5a7f4e1d58ef8e165e29be15f7049e158ba94e1421d76e11cdd0ae10b481ee0fe9370e0ed24d5e0df01ffe0c1c444e08b470de068f562e03964cbe00b1933dff6b1dadfd98e58dfbcfb42dfa5c4f8df9acc22df61e50edf44ac44df2574efdee9e862de7dfbdcde5ee827de5cdd35de4cbf05de426edede35133bde319a85de1583bfde12097addba565adda1d98bdd887eb5dd69cb10dd666938dd19ba99dce0ec51dc56ca67dc42c9a0dc2f830bdc2162a7dbe4938edbd14a33dbb01b8edb530e9cdac7a095dab84a1eda8f73e2da74e3e0da6c1338da56dbba
  | 6, 22 => 0xefa1d04eef94a9f8ef7ecd93ef6c3dd1ef022508eed69dd8eeb05011ee887b74ee60129deda65b3ded9e4901ed63dcf9ed5c63ceecf8eaedecf83e04eceb202bec8a5e62ec7adc4fec2e8b1cebf3b78aeb70561aeb5eef8beb421214eb050400eaffde34ea62a524e9b28e85e98f4e2fe973d948e9615c2fe8f1b27be8ce5636e857e834e804e0dce7ea980fe7b0d31ce7ac3dafe7a830f1e774436fe72be84ae6f35c57e6f29705e6ea1317e6e7a113e69a928ce63d31e8e624b88be6166ebfe60dd8fbe6086e6be5bd0eede5958d31e54dc0c0e52fe1fbe4fb1b31e4f310d1e4ca4b6de4c5c1d1e421ebe2e419dbd8e3f8dd58e3bf9d50e3b3d52fe396e8cb
  | 6, 23 => 0xf88c5d73f88944bdf88012cef87d8c37f86f6741f85f8512f81d7f5bf80d4558f808f761f7e2c4e5f7dbdf96f755e6b0f73855baf6e1a004f6c7ba2cf6c0e765f6b832bff6884a7ff6808a04f5f65af1f5f3122bf5e803fef5c0234df54b434af5480838f4d8bbe3f4c4bfc4f4a3a5d5f445d33cf4316788f42f7dfdf417190cf40efcf2f40954d0f3f6ef97f3ecf1a2f373a908f32ffe27f2ee428bf2ede6a1f2c2b5abf2b025d0f262df38f260327bf25dc3abf1f682faf1e848a7f1c7c1c8f1af9a70f1ae74b0f1a8cf9ff1a7f832f1821e53f171a8edf16f6e7af11081a2f0f1569bf0e895cef0ab8376f09b4f36f089bec1f02553f3efd07ccdefbd2108
  | 6, 24 => 0xfff0bf23ffed798dffa8f467ffa7b2b7ffa5d469ffa37c1bff7d6f49ff35d148ff1ec9a1fea4e0d4fe8459e5fe366731fe2d0958fe05e64efdb6c0c9fdac6673fd27d3b4fd20d859fd123ab5fcc7f1e9fcc2c8c9fcbe0ecefc7e103afc7641d0fc6df6a1fc61239efc454922fc346708fc194177fc1794f5fbf551f2fb8a87c7fb4e5180fb454301fb330faffb2c8598fb0ad37cfac3babafa8faf2afa886012fa656ba9fa4aa531fa27d525fa09e84cf9fdf8d9f9e4c8c4f99d33caf99b66f6f95906c5f9585946f952da93f89e7c6e
  | 7, 0 => 0x12f8c3e0122964b11216081511db8166118d17b11177bcf111502c2910caffd91015e7e8100d2640100a5de30fcbce680f74330a0f1fc34c0eea56dc0ecfd2f40e61c7020e4e26080d944fd00d8a7f7c0d8508660d763ea00ce010510c9b499d0c18363b0b83a1080b780aae0b07501d0ab11eaf0a2ca8ba09ccb22109119b5f09004d7708bde4ef08a6a9c70790033e074a0b5d0742099c072bbdb9071449c306f7c6d906d8ea41069f9c32055cd66c04ce6279047a2ae204430d3c03dc53e603c96992035afcf9033162f402f0c35e0270b44d0267141d022acfee01f41ecd01f1fcf401ec7d33015f4d66014f8f1f00d3f82900ad6a6d0057e2750019b970
  | 7, 1 => 0x24eaa76a24de598924a14de324875ca82450da4e2404bbe823cc6c9e235c090b22c544e82139f5ef2080f014207238df1ff8eaa61f8b4e681f04e7601f005cce1ed5b3871eb251251e9fffea1e5ac8c61d95419e1d781eda1d7664661d7537d51d179d621cbc6e9a1cb9891a1ca655071c228e531c1c39551ba7ba601b503e971b19ed2d1b1493a51b0945681a932b1719e2ee1b19e031d819bda8e919b539ee19709d9f1968c2b9194ada491917df971810845317be3d9c17b1a6071780d5fe176e82ba17661528174cf5f616c581c81698922315dbc53615d717ce1540ca3914ca4f3214a7557f1425ef78141fe00713d4c3ef13babfe013a6e50b130820c6
  | 7, 2 => 0x391af85a38f797d238b001f238a9a9333832c404382d643837e1e1b637b3dcbf37717102373a0830371e722c3613d20435a11b19357082ff3518bc4634eee59e34a4666b343a676e33d83d0b331ed049331619ca3306003832b0395332a6645e32a636ca3263cfac325007ce32016dec31c4b2913072015d2ff4b9772ff0b6b22fe8b9722ee650f02ed90e1d2e4d4cc62e41ee062e04acf82dafe4b02d8639682c986d552c936f952c110c782bfdbb5f2bba57702a9ec77b2a1e61942a11533f29b9f88629b3ef3f2998de56296b2a2929329e1b28fa54042837ce6e280a7c3027ff64cb279c8b0c26cb1e1e26a23e2c2657f936262ab85625f25ad725061f36
  | 7, 3 => 0x4b7238d74b57cbcd4b109b1b4ad0e0c04a5f1ad64a45ecda4a0e1d6b49fadcbb49e02f204947acae491ccb10488c74a34868052e4819ec9146f005c346cc7f9e46ac07c8467e4f2b45bb4b2b457f597545690bcf455c08b944eb50dc44a0677f44761ee243f3233943a66a7b4351393c433de1324335c3fa430409eb42f635cf42f5eed342c83aa6427da1ec41b4620d41500d5c409093fc3f65af193ef7bc403ee14c233ea8905d3e9f242f3e6f5a423e603cc83e06536c3e012c293dba9d333db0e30e3d91ae963d8564c03d13329d3ce57e703c5a29333bc43a353b8cfafd3b7861213b6463c23b232d033ae0f2ae3aabe4413a7e301439453b2b391d6424
  | 7, 4 => 0x5e8f17175e68d2455c9aa8405c8defeb5c3a874c5c17a32d5bb2fa7d5b7864b15ae7f4795aa99f0b5a5889ea5a1f384559b1a5a75952ef9f586e295b57a26a5f57977ec55792f894576c39c3574c720b5717adb05690ec3b5690a353566c1fe6565c90b85652a316561f6d0655fc77535507672254a2078b544cc37354093bba5408d6f65363d64c5345ec8752e74e2652c11761528d624052663ecb525a622952223e2b52131fe951a96ecc5170785d5161f6405134f17a51314e3650a99c3d509ea6644f92fd004f1b07b14ef6359a4ecda31e4eb735ee4e4222c64e13c9394df54fcb4d88ede44d3a17874d0f68634d0cf3bd4d04cf514d0084964c9bd86f
  | 7, 5 => 0x73c1155e733204a67331ad1f731c3350726ed44872449cf571e0253471df7d0171a67c377169364e71433f0a712d7605708ba17a6fd1ab766f1098656eccfbb86e7cff466d879ef66ca344006c1f7c5d6c0936876bf1dd696b7f37516b4fe9576aed01e66ab807216a9646bd6a838aac69fe99f869b600296945fbde690ffd15689a233d6878f6cd6867be0c685118c36748fa0066ff51676669455066267a51660f146365ffdc4465b1694a64e94d5f64d755c664af3e6d645c6af5645191ea6425d0e863bf2bf56388fd3b6320ab1b6309964062f22854629fff5062286f3661e96ec161957877618ddc0b613fbaf160aad6e15f9a16ad5f779f815ee23a15
  | 7, 6 => 0x888e3a9a882f0ae8882a533185eaa48585cd4c688510a7bc849515d68428f05a837e1ca882f8f38d82c633ca82a3eafa82a35357827636cd82480030822fed55822306d6820d7eca81d7120081d45b0281ab2dbd81a0eca8814bf919809865ae80251fc77ff07cc67f6b08ef7ef5f0e77ea29fa37e8342467e639d7a7dfb276e7df138f07dadf6ff7d8328617d4b9f487d1f7a347d1c3c727c59343b7b3e8a0a7b36b1007b010eb17ac8abc17abb34437ab726ff7a8c125b7a37b93479e6595079b4a93c79a5e3d4798bfcb8793666417915795b78f3596d786d45bb77e0c02b77df9bfc77dce9e0779eba8a778ea0a57758343f7739803c76b943617677e240
  | 7, 7 => 0x9d9022c99d5b6a339cb6b9ff9c94d5f39c43c19e9c0142739b76ed469b6a943a9a34133b9a23eee09989a41099363be199164b2698317d8497e0436c97d46a59974a6e6196c5a9d796c56a9396a8f6c196474f5f961a872795dbe43795d41f0895b9eea395b644b895a85e9195590f0495274f3694a247a494776d7c943996fd939fa35a9390b9b8931ebe9892ecc6f892b43f639259439292540d6b91f66c2b91a12efe918d6fbe90c58a0a8fd388828f4d05248f4833458effea828e6110748e35b6ab8e3219eb8e13934a8dec098b8d6c3a268d39189c8c69d1a48b2b1af88b08465b8a97a7968a901e018a649c27896f8b808964817888eff2ad88c194bb
  | 7, 8 => 0xb1d04427b13d53e9b0a8fdb7b0a7c5dab082f8efb0457b54afd889c4aeee447aae2b9889ae15d251ad26c969ac34e227abda0dc3abb732aeabb6540fabb3c79eab7cccc3ab5a97b3aad04e28aacf4276aab0e09baaa6bd3eaa907471aa887cb1a9d4e37aa9b6b569a9a2cde2a8fbbf9aa8f34957a8da3257a8c5cd14a7f941d7a7496104a6a04bc4a6962919a65ee6fca60d45cba5d397d9a59d6d45a56a93dba548429ca4500052a36c497da2eb4b04a2e02fdca29cbfdba2630654a25f47d8a252e9e5a0b36ce3a07e57aea0380e8aa02817a6a00122a09ee59bf99ee3bf5e9ec802419eae4deb9e97aa299e586a219e53e4879e506dc59e4c1e879e26305a
  | 7, 9 => 0xc2988ce0c283c7dbc250cd29c244a299c224999ec1e43bf5c09083c8c075a908c05db615c01833abbfd70f83bfbc6065bfbbf779bfb2877dbf63bc84bf3186f5bf22d453bf14b2c8bed0e5d2be1f0121bd5ca7fdbcca3899bc8a3c05bc7a7806bb9c1ed5bb92b625bb7058d2bb22f13eba500fa9b9d93b43b94de606b9420114b9197811b8e91a81b8c29e56b890f4c8b8901199b86f08e6b86b752db853971ab8137917b7b13c00b771ece7b7419924b6ff513fb6cd3d62b69a4b38b65febeeb65a762cb6124365b5958867b58b6df3b52fe4b3b5167948b4d444bfb4491df3b3c73a14b38821bfb31efbd3b3151a3fb3059fb3b275a364b24853e4b21c58e0
  | 7, 10 => 0xd68291d8d681480dd675b85fd65cfa79d656cf2cd5e7937ed5cb1079d59d3ae5d56440dfd54de56bd4962732d492b436d48d4a34d3dee363d3d80a5cd34cb51fd21ff5cfd170bc00d1603445d1558d69d10e0056d0cb1687d09d8879d05c61bccf9d4f0bcf90e6c8cf63a5e8cef2dfe0ce55b313cd58f6b2cd575358cce25302cc102732cb1a46fdcb16889fcab93b56caa27132ca79a586ca72e381ca61b66fca055bc1c9ee5049c9b84af5c9a2d2cdc8a737a2c840c67ec812572ac7f48873c7d0537ec7ab31eac777b013c7672c3bc61783a2c612afe9c5f65da9c5eac0e2c5d8dcdcc514432bc4e5b37dc4d1b16bc48a34fac44232fac35e68ccc2b02888
  | 7, 11 => 0xea6bc8f3e9ffe44be8f5bf9ce854822ce8267f0ae7c99acce75332cae7510cd1e73f40fee65aa275e6442540e62cee48e5d7ed9be59d83b9e5369175e4ca4b6de45e7a81e44bfe1ee430e159e423f6e2e40b725ce30d1348e1f5a7f4e1d5e60ae19e1df7e11cdd0ae10b8b91e104ec55e1019d5ce0c43cb8e09c5d49dfbcfb42df8e5964df1c2c09def61d56ded3e9cfdebcb3a8dea8d01bde78e584de2f08e4de07bdffdde74577ddd3eaf0dc777c0edc3c73e2dbfcb839dbd5f6e8db9777a6db74171edae18082d9bac692d9b6877cd98b9850d958c308d91cf544d8848f65d87a3226d854e7e3d84834fdd838c965d82f0282d82765ead8048941d7793404
  | 7, 12 => 0xf89b7128f88c82c3f8783112f84b2063f805e098f7ed0891f701acb3f6cf34f9f6c7ba2cf6b089a4f5d4c601f5c26bd3f5806632f557eb0df5503a51f4c4e514f4bad829f434caa2f434c944f3e73998f37a0ca6f373a908f3601fe6f32bc1eff2ede6a1f2e8ebf5f2cd938df2c17530f2b5d385f281f8abf25dc3abf2423e50f2232462f1e181bdf197cf25f1540e32f1189149f1143a6cf0eb5010f0893b34f0664531f037c017f0056d30efd07ccdefbc964cefbbd606ef75e924eeab3ce4ee94f64bee5b9354ede4f91feda289eaed63dcf9ecd3174fecc1d01cec810111ec76612bec5cae6cec47c212eb91387beb645036eb18aa80eb01331aea7b5bc9
  | 7, 13 => 0xff69f3a0fefa9436fef7ff0afe612d1ffdd709c4fda2187efd4cd55dfd477a07fcf791a2fc88ac8dfc0f2514fbe3a55afbcf30a9fba9b10efb4886cefb454301fb32f687fb1bc60cfb0ad37cfa9ae3d2fa7c6152fa0144e6f9c74252f9586108f91afb22f917d800f89bec52
  | 8, 0 => 0xe396e8cbd689c9ded31ab4cbcad33f65c70ba1b6c3de8bc7be8e7eb4a9bff0a6a59371c19c350ceb8b94a2a87d15ff18778eff3e726ed448618eefe722f058df1d179d620ea0e5d5040b6f33
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x50105204
  | 4, 0 => 0x2a220100000c0106a420a409503048000060083400c0204801804080030041aa060901000c010600000007484148120280100800000030000000700300810006008350105204a420a4094830480a906090100000003a4a184060030041a8a8010000000003a420a409501048028082902510c1202a81824040000000e0060102000c0106a0908403501048028860901520c1202
  | 5, 0 => 0xb51210806982090080000001a60824000000000c0086081000c41020000000a000000040000001800000060021820400000008000000280000004429084020000000c0020880800000000000000600420410006008354041200000000094830480a028010080000005a8880402000000180000002d4440200a888040200000014000000080000006000000074c1048040000002c150420100210209481048040000001d2105201a8082402852108040000001540c12020000000a000000140062082000c4102a4880400000000040060083544402010018820950104802a020900000000030000000d4c404804000000180000004
  | 5, 1 => 0xa60824020000001400000030000000200000008000000180000003000c410200000003484148040000001800c41020000000a000000140000002d3101201a810a40200000014000000180000005a408240149100800822010080100104a420a40200310408008288200000001000000070140080698209008000000100000004000000180000003000411000000000a003104080000001800000020018020c0000000a9820900800000060000000b4d1008000086081800000010000000a4110080400000035444020100000006000000140000002b20c12000018820800310412a060901000000016298840000000016828210080000001
  | 5, 2 => 0x600000016a24210080000006a810a4020000000800000010010110100000004003044080000001801081040000000c00000019826010000000001a090840301400804006208140500201a420a40800000006a220100a14842010000000a000000198260100000000010000000600000014000000300000003a6082402000000080062081000000020008220000000018000000300000003a0a0840350304802a0609010000000600000006411008040062081544842010000000a0030041000000018000000500000008000000140000002d110920142908402004204100000002800000050018820400000004006208100000005
  | 5, 3 => 0x2088040200310408000000180100104208804030541080400000030000000320880403501048040062081000000020000000d511008040000003504842010000000a00000014008008200000006a020a40800000018000000300000001a60824034c10480400000030010c1020000000a0000001aa02090042508201000000054c4048040000002800c01040000000a0030440000860810000000300000004000000040000002d210520100000006000000140000002800c41020000000a00310408000000180000003002182040000000c0000003000c01060000000a000000180000002d40412012088040000310408000000280105104
  | 5, 4 => 0x7511008021284100800000020000000b4c40480400620815150020140900402000000140000002800c4104a420a40800310408006208142508201a88804020000000e9880900d31012010000000750214804002088000000002000000000000001400000028000000620880400003104080062081000000010000000a0000000c006208100000003a0908403454008040000002800000030000000c003104100000000800c41040000000b4121080400840825210520400000006003104080086081800000030000000800000004000000280000005000000060000000c0000001000000040021820550214804006208154484201
  | 5, 5 => 0xa0000000c0000000800000030000000a00000014000000352041201a2a00400c13008000000000800c01060000000800000014006008321484201a4182404000000100062081000000050000000a0043040c0000002800000054090040341210804006208100000005a2182404000000140086081000000020000000a812008040000001800000020000000b51100806a220100800000020000000b484148128884900800000050000000a000000040000003000000050018020c411008020a82100d304120100182200000000140000002d404120100188205501048040000002c0500201a88804020000000c000000280108104
  | 5, 6 => 0x82200000000160a82100800c01040018820441100804000000280000005000000054c404804000000100000004a688040000310408006088100000005000000060000000400000028010c1020000000a00310408000000280000002409004020000000a1284100800000030000000a00414412a06090100108104a88804000000001400000028000000500082202411008040000002800000020000000a000000069820900d3041200a40824020000000a906090100000005001802080000001800600830000000500000006000000169820900904402010000000c00000008000000280000005a2a0040200420410000000190440201
  | 6, 0 => 0xa48044008120080000000010000000200000006000000080000000000000050000000b4c10480298429000000000364990400000000080000002801001010000000c003044000000001d34402000000000800400400000000220480200000000020000000ea042900800000040000000745300800000000100000003a018a4014c1048040000002d240e2000000000a00000018000000280000001000000040042440400010808000000300000006000000118260100000000020000000a00000014000000000000002629884000000000ea060900504842010000000c00000012980510000105101000000080000000d024010080000003
  | 6, 1 => 0xa000000080062081540852016498040000000010000708005881200a6082400000000080000002800c1102609804000000000c0000002324c820000000007491008000020080d040e200000000060000001a8282100000411010001420200000008008288200000002a610a4014c1048000000001000000020000000751100800000000180000002000000020000000400000030000000380a004020000000d9264100500c520000000000000000080000001d204120042908402000000140080880800411010020220200000000002008080000004000000040000001188601005048420000000006000000040000002d4440200
  | 6, 2 => 0x14d10080000000000000000400000004000000098a6210000000002000000080000001698209000000000300000008000000169020900000000060000000c002104040000002800000062088040000314401024010000000004000000040000001400000030000000500000006000000029820900000000050500440000000014000308080002101001002034c1048000080082000000010000000a000000080000001b14c42000000000c000000040000000800851010000000b41210802922010000000004000000040000001800000010000210064990400000000100000001d3085200a298040000000010000000280000001
  | 6, 3 => 0xa608240000000018000000100000005a480c400000000080000001000000040000c203493008029a2010000105104030044000000000a8003100000121010000000741210800002088000000004000000020e0188000000001b14c420000000006001004040000001800000020000000400000011826010000000005a68804014c214800000000000000006a2102400000000100000002b24c0200000000060000000c0000000800000050000000a000000080000000000c010064990400000000080000000800000020000c202c5310800000000280006101a60824000000001800000015050c2000500c400c9320802902090080000003
  | 6, 4 => 0xa0000000000820800000000262988401503048000084880800000030000000000000008000000080000005000000050942080400000030000a10100000008004104068a6010000000006a62024020000000c00000032148420000000007412108000000001505082000000000c000000100000003000c11020000000c0000001800000020000000362988400000000010a42100800000020000000a0000001000000018008010100000004001004000007080000000050000000a812008040042880d048420000000004163108029a20100000000050000000a0000000c0000001000c4102a408240000000008000000100000003
  | 6, 5 => 0x142020000000400000010000000400000006001044000000003000000020000000349104802a22010080000003a0908400852108000000001000000030000000600000004822010000000003a8082402000000080000001800061010000000800000016a020900d20c5200a4082400000000040000001000000020020a20800000014000000100002101000000074d100800000000252441200a001440144008800000000080000005a09084000010040400000010000000540900400000000180000000800000040000000c00000000000000100000004a688040000000008000000300000003a60824020000000a824210000000002
  | 6, 6 => 0x4000000040000001d2105201a4082402000000180082080000000050000000a000000100000002000000040000000800000014000000180000003000000020000000c000000280109101a81824001631080000000018000210100004202000084040000001d140e200000000020000000ea22010080000004000000040000001800000008000a10100000000000000180000001000c1102000000000000000c0000000800000024090040000000000000000280000006000000060000001800000030000000100188204000000040000003524c4200000000060000000c00000018000000582a0840200000008000000200000001
  | 6, 7 => 0xa418a400000000100000001a0480200a68804000000000c00000020480a2000000000600000008000000100000002000000054810480000090808000000400024202000000140003080540c120000000006000000180000002d34842006499040000000018000000280000005a68804000000000c00000035150020100000007484148040000001800000000000000881200802a060900000000020000000c000000180000001800000020000000a0000000c0000001800000030000000a000000040000002800000040000000800000016a042900800000030000000200000008000000250484201a81824000000000c822010080000005
  | 6, 8 => 0xa000000018a6210000000003000000054c00880000000028000000200000006000000180000003000000030000000000000004000000180000006000000040000001680031000008510100000000000000168a401000010410100000002004104040000001048022004090040149430800000000100012101a60824014c404804000000200000001a010a40000000008000000180000002000000094c214802a2201005404120000000006002004040000000000000034090040000000008000000000000001001022020000001800000010000000500004202411008000005080d14c8200000000000000000c000000180000005
  | 6, 9 => 0x6000000140000001800000030000000d05410804000308000081101000000054c214800000000280000003000042020000000c00000010000000600000006000000080000002000401010000000c00000002a2421008000000500210202000000140000003000000050000000c000000180000001524c0200a80824034d10080082201000010c102000000060000001400030808000000460980400812008028805100000000030000000400000008000000080000004a4082401512108040080880800000030000000a000000080000001d304120000000002000000180000001000000030000000200000018000000152500200
  | 6, 10 => 0x60000001000000010000000200000008000000140000002800000030000000a00000000000000200000005a290040000000008008488080000003000000040000000c0000002520412000000000b48104800000000300000004a080c40000000004000000300000005a60824000000000ea220100800000050010a202000000080000002800000050000000800000004000000280081101000000094931080000000035140e200a6908400000000040000001000000030000000a0000000c00000015048420000000002000000169020900000000030008220200000008000000180000005000000040000001a922010000000003
  | 6, 11 => 0xc000000000062081000000030000000a00000014000000180000006000000040010440400000030584020000000002000000000000001000000000018220000000014000000180000003a810a402003044080000000d30412000000000000000014000000153085200a808240000424404000000152041200a09884000000001400000008000000100000004000000100000001000000020000000400000008822010000006101a018a4000000001400000019044020100000004000000180000002800000030000000c16100802028010080040101a40824014540080000000018000000100080202000000110240100d3041200
  | 6, 12 => 0x4000000040000001800000040000000a000484000000002838022000000000a00000008000000000000003a60804014c21480280429000010510100000004000000040000000000000060000000b403148000000002d3440200000000000031040a988090080000004a28044004110080000000010000000600014202000000100000002d140220040882400000000080000001520412000001420200000014000000080000005a29004000a0088028a8010054085201609804000000000800000018000000300000000000000140000001904402000000000c0000000400000020380a200000242020000000d8a6210000000000
  | 6, 13 => 0x4202000000040001080a0480200000000054c018800000000180000000000000074c2148000000001000000030000000a004204069201100000000020000000a0000001400000020000210100000006000000180000002000c4102a40824020000000400000018000000300000004000000080000001800000020b0824000000000c000000300000005000822020000001400000020000610000000008000000140000001b20c120000000008852108000000003000000020700c400004004069a20100000000020000000a00000008000000180000002000000020000000c0000001800000020000000c41100800000000180000003
  | 6, 14 => 0xb10a400000000140000003000121002088040085210800000000100000003001082020000001682421000000000000000006000000100084080d20c520000024202000000180000001800000050000000c002144040000003000000050010020200000008000000200000004000000034c1048000001080d1508200000000040000000c0000002800000040000000c00000010000000200000000a21824000031040800000010000000400000006000000040000002000000060000c20241100800000000280000005a608240200000015022090000100104a418a40000000008000000100000005000000060000000c004088080012101
  | 6, 15 => 0x8000000080000002800121010000420200000014000108000000003000000060000000a9282100000000010000000200000014000308052406200000000040000000c000000180000005000000060000000a8a601005408520120880400000000140000002800000024290840200000008000000180000000a418a4000000000c00000028000000400000002000000140000003500062000000000800000010000000200000002208804014032480000000028000000600000008000000140000002000000040000c2000000001a90629005250c200000000040000000d0a42100800000060000000a004104040000001d3085200
  | 6, 16 => 0x20000000c00000005404120000000008c13008000000001800000060000420000000010000000152041200a610a400000000080000002800000020020a2020000000c008288080000005a000c4000000000000820808008410100000002000000080000001324c8200a6908401483148000000002504c82000000000a000000180000003514c0200000000074002880082201000000000360980400000000182c6010000000003a418a401503048000000001000000060008220349300800000000180000005000802000004840400000020000000300024202000000040086080214842000021820400000004000000080006101
  | 6, 17 => 0xc000000000000000000000010000000a411008058a6210000000002002102080000000c00000030000000362988400000000080000000d2105201a29904000a0188000003080d348420000082202000000100020880800000050000000c0000000c0000001510812000b08040000000008008288080000004000000040000000e98209000000000300000005501048000080080a1484200002002034d210800000000100000002000802020000000a88649000000000600000006000000098a6210000000003208804020000000c00620815100a2000000000c00000014008488080000002a690840149400800000000100000005
  | 6, 18 => 0x80202000000140062080510c120042908402000000168a01100000c41020000000600000000000000180000002a60824014d2108000000002d308520060980400000000058260100000000040000000c000000080000003514c02000000000a0000000c00000034250820100000006000000180000000800000060000000a00404404000508080000005000000060000000a820710000000006a61024014d2108029a20100018022000000000a0000000ea02090000000002000000054c1048040000001b04c02000000000200000008008008080000002000000050942080400070800480e2000000000800000014000000153101201
  | 6, 19 => 0xb054108040000000d30852000000000a0000001000000008000000100000002000000140000001d040e2000000000a000000140000002214842000000000c0000000e9a20100504c42000000000b491008000000002000000030000000b4c2148000000002800000030000000c0000001a0a8210080000006000000040000000e8a86100304c0200a2102400000000100000003000000012088040000000010000000153085200000000020000000400200808000000100000002000000080000001b24c8200002102080000001a824210054041201a4804400c130080000010805008520000000008000000150a4210010440200
  | 6, 20 => 0x7443248000000002000000060000000c00000008000000000000004a418a40000000000000000105885200a808240000000015906210000000002a610a401412108040000001800841010000c200000000100082882000000050000000a0000000aa220100800000020000000c000000100003080b14c4200000000080000000c00000018010c102a010a400000000140000002800000020000000800000018000000300000001000000060000000800000018000000200000006c130080000000010010810100000008000000080000001520c5200000000054c104800000000080041101a890840351100804000308080000005
  | 6, 21 => 0x80a00402000000040000001504842000000000800000006820310000000002000000080000000c000000080000003000000040e02880000030808000000300000004000000180020880000000030000000400000010008088080000003a608240000000010000000100000002a2192400000000042c42900000000020000000200000010000000080000003000000060010040000800820000000500000008000000169207100504c82000000000a00000014000000280000005a8082400000000080003080800000040000000c0000001a9842900504c4200a6880400163008000042880904402000000000c0000000c000000180000004
  | 6, 22 => 0x20a202812008000000003000000030000000800000000000000280000006a40824000000001800000028000000364182400000000190a42100500c92008618040000000000000000080100104000000060000001400000020000000200000002000000180000001800000050000000400048406a04290083802200000000080000000c00000010000000200000004852108000000002d2406200000000060000001a0a82100800000050000000a001044000001080800000000000000600000018002088000000001208804020000000c0000003514c820000000004000000040003080800000020000000600000014000000200000001
  | 6, 23 => 0x4000000080000000800000050000000b493108000000003304c02000000000a00000014000000280000003a808240000400404000000100000006a80824000000000c0000002000000050000000ac5310800000000280040100a608240200008404000000100000002208804014c2148000000002800000020000c202000000160280100a14842000000000400420410000000180000004000000020000000c0000001324c02000000000400000006a020900000c4102000000060000000c000000200000002a69084000000001a824210000100100000000040000000ea020900800000030000000c85210800000000200000005
  | 6, 24 => 0xa0a084000000000c00000018000000300000008852108000000001800000050000000600000014000108053041200a80824000000000c000508080000002621804000000000c0000001800000060000000600000008000000280000000000000020000000800000012148420000004200000000080000003510812000000000a0000000e8064900000121010000000400000008000000000000002a808240000104400000000280000006a2212402000000088220100000000000900c4000000000c000000100000002
  | 7, 0 => 0x80000000c0020880000811010008020000000004000108080000003000000080031440000420808000000000210202003244000007080000c01000000000600000018000708000000003000000060000001400628800010810000000008000000040000001000061000010a20000000004000708000000003001822000000000c0082080000c5100000000060021440000000008000000100000004000000040007080000000010000000a0041040000000028000000100000004000000100082080800000020000000600320400000000100000001000042000000000400408800000e1000000420000100400000000100000003
  | 7, 1 => 0x6000000080000002000c110000000002000000140000002000c01000020820000038400000000100000002000000040031440000000018000000500014200000000100000003000411000000000400000008000000280104100000000000000000c00000010000610000080202003144000003080800000040021020000300400000000180041100000000040040440400620800010910100000008002104000007080000000030000000a002144040001080000c410000000004001044000060080000000010018a2000003840000000008000000200000006000000080000001800c01000018a2000000000c000000100000001
  | 7, 2 => 0x14200000000040001080000000040010a20000018400000000100084100000000040000001000208808008510100000004004104000084080000000030000000a00000010008008080000003000042020000000c00000030000610100000004002104000040880000000010000420000100400000000200012100001902000000000400000008000000200000004000000080000002000061010020a20200028400000108000000004000000020000000800000018000000500208200000000100000001000000020000c2000000000400640800000000100000008000000080060080000411000002420200000004008208000006100
  | 7, 3 => 0x600324400000000180002100001082000001840000000018000a10100000006000000140000000800c0100000000040000000400420800000e1000000c20000018400000000280000002000000040031440000000020000000200200202002144000000001800061000008220000400400000000300000002000000040021440400000008000000200000000000084000000001000000040000000600210400000000080012100000000060000000c00030800000000200000004000184040000003000000020010220200008404000000180000003000000000000000c0000002000841000000000400000008000000100000000
  | 7, 4 => 0xc000484040009080000000040000000400008400000000180000004000000020000000c008408000000002000000000000000c000908000105101000000080010440000420808000610100000004004204000001080800000030000000200000008006208000006100000142000002840000600800000000200000000004204000040080000000030021820000018400000000080000004000000060000000c0000000800021010002420200000008006088000002100000000000000000c000508080000004000000040000001000620800010810000000008000384000000000800000000018a2000000000c0000001000c0100
  | 7, 5 => 0x1420200000010006008000000001000000020030440000000008000000400188200000484000042880000000030000000800000008002008000080100001822000000000400648800010410100000004003144000000002000c11000000000600304400000108000000002000000040000000c00400808000e1000000000400000008000000100000003000000040041040400000028000000200210200003044000007080000000040000c20000000004000000080000003001002020000000800090808000a1000000c202000000040000000800411010000000c000000100040080000000030000c2000000000c000000080100101
  | 7, 6 => 0x60000000c00648800000610000000008001004040001080000000020000c2000000000800820808000000200212202000000080000000800000020000c2000000000c0082080000000040000000600000000000508000000002000000060010040400860800000610000000006000000180000001000000050000000c0004840000848808008010000014200000000080005080000000060000420200000008000108000006100000000020030440000000018001210000102200000184000000001000061010000000a0000001000000018008410000000006000000100000001000000030000000400000008000908000041100
  | 7, 7 => 0x420000400400008608000000005000000020000000800000010000a10000000006000000180086080000000060008020000000010000508000000001001002000000000800208800000000300000004000284000000001000000040001c20000214400000000180000000000242020000000800000010010c100000000000000000400000010000000200000002000284040000001800000030000c2000000000c00000018008110000180200000084000000002800000060000000200018400000308080080101001902000002840400000008000000100202202001004000000001000000060000000400048400000000080002100
  | 7, 8 => 0x180200002144000000001000000030000000600200400000708000000001000000060002840000000018010c10000200200000000080042880800000010018220000204400000000100002100000000000002840000628800000e1000000420000100404000000100000005001902000000000c000000080081100000000060000000400428808000a10000004200000000140000000800851000000000a00038400008408080000000000042000000000800030800000a1000000000800204404008608000000002000042020000000400000008000000500000004000184040005080000000050000000400310400008408080000001
  | 7, 9 => 0x420200038400000000180000003000000040000001400828808000000400014200003004000007080000000010010a200000000080062080000000020000c200000384000000001000000010000000600000008004008000000001001882000000000800828808000a1010002420200204400000108000000001000000060000000c0040080000000020000c200003104000000000800000010000000800000008000000180040100000142020003840000000010000610000000006004044040040080000021000002420200104400006488000000006000000060000000c0062080000401000001c20000000008000000180002100
  | 7, 10 => 0x8000000080000000800000020000000400324400000908000000002001082000020040400000018000000000080200000000100040880000021000019220000000018002008000000001000000080000000000208800008510100000006000484040000000800c9100000000060000000c006008000000001000802000031040000000028000000300000006002044040000001800c110000200200000084040003080800c9100000000020020040000000018000000300200202003104000000000800000020018a2000000000c0020880800000050020020000000008000000000080100000000040000000c002088000100101
  | 7, 11 => 0x1902000000000c00200808000e1000000000200000000000000300100100000000060000000800420808000a10100000004000284000000001800000030000420200000004000000100100100000802000000840000000018000a100001922000000000c0000000800000000000c200000000080020080000000020000000c0010440000000018010010000000006000284000000000000c91000000c20000214400000000100000005000000060041040000000018000a10000000002000000080042880000000010000000c0002840000000010000000200000004001004000000001800000020000c20000410404004088000002100
  | 7, 12 => 0x218200000084000000001800000000010a20000000008000308080100100000000040032040000000030008010000000004000000040040880000021000000000800000004000308000000002000000020000000800000008000000000000008003204000000002800c51000010a2000000000c000000100000005001022000001840400010800000a1000008020200000010004208000000005000000060000000400070800000000400082202003204000020080001091010000000600000008000508000002101000000080020440000000010000e100000000060000000c0001080000000000010820200400400000000080104100
  | 7, 13 => 0x2104000042880000c8100000142020000000c000000180000005000822000010040000030800008410000000004000000080000000800061000000000600214400000000080000002000242020000000800600800000000400000006001044000040880000c4100
  | 8, 0 => 0x40000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000040000000800000000000000000000000000000080000000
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
  | 2 => 6
  | 3 => 27
  | 4 => 103
  | 5 => 274
  | 6 => 576
  | 7 => 361
  | 8 => 25
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 1
  | 4 => 38
  | 5 => 448
  | 6 => 1588
  | 7 => 859
  | 8 => 19
  | _ => 0
def facts : List SliceFact := [(Restriction6.dom, Restriction6.roots, Restriction6.goal, 8), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 7), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 6), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 6), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 6), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 5), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 296, 9, 64, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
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
private theorem tagChecked_288 : ∀ i, 288 ≤ i → i < 296 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 8 288 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 296 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split tagChecked_36 (range_split tagChecked_48 tagChecked_60))) (range_split (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)) (range_split tagChecked_108 (range_split tagChecked_120 tagChecked_132)))) (range_split (range_split (range_split tagChecked_144 (range_split tagChecked_156 tagChecked_168)) (range_split tagChecked_180 (range_split tagChecked_192 tagChecked_204))) (range_split (range_split tagChecked_216 (range_split tagChecked_228 tagChecked_240)) (range_split (range_split tagChecked_252 tagChecked_264) (range_split tagChecked_276 tagChecked_288)))))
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
private theorem z3_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_24 : ∀ i, 24 ≤ i → i < 27 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 3 24 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 27 → dat.check 3 i = true := (range_split z3_0 (range_split z3_12 z3_24))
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 103 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 7 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 103 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36)) (range_split (range_split z4_48 z4_60) (range_split z4_72 (range_split z4_84 z4_96))))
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
private theorem z5_264 : ∀ i, 264 ≤ i → i < 274 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 10 264 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 274 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 (range_split z5_36 z5_48))) (range_split (range_split z5_60 (range_split z5_72 z5_84)) (range_split z5_96 (range_split z5_108 z5_120)))) (range_split (range_split (range_split z5_132 (range_split z5_144 z5_156)) (range_split z5_168 (range_split z5_180 z5_192))) (range_split (range_split z5_204 (range_split z5_216 z5_228)) (range_split z5_240 (range_split z5_252 z5_264)))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 576 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split z6_36 (range_split z6_48 z6_60))) (range_split (range_split z6_72 (range_split z6_84 z6_96)) (range_split z6_108 (range_split z6_120 z6_132)))) (range_split (range_split (range_split z6_144 (range_split z6_156 z6_168)) (range_split z6_180 (range_split z6_192 z6_204))) (range_split (range_split z6_216 (range_split z6_228 z6_240)) (range_split z6_252 (range_split z6_264 z6_276))))) (range_split (range_split (range_split (range_split z6_288 (range_split z6_300 z6_312)) (range_split z6_324 (range_split z6_336 z6_348))) (range_split (range_split z6_360 (range_split z6_372 z6_384)) (range_split z6_396 (range_split z6_408 z6_420)))) (range_split (range_split (range_split z6_432 (range_split z6_444 z6_456)) (range_split z6_468 (range_split z6_480 z6_492))) (range_split (range_split z6_504 (range_split z6_516 z6_528)) (range_split z6_540 (range_split z6_552 z6_564))))))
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
end Restriction14
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeee0eac0ece0c8c0eee0eac0e8e0c8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340282366920938463444927863358058659840, 26, 90)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (317524098862086446103244498267237566656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [16, 9]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115173

theorem PEqualNP.Outside.L_meta_115173 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 317524098862086446103244498267237566656 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 317524098862086446103244498267237566656 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 317524098862086446103244498267237566656 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (317524098862086446103244498267237566656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115173.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [16, 9]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
