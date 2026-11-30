import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114825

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
end Restriction0
namespace Restriction1
def dom : Nat := 0xf0000000f0000000f0000000f000
def goal : Nat := 0xe0000000c0000000e00000008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4867778306009768857636055159930880, 14, 78)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xf000f000f000f000
def goal : Nat := 0xe000e000a0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction2
namespace Restriction3
def dom : Nat := 0xf0f00000f0f0
def goal : Nat := 0xe08000008080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(263882790727680, 37, 45)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction3
namespace Restriction4
def dom : Nat := 0xf0f0f0f000000000
def goal : Nat := 0xe0c0e08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xff00ff0000000000ff00ff00, 24), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction4
namespace Restriction5
def dom : Nat := 0xf000f00000000000f000f000
def goal : Nat := 0xe000c00000000000a0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (13, 15), (13, 29), (14, 15), (14, 78), (28, 29), (30, 31), (30, 94), (76, 78), (77, 79), (77, 93), (92, 93), (92, 94),
  (12, 15), (12, 29), (12, 31), (12, 78), (12, 79), (12, 93), (12, 94), (13, 95), (14, 95), (28, 95), (30, 95), (76, 95),
  (77, 95), (92, 95), (12, 95)]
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
end Restriction5
namespace Restriction6
def dom : Nat := 0xf0f00000f0f00000
def goal : Nat := 0xe0c00000a0800000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xf0f0f0f0f0f0f0f0
def goal : Nat := 0xe0c0e080a0808080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (5, 7), (6, 7), (13, 15), (13, 29), (13, 45), (14, 15), (14, 46), (21, 23), (21, 29), (22, 23), (22, 54), (28, 29),
  (30, 31), (30, 62), (37, 39), (37, 45), (38, 39), (38, 46), (38, 54), (44, 45), (44, 46), (52, 54), (53, 55), (53, 61),
  (60, 61), (60, 62), (4, 7), (4, 15), (4, 23), (4, 29), (4, 31), (4, 39), (4, 45), (4, 46), (4, 54), (4, 55),
  (4, 61), (4, 62), (5, 63), (6, 63), (13, 63), (14, 63), (21, 63), (22, 63), (28, 63), (30, 63), (37, 63), (38, 63),
  (44, 63), (52, 63), (53, 63), (60, 63), (4, 63)]
def dictW : Nat → Nat
  | 0 => 0x303030300000000030003000300030002020202020202020101010101010101000f000f0f0f0f0f000f000f000f000f00000f0f00000f0f000000000f0f0f0f0
  | 1 => 0x50505050f0f0f0f0505050505050505050505050000000005000500050005000404040404040404030f030f030f030f030303030f0f0f0f03030303030303030
  | 2 => 0xa000a0000000000080808080808080808080808000000000800080008000800070707070707070707070707000000000700070007000700050f050f050f050f0
  | 3 => 0xc0c08080c0c08080c000c000c000c000c000c00000000000b0b0b0b0b0b0b0b0a0a0a0a0a0a0a0a0a0a0a0a000000000a0a08080a0a08080a000a000a000a000
  | 4 => 0xe0c0e0c000000000e0a0e0a0e0a0e0a0e0a0e0a0a0a0a0a0e000e000e000e000e000e000a000a000d0d0d0d0d0d0d0d0c0c0c0c0c0c0c0c0c0c0c0c000000000
  | 5 => 0xf000a000f000a000e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0e0e0e0e0a0a0a0a0e0e0e0e000000000e0e00000e0e00000e0c0e0c0e0c0e0c0e0c0e0c0c0c0c0c0
  | 6 => 0xf0f08080f0f08080f0f00000f0f00000f0c0f0c0c0c0c0c0f0a0f0a0a0a0a0a0f080f080f080f080f000f000f000f000f000f00000000000f000c000f000c000
  | 7 => 0xf0f0f0f000000000f0f0f000f0f00000f0f0c0c0f0f0c0c0f0f0c0c000000000f0f0c000f0f0c000f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f0a0a000000000
  | 8 => 0xf0f0f0f080808080
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xb7ffffe73ffffdb33fff39f1e0e387fff83f80ff03ffffc003fff
  | 1 => 0x7a00001fc60002444000c60207088a800181833bb103fff380800
  | 2 => 0x554000039b317f77ffffff3e7fefffffff1fffff557ffff8c99d
  | 3 => 0xddfffff9f9fffeeeafffcfcf98970000067e00009320003183860
  | 4 => 0xfffffffffffffbf00000fff000126600063070f9ffeffffffffe3
  | 5 => 0x0
  | 6 => 0x222a0006060ce910000030300008080001800300001000000001c
  | 7 => 0x140000001b000088000000c1800000000000001f557ffff8c99d
  | 8 => 0x800000000e6eeafffcfcf98815500000e6cc40800000070000
  | 9 => 0x400000038000119d000303c7f488a800181833a023000000307c
  | 10 => 0x260000063e00010b0000300de0015700000e6cfc0aa8000073662
  | 11 => 0x4188001801c0e13bf00031fdffc9d500018fecc44c54000c7c19d
  | 12 => 0x49980018c1c3e24cc000c60e1f120000063000008320003003860
  | 13 => 0x71e0001f01fc038f0000f80fe0135500063e6cc4d454003d8c19d
  | 14 => 0x71f0001f01ff039f5000f83fe75cf80007c1ff00e400003e0c000
  | 15 => 0x7e00001ffe0003cf0000fe0fe01d7d0007ce7fc4e800003e70000
  | 16 => 0xfc00003ffc000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x67e32afd780003251951a0c00007183780ee000007c001baf
  | 1 => 0x880c440080000448622246000022431112300000000000000
  | 2 => 0x13011b1220000076d7b73e6c00022fb11377e0001121888918
  | 3 => 0x133f1b1ff780009808d891000004c046c48800002202122040
  | 4 => 0x1b91df56ac0000dc0efa914000066473552b00002e967766c3
  | 5 => 0xfffe880c440087fff2371054a9ffff9100828001fffc048001024
  | 6 => 0xfffecfee4eddfffff6607270043fffb1fb82b75ffffd16988993c
  | 7 => 0xffff66f32bb53ffff892848c193fffc404244081fffd9fdc9dbbf
  | 8 => 0xffff9b5cd5cbe7fffbb79dddb9ffffddbceeedcffffee82776440
  | 9 => 0xfffffc1fff2287fffefff6fefffffff7ffb7f7ffffff36b9ab97c
  | 10 => 0xfffffc1fff2287ffff1cf90fe23ffffffffffffffffffdffff6f7
  | 11 => 0xffff8b5c45c9e7ffffffffffffffffffbfffedeffffffffffffff
  | 12 => 0xffffdffedfdffffffcdae6ae5f3fffe6073540a1ffff26b92396c
  | 13 => 0xffffe7ff2bfd7fffff1cf90fe23fffffbfffedefffffbffdbfbff
  | 14 => 0xfffff3dfb1ff67ffff7ffb7feffffffbe7dbff31ffffd83ede410
  | 15 => 0xfffffc1fff2287ffffdcffaff63ffffdffeeffdfffffe83f76440
  | 16 => 0x1fffffdffff6f7
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x7eed49b480d99ae47ea921646cad216472c9621464ad5164
  | 4, 0 => 0x6cc95a136ac95aa426d5b32426c92bf6cb9216580d992e2cafdb325c595fb664a4b2bf6cd109857ed909b22b01bb2426d5fb664b0b2bf6cc941b57ed99ae2caf9921406d5fb25ca8b2b664b109a56cc959b2cad992e56595b356480dabf6ecd09b57ed932130ae5921406d5fb64884dabf7684d9857ed91a136afdb2442595fb65278dabf7c84d9857ed992542ad992d406d60366684dabf549109b5
  | 4, 1 => 0xd9927426d5b2b4884dabf6ec97165
  | 5, 0 => 0x7ed992036599fb76484d9667ed992136159fb66484d9567ed99213625803f6cc8708500fdb211c095b324280d9a67ed9926426d9fb664c109b600fddb2426d5fb66484d8467ed9924426d8036648470057ed992136359fb664b509b67ed9921364d803f6c9109b500fdf32426d5fb65c9109b680d99213659803f646c40157ed992e426d9fb66484c1667ed992136519fb664a509b600fd09b04055fb66484d9667ed9921365d9fb66484d8a67ed992e42599fb664b109b6
  | 5, 1 => 0x7ed99213665803f6c6c40257ed99a136599fb66484d9066cc972b426d9fb96484d9a67eed9213c6d8036646c400500d909b04015fb66484e1b67ed9922426d9fb664bd09b67ed992136319fb66484d8f67ed909e36619fbe64c509b67ed992136199fb66284d98600fdb325c595fb66484d8367ed9921362d9fb668c909b600fdb3236215fb664b8d9667ed99213e6d803f648470157ed9ab2426d9fbc6cc909b67ed99213a6d803f6ec909b57ee1b32426d9fb664ad09b6
  | 5, 2 => 0x1fb66484d8867ed9921361d803f6cc908e500c909b02015b32628501b600fdcb2426d5fb66484d8e600d992b426d5fb25ca909b6
  | 6, 0 => 0x1fb6648501b67ed99213621803f6cc908e57ed99213639803f6484d8157ed99213c6d9fba6cc909b67ed9931426d803f6cc8d88500fdb21360940366484d8057ef5b32426d803f6cc909b57ed992136619fb664b909b67ed992136599fb66484d9a6
  | 7, 0 => 0x3f6cc909b5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xad3e4b428bd999b882d98987723de62f48a48aef37f0784b
  | 4, 0 => 0xf7215168f1186797ebdf5dffe67b7a1ab6caf9b3afde9053a0ea773a9e72c51a964d89bd910368fa8bf424758605ddd6847ead78842859a26a9682096a662a8b69ef2e4b669d09565fb9c9ff5957f552560165fe53bdadf7507212e9484f4c05347c560431648b5630267c8829f108be265f5ae622bb0e6d1568de840c02734d0595cc8d03057a0401b40aef
  | 5, 0 => 0xe39cd4eae2d1d426e1920ad7d868f794d4dbe766cb98cafdca613baec7a66fa2c0cefb4dc07ae28fbf1239c7b92c23fbb362be3da873e108a5a33fb3a4c8d2099f29b44f9ac87412964d89bd91b1668c8ed64b368b5aafbb8838732a8804865d87f564f88517e6a480bc3dce80a92ece7ce7f1f47c59721b7ad9564d7600c49f700024b7630b3e4b629a7bcf6273e3df5ef887e25926d46a524f60154b91951447b5d74b44a557d03dd60b2e3950f4c2373d46d33723fb91332788c932945c6431a43df331648b5623186d2a1fc4f8a2159ea566159a5ab515280b2513eb9a401129b5230fddea620ec2e6600d796a090b37f42b0b19b5080a22dab50302db0a
  | 5, 1 => 0xfc0dc422faa15712f7b5ff19f39781dcef4ec3d9eda594e3e96cfbb9e67b7a1ae5778abe
  | 6, 0 => 0xfd23a97ffc0dc422f7b5ff19e96cfbb9b4298564b352ce59ac4cc052a87802b88838732a8160fed566359a513f511b9026c79dd91ef0cab015280b250d796a0904bad3f3
  | 7, 0 => 0x26c79dd9
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xfae03ea7fa97653cf7171d72f5cc4ff7f5bc97c2f482fa69eda594e3ec83e00ae43029d4d1c64206d1439d09d06c634ebd0a8054b833017baa5a83e6a96ff307a64f940398f419a7917393e490eaabab88a3aa157c59721b70af02cd69e36b8f648e17cb5c918b785c3c22ed5937ec904d731f684b8db08446e0cfaa3e26e4113dd60b2e2eecd9362eba179126c79dd91d67494c19a3021b14487093102d0cf70f7c63b60df9e9bc0d64d14b0d4de1fb0539bf9201526ede00cc4778
  | 5, 0 => 0xaca1bacaac4cc052a87802b8a836bc5aa4984ccea04a238e9ff74fd69fe2ca179f0297a99913b6c998f8f3ca930400dc9199c6b78739ba5286b456c1839cb4c58160fed57f4908a873ae9a6f6ca3484269b3556d66359a516200a335614b6b2d605acde76002a38d5e75b49d5e2d3e1f5b00cb125725d794539bdc87525e7efd522dbde74ef5b7694df79ea54caed705427d4492409dad8d3f511b903d8eff1a3845fdcc37f1ee7d35d29079358e1d5530fff654304ede762eecd9362d7dc85626c79dd9265e4e5e22f467b11f4b36b51ef0cab01bcef9381982df221862c72e098e6c4407f1ea6107d984340696dea20606d4b404bad3f303918f4800b8fa24
  | 5, 1 => 0xfd23a97ffba68371fb57f8a9fb4568e4fae03ea7f99f2810f7171d72f5bae4d6f5086d1bf4040dbaf15c3e26ee2b523dec857cefe6771dd6e006cfa3e0005850db4e2e32da279cd3d98e2819cea7f39acbde9973cbc01456cb338b59c3885344c1b755b8be7223bbb4298564b3e27012b352ce59ae31abfaae09b495acd77d4f
  | 6, 0 => 0xfba68371f5bae4d6e006cfa3db4e2e32d98e2819c1b755b8ae31abfaacd77d4f9ff74fd68739ba5273ae9a6f614b6b2d6002a38d37f1ee7d
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x1000010000100003000000000385100c1102c910000003c11020000000003c910000002000000000200002000000000100003000010000000002000030000100003000030000300003000020000300002000000000000001c9102000030000300002000030000300002851000000000003
  | 5, 0 => 0x200001000000000300000000010000000001000020000200003000000000100000000020000200000000030000100000000030000200000000000000100001000010000200001000000000000003c81010000300003000010000200002000010000000003000010000000002000030000000002000030000000001000010000100000c810100003000010000200002000030000100003000020000000000
  | 5, 1 => 0x200002000010000200000000010000100002000020000000001000000000100003000010000000000000000000000002000000000100002000000000000002000010000000000000010000000002
  | 6, 0 => 0x200002000010000000000000000000200002000010000000001000000000100001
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
def facts : List SliceFact := [(Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 65, 7, 64, widthAt, 20, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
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
end Restriction7
namespace Restriction8
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0c0e0c0e0c0c0c0e0c0e080a0808080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320265757102059730301108577278172856320, 6, 70)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeac8e88800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xf0f0f0f000000000f0f0f0f0, 28), (0xff00ff0000000000ff00ff00, 24)]
theorem lower : Lower dom roots goal 8 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction7.lower
end Restriction9
namespace Restriction10
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeac8e8c800000000eac8e88800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340282366841710300949110269838224261120, 38, 102)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeac8e888aa888888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17361641481138401520, 41, 45)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0xff000000ff00
def goal : Nat := 0xe80000008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction12
namespace Restriction13
def dom : Nat := 0xff00000000000000000000000000
def goal : Nat := 0xe800000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (105, 107), (105, 109), (106, 107), (106, 110), (108, 109), (108, 110), (104, 107), (104, 109), (104, 110), (105, 111), (106, 111), (108, 111),
  (104, 111)]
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
def dom : Nat := 0xff000000ff000000000000000000
def goal : Nat := 0xe8000000c8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(5172014448931175958106549077934080, 77, 109)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction13.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xff0000000000
def goal : Nat := 0xe80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4), (0xff00ff0000000000ff00ff00, 24)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction15
namespace Restriction16
def dom : Nat := 0xff000000ff000000ff000000ff00
def goal : Nat := 0xe8000000c8000000e80000008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (9, 11), (10, 11), (13, 15), (13, 45), (14, 15), (14, 46), (14, 78), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45),
  (44, 46), (73, 75), (74, 75), (74, 78), (76, 78), (77, 79), (77, 109), (105, 107), (105, 109), (106, 107), (106, 110), (108, 109),
  (108, 110), (8, 11), (8, 15), (8, 43), (8, 45), (8, 46), (8, 75), (8, 78), (8, 79), (8, 107), (8, 109), (8, 110),
  (9, 111), (10, 111), (13, 111), (14, 111), (41, 111), (42, 111), (44, 111), (73, 111), (74, 111), (76, 111), (77, 111), (105, 111),
  (106, 111), (108, 111), (8, 111)]
def dictW : Nat → Nat
  | 0 => 0xee000000ee000000ee000000ee00ee00000000000000ee0000000000e0000000e0000000e0000000e000cc000000cc000000cc000000cc00aa000000aa000000aa000000aa00880000008800000088000000880055000000550000005500000055003300000033000000330000003300
  | 1 => 0xff000000ff000000000000000000ff00000000000000ff0000000000f0000000f0000000f0000000f000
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
  | 5, 0 => 0xa98415a984316a9843260a98305a987436a984306
  | 6, 0 => 0xa98435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xce4133db
  | 4, 0 => 0xe89874cfd30d760c45626ce9
  | 5, 0 => 0xab053a9ca46b74f864839bc95caec62b4a2eaf1a26cf463c
  | 6, 0 => 0xa5c9238d
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xbc0e865db48f9944a5c9238da369df456d3d2bb44022ca2107851b78
  | 5, 0 => 0xf247f831e9e2ba12dea08f7bdb98d451d13a6b9ccf2f87d2bdfd72a7bd227330b5d38240a5c9238d9733a5548d96881e73b052dc6beede1f68b8492e6814095f634f820b525ab412437696523b511abd39182d9d3054512b2f55e3532b1767c125db34a8207e47da1d8c9ce61bcce57c1590092a04111c1e
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x24c6
  | 5, 0 => 0x114c85cf707811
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
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 5), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 5), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 112, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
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
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xea00e800ea00c800ea00e800aa008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953139004072225113288479380256849920, 9, 25)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xe8c80000c8c80000e88800008888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5172014450135379411518684072574720, 37, 45)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xff00ff00ff00ff000000000000000000
def goal : Nat := 0xea00e800ea00c8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338953139004072225094913792896307036160, 73, 89)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeac8e8c8eac8c8c80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338958311018522360474325031204914462720, 81, 89)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0xf0f0000000000000f0f00000
def goal : Nat := 0xe0c0000000000000a0800000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction21
namespace Restriction22
def dom : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def goal : Nat := 0xe0c00000e0c00000e0c00000a0800000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320260870234428168145122390149808783360, 22, 54)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction21.lower)
end Restriction22
namespace Restriction23
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeac80000eac80000eac80000aa880000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320260870308994712698952717649727979520, 50, 54)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction22.lower)
end Restriction23
namespace Restriction24
def dom : Nat := 0xf0f0f0f000000000f0f0f0f0
def goal : Nat := 0xe0c0c0c000000000a0808080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74277535725078705212825333760, 21, 29)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction24
namespace Restriction25
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeac8c8c800000000aa888888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74567682349004793905062932720, 66, 70)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction24.lower)
end Restriction25
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeac8e8c8eac8c8c8eac8e888aa888888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 3), (2, 3), (5, 7), (6, 7), (6, 70), (9, 11), (9, 25), (10, 11), (13, 15), (13, 29), (13, 45), (14, 15),
  (14, 46), (14, 78), (17, 19), (17, 25), (18, 19), (21, 23), (21, 29), (22, 23), (22, 54), (22, 86), (24, 25), (26, 27),
  (28, 29), (30, 31), (30, 62), (30, 94), (33, 35), (34, 35), (37, 39), (37, 45), (38, 39), (38, 46), (38, 54), (38, 102),
  (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 57), (50, 51), (50, 54), (52, 54),
  (53, 55), (53, 61), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (65, 67), (66, 67), (66, 70), (68, 70), (69, 71),
  (73, 75), (73, 89), (74, 75), (74, 78), (76, 78), (77, 79), (77, 93), (77, 109), (81, 83), (81, 89), (82, 83), (82, 86),
  (84, 86), (85, 87), (85, 93), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (97, 99), (98, 99), (98, 102), (100, 102),
  (101, 103), (101, 109), (105, 107), (105, 109), (105, 121), (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 121), (114, 115),
  (114, 118), (116, 118), (117, 119), (117, 125), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126), (0, 3), (0, 7), (0, 11),
  (0, 15), (0, 19), (0, 23), (0, 25), (0, 27), (0, 29), (0, 31), (0, 35), (0, 39), (0, 43), (0, 45), (0, 46),
  (0, 51), (0, 54), (0, 55), (0, 57), (0, 59), (0, 61), (0, 62), (0, 67), (0, 70), (0, 71), (0, 75), (0, 78),
  (0, 79), (0, 83), (0, 86), (0, 87), (0, 89), (0, 91), (0, 93), (0, 94), (0, 99), (0, 102), (0, 103), (0, 107),
  (0, 109), (0, 110), (0, 115), (0, 118), (0, 119), (0, 121), (0, 123), (0, 125), (0, 126), (1, 127), (2, 127), (5, 127),
  (6, 127), (9, 127), (10, 127), (13, 127), (14, 127), (17, 127), (18, 127), (21, 127), (22, 127), (24, 127), (26, 127), (28, 127),
  (30, 127), (33, 127), (34, 127), (37, 127), (38, 127), (41, 127), (42, 127), (44, 127), (49, 127), (50, 127), (52, 127), (53, 127),
  (56, 127), (58, 127), (60, 127), (65, 127), (66, 127), (68, 127), (69, 127), (73, 127), (74, 127), (76, 127), (77, 127), (81, 127),
  (82, 127), (84, 127), (85, 127), (88, 127), (90, 127), (92, 127), (97, 127), (98, 127), (100, 127), (101, 127), (105, 127), (106, 127),
  (108, 127), (113, 127), (114, 127), (116, 127), (117, 127), (120, 127), (122, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xff00ff00ff00ff00ff00ff00ff00ff0000ffff0000ffff0000ffff0000ffff0000eeee0000eeee0000eeee0000eeee0000777700007777000077770000777700005555000055550000555500005555000033ff000033ff000033ff000033ff0000333300003333000033330000333300000000000000005555555555555555
  | 1 => 0x115511551155115511551155115511551133113311331133113311331133113311111111ffffffff11111111ffffffff111111111111111111111111111111111100110011001100110011001100110000ff55ff00ff55ff00ff55ff00ff55ff00ff33ff00ff33ff00ff33ff00ff33ff00ff00ff00ff00ff55ff55ff55ff55ff
  | 2 => 0x33007700330077003300770033007700330033003300330077007700770077003300330033003300330033003300330022aa22aa22aa22aa22aa22aa22aa22aa22222222222222222222222222222222220022002200220022002200220022001f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f11ff11ff11ff11ff11ff11ff11ff11ff
  | 3 => 0x33ff33ff33ff33ff33ff33ff33ff33ff33ff000033ff000033ff000033ff0000333377773333777733337777333377773333333333333333777777777777777733333333333333333333333333333333333333333333333322222222222222223333333300000000777777770000000033332222333322223333222233332222
  | 4 => 0x555555555555555555555555555555555555555555555555000000000000000055554444555544445555444455554444550055005500550055005500550055005050707050507070505070705050707044cc44cc44cc44cc44cc44cc44cc44cc4444444444444444444444444444444444004400440044004400440044004400
  | 5 => 0x7700770077007700770077007700770070f070f070f070f070f070f070f070f07070707070707070707070707070707070707070707070700000000000000000707070700000000070707070000000006666666666666666666666666666666655ff55ff55ff55ff55ff55ff55ff55ff55557777555577775555777755557777
  | 6 => 0x88ff88ff88ff88ff88ff88ff88ff88ff888888888888888888888888888888888800880088008800880088008800880077ff77ff77ff77ff77ff77ff77ff77ff77777777777777777777777777777777777777777777777700000000000000007777777700000000777777770000000077770000777700007777000077770000
  | 7 => 0xaaaa8888aaaa8888aaaa8888aaaa8888aaaa8800aaaa8800aaaa8800aaaa8800aaaa2222aaaa2222aaaa2222aaaa2222aaaa0000aaaa0000aaaa0000aaaa0000aa88aa88aa88aa88aa88aa88aa88aa88aa00aa00aa00aa00aa00aa00aa00aa00aa008800aa008800aa008800aa00880099999999999999999999999999999999
  | 8 => 0xc0c0c0c0c0c0c0c00000000000000000bbffbbffbbffbbffbbffbbffbbffbbffbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbaabbaabbaabbaabbaabbaabbaabbaabb33bb33bb33bb33bb33bb33bb33bb33bb00bb00bb00bb00bb00bb00bb00bb00aaaabbbbaaaabbbbaaaabbbbaaaabbbbaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 9 => 0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc008800880088008800cc008800cc008800cc008800cc008800c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c88888888888888888c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c08080808080808080c0c0c0c0c0c0c0c08000800080008000
  | 10 => 0xcccccccccccccccc8800880088008800cccccccccccccccc0000000000000000cccccccc00000000cccccccc00000000cccccc00cccccc00cccccc00cccccc00cccc8888cccc8888cccc8888cccc8888cccc8800cccc8800cccc8800cccc8800cccc4444cccc4444cccc4444cccc4444cccc0000cccc0000cccc0000cccc0000
  | 11 => 0xddddddddddddddddddddddddddddddddddccddccddccddccddccddccddccddccdd55dd55dd55dd55dd55dd55dd55dd55dd00dd00dd00dd00dd00dd00dd00dd00ccccddddccccddddccccddddccccddddcccccccccccccccccccccccccccccccccccccccccccccccccccccccc88888888cccccccccccccccc8888888888888888
  | 12 => 0xe0e0e0e0e0e0e0e00000000000000000e0e0e0e0c0c0c0c0e0e0e0e080808080e0e0e0e000000000e0e0e0e000000000e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c00000000000000000e0c0e0c000000000e0c0e0c000000000e000e000e000e000e000e000e000e000ddffddffddffddffddffddffddffddff
  | 13 => 0xee88ee88ee88ee88ee88ee88ee88ee88ee00ee00ee00ee00ee00ee00ee00ee00ee000000ee000000ee000000ee000000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaae8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0
  | 14 => 0xeecceecceecceecceecceecceecceecceecceecceecceeccaa00aa00aa00aa00eecceecceecceecc0000000000000000eecceecc00000000eecceecc00000000eecccccceecccccceecccccceecccccceecccc00eecccc00eecccc00eecccc00eecc0000eecc0000eecc0000eecc0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 15 => 0xf000f000f000f000f000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000000000eeeeeeeecccccccceeeeeeee88888888eeeeeeee00000000eeeeeeee00000000eeee8888eeee8888eeee8888eeee8888eeee0000eeee0000eeee0000eeee0000
  | 16 => 0xf0f0f0f000000000f0f0f0f000000000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e00000000000000000f0f0e0e000000000f0f0e0e000000000f0f0c0c0f0f0c0c0a0a08080a0a08080f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0c0f0c0f0c0f0c0e0c0e0c0e0c0e0c0f0c0e0c0f0c0e0c0f0c0e0c0f0c0e0c0
  | 17 => 0xf1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f08080808080808080f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0c0c0f0f0f0f0a0a08080f0f0f0f0c0c0c0c0f0f0f0f080808080f0f0f0f0c0c0c0c0f0f0f0f080008000
  | 18 => 0xfcfcfcfcccccccccf8f8f8f888888888fafafafafafafafafafafafafafafafafafafafafafafafaaaaaaaaaaaaaaaaafafaf8f8fafaf8f8fafaf8f8fafaf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f88888888888888888f8f8f8f888888888f8f8f8f888888888f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0
  | 19 => 0xff00ee00ff00ee00ff00ee00ff00ee00ff00ee00ff000000ff00ee00ff000000ff00e000ff00e000ff00e000ff00e000ff00cc00ff00cc00ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00ff00aa00ff008800ff008800ff008800ff008800ff005500ff005500ff005500ff005500ff003300ff003300ff003300ff003300
  | 20 => 0xffccff00ffccff00ffccff00ffccff00ffcceeccffcceeccffcceeccffcceeccffaaeeaaffaaeeaaffaaeeaaffaaeeaaff88ff88ff88ff88ff88ff88ff88ff88ff11ff11ff11ff11ff11ff11ff11ff11ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00aa00aa00aa00aa00ff00ff0000000000ff00ff0000000000
  | 21 => 0xffff3333ffff3333ffff3333ffff3333ffff1111ffff1111ffff1111ffff1111ffff0000ffff0000ffff0000ffff0000ffccffccffccffccffccffccffccffccffccffccffccffccff88ff88ff88ff88ffccffccffccffcceecceecceecceeccffccffcc00000000eecceecc00000000ffccff88ffccff88ffccff88ffccff88
  | 22 => 0xffffcc00ffffcc00ffff8800ffff8800ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaa00000000ffffaaaa00000000ffffaa00ffffaa00ffffaa00ffffaa00ffff8888ffff8888ffff8888ffff8888ffff8800ffff8800ffff8800ffff8800ffff5555ffff5555ffff5555ffff5555ffff5500ffff5500ffff5500ffff5500
  | 23 => 0xffffe0e0ffffe0e0ffffe0e0ffffe0e0ffffe0e000000000ffffe0e000000000ffffccccffffccccffffccccffffccccffffccccffffccccffff8888ffff8888ffffccccffffccccffff8800ffff8800ffffccccffffccccaaaa8888aaaa8888ffffccccffffccccaa008800aa008800ffffcc00ffffcc00ffffcc00ffffcc00
  | 24 => 0xffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffaa00ffffaa00ffffff0000000000ffffff0000000000ffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeffff0000ffffeeeeffff0000ffffeeee00000000ffffeeee00000000ffffee00ffffee00ffffee00ffffee00ffffee0000000000ffffee0000000000
  | 25 => 0xffffffffccccccccffffffff88888888ffffffffccccccccffffffff88008800ffffffffc0c0c0c0ffffffff80808080ffffffffaaaa8888ffffffffaaaa8888ffffffff88888888ffffffff88888888ffffffff88008800ffffffff88008800ffffffff11111111ffffffff11111111ffffffff00000000ffffffff00000000
  | 26 => 0xffffffffffffffff8800880088008800ffffffffffffffff3333333333333333ffffffffffffffff3300330033003300ffffffffffffffff2222222222222222ffffffffffffffff1f1f1f1f1f1f1f1fffffffffffffffff1111111111111111ffffffffffffffff0000000000000000ffffffffffffccccffffffffaaaa8888
  | 27 => 0xffffffffffffffffff00ff0000000000ffffffffffffffffbbbbbbbbbbbbbbbbffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaa8888aaaa8888ffffffffffffffffaaaa8800aaaa8800ffffffffffffffffaa00aa00aa00aa00ffffffffffffffff8888888888888888
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x80cc019806a00aaffffffffffff000f070000e38003c790001c4d405f01be02f802fffffffffffff80067fc003cfe0019ffc0001dfe02e80dd01540157fffffffffffc0033f2001e79000ce1a0000ecb000000076d5f555fffffffffffe0000000000007ce78f2ff9389a
  | 1 => 0x8f1e3c3c78f0f0fffffffffffff07f01f83f807c1fc07f81fe00fc07f01fe03f807fffffffffffff8007ffc003ffe001fffc000fffc01d80bb00fc03fc000000000000000fee001df70003ffe0007fff01fc07f80fe01fffffffffffffe001fff000fff8007fff0003fff
  | 2 => 0x508141028405000000000000000c80c0064008032030000a0000047ef1ede3f787d7ffffffffffff83ff8fc1fc73e0ffe3fc0ffe27e3ef8fdf1f7c3d7ffffffffffffc1ff3fe0ffe7f07fcffe07f8eff1e3c787ffdfff5ffffffffffffe0fe03f07f00fffff8ffffff89f
  | 3 => 0xd68d591ab4a5a0affffffffffffc9cc0764e083b2730790bc800d6ecdba9b762aa82ffffffffffffe79e0e73cc4339e7803451b00175227fffa903ffffffffffffffff243011ffffffc90c001fffffffa912a225480a001ffffffffffff921808c9010464860001400000
  | 4 => 0x932266449505550000000000000630f8831f1c418c38680363b280100120008002800000000000000007000038c00001c000001d83dfbf777efcdcccfffffffffffffe7ff9ff3e3eff9ffe0638381c7bf3efa7df9ebe1fffffffffffff9ff83fcff10fe7fe0ff17fc01f
  | 5 => 0x50e143c287050f0000000000000c80fe06407f83203f800a01ff02850a1a1c3878780000000000006406703203cc1f01fc03f00ff8142850d0a1414140000000000003203381901e60c80ce002800ec012644cc892a0aaa0000000000000c61f1063e38831870d006c765
  | 6 => 0xddbb7776ed55555ffffffffffffcf3cfce79f9e73cf3868a363b2aeddbbba24a82aa800000000000679e7e73cfcf20c61c3401b1d9576e8000fffc00000000000000033cf3f2000000ffffffe0000000ba66eccdd2aaaaa0000000000019e61f1cf3e38e79870d146c765
  | 7 => 0xdfbf7f7efdf5f5fffffffffffffcffcffe7ff9ff3ff3ff8bfe3bfaf80be017c02f8000000000000067f80033fc0019fe00005ff000377fddffbbfd57ffffffffffffff3cffff9e7fffcf3fffe28dffffbb76eeeffffffffffffffffffff9e79f9cf3f3cffffffffffffff
  | 8 => 0x4499133224cc8cc000000000000c10c1c608786304307e79c1f8e1122444489555550000000000001861818c3030c61863cbae4e268891222244aaaaa8000000000000c30c0c61818630c31e5d7271344081010204141400000000000006006003000c01801800e803880
  | 9 => 0xf6cdd99bb6afaaafffffffffffff9cf077ce0e3be73c797fc9c4d3b66eccc00000000000000000007ce783be7071c00000000000001d917622ecabeaa8000000000003e70c0df38186f9c31e5ff27134e18383070c1e140000000000001f01e00f801c07c07800fc03880
  | 10 => 0x4c98000264c0000000000000000c70c1c00000031c307e000000015bb5776adfd7ff8000000000001b79fdcdbfbee6de7fffaffffffff7ff6fffbffebffffffffffffffffc7fffe39fffff1ffffff13fedffb7ff6fff5fffffffffffffff39ffff9cffffce7fffff93fff
  | 11 => 0x70e1c3c3870f0f0000000000000f80fe07c07f83e03f807e01ff0264c9999326666600000000000063860e31c3c318e183f3cf8fc713264ccc993333300000000000031c30718e1e18c70c1f9e7c7e389932666000000000000000000018e1838c70f0c00000000000000
  | 12 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffe00000000000000000007fffffffffffe00000000000001fff8000fffc0000000000000003fffffe000000ffffffe0000000fe03f807f01fe00000000000001ffe000fff0007ff8000fffc000
  | 13 => 0x8f1e3c3c78f0f0fffffffffffff07f01f83f807c1fc07f81fe00f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 14 => 0x20024001000500000000000000000e0000718000038000003b000100120008002800000000000000007000038c00001c000001d8000000000000000000000000000000000000000000000000000001a912a225480a001ffffffffffff921808c9010464860001400000
  | 15 => 0x90024004800500000000000000063000031800018c0000036000048012002400280000000000000031800018c0000c6000001b000024c89991254155400000000000018c3e20c7c710630e1a00d8eca120048009000a000000000000000c60000630000318000006c000
  | 16 => 0xddbb7776ed55555ffffffffffffcf3cfce79f9e73cf3868a363b2a850a1a142828280000000000006406703203cc19019c005001d8226e89dd13541557fffffffffffc18f3f20c7e79063ce1a00d8eca12644cc892a0aaa0000000000000c61f1063e38831870d006c765
  | 17 => 0x6fdfbfbf7efafafffffffffffffe7fe7ff3ffcff9ff9ffc5ff1dff76eddddbb555557ffffffffffff3cf3f39e7e79cf3ce1a28d8ecab366cecd9aaaaaa0000000000019c79f1ce3f38e71e70d146c765
  | 18 => 0x44444000000000000000000000000000003c38e0e0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 19 => 0x20408081020a0a00000000000003003001800600c00c007401c401020404000000000000000000001801800c0030000000000000000800200040028000000000000000c000006000003000001d00000000000000011111000000000000000000000000000000f0e383818
  | 20 => 0x22008801100aa0000000000000030c0001860000c3000075c80001100440088055000000000000001860000c300006180003ae40000891222244aaaaa8000000000000c30c0c61818630c31e5d72713444011002201540000000000000061800030c0001860000eb90000
  | 21 => 0x22448888000000000000000000030c303186061800000000000001122444400000000000000000001861818c3030c00000000000000891000044a80000000000000000c30c0c00000030c31e4000000044811102241554000000000000061860030c0c01861800eb93880
  | 22 => 0xa2cc899916aaaaaffffffffffff30cf071860e38c33c7975c9c4d1122444489555550000000000001861818c3030c61863cbae4e268891222244a80000000000000000c30c0c61818630c31e4000000044891110000000000000000000061860630c0c300000000000000
  | 23 => 0xf6cdd99bb6afaaafffffffffffff9cf077ce0e3be73c797fc9c4d3962e4c5cb57d550000000000007c6781be3070df19e3cbfe4e26bdb37666edabeaabffffffffffffe73c1df3838ef9cf1e5ff27134e18383070c1e140000000000001f01e00f801c07c07800fc03880
  | 24 => 0x200000000000000000000000000000070000000000000000000000000040000000000000000000000000000000003c00000000000008000020300000000000000000000001c000000001c007e01ffbffb7ffdfff5ffffffffffffffffe3ffff1cfffff8ffffff89f
  | 25 => 0x810222000000000000000000000600180307040000000000000004080000206000000000000000003000c00000000c003f0000000020400001030000000000000000018006000000006001f80000000000004000111190000000000000000000000e0000000f0e383f18
  | 26 => 0x932266449505550000000000000630f8831f1c418c38680363b284081110206466600000000000003000c01838200c003f38f8fc702040888103233300000000000001800600c1c1006001f9c7c7e381020444080808880000000000000c0030060e08030000c0060704
  | 27 => 0x206082c1030a0f00000000000003003e01807780c00f807401ff01030416081850780000000000001801f00c03bc06007c03a00ff80800200040028000000000000000c000006000003000001d00000012644cc893b1bba0000000000000c61f1063e3883187fde3eff7d
  | 28 => 0x2244888912aaaaa00000000000030c3031860618c30c7975c9c4d1120444089055500000000000001861800c303006186003ae4e20088022004402a800000000000000c3000061800030c0001d72000052e54dca96b4bea0000000000006c67f1363ef89b19f0de86ffe5
  | 29 => 0x22648ac913aaafa00000000000030c3e31867798c30ff975c9ffd1132456400800280000000000001861f18c33bcc0001c000001d8089922b200000000000000000000c30f8c619de60000000000000044c8000227400000000000000006187c60000001861ff20000000
  | 30 => 0x2b7688895bf000000000000000036f3fb9860618dbcfff800000015bb0000adf80000000000000001b79fdc0000006de7ffc0000000ac02b005602bc00000000000000dbc0006de00036f0001d7f800056015802b015e000000000000006de00036f0001b78000ebfc000
  | 31 => 0x40810302040c0c0000000000000c00c0060078030030007801f8015bb5776adfd7ff8000000000001b79fdcdbfbee6de7fffafffffcaddabbb12541554000000000000dbcfee6dfdf70630e1a00d8eca56ed5dd800000000000000000006de7f736fefb80000000000000
  | 32 => 0x4c0130004000400000000000000c700006380000180000003000026089911302662200000000000063800c31c38218e00033cf81c1102040c000222320000000000003003001801e0000001e1c707e30800204040119190000000000001800000c00e0060000f0f383f18
  | 33 => 0x4c98000264c0000000000000000c70c1c00000031c307e000000026089911306666600000000000063800c31c38218e003f3cf8fc713044c88000000000000000000031c00618e1c100000000000000098200004c1800000000000000018e003000000063800fc0000000
  | 34 => 0x4c9933300000000000000000000c70c1c63878600000000000000264c9801326020000000000000063860e31c00018e183f001800013260000993000000000000000031c3070000000c70c1f8000000099300004c9800000000000000018e183800000063860fc0000000
  | 35 => 0xdc997332e4cdcccffffffffffffcf0c1c67878633c307e7bf1f8e264c9999326666600000000000063860e31c3c318e183f3cf8fc713264ccc101011100000000000031c30718e1e18060001800c0e089932666000000000000000000018e1838c70f0c00000000000000
  | 36 => 0x4c99333264ccccc000000000000c70c1c63878631c307e79f1f8e264c9998000000000000000000063860e31c3c30000000000000013260000993000000000000000031c3070000000c70c1f8000000099326664c9999980000000000018e1838c70f0c63860fcf3e3f1c
  | 37 => 0x6edc888a64c0000000000000000f7cf1f186061b1c307e000000026dd9bbb36ee6ee800000000000639e7e71cfcf38e79ff7cfbfdf536ecddd125415540000000000031cf3f38e7e790630e1a00d8eca9b326e64d999b980000000000018e7838c73f0c639e0fcf3eff1c
  | 38 => 0x7021c243810f050000000000000f800e07c07183e003807e003b03800e001c0078000000000000007c00003e00001f000003f000001c307060e183c280000000000003e03c01f00380f80f001f807100e14386870a1e0a0000000000001f019c0f80f307c06700fc00760
  | 39 => 0x7061c2c3830f0f0000000000000f803e07c07783e00f807e01ff03830e001c1878000000000000007c01f03e00001f007c03f000001c007080e003c300000000000003e00001f01c00f800001f807e00e0838107041e140000000000001f00600f800c07c01800fc03880
  | 40 => 0xf4e9d3d3a70f0f0fffffffffffff90fe47c87fa3e43f807e01ff03870e1e1c3878780000000000007c07f03e03fc1f01fc03f00ff81c3870f000400140000000000003e03f81f01fe00000e000000ec0e1c000070e00000000000000001f01fc00000007c07f000000000
  | 41 => 0x72e1cbc3970faf0000000000000f8cfe07c67f83e33f807fc9ff03932e565c9d7d7d0000000000007c61f1be33bcdf187fcbfe4ffe9e5cf9b9f2d7d7d4000000000003f8cfe3fc7df1fe33e1bf8dffcae1c387870e1e1e0000000000001f01fc0f80ff07c07f00fc03fe0
  | 42 => 0x72e5cbcb870f0f0000000000000f8cfe37c67f9be03f807e01ff03972e5e489d557d0000000000007c67f1be33fcc6187fcbae4ffe9cb9000044e80000000000000003e33f8c00000030c3fe40000000e5c397872e1f5e0000000000001f19fc0f8cff07c67f00ff93fe0
  | 43 => 0xffbbff77fd5ff55fffffffffffffffcfcffff9e7fff386fffe3b2ffc4fe89fe07f807ffffffffffffffe023ffc411fff8003fff0001fc07f00fe03fc00000000000003ffc001ffe000fff0001fff8000e5cb97972f5f5f4000000000001f19fc6f8cff37c67ff2ff93ffa
  | 44 => 0x7f01fc03f80ff00000000000000fff0007ff8003ffc0007ffe0003f80fe01fc07f800000000000007ff8003ffc001ffe0003fff0003ff37f66ffabfeabfffffffffffffffc1dffe38effff1e5ffff134ff83fb07fc1ff40000000000001fffe00fff1c07fff800ffff880
  | 45 => 0x7f41fc83f80ff00000000000000fff3007ff8603ffc0007ffe0003f99ff33fcaffaa8000000000007ff87c7fff8e3ffe1c37fff1d95fcc8000fe540000000000000003ffc3e2000000fff0e1a0000000fe43fc87f21fea0000000000001ffe1c0fffe307ff8700fffc760
  | 46 => 0x7f45fc8bf80ff00000000000000fff3037ff861bffc0007ffe0003fa2fe4424002800000000000007ff981bffc30c0c6000001b0001fd17f2200000000000000000003ffcc0dffe18600000000000000fe83f907f41ff40000000000001ffe600fff0c07ff9800ffff880
  | 47 => 0x7f11fe23f8cffcc000000000000fff0187fff043ffc07e7ffff8e3f880001fc600000000000000007ff80c0000001ffe03f00000001fd17f22feabfea8000000000003ffcc0dffe186fff31e5ffff134fe8bf917f01fe00000000000001ffe606fff0c37ff8000fffc000
  | 48 => 0x7f77fc03fbfff00000000000000fff3fbfff8003ffcffffffe0003fbb0001fdf80000000000000007ff9fdc000001ffe7ffc0000001fd87fb0fec3ffc0000000000003ffcf81fffde0fff3e01fffffc0fec00007f600000000000000001ffe7c00000007ff9f000000000
  | 49 => 0x7fe1ffc3ff0fff0000000000000ffffe07ffff83ffff807fffff03ff0ffe1fc87fa80000000000007ffff03ffffc1ffe1c03fff1d81ff80000ffc00000000000000003ffff80000000ffffe000000000feeffddff7ffffe000000000001ffe7f7fffefbfff9ffffffffff
  | 50 => 0x7ffe0003fff0000000000000000ffffff8000003ffffff80000003fff0001fff80000000000000007fffffc000001ffffffc0000003fffd444fffd4003ffffffffffffffffff920208ffffffe2800000fffc0007ffe0000000000000001ffffff0000007ffffff0000000
  | 51 => 0x7ffe888bfff0000000000000000ffffff986061bffffff80000003fff4445fff80000000000000007fffffcc3030dffffffc0000001fff8000fffc0000000000000003fffffe000000ffffffe0000000fffc4807ffe0a00000000000001ffffff0630007ffffff006c000
  | 52 => 0xffffffffbf37333fffffffffffffffffffffffffe7ff818e0e071ffffffff52028007ffffffffffffffffffffffff92180005000001fffffff00000000000000000003ffffffffffff00000000000000fffff917ffe0a00000000000001fffffffff0c37ffffff006c000
  | 53 => 0x7ffffffc0000000000000000000ffffffffffffc00000000000007fffffff76aaaaafffffffffffffffffffffffff9e79c3451b1d95fffffffa1414140000000000003ffffffffffffc80ce002800ec0fffffff892a0aaa000000000001ffffffffffff831870d006c765
  | 54 => 0x7ffffffc4800500000000000000ffffffffffffc18c00000360003ffffffe24002800000000000007fffffffffffe0c6000001b0001fffffff00400140000000000003ffffffffffff0000e000000ec0fffffff80000000000000000001ffffffffffff80000000000000
  | 55 => 0x3fffffffc3800000000000000007fffffffffffff01fc000000003fffffffbb555557ffffffffffffffffffffffffcf3ce1a28d8ecafffffff892a0aaa000000000001ffffffffffff831870d006c765
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x11004804000000a060000c300028500001808000000000000000005c00e0160180022fc00203e0008a7c000107c0000000000000000200000080000011400010000004410000080000000000000000000000042800000000000000050c50604101000
  | 1 => 0xe3871c38c3303d00f81e807c0f406b81da00f80000000000000000fc07e03e078007bfc002f7e001eefc000f6fc00000000000000007e03f01f03c003dfe0017bf000f77e0007b7e00000000000000003200900c000001cac00098600072a80003410
  | 2 => 0x79c3ae1e61981ed07c0f463e07b43dc0edc07c0000000000000003ae1c70eb0cc0f517e07b01f03d45be076883e0000000000000001c70e3c7986607a01f03d00fd1ed0f743b501f
  | 3 => 0x4102081000001800600c00300600600180008000000000000000000000000000000000000000000000000000000000000000000000001fff000ffc000001ffefff00000017dfd7fe00000000000000000000000000000000000000000000000000000
  | 4 => 0x5082801421404c24d026161013093040a243200000000000000002841400a10a0261268130b08098498205121900000000000000000c9264932535461c68630e0e31871a0618381c60000000000000001c70e387186607a01f03d00f81e80d703b401f
  | 5 => 0x5182841461404c2ed02616d0130bb140a25b200000000000000002841401a30a0261268130b081d85d8a15125900000000000000001420a005085013093409858404c24c102890c80000000000000000b555a2ad5ae69ce9b34e7c29a73a61f14fc64f
  | 6 => 0x5082801421404c24d026161013093040a243200000000000000002841400a10a0261268130b08098498205121900000000000000001420000d58001309340001000edaecd08202800000000000000000a105002842809849a04c2c2026126081448640
  | 7 => 0x5ebaf1d7ad734ff4dfa7fe17d3fd36f8bfe32f8000000000000002f01780bc0b827f84013fd0809fe11005ff0900000000000000001464a1251850130bb58985b4c4c2ed502896ca0000000000000000a105006ac2809849a04c2c2076d76685549640
  | 8 => 0x859424a16000a18e5650c4c328639746181a08000000000000000479e3af1e619d1ed07e8f463f47b43df0edc07c00000000000000214509285000286281943030ca18a1c18606020000000000000001020808408001401400a001805005020c003000
  | 9 => 0x851424a14000a18a0650c0c328628706181808000000000000000428a1240000050c50328606180000202080804000000000000000214509285000286281943030ca18a1c18606020000000000000001020808408001401400a001805005020c003000
  | 10 => 0xc59000316000e58e5600040039639742080a000000000000000006acb525ab0a076d76b3b6b699db5dba35d2d9400000000000000023cf1d78f30ce8f683f47a31fa3da1ef876e03e0000000000000010b284942c001431caca1898650c72e8c303410
  | 11 => 0xd18684346140ec2ed07616d03b0bb146a25b2000000000000000066db32d9b49173c72f39e3639cf1cbf34f8d870000000000000003165892c58403963959cb1b0ce58e5d1a686c200000000000000018b2c49000001cb1cace58d8600000808202010
  | 12 => 0xd596a4b56140edaed676d6d33b6bb746ba5b280000000000000006acb5240000076d76b3b6b69800002020808040000000000000003564000d58003b6bb58001000edaedd08202800000000000000001a80d406a0281db4100eda42076d0440d748240
  | 13 => 0xfffffffffffffff2e797bcb9ebf13d12f89e92fc4f44eb95da4dffffffffffffffff9534ada54f5f892894c49496624a245ca2d26bfffffffffffffffc810428204a304004802004a010012005001340000000000000001bf7debefdae7dffdbfeffdaff7ff6ffd7ff65f
  | 14 => 0xfffffffffffffff7aebdb5ebfff5e75f9af3f3cd79d78f9e7e7f7fffffffffffffffb861c50e19e62e12f8170b9c0b84bc20f123f83ffffffffffffffdc10e28704f31708680b84ce05c21a0078917c1ffffffffffffffe54d2b6953d7e24a253125259892891728b49af
  | 15 => 0xfffffffffffffff7a6bdb5e9fff5e71a9af3b3cd79c68b9e7e5f7fffffffffffffffbd21ed0f49fe2f38d0179d9c0bce3400f3f2f83ffffffffffffffdea0f407a8fc179d340bcf8405e74c1079f8c81ffffffffffffffef407a03d07e0bce1005e74202f384003cfc240
  | 16 => 0xfffffffffffffff70c38a1c33cc5c25f02e173817097841e247f07ffffffffffffffb861c50e19e62e12f8170b9c0b84bc20f123f83ffffffffffffffdebaf6d7afffd79d7e6bcfcf35e75e3e79f9fdfffffffffffffffef5d7b6bd7ffebcebf35e7e79af3af1f3cfcfef
  | 17 => 0xfffffffffffffff8d346d800000a38a0e51c1c7000004041010087ffffffffffffffbf7dfdefdfffaffaffd7ff9febfebf7cfff3fffffffffffffffffdebaf6d7afffd79d7e6bcfcf35e75e3e79f9fdfffffffffffffffef5d7b6bd7ffebcebf35e7e79af3af1f3cfcfef
  | 18 => 0xfffffffffffffffaf7d7fca9ebfb3db2fd9e9efc4944cbd55b4dffffffffffffffffc69a36d1a51551c50728e0e3947143d38e8e473ffffffffffffffe34d1b60828aa8e283947071c02001294545239fffffffffffffff1a68db00041147141ca3838e0000080a202910
  | 19 => 0xfffffffffffffffa1450e28528cb00b205801e82c02c907401cd07ffffffffffffffd0a2870409465805902c00f402002402a00a683ffffffffffffffe811428a04a32c004816004a0b001201d001341fffffffffffffff5efaffd7bd7f67b65fb3d3dfd9ed9f7ebb79bf
  | 20 => 0xfffffffffffffffae6d7b6b9ebfb3d129d9e92cecf44abf5da4d7fffffffffffffffd722bd15c95e59e8902cf494167a2503aed2683ffffffffffffffebc55d2af0ac2cf681967a30cb3da1c1d76e021fffffffffffffff5c0ae057056167a000b3d00059e8040ebb4000
  | 21 => 0xfffffffffffffffaf7d7fc8128cb3db2fd9e9efc4004c055014d87ffffffffffffffd7bebfe0000059ed97ecf4f7e00002020808043ffffffffffffffebde000af7002cf6cbe000000b3db3ee8202001fffffffffffffff5e8afc57a57967b640b3d3d059ed960ebb79a0
  | 22 => 0xfffffffffffffffaf7d7febdebfb3db2fd9e9efecf6cfbf5dbcdffffffffffffffffd7bebff5ef5fd9ed97ecf4f7f67b67dfaede6ffffffffffffffffebdf5ffaf7afecf6cbf67a7bfb3db3efd76f37ffffffffffffffff5efaff953d7f67b65fb3d3df8928997aab69bf
  | 23 => 0xfffffffffffffffaf7d7febdebfb3db2fd9e9efecf6cfbf5dbcdffffffffffffffffd7bebff5ef5fd9ed97ecf4f7f67b67dfaede6ffffffffffffffffe9554baa54a32c62c996307acb18b3c1d607361fffffffffffffff428a1c50a519601640b003d05805920e8039a0
  | 24 => 0xfffffffffffffffcdb66d800000e78e5e73c7c7000004041010087ffffffffffffffe6d80019b40073c72f0002001cf1cbf10405003fffffffffffffff061830c18c23903941c81f00e40e451e087e01fffffffffffffff5efaffd7bd7f67b65fb3d3dfd9ed9f7ebb79bf
  | 25 => 0xfffffffffffffffcdb66d800000e78e5e73c7c7000004041010087ffffffffffffffe6da36d9b51573c72f28e2e39cf1cbf38e8f473fffffffffffffff36c000cda0039e3978001000e78e5f88202801fffffffffffffff9b6cdb66d655cf1cbce78f8e73c72fcf3e3f1c
  | 26 => 0xfffffffffffffffffffffdebfffffffffffffffd79d7cfdf7f7ffffffffffffffffff7ffbffdffdffbefbffdf7f7fefbefffefdfefffffffffffffffff36d9b6cdacab9e3979cf1f1ce78e5f9e7c7e39fffffffffffffff9b6cdb245655cf1cbce78f8e230229cb2e2f1c
  | 27 => 0xffffffffffffffffbefdf7efffffe7ff9ff3ffcff9ff9ffe7fff7ffffffffffffffff8e3c71e39e67e17f83f0bfc1f85fca3f12ff83fffffffffffffffc01e00f00f03f08201f84840fc20801f890481fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 28 => 0xfffffffffffffffff7fffffdffffffbaffffbfffffeefbffffdfffffffffffffffffffa3ff1fe9fe7ffdd03ffdfc1fff7583fffef83ffffffffffffffff81fc0fe0fc3ffc201ffe840fff0881fff8481ffffffffffffffff7dfbefdfffffcfff3fe7ff9ff3ff3ffcfffef
  | 29 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffee19e67fffffffffffeb84be22f92bfc3fffffffffffffffffffff000003ffffffffffff00001010404021ffffffffffffffffff0007ff801ffffff0008007ffffff4101400
  | 30 => 0xffffffffffffffffffd7ffffebfffffffd9edefffffffff5dbedfffffffffffffffffffc001ffe007fffffc002001ffffffd0405003ffffffffffffffff9bfedfe7fffffc6a7ffecf3fff1aaffff97dfffffffffffffffffc0fe07f07e1ffe100fff4207ff8440fffc240
  | 31 => 0xfffffffffffffffc1860c306308e40e507207c039039147821f807ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7affffffffffffffff5e75f3f7dfdffffffffffffffffffffffff800001ffffffffffff80000808202010
  | 32 => 0xfffffffffffffffcd366d920b2ae78a0e73c3c7118004a597158e7ffffffffffffffe6533499959573c22c39e3821cf08973cf83c33fffffffffffffff36d9b6cdacab9e3979cf1f1ce78e5f9e7c7e39fffffffffffffff9b6cdb66d655cf1cbce78f8e73c72fcf3e3f1c
  | 33 => 0xfffffffffffffffcdb000336800e78e5e00040039e397e2080a007ffffffffffffffe6db36d9b59573c72f39e3e39cf1cbf3cf8fc73fffffffffffffff36d9b60000039e3979cf1f1c00001010404021fffffffffffffff9b600066d001cf1cbc00080073c72fc4101400
  | 34 => 0xfffffffffffffffcdb66d800000e78e5e73c7c7000004041010087ffffffffffffffe6db36d9b59573c72f39e3e39cf1cbf3cf8fc73fffffffffffffff36d1b6cda8ab9e397947171ce78e5f9c747a39fffffffffffffff9b68db66d411cf1cbca38b8e73c72fce303d10
  | 35 => 0xfffffffffffffffcdb66db36b2ae78e5e73c7c739e397e79f1f8e7ffffffffffffffe6db36d9b59573c72f39e3e39cf1cbf3cf8fc73fffffffffffffff36d9b648acab9e3979cf1f1c460453965c5e39fffffffffffffff9b6cdb041455cf1cbce78f8e0100094a2a291c
  | 36 => 0xfffffffffffffffefff7ffbffbff7df7ffbefeffdf7dfffdfbfdfffffffffffffffff7ffbfe54f5ffbefbffdf7f7e24a265eaada6fffffffffffffffffbfe56deffaffdf7dfe24b4b3f7df7fed36bb5ffffffffffffffffdbeedf76f75def1efcf78fde7bc7bfcfbe3fbc
  | 37 => 0xfffffffffffffffeffd7ffbfebff7df7fd9edeffdf7dfff5dbedffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7affffffffffffffff5e75f3f7dfdffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 38 => 0xffffffffffffffff0c78a3c33ccfc25f07e17383f097847e247f07fffffffffffffff823c51e09e67e10d03f099c1f843403f122f83fffffffffffffffc41e10f10f03f0aa01f84b40fc2a841f896481fffffffffffffffe10f00784781f849a0fc2c207e12608fc48640
  | 39 => 0xffffffffffffffff1c78e3c73ccfc2ff07e17f83f0bf947e25ff07fffffffffffffff8e3c01e39e07e17f83f0b081f85fca3f125903fffffffffffffffc61e30f18f23f0bb41f85f40fc2ec51f897e81fffffffffffffffe28f1c78a799f85740fc27f07e15d20fc4bbe0
  | 40 => 0xffffffffffffffff1c78e3c73ccfc2ff07e17f83f0bf947e25ff07fffffffffffffff8e3c71e39e67e17f83f0bfc1f85fca3f12ff83fffffffffffffffc71e3870cf33f0bfc1f85fe05c25e117895fc1fffffffffffffffe3800078e001f85fe00008007e17f284001400
  | 41 => 0xfffffffffffffffffc7fe3ff3fcfffff07ffff83ffffb47fffff07ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbf7dfbfffff9ffe7fcfff3fe7fe7ff9fffdfffffffffffffffff7dfbefdfffffcfff3fe7ff9ff3ff3ffcfffef
  | 42 => 0xffffffffffffffffffffffeffffffffffffffffff9ffdfff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000fff003fffffe001000ffffffe8202801fffffffffffffffffdffefffffffffff3fffff9fffff7ffffffef
  | 43 => 0xffffffffffffffffe87f03fa3f0fff4d07ffe103ffd3247ffe3207ffffffffffffffff03f81fc1f87ff8403ffd081ffe1103fff0903ffffffffffffffff81fc0fe0fc3ffc201ffe840fff0881fff8481fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 44 => 0xffffffffffffffffe6ffb7f9ffffff1a9fffb3cfffc6abfffe5f7fffffffffffffffff23fd1fc9fe7ff8d03ffd9c1ffe3503fff2f83ffffffffffffffffc5fd2ff0fc3ffea19ffeb4cfffa9c1fffe4a1ffffffffffffffffe0fe87f87e1fff500fff5a07ffd460ffff240
  | 45 => 0xfffffffffffffffff47fe3f93fcfffba07ffbf83ffc6a07fff5f07ffffffffffffffff77fdbfdffffffafcffff9e7ffebd7ffff3fbfffffffffffffffffba000fef003ffd7e6001000fff5ebe8200801ffffffffffffffffd8ff47f67f9ffebe0fffe707ffaf48fffcfe0
  | 46 => 0xfffffffffffffffff7fffff93fcfffbaffffbfffffc6e07fff5f87ffffffffffffffffbfffef4ffffffdd7fffdffebce365efbfafffffffffffffffffffdffff704f33ffeebfffefff5c21b017c957e1ffffffffffffffffe8ffc7fa7f9fff740fff7f07ffdd60ffffbe0
  | 47 => 0xfffffffffffffffffb7fdbfebfafffede7fffd73fffb7e7ffffae7ffffffffffffffffd8001ff4007fff6f0002001fffdbf10405003ffffffffffffffffdffffff7fffffeebfffeffffffbbefffff7ffffffffffffffffffeffffff3ffffff75ffff7fffff8dd7fffebff
  | 48 => 0xffffffffffffffffffff03ffff0fffffffffe103fffffffffeb207fffffffffffffffffc001ffe007fffffc002001ffffffd0405003fffffffffffffffff1ff8ffcff3ffffc1ffffe0ffffed1fffffc1fffffffffffffffff80007fe001ffffe00008007ffff684101400
  | 49 => 0xfffffffffffffffffc7fe3ff3fcfffff07ffff83ffffb47fffff07ffffffffffffffffe3ff1fd9fe7ffff83ffffc1ffebd23fffbf83fffffffffffffffff0000ffc003ffffc0001000ffffed08202801fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 50 => 0xffffffffffffffffff95b7ffebfffffff892d2cfffffffb4daed7ffffffffffffffffffc851fff467fffffc402941ffffffda407683fffffffffffffffffe000fff003fffffe001000ffffffe8202801ffffffffffffffffff0007ff801ffffff0008007ffffff4101400
  | 51 => 0xffffffffffffffffffd7ffffebfffffffd9edefffffffff5dbedfffffffffffffffffffebfffff467fffffecf6f7ffffffffac0f6c3ffffffffffffffffff1b6fff8abffffff47171cfffffffc747a39ffffffffffffffffff7b6ffffffffffff5e7e79fffffff7dfdfef
  | 52 => 0xfffffffffffffffffffffcc94d5ffffffffffffc61c6c1c70f079fffffffffffffffffffffe000007fffffffffffe00002020808043fffffffffffffffffffff000003ffffffffffff00001010404021fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 53 => 0xfffffffffffffffffffffc8128cffffffffffffc4004c055014d87ffffffffffffffffffffea10a07fffffffffffe9849a225929943fffffffffffffffffffff508503ffffffffffff4c24d112c94ca1fffffffffffffffffffffa84281ffffffffffffa612688964a650
  | 54 => 0xfffffffffffffffffffffde9fffffffffffffffd79c6cbdf7f5fffffffffffffffffffffffef49fe7fffffffffffebce3602fbfafc3fffffffffffffffffffff70cf33ffffffffffff5c25f117c95fe1fffffffffffffffffffff953d7fffffffffffff8928997aab69bf
  | 55 => 0x7fffffffffffffffffffffe38007fffffffffffff85fea3080d043fffffffffffffffffffff7affffffffffffffff5e75f3f7dfdffffffffffffffffffffffffbd7fffffffffffffffaf3af9fbefefff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x87786e4b4adab976c4ad6e654b4b89587774a278654b4
  | 4, 0 => 0xbca2974a405c88e786e4b5bca2876b5a5ad95876e5a5c8ad8d6e4c5ad8e7a6e4b5a28e7a784b5adab8959405d1c8b8643b5adab895a405ad6e6765365ada26c65585ad9587774f5a2786765365ad92876e5a5b895875a3a5ada26658405ada2876c585ada27e654b5ada26b655a5c8b8958e775ada2654b405ada2877e4b5adab876c585c8ad6e694b5bca289594059587786e5a5c8a278694b5bca2895a405adab974a405adab876b5a5bcab895a405
  | 4, 1 => 0xadab895a3b5ad6e6b655a5b88b8777405bba2885a405ada26b654b5a2786b655a5d1c8b8693b5bca2876c585ad956e655a5ada26b625a5dcad876e4c5ada4918b7e5d1c8a7693f5d1c58e773f5a29578655a5d1c08e73405bca28a5a405ada26b65365
  | 5, 0 => 0xc8ada27d69366cfbcab8e5a406c88e7c786e366c8a2786958406a2958e7a785a6cfadab8e5a3b600bca2895a405c8a28b7869366ad8e7c7a6e366ada27a6958406c88e786e56366c8bca26958406c8b88e7775406ada28e7a58406ada28e7b58406d1ada4918e7e6ad8e7a6e56366ada267655a406ada268655a406a28e7c7a78366d1b3a4874a406ad8b87774f406b2a28b875a406c8b88e765a406d1c8ad6e64366d1c8a269503f6a28e7a7856366bcada2895a406c8ada2937e586ad8b875a402f6cfadab895a406d1c8ad6e6a366
  | 5, 1 => 0xa28b78655a406d8c8ad936e5a6bca2978e5a406c8b88e7756406ada48c875a406ada28b7e65366ada28b8777366c8ada26458406d1b88e7774406d1c8a27164366ada9a28e58406dec8ad8e77366adab895a58406c8ada29669586b3a28b877e366c8adab8e6c586d1c88e7772406ada287835a406bca28e895a406c8958e786e5a6ada2655a47406dcada26c655a6bda28b8753406d1ada26c65366bca2875a49406ada2897e58406c8ad6e6958406ad958e7a6e5a6ada28c877e366dcadab895a406c8ad8b6e69366d1b88e8777406
  | 5, 2 => 0xb0a28b875a406ada25a402c2b6c8bca2895a406dcc8b88e77406c8ad958e774f6d1ad876e69366ada2676540366baada28a5a406ada26b69655a6ada28d655a406c8ad928e6e5a6d1c8b36e69366d8c8ad6e69366d1a2877869366d0bca28e5a406c8ad968d6e5a6c8ad6e6967366ad8b6e655a406ada285845a406c8ada28158406c8b8958e5a3a6d1c8ad6e69366c8ada26c69586b3a28d875a406cdbca28e5a406d8c8a27869366cfbca28e59406c8ada28e6c586b3a48b875a406c8a2786967366bca287584a40600ada26b655a5
  | 5, 3 => 0xd1c8a269533c6c8ada26b69366ad6e67655a406c8ada26958406d1ad876e4a366d1ada26b655a6ada28e7d7a366cfbca2895a406aea28b875a406cebba28e5a406c8ad6e6956366c8ada26c685a6a28e7a7858406c8a27c7869366adab8e895a406ad8b87705a3a6ada2875a48406b8a28d875a406d1ad6e6965366a27867655a406adab875a49406bca28e7a58406d1c8c78e773f6c8a2786956366ada263625a406ada27e6765366d1c8ad6f69366d1a2786965366cfbca28e5540600adab895a405dcad96876e5a6c8adab6958406
  | 5, 4 => 0xc8ad6e6b695a6bca28d875a406dcbca2895a406dcc8ad8e6e4c6ada28d877e3668b87786e5a406ada48b877e366dcc8ad6e69366cfada26958406b3a28c875a406d1c8b87764406cdadab8e5a406cfadab8e59406c8a2786b695a6ad8b877e6e366adab87584a406d1c8b88e77366ada27a6b695a6dcc8a27869366adab978e5a406ada2876958406dcc8ad936e5a6d1c8a27969366d1cbada4937e6a28b877e78366d1c08e6d5a406c5baa28e5a406d1c8a28678366c88e786e58406ad8e7a6e58406ada26b67655a6c8ad7c6e69366
  | 5, 5 => 0xb88b875a403a6adab8e7a58406ada27e6b655a6ad8b876e5a366d1c8a2786a366d1cbad6e69366c8ada26b645a6d1c8a47869366c8baa28e54406cfadab8e55406ad9f8b875a406d1c8786e69366ad8d876e5a406d1cba27869366c8b88e8b77406b6a28b875a3f6ada26b655a406d1ad7a6e69366c8adab895a406bca2895a58406c8bca28e6c586ada28e7458406ada2696558406ada28e6558406ada2885a57406d9c8b88e77406d1a27a7869366ada296877e586d1c8b3a469406d1c8b8ac69406
  | 6, 0 => 0xc8b2a28e8b5a407d1ad8e877e6e367ada28e7a5640367c8ad8e705a563a7d1c8b3a48e7e367dcc8b7a28e5a407c8ada28e5840217d8c8ada48e7e367cfc8adab8e5a407dcc8ada2645a407cfbca28e5a58407d1c8786e695a407d1c8ada26440367d7c8ada2935a407c8ad8e8b5a402f7d7c8b2a28e5a407dcada9a28e5a407d1c8b38e7e6e367d1c8ada47e69367d9c8ad8e774f407d9c8b2a28e5a407d1c8b3a2695a407d8c8ad8e7e6e367c8b0a28e5a40267d1a28e877e78367d1cbb3a28e7e367d1ad7a6e695a407d8c8ada2695a407d8cbada28e7e367d1c8b8ad8e77407dcad8e876e5a407c8b88e8b5a403a7
  | 6, 1 => 0xdcc8ada2815a407d8b3a28e875a407d8ada28e5a40317d1c8ad8e7e6f367d8cbada48e5a407d1c8ad9f695a407d1c8a278695a367d1c8b88e77403a7c8bca28e5855407d1c8b88e5a4015700ada28e7a58406d1ad9e8e7a5a407c8aea28e7c5a407c8b7a28e5a58407dcc8b0a28e5a407d18e87786e5a40700d1c8b88e7740600ada267655a406ada28e7c7a40367d1ada48e877e367d1c2ada2695a407d1c8ad8e776e367d1c8b88e705a3a7d1c8ada2805a407c8adab8e7e58407d1c88e77714f407dbc8ada2945a407c8aea28e5a56407d1c8ada2695a3f7d1cbada28e77367d1c8b3a48e4a407c8ad8e8b774f407
  | 6, 2 => 0xc8bca28e5a49407c8ad8e7e6e56367d1c8b2a28e77407d8c8ad8e6e5a367d1ad9f8e875a407ada28e75745a407d1beada2695a407cfbcada28e5a407c8ada28e8c7e367ada26967655a407d1c8ad6e645a407c8a28e7e7c78367d6c8b3a28e5a407d1ccb6a28e5a3f7d1b6a28e875a3f7a28e7a785a56407d1c8ad6e695a367d9ada28e7a5a407ada28e7e7c7a367d1c8ad8e6e5a367d7c8ada28e7e367c8a28e7e7856367d6c8ada2695a407dcada28e5a40197d9c8ada28e7e367dcc8ada2937e367d1c8ad8e6e5a457d1b3a28e5a40317d1cbb3a48e5a407ada28e875a57407ada28e7e7a56367d0baada28e5a407
  | 6, 3 => 0xd8c8ad8e5a402f7d1c8ada28e362a7dcc8ada4935a407d9c8ada28e77367d1c8ada58e5a3a7ad8e7c7a6e5a407d8c8b8a28e5a407c8b3a28e8b7e367d1c8a2937e78367d1ad8e876e5a367c88e786e5a56407d1c8ada27869367d1c8ada08e77367d9c8ad8e6e5a407d7cbada28e5a407c8ad8e7e7c6e367c8ada28e835a407dcc8aea28e5a407c8ada48e7e56367c8ada27e6958407d1c8ad8e5a402f7d1ada2937e7a367d1c8b8a2695a407ad8e7a6e5a56407d1c8ad8e7f77367dcc8ad8e705a3a7d1c8ada27764367ada28e5a5840197c8bda28e8b53407a28e7c7a785a407d1c8b38e6e5a367ada28e5a4032317
  | 6, 4 => 0xc8ada28e7758407d1c8ada4937e367d1c8a28e7771367c8ada286855a407d1aea28e7a5a407c8b6a28e5a563f7d2c8ada38e5a407c8ada48e8c5a407ada28e5a5640317d8c8b2a28e5a407c8ada28e8b77367d1ad8e875a402f7d1c8ad8e6f5a367dcc8a28e7e78367dcc8ada26958407d2c8ada28f5a407d1c8ada2695f407c2ada28e5a56407ada28e877e58407c8ad8e77754f407d1c8aea28e7e367d1c8ad937e6e367d1c8a28e7e79367d1ada264625a40700cfbca28e5a406dcada28e7e7a367d1b88e875a403a7c88e7c786e5a407d2c9ada28e5a407d1c8b38e5a402f7d2c8aea28e5a407c8ada48e7e7c367
  | 6, 5 => 0xd1c8b3a48e7e407d8c8ada2937e5a7c8ad8e6e5a56367d1c8ada28e7e38700d1c8ad6e69366c8b3a28e8d5a407d8c8ada26940367dcc8b8a18e5a407dcad8e7a6e5a407c8ad9f8e7c5a407c8b3a48e8b5a407c8ada2696740367d9c8ada2645a407d8c8b3a2935a407c8bca28e584a407d7c8ada2905a407d1ad8e87774f407d1b2a28e875a407d1ad8e5a40312f7dcc8ad8e7e6e367d1ada267655a407adab8e875a58407cfada28e7e58407dccbada28e7e367c8ad8e5a40322f7dccfadab8e5a407c8ad9f8e5a56407c2ada28e7c5a40700d1c8a27869366dca28e7a785a407d1c8ada2693c367c8bcbaa28e5a407
  | 6, 6 => 0xc8ada28e7a58407d8c8ada27e69367d1cba28e7e78367c8ad8e5a56402f7c8bba28e5a57407d1c8b3a28e7e367dbc8b3a28e5a407d1ad8e7e7a6e367c8adaaa28e58407c8ada27e6967367ada27c69655a407d1c8a271645a407d1c8ada26e69367dac8b8a28e5a407c8b88e5a56403a7d1c8a28e7869367d1c0ad8e6e5a407c8ad8e7c6e5a367c8ada2695a58407d1ada2935a40317cfadab8e5a58407dcc88e786e5a407d1c8b3a25a402d7ada28e745a56407ada269655a56407d1a28e7e7a78367d8c8ada25a402d7d6c8b8a28e5a407d1c8b3a26940367d2c8ada2695a407d1c8ae8e6e5a407dcc8ada48e7e367
  | 6, 7 => 0xc8b2a28e5a56407dcc8ad968e6e5a7c8b9ada28e5a407d1bda28e8753407d1c8a48e7e78367dcc8ad9f8e5a407d1c8ada25a402e7c8adab8e5855407dbccada28e5a407d1ad8e77744f407d8c8b3a28e7e367c8b0a28e8b5a407c8c7baa28e5a407d18e7a786e5a407d1ada25a40312d7d1a28e5a4031307c8a27869675a407d1c8ad936e5a367dcc8b6a28e5a3f7d1ada48e7e7a367dcb3a28e875a407d1c8ad8e6e69367dcada28e5a40317d1b3a28e7a5a407c8ada25a40322d7dccbada48e5a407c8a28e5a4032307d1c88e7e786e367d1c8b3a27e69367d8ada28e7a5a407dcc2ada28e5a407ada27a69675a407
  | 6, 8 => 0xd1c8b3a28e77367dcc8ad8e5a40167d1c8ada25a40237d1c8ada26953407d1c8ad9f8e7e367dcada28e745a407d8c8ada28e77367dcada269655a407d1c8ad935a402f7d1ada2696540367dcc8ad8e6e5a367d1c8b38e6e5a407d9c8ad8e705a3a7c8ada28e7775367dcada28e655a407c8ada2865a56407d1b3a28e877e367dbc8b6a28e5a3f7d1ada28e7e36317d1cbada48e7e367d8c8ad8e6e5a407c8ad6e69675a407d1ada28e7a5a3f7d1c8b88e774f407d1cab2a28e5a407d8ada28e877e367d1c8ada2643a367c8ada25a402d2c7d1c2ada28e7e367d1c8ada68e4f407d1cbad8e7e6e367c8ad8e77564f407
  | 6, 9 => 0xcfc8bca28e5a407d1ad8e7a6e5a367d1c8ad8e6e4a36700c8ada26958406d1c8ad5a402f2d7c8ad8e5a5840167d1c88e5a40302f7c8aea28e8b5a407d1c2ad8e6e5a407d1ada27e6965367d8c8b3a48e5a407dcc8ad8e5a402f7d1c8ad8e5a40177d6ada28e7a5a407c8ada27c6940367d1ada28e7e65367d1c8ad8e6e5a3f7d1ada28e8777367c8ad8e8b705a3a7d1c8b2a2935a407c8ada28e5a48407c8b8a28e8d5a407d6c8ada28e7e367dcc8b88e5a403a7d1ad9f8e7a5a407c8ada25a56402d7d1a28e7a785a367c8adab8e5a49407c8ada2867c5a407c8ada2695640367d8cbb3a28e5a407ceada28e5a57407
  | 6, 10 => 0xd1c8bda88e53407c8a278695a56407ada28e7e7a58407d9c8ada2695a407dcb8a28e875a407d1b8a28e7a5a407d1c8b08e5a403a7d6c8ad8e6e5a407c8b3a28e7e56367c8ada27e7c69367c8bca28e7e58407d1c8ad8e7e362f7ada28e8b7e7a367c8ada264635a407dcc8bcab8e5a407ada27a695a5640700cfadab8e5a406ada27e67655a407d1a27869655a407d1b3a48e875a407d1ada48e5a40317dcc8ad8e774f407dcc8b2a28e5a407d1c8b8a28e7e367c8b8a28e5a58407d8ada48e875a407d1c88e786e5a367d1a28e78655a407c8ada275645a407c8ada27e6956367c8bda28e5653407d1c8ad9c8e77407
  | 6, 11 => 0xd1cbad8e5a402f7c8ad8e7e6e58407d1c8a25a40302d7d1c8aea28f5a407d1c8b88e6e5a407c8ada28e7756367c8ad8e8b7e6e367d1c8b6a2945a3f7dcc8ada25a402d7c8adab8e584a407c8ad6e695a56407d1c8ad9d695a407d1ada28e7774367c8bcab8e5a58407dcc8ada26940367d1c8b2a28e7e367d7c8b3a28e5a407c8a27c78695a407d1c9aea28e5a407c8ada28e6958407d9c8b3a28e5a407a28e8b7a785a407c8b3a28e7e7c367d1ad8e746e5a407d1ad6e69655a407dcc8b3a2935a407c8a28e7e7858407ada27c7a695a407dcc8ada2865a407d1ad8e6e655a407c8a28e8b7e78367d1cbad8e6e5a367
  | 6, 12 => 0xd1c8b88e5a3a367d2c8ada28e7e367dcada27a695a407d8c8ada2935a3a7d1ada27a6940367ada28e8d7a5a407c8ada2968e7e587d1cbb2a28e5a407d1c8ada27e362d7c8b3a48e5a56407dcc8ada27e69367c8bca28e8d5a407d1ada25a402d2b7d1c8ada38f5a407dcc8bda28e53407c8ada28e8d7e367c88e8b786e5a407d1ada2867a5a407d1b0a28e875a407dcc8adaa8e4f407c8ada48e8b7e367d1c8b3a2937e367c8ad7c6e695a407d1c9ada38e5a407d1c8b5a28e5a3f7dcada28e7a58407d8c8ada2937e367c8b3a28e8c5a407ad8e8b7a6e5a407d1c8ada2867e367d1c8aea38e5a407c8a28e75715a407
  | 6, 13 => 0xd1c8b3a4935a407dcc8ad6e695a407dcbca28e875a407d8c8ada4935a407d1ada27e7a69367d1ad8e87705a3a7d1c8ad6e6940367d9ada28e745a407d1cbada25a402d7c8ad9f8e8b5a407c8ad8e8d6e5a407d1cbada26940367dcada28e877e367ada28e7a5a58407d2c8a28e785a407c8bab6a28e5a407c8b6a28e8b5a3f7ada28e8b5a40317d1c8ad866e5a407d1c8b88e775a407c8ada2645a56407d3c8ada2695a407d2ada28e7a5a407d1c8ada2693a367dcc8a278695a407c2ada28e8b5a407d1ada286845a407d1ada274645a407d1c8ada29377367d1c8a2786940367dcc8b3a28e7e367d1c8aea2695a407
  | 6, 14 => 0xd1c8ad7e6e69367c8ada269685a407bca28e875a58407d1a28e74715a407d1cbada27e69367d1c8ad8e7e6e367c8ada28e7757407c8ad8e6e5a58407d1c8ad77644f407dccfbca28e5a407ada28e8b745a407d8c8a28e7e78367d1c8b2a2905a407d7c8b8a28e5a407d7caada28e5a407d1a27a78695a407c8ad8e8b6e5a367d1c8ada45a402d7baada28e875a407d1c8a28e825a3f7d1b3a28e7e7a367c8b0a28e5a56407d2c8ad8e6e5a407dccbb3a28e5a407d1c8ada46940367d8ada28e7e7a367d9c8b88e5a403a7d1c8ad8e774f367d1c8a27e7869367d1aea28e875a407dcc8ada28e77367d1c8b3a28e77407
  | 6, 15 => 0xdcc8b3a48e5a407d1c8ada28e773f7
  | 7, 0 => 0xdcc8b8a28e5a4f408d1c8a28e786e5a408d1c8ada2695a40118d1c8ada28e5a400b8dcc8ada28e775a408d1c8ada28e5a4020800c8ada28e5a5740700d9c8a28e5a40067d1c8ada28e7740368d1c8ad8e5a4f3a36800d8c8b3a28e5a407d1ada27e7a695a408dbc8ada28e5a403f8d1c8ada28e5a52408d1ada28e7a6e5a408dcc8ada28e5a3a368dcc8ada28e5a401a8d1c8b3a28e5a403a8dcc8c4ada28e5a408d1c8b3a28e5a401b8d8c8ada28e5a403a8d1c8ada28e5a401d8d8c8ada28e5a401b800d1c88e786e5a407d1c8ada28e7e6e36800d1c8ada48e7e367d1c8ada28e705a368c8ada28e7e5a58408d1c8ad8e6e5a400c8d1c8ada2695a403a8d7c8ada28e5a4035800d1ad8e7a6e5a407
  | 7, 1 => 0xd6c8ad8e401b07700d1c8ad8e6e5a367d1c8ada28e5a403e8d1c8ada29f8e5a408d1c8ada28e7e53408d1c8ada28e7e36278c8ada28e5a5840278d1c8ada28e5a40348d7c8ada28e5a4f408dcc8bdb6a28e5a408d1c8ada28e705a358d1c8ada2695a40368dcc8c6ada28e5a408d9c8ad8e5a4f403a8d1c8ada2988e5a408d1c4ada28e7a5a40800d1c8ad9f8e5a407d1c8ad7e6e695a408dcc8ada48e5a40368d1c8b8ad8e5a403a800c8ada28e401b007d1c8ada28e5a3f3a8d1c8c4ada28e7e36800d1c8b6a28e5a3f700d1ada28e5a40317d6c8ada28e5a4015800d1c2ada28e5a407c8ada28e5a57403a8d1c8ad8e6e5a40108d6c8b6ada28e5a408d1c8ad8e775a4f408d1c8a27e78695a408
  | 7, 2 => 0xd8c8ada28e5a27700d1c8ada269401b7d8c8b3a28e5a4036800d1c8ad8e5a40377d1c8ada27e695a368d1c8ada28e6e5a368d1ada28e745a403a8d1c8ada28e5a40148d1c8ada28e5a400e8d1c8bda28e5a5340800d1c8b88e5a403a700d1c8ad8e271b077d1bdada28e7a5a40800d1c8ad8e7e3607700c8ad8e5a584007700d5c8ada28e401b7d1c8ada28e5a4d408d1c8c4ad8e6e5a40800d1c8ada2695a277dcc8ada28e5a401c8d1c8ada28e7740358d1c8bdada28e7e36800d1ada28e745a407c8bdada28e5a58408d1c8ada28e7e5a458dbc8bdada28e5a40800d1ada269655a407d6c8ada28e5a403a8d1ada28e7a5a40278dcc8adaaa28e5a408d6c8ada28e5a40138dcc8ada29c8e5a408
  | 7, 3 => 0xdcc8ada28e5a40158d1c3ada28e7a5a408dcc8b4ada28e5a408d6c8ada28e5a4540800d1c8ad8e774f40700d1c8b2a28e5a407dcc8ada28e5a40088d9c8ada28e7e5a408d1c8ada28e5a402f800c8adab8e5a58407d1c8b3a29a8e5a408d1c8ad8e705a4f3a8d1c8bdad8e6e5a408d1c8ada28e5a42408d1ada28e5a4036318c8ada28e5a58401c800d1c8b3a28e401b7d1c8ad8e6e5a40278d1c8b3a28e7e5a368d1c8b8a28e5a401b8d1c8ada28e605a40800d8c8ada28e401b7c8ada2a18e5a58408d8c8ada28e7e5a36800d1c8ad8e5a402f7d1c8ada29a8e5a408d1c8ada269615a40800d1c8b3a28e5a27700c8ada28e7e5840700d1ad8e7a5a4007700c8a28e5a4006007d1c8ad8e776e5a408
  | 7, 4 => 0xdcc8ada2695a40700d6c8ada28e5a27700d1c8ada26940367d1c8b3a28e5a4033800dcc8ad8e5a2707700d8c8a28e5a40067d1c8b6ada28e7e368c8b6ada28e5a58408d8c8ada28e5a40338d1c8ada277645a408d4c8ada28e5a40138d4c8ada28e5a401b8d1c8ad8e705a403a800d1c88e401b07067d1c8aea28e5a400c8dcc8ada28e7e4036800d1c8a2695a4006700d1c8ada2865a40700d1c8ada28e360c7d1c8ada28e5a40228d1c8ada28e5a403d800d1c88e5a2707067d1c8ad8e774f403a8d1c8b2a28e5a403a8d1c8ada28e775a368d6c8ada28e5a40368d1c8b3a28e5a40358d1c8ad8e5a4f40158dcc8b3ada28e5a408d1c8b0a28e5a40248d1c8bfada2695a408d8c8ada28e5a40358
  | 7, 5 => 0xdcc8a28e7e785a408c8ada28e5a58403a8d1c8b6ad8e6e5a408d8c8ada28e5a4f408d1ada28e5a4033318d1c8ada28e7e361b8c8ada28e5a58401b8d1c8a28e7e784036800d1c8b8a28e5a277d1c8aea28e7e5a408d1c8ada28e5d5a40800d1c8ada27e6936700d1c8bda28e53407d9c8ada28e5a40278dcada28e7e7a5a408d1c8b8a28e5a403e800d1c8a28e5a40057d1c8ada2695a4f408d1ada28e7e7a40368d1c8ad8e5a40362f800dcc8b3a28e5a407d1c8b3a28e5a53408d9c8ada28e775a408d1c8b8a28e5a40368d1c8ada38e5a400c8dcc8ada28e5a4013800dcc8ad8e401b077d9c8ada28e5a3a368d1b6ada28e7a5a408d1c8b3ada28e7e368d1c8ada28e5a400f800d1c8ada25a402d7
  | 7, 6 => 0xd1c8ad6e695a407d1c8ada48e7e40368d1c8ada28e5a40108d1c8b8a28e5a4035800c8ada28e5a401c7dcc8b8ada28e5a408d1c8ada28e5a40288d1c8ad9b8e5a4f40800d6c8a28e5a40067dcc8ada28e5a45408dcc8ada29b8e5a408dcc8ad8e7e6e5a408d1c8b3ada48e5a40800dcc88e5a4007067d1c8ad8e7e6e40368dcc8ada28e5f5a40800d1c8ad8e5a4010700d1c8a278695a407d1ada28e7a5a403a800d1c8b3a28e7e367d1ada28e7a5a401b800d1c8b8a28e401b7d1c8a28e77715a408d1c8ada2695a400c800d8c8ada28e7e367d1c8b2a28e5a40368d1c8b3a28e5a4f40800d1ada27a695a407d9c8bdada28e5a408d6c8afada28e5a408d1c8b0a28e5a40278d1c8ada28e7e3a368
  | 7, 7 => 0xd1ada28e7a5a4036800d1c8ada28e7e337dcc8ada28e7e5a368d1c8ada28e5a4039800d1c8b3a48e5a407d1c8b3a28e7e5a408d6c8ada28e5a4f40800d1c8a28e5a40027d1c8ad8e5a40332f8d1c8b2a28e5a4035800d8c8ada48e5a407d1c8ada28e5a44408d1ad8e7e7a6e5a408d8c8ada28e7e5a40800d1ada28e5a400d7dcc8ada18e5a4f408d1c8ada28e5a40188d1c8ada28e5e5a408dcc8b3a28e5a40368d1c8ada26e695a408d1c8ada28e773a368dcc8bca28e5a5840800d4c8ada28e401b7dcc8b1ada28e5a408dcc8ada28e5a40038d1c8ad8e6e5a403a8d1c8ad8e6e5a401b8dcc8baada28e5a408d1a28e7e7a785a408d1c8ada25a40362d800d1c8ada28e77367d1c8ad8e5a403a248
  | 7, 8 => 0xd1c8ad8e6e5a40368d8c8ada28e5a3a368d1c8ada28e5a40258d1c8ada2645a403a8d1c2ada28e7e5a408d1c8a28e5a401f1e800c8ada28e58401b7dcc8afada28e5a40800d1ada28e7a5a277d1c8b8a28e5a401f8d1c8ada28e7e5a3f8d1c8b88e5a4f403a8dcc8ada28e5a40358d1c8c4ada2695a40800c8ad8e5a400700700d1c8ada2645a407d1c8bdada28e77408d1c8ada28e5a3613800c8ada28e5a58277dcc8ada28e5a40298d9c8b4ada28e5a408d1c8ada88e5a53408d1c8b3a28e5a403f8c8bdbaada28e5a408d9c8b6ada28e5a408d1c8ada28e5a453a8d1c8ada28e5a45138d1c8b8a28e705a40800dcc8b8a28e5a407d1c8b6a28e5a403f800d6c8ada28e271b7d1c88e7e786e5a408
  | 7, 9 => 0xd1c8ada28e4036218d1c8ad8e7e6e5a368d8c8ada48e5a4036800d1c8ad695a40077dcc8ada28e705a408d1c8ada28e5a5140800d6c8a28e401b067dcc8ada28e5a53408d1c8ada28e5a43408d1c8b3a28e5a40278d1c8b2a28e5a4f40800d1c8ad8e6e5a277d6c8ada28e7e5a408dcc8bcada28e5a408d8c8ada28e5a40278d1c8bdada2695a408d7c8ada28e5a403a8d1c8ada28e7e36358d1c8ada28e5f40218d1c8ada25a40332d8d1c8a28e5a4033308d9c8ada28e5a401b800d1c8b0a28e5a407d1c8ad9f8e7e5a408d1c8a28e7e785a368d1c8ada2695a40278dcc8ada28e5a40338d1c8ada28e5a41408ddc8ada28e5a401b8d1c8b3a28e5a3a36800d1ada28e7a401b7d1ada28e7e7a5a368
  | 7, 10 => 0xdcc8bca28e5a40700d1c8ad8e705a3a7ddc8ada28e5a4540800dcc8ada28e271b700dcc8ada28e7e367d1c8b8a28e7e5a408d1c8ada28e5a400a8d1c8b6a29c8e5a408d1c8ada28e5a40128d1c8ada28e5a4640800d1a28e7a5a40067c8bcada28e5a58408d1c8ada5a28e5a408dcc8ada28e5a401f8dcc8ad8e5a4f403a8d1c8ada48e7e5a36800d1c8b38e5a40077d1c8ada28e5b5a40800d1c8a28e271b06700d8c8ad8e5a4007700d1c8a28e7e3606700c8a28e5a5840067d1c8ada2998e5a408d1c8ada28e7e36338dcc8ada28e5a40218d1ada27e69655a408d1c8ada28e5c5a408d1c8ad9c8e5a403a8d1c8b3a48e5a4036800d1c8a28e5a40047d8c8bdada28e5a40800d1c8ad8e6e401b7
  | 7, 11 => 0xd1c8a28e7e7836700ddc8ada28e401b7d1c8ada2867e5a40800d9c8ada28e5a277d1c8ad8e706e5a40800dcc8ad8e6e5a407d1c8ada6a28e5a408d1c8ada28e7e360c8d6c8bdada28e5a408d1c8b6ada2695a40800d1ada28e7e7a367d1c8ada28e5a40098d1c8ada48e5a40338dcc8ada28e7e58408d1c8ada28e7e5f408d5c8ada28e5a4015800c8bca28e5a58407d1ada28e7a5a4f408d1ada28e77745a408d2c8ada28e5a400c8d6c8ada28e5a4027800d1c88e6e5a40067dcc8ada28e5a4e408d7c8ada28e5a40368d1c8ada28e7e4f368c8ada28e5a584f40800c8baada28e5a407d9c8ada28e5a4036800d1c8aea28e5a407dcc8ada28e5a400c800dcada28e7a5a407dcc8ada28e5a40018
  | 7, 12 => 0xd1c8ada2695a401b8d9c8ada28e5a40358d1c8b3a28e7e40368d2c8ada28e7e5a408dcc8ada28e5a403f8d5c8ada28e5a401b800d1c8ad8e7e6e367d9c8ada28e5a40298d8c8ada28e7e40368d1c8c1ad8e6e5a408d1c8ad8e6e5a4f40800d1c8ada25a4011700dcc8a28e401b067dcc8ada27e695a408d1c8a28e785a400c8d1c8b8a28e5a40278dcc8ada28e6e5a408dcc8adab8e5a58408d8c8b3ada28e5a408d1c8ada27e694036800d1a28e7a785a407dcc8ada28e5a4024800d9c8ada28e401b700d1c8b0a28e5a277c8ada28e5a584e40800dcc8a28e5a27067d1ada28e7a5a400c8d8c8b6ada28e5a40800d6c8ad8e5a40077
  | 8, 0 => 0xd1c8ada28e5a403a36900d1c8ada28e5a40038d1c8ada28e5a40361b900d1c8ada28e401b158d1c8ada28e7e6e5a4090000d6c8ada28e5a407d1c8ada28e5a4f402790000dcc8ad8e5a4007700d1c8b6ada28e401b8d1c8ada28e5a45401b900d1c8b8ada28e5a40800dcc8bdada28e5a40800d1c8b6ada28e5a278d1c8ada28e5a402721900d1c8ada28e5a4540800d1c8ada29b8e5a40800d1c8ad8e7e6e5a4080000d1c88e5a400706700dcc8ada28e5a4027800dcc8ada28e5a5840800d1c8ada28e5f5a408d1c8b3ada28e5a40369d1c8b6ada28e5a4036900d1c8a28e7e785a40800d1c8a28e5a4027068d1c8ada28e7e5a400c9d1c8b6ada29b8e5a40900d1ada28e7e7a5a408d1c8ada28e5a403a1b9d1c8ada28e5a401b1390000d1c8b3a28e5a4070000d8c8ada28e5a407
  | 8, 1 => 0xd1c8ada28e5a3627800d1c8a28e5a403a068d1c8bdada28e5a403f900d1c8a28e5a401b068d1c8b6ada28e5a4f40900d1c8ad8e7e5a4007800d1c8ada28e5a40338d1c8bdada28e7e5a40900d1c8ada28e5f5a278d1c8afada28e5a401b9d1c8ada28e5a403a35900dcc8b6ada28e5a408d1c8b6ada28e5a53409d1c8ada28e5a4027249d1c8ada28e7e5a40279d1c8ada28e5a403a29900d1c8afada28e5a40800d1c8ada28e5a4035800d1c8ada28e5a4029800d1c8ada28e403a1b800d1c8ada28e401b138d1c8c4ada28e7e5a4090000d1c8b8a28e5a40700d1c8ada28e5a3a27800d1c8ada28e5a271b800d1c8ada28e7e5a36800dcc8ada2a18e5a40800d1c8b3a28e5a4036800d6c8ada28e5a401b8d1c8bdada28e5a4f40900d8c8ada28e5a4036800d1c8b1ada28e5a408
  | 8, 2 => 0xd1c8ada28e6e5a40800d1c8ada28e5a40248d1c8bdada29c8e5a4090000d1c8a28e5a2706700dcc8ada28e5a403680000d1c8ad8e6e5a40700d1c8afada28e401b800d1c8bdad8e5a4007800d1c8a28e5a4036068d1c8b6ada28e7e5a409d1c8ada28e5a403633900d1c8ad8e5a4027078d1c8bdada28e5a4027900d1c8ada28e5a400c80000d1ada28e7a5a40700d1c8ada28e5a40018d1c8ada28e5a4f401b9d1c8ada28e5a40363590000d1c8ada28e271b70000d1c8ada28e7e3670000c8ada28e5a5840700d1c8ada28e5a401f800d1c8ad8e5a4f403a80000d6c8ada28e401b700dcc8ada28e5a403a800d1c8b1ada28e5a27800dcc8ada28e5a401b800d1c8ada28e40361b800d1c8ada28e5a4021800d1c8ada28e705a40800d1c8ada28e5a5340800d1c8ada28e45401b8
  | 8, 3 => 0xd1c8ad8e5a401b07800d1c8a28e5a4f40068d1c8bdada28e5a403a900d1c8bdb6a28e5a408d1c8bdada28e5a401b9d1c8ada28e5a403a27900d9c8ada28e5a403a8d1c8ada28e5a40271b900d1c8ada48e5a40368d1c8ada28e7e5a403690000dcc8a28e5a40067d1c8ada28e5a4f403590000d9c8ada28e5a407d1c8ada28e775a403a900d1c8b6ad8e5a4007800d1c8b8a28e5a4f40800d1c8ada28e775a40800d1c8ada28e4f401b800d1c8ada28e5a3a36800d1c8c4ada28e5a40800d1c8ada28e5a4f278d1c8b6ada28e5a402790000dcc8ada28e401b700d1c8ada28e5a2721800d1c8ada28e5a403f8d1c8ada28e7e5a403a9d1c8ada28e5a4f403690000dcc8ada28e5a277d1c8ada28e7e5a401b9d1c8b8ada28e5a4f4090000d1c8a28e401b06700d1c8ada27e695a408
  | 8, 4 => 0xd1c8ada28e7e5a4f40900d1c8ada28e5a401380000d1c8ad8e401b0770000d1c8ada2695a40700d1c8bdada28e401b80000d1c8ad8e5a2707700dcc8ada28e7e5a40800d1c8bdada28e5a27800d1c8ada28e40271b800d1c8ada28e7e40368d1c8b4ada28e5a403a9d1c8ada28e5a401b159d1c8b6ada28e5a403a9d1c8b6ada28e5a401b900d1c8b3ada28e5a40800d1c8ad8e5a403607800d1c8a28e7e5a4006800d1c8ada28e5a4015800d1c8b4ada28e5a408d1c8b1ada28e5a40279d1c8bdada28e5a403690000c8ada28e5a40007d1c8ada28e5a4036279d1c8ada28e5a4f401f9d1c8ada28e5f5a40279d1c8ada28e705a4f40900dcc8ada28e5a4f40800d1c8ada28e7e401b800d1c8ada29c8e5a40800d1c8ada28e5a2724800d1c8ada28e7e5a278
  | 9, 0 => 0xd1c8ada28e5a403a8d1c8ada28e5a401b8d1c8b6ada28e5a40800d1c8ad8e5a40077d1c8bdada28e5a408d1c8ada28e5a40278d1c8ada28e7e5a408d1c8ada28e5a4f40800dcc8ada28e5a40700d1c8a28e5a4006700d1c8ada28e401b700d1c8ada28e5a277d1c8ada28e5a40368
  | 10, 0 => 0xd1c8ada28e5a407
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xbddc89cca03a792b5a5c645f4f5886054d87bf5f
  | 4, 0 => 0xfde5210cee7c4e7ce48b398ce36f3a10e2029bf4e1a7a97cdf29f245dd21a321d786adfdd36b7d48d0752798d02584cdcb263af2cb23ae39cab208fdc6f94ff6c5c49685c33a0ee6c0d24e61be4a1951bb74bfaeb9485e44b93f92d2b8513a88ab7c95889ef032eb8b71f99188418dfb88198669819617c97f0c21477b44e169740da2ed6aa896fa68481b3e6357c810628c99f25fe934564fc6158a4f90210e444e4a39401372143fff376c3bfe63f83b06d36a332a926c254fbf0823c41d541e668ea1020b690c
  | 5, 0 => 0x5fe4bc845f9715715c4dcae05656fc3254f144bb54739ad253c453175392b993536bd04d523ccf9150911c5a482e4e22444acfc443056e8f42ae9868408101993f33442d3f1373ca3c6afc403b7462ef3ae7c7143907ae90384071e836d1b51636cee784367a597a35ddcc6d357b8426345e9f4633e44a8c31e6384c3112d15d2daabde72a94463f2a8eb4242909276d28a6df26266dfe3f254fbf082511934c2495d55b231048a4218f4d5221148d58210961011f9cb5631ea5eef61cad1c9e1b966e8919fc68881802cae217c1305b144d592f143ed4ce14273e2e13fa87fb139a9a310f8b68660ec1c9890c8acf780b872f1907a3b20407692609021c6926
  | 5, 1 => 0xaa82f346a8dce1f3a88f82aea74ab247a6e94cd7a6051cdda5fcc103a4775716a40f0d0fa36d0b2ba3446b6da3050605a15b2a899f6f2d3f9f5ccb339eb63df09db381cd9d6e2e049c3e90519bbaddae99c0b6779966907497227231966fc66d93b7e2c29049bbfc8f83cf228f69eb5188df11b088418dfb8528fcb684065c4b81e4d6d38136a363800e8f287febf7b47f79b0cc7e0040987d4d43187ac2ab817a7804cf78918eee747b327273cbe03471a7ec13712b9b986e6d516b6df367f06dbc59766cb961846befcab96bd9e9c16b16267f675292e56738ead666cc8c846642e66064d347136487412b63c5579563413ddd60e7b47660ab474a5fe93456
  | 5, 2 => 0xffdb4a81fc585f67f6ac840ff5dd3185f547c426f319f086f1d40eaff15de6ceeed022aaebd0e0a3e94bd7bae911080be8e6595be6454b86e4f8c911e3d44e5ce3b00b2be3182942e3005e1be15900d1dd8f32a6dcddcba9dc36afb3d8c31c72d6c78fc5d68a0c13d6438442d5e79b82d4b69f3dd49e1d0cd41f2189d41d1a46d0f27b99d0e2b71dd0a092a9d03986f1cd154402ccd966efcbb37a35ca8a9921ca20be37c934b553c779101ec74a7c89c4c8653fc39d163dc1c74364c1519dc0c004c1efbf3f99d3bdf85ffabac8904dbaa9d442b8412c61b7f3c03fb6cf8980b5f07e66b566064cb428ae52ae2fcf89ac6ee36eac43d23f
  | 6, 0 => 0x234b8088233e35f32317a3f322d38b9a22be917b22995519225609e4222f7057207f8b8b1f9e30911f9cb5631f498a551eda36871e7e77cf1d4594fb1cc11ec21a6523aa19fc688819c9920a199cdbd31951f8cc1831575b17ab16dd179faa45175618c3174e0e7215e09bcf15dacfb5158c594515659ad614bae8b414ac64531494cdb3114ffd1010ca2b38108200960f687b6f0e17f2970da95cd00d44874e0b893b4e0b04505a09e1de040987045008ce56e0088471fa08114189081021540802b321071b9cac0662c161063da755062610b505aec25304f7a88b04c4ab7d047b5810044fe027038e2587038ace32022bec0601a0341a00897da60048da06
  | 6, 1 => 0x47d2f55047d1545946dc45e545c3259e4559bb4b450bd1a0433229c0431c27ed4281418c4264c9564205499741b8fe554109df704079e4523f98386c3f938eb73f81034f3f6fcb373ee106a83e0e02003d7d9c223c8862c33c5063d33c0c6ace3a2bf9153a16fc183959d7c2391a804938ae016d38372ca0383068f237f4ee0e373c7709369427e5367b6404360c74d135d36f8b356ccbbd3557c10a3513acab34cc2ecb348b39013410967632bee9b73264f2d931b8ee78305be62d2f37c5ce2f2aaee42dac60892cc60aee2bb71ba32a1e2e3f29bf82e5295f38cb28b3fb1128341da02649a070261b92a7253b981424e2859c2480c6a223c6a41c236b6667
  | 6, 2 => 0x68065bb567c74b0467a8f42b67592c9b675292e5673a1c0966dba8c26668887165a166506417013263aecd6262f0162561a264b961441f6f6118d6cf60f54e7860c66c9f60aed5ff607e0524602923676018510f5f1892bc5f0336ad5d5d66e25cb03f6b5c6d27bf5b179a605acfa4e55a7dede558ccc1505878d9775837c45a582976bd57a2c54f56d38cbb56025db755ae8d8a55a0110255859371555ed44054b4234d5456817a5431e29c542b49d553e857e053547e6752ed6ed852b3a3b4529bc71851d03e1351481c7250bcfc4350364aa14f55e68c4df990ba4debc2ae4dd89c3b4d5b9f9e4c62e2524b04b0694aff5c6f49f6e97149441b5347e06d7a
  | 6, 3 => 0x85f300d485968c3b8540b59384c809b984ada34684ac95e28408812383715a7e833991d3831f6b8f82dddbb48252665881ef425e81d9076c81c38a9e819c6831815db0bb806ab2d27f350c847eb4c47d7e6fb0cf7e6dd01d7e491ecf7e00c56f7df5c4e57df00c577dcea2787c60c4837bfc15c77bdcd14e7b6539957b64d1f27a5b858379d821a6799507fe796f74aa78a7e2ed7888828677a829247667e5ba7616d5b775ec8f097312b1ca72b2cbd672447b8571b26c7071a70d2771992b1d71200a1c70a85afd6f22ce466d75e1f46cd3acf76b9a45196b3c6eeb6aba66ee6a134af8699340ba69187aca6906945968ff9ce36890992a687c11536876022a
  | 6, 4 => 0xa8976c5ba77cb200a756dc5ca74ab247a67edbfba674d239a657b98ea47c9c94a4717fb1a46ec5e4a3708129a304702ca1ed0d47a1b13be7a1778eeea0fb32a3a0abe02aa04beae89f23cd759eb4bf7b9e2111529ddbbd899c38f8fe9b3c08a99aeb58359ab4fa249aa80d009a2e45fc990eccc59878281c9857e5e196c560e096178a84960e4d0195dce3d095cb79d39573154c944f627093f3966393a8467a9231335191724d00913defad90ce493890b5107790427a8c9034b339900f65f38f3630398f1b328c8f0f9e398eb68bc18eaa55178e3255bb8dde5c618d33adbb8d13d7e28d123c188cd1ccb88c3c59a68c2bb8ff89d967b68669acfe860a9774
  | 6, 5 => 0xc944f9c3c92d88e5c79d3f08c77f94f8c76feab8c59015bdc535f4c4c45ff874c449f5a6c40aa5c2c3ba67b2c2c364e6c2a4e9d8c234c01ac20d239ec04e7bc0c04a281abfe52984bfcb4db3be65ef7fbe60177bbdd992adbd79c1e0bd5ba88cbcb48c96bc759a4bbc58e3e5b9ec4abbb9a46175b940f955b8614fc4b77e7944b7319b5ab6e5c2b2b660051cb55a5d6db511524fb4a266efb49724feb47ebfb0b47a5b0eb47407d2b46449d0b3caef96b26870fbb2207429b1ce3ae2b0ece3e9b0ca6b2eb0bfb841afdfe796afc8d5aeafa243aeaf9f92f6af87fc56af2a2406aeca29d4ada4e18dad7590c9ac6c5455ac21b9a7ab74a100aa0c348ea93aa83a
  | 6, 6 => 0xedcebf2aed4f6334ebc03e91ebaacb09eb485ed5eb3dd5c1eb1969baeaed76cfea8a7f3de9b9673fe953e8e0e84dad35e843b6f4e774d162e6db7b0fe6035bbfe441dde1e355f02ce2b0a791e23d3fa9e16f54d8e105752fe0e29c46e089c56ce07abe34e0720af2df81e34dde8428f3de51d464de44c4bade0f5690dd5c8a6edd175459db6a595dda81df6bd8ce47f8d84be5f1d6866517d6552b07d5c885edd5107510d50d0083d5099c82d48aa9cbd3d9e86ad3c10d16d3a13010d10e222ed0a71676cfe323c8ce6c6ea4cd8cf1f0cd82d387cd3c19b5ccb9ce84cc0cc5d1cc011a77cb3f71f4cb182594caf828a6caae37adca6ae0dfca5184b5c99b6ea0
  | 6, 7 => 0xfea1fc05fe9301bcfe15e29efda59deffc26c3c9fbfdddecfb4a2619faa24f5dfa4d54a7fa42552bf9d45979f97b58ccf95c33cdf823038bf7259bf9f6ebc99af6e38a61f6b98087f64ac10af5a31a85f51b96fcf4c42b40f44e18e3f3b09979f3b0200ff38960bdf366487df22a24c2f1da1d08f17adea6f1413d9ef096a4e0ef25113feeb56aca
  | 7, 0 => 0x2cd044172bb71ba32a55eabb2a17aa78291b364b283c256027dc2b2e270e2a58269f64dc25dbae2724dc62a7245e6b9322dd88df218db84a202ba8741f31ef861f25c1d81e8bdee31d51a5451cf0450f1c0fcd8019e312b119b9ac9d19ae387a18c24ac5179eee2915de658b159d659c1506159014bc287011f0daeb11b739e311322ead110559af104452cf0fe0a3c90f9b0d840f8420790dd318ef0d77a49e0d65140a0ccaef9b0c9088400bbe5b1a0b4c96eb0b1ef8020b0c7ae60a7522340a3021190a057bbf08f32d3308c3dbf707e1879e079ca36f069fe7d60613710f059437fd02ef2e2002e0ba9002728abe020bae4a00ffc1b100f57971001a9246
  | 7, 1 => 0x4cfbfe6c4ceea4194cb976814b79131d4a18beec4a01284c494a351f48aa19e5486f84c2486ae50947f2a15e475eb21f475281cd4515633a43eb415441bb1fa340ebbff84081ec1240609e853f657d773eea1cbf3ec7cbd73ea6077a3e3caa643d7d9c223b79540f3aa231613aa148663a9a6ebf39bb85c738f0170c38a753a0387d544537e605ea37b97ecf377f3dd7375ae47736a904433692db13362d5bd2361792c835f2780535b5349f350c99a43484fe04344342de33e348ac32d5837f3297233531ff734f319b8e5831549a6b2f60bc212f0cbb1b2ec88e662eacc0e92e4bc83a2e2c61b92e2172702db5f2372db468492d886c7e2d85961d2d39292c
  | 7, 2 => 0x73ca7aac737987b273257ecf72e5c50272cbac767297e21c7237e7ea719481327142e9e670ac46e67054cce26f82c8786e1a5c066e13ba556dd19be36d70d98a6d2730ba6c03ff156b9ba26968a692b167c2031c66a94fe0663921e36405c72163e121ac62e2a660622d545a611336936057fb065fc392f65f756e6e5ec3219c5ebc490e5e51bede5c864f945c4490c35be2dcc85ba815635adfb81d5a7fbdeb5a209ca259cfd407597a06005868c2525856fee358375ac2579fa98e555ce01654c64f76541d8d6b530297df5294fadf525ae1b751ece33051e30b9951cb74f95176593451149c194f5fcdb84f51cbd34efd138c4e8ec8b74dccae254d3bd997
  | 7, 3 => 0x9cb06eaf9aefa059996e2540996b8830991b27fb98fe7ecb98ba2f9b97b3d94f9786fdd39725c6f296f733da96f28bd796dde1ff96da8aaa96a0d515961c23b3950b814e94299f2a92eaf9ab92ba77ca916889e2911bd2a79090a6539024324d8d1961678c1f48968adda8ce8a10a5da8a093cff89ec182b899e3d35896a4d9687c88f2a86b604f58672fb6a86016f3885b1ddda859eb50c836aaf168306bcb5817c7ffc80d6236080b0ef4e809f1fac8056386b7f0d9de67e6926327c8723e07b8112ca7af3ea2a7951c4cd7888828678102505778d61787749890076ec276576648e65752a1edb7509b92374fb0b6174e4501074b2caec73ebb11a73d981e4
  | 7, 4 => 0xc2e4fa1dc27a6b5cc2202a69c16982abc1056ee0c0e8554bc02d10e2bfb6d69bbe7edff3be681f3bbccfb25dbcbb153dbcaef543bc4da14ebc442b1abc32fae8bb9b2778b933d3ddb8fa71a1b8cc834db8a560e0b86f7711b7bec0f1b5e91191b5a5c65cb562652db552177eb487cae2b3e6c401b1679b79b0380906aface793af7df278af43a758add0c521ad47c8fdaca1b544ab875d01aa5fcbebaa0fdb2fa9ed9174a9521735a8dc15bda883beb0a86d5473a6dfec6aa5934a41a57d7c50a539a35fa4bdf210a4155459a3b8649ca3578ae0a34741e5a258ea28a16b6f2da0b74d129f52c52e9f2269149e9989a59e63a49c9d750f4f9d024fc49cd6c0c8
  | 7, 5 => 0xedcdaa5dec0ea802eae0dd24ea4ce380ea11b4fce9dbcff3e9d4e244e9c5e798e8e92b6ee805f7eae7d4cb94e76dea2ce6ab3c5de63d2b50e5eb8390e5d83b38e5791616e4560231e31ae61de2d3b84ae21895b3dfe5d65bdfadd3aadef9d15adeddbf48de7dc516de6de949dd0fc0bbd9e8f72dd8ff682ed70e4c2ad514bd9dd51290ded490280ed2eb84afd25f6007d1960941cfa0204bcf6b1ae5cf47c798cef3967bcea4c281cd185292ccb42686cc482e13cbbdfc70caefa3ebcac74a1fca6f3cb9ca2eedacc869666fc84b4898c7a00fa9c7401577c6aa06a8c61896e8c51af397c4e4c229c4adb45ec48ab92fc4441e8ac4395fc9c314c0d5c3058ccf
  | 7, 6 => 0xffbe21e9ff0b68d2fc4f595bfbe055a2fb6670e3faad9f7efaa24f5dfa5678fbfa2b653af886cc74f72385faf5b58256f58a2125f57f98c7f537094af509c0bbf4cdb893f40da19af3cb98b0f3499f4df345ed46f218bd93f0975b12f024da45f01458e2ef3fa993ef3e2a81eee7bdd7ee1fb331
  | 8, 0 => 0x5950f1a6591d08e258dd22bd57db691a5760eeba54b93f234fcb43744f82b7604f66692a4b11b40a4ab0cd164a1938b34900857748bed9b248b221a545fbdd3f4489072542e680693e3190923c3cbf563c0c633c3a2fa8e238dcd09235f247c434b0a7fc33e751362e3f82422d6425a12c74526f2b8df1b82b4031802a9d5e4328b524ff27928d5d277385372625bb48260a344225eba58a24bd5bfd237cc3742342f58f21d7fc3b2017e1021e463bb11cf87dfd1bc10fb61b4f4f561b2a1b441b184ba21986c9dc1775a5f61751f79617004fd6149f36110fbb5b380e43a6a20d7fac5e0a3be3dd09fa9e2a084ac7d90414db5503e47f3b023b2f1200173af1
  | 8, 1 => 0xc47e9c4fc4214646c089b454c054da1dbf48148cb9b91e99b9b116d9b8777ed1b7cad13bb7ae280bb6d9903fb5b50a7ab1e6ca2cb1de8627acc67250abab5aa3aa14397aa740fcbaa4ee4e2aa36c5929a0f68528a0bf54d299f946b397fa38e195df9cd9944f7e2993b9626393aecf21930dde6192e66b1390034d1b8ff8c4bd8f46e4898c91e9898aafdb0689b8d5898671ac5c8454fbe98339980b80f3754e7c7bb2c47b55b4627af43a037a22df9374ec57d073789424718778206f8de9936f1918b96e0f76f86cd88bfd6c0f35376baf3b05663728666568cfe1649c36706313027a6303779761d162b25f9b69385f941f8d5b7e9ad65a30029159ffe03c
  | 8, 2 => 0xff53bb8dfd5bd256fca68050f9357504f76ff88df65c08bef20c0586f12580fbf09f62d2efd60c0ceefcef24edfdd747ec5cb156eb1b118ee9763f82e91ee5f9e8160beee7752a62e732a277e6ca4e6ce3e85e36dd5f3c9add17c87bd905b277d32d3fffce4d24e7ce173fdecb35c262c7b25522c4f802ddc4eb4ad0
  | 9, 0 => 0xfd8c2e70fc4a8ea8e49264a9bdf5ef6ab8bf67a7b1eed1ec8c85317c68906bd45b48b5cd5152bc35347272a92e27fb1720ead852
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x41aae49d02f15521
  | 5, 0 => 0xc2ef263cbbe24f33bb2594d3b9b5edc9a38e7b03a31048309008b6bb802f979451a89050458c076344bbd9be42187422401e793d349e9fd42aa041b41ed41e261e5110c01a6523aa
  | 6, 0 => 0x28abd00a287e0553282b70da278a5d3d2768d0ef2757b80025eba58a24ead637216dd25b207e361e1f9f92f01f7589271f25c1d81f0951771edd42b81eaa819d1d1e9dd31cf984ad1c7488231c4e76481b210f611afaa9b21a9b968b1a45e51019b475a219ae387a1933a8e418455ee817e496291721233614f4850c14386dc91427a7ec13222d37115e817d10c6c11d101c598a0f603c170ebebb0c0e7cc8160d58e8b20d57725c0c9ac6eb0c64a4c40bbd88140b337e3b0ae07ad80a4c9eb90a2c00e40968be1a08cdc4bb086d297a08677109072e5023069a615b05fa75c704b4d20a04b3bdfb0451b84e039f374a028f33ee023b2f1200de250d00173af1
  | 6, 1 => 0x551d6b965479704c5353217351f18bbd51e0156d518a4b6f50a98f03509c4f874f42ca104f41199e4e20ba2c4bb143554b526e664aea66bd4ab0d3b44aad26eb4a7c7eb54a7578f24a18beec4a01284c48df539848c6c315472c6e6c463b5f9045847125454ddea8454afd2a447f4d914454191743d3b301439eb67f4329ea8742f119c742c7cc4f425b312a415190ee412b0c533e364bd83dd2afbe3dc913d43dae27cd3b4acb273b12165e3ab3211d3a9a6ebf39e6e50138dcd092389ac45a3722403a36e742de35b5349f33ffc2d433a53f523338314731faf8a5310cfc933107e8d42e977da12e840d252e2172702d0a9c992a4aaf3a2a17a3aa2973a1e3
  | 6, 2 => 0x812637a57f1c19b27dce0fec7ca3bb6a7bef80287b70afe27a9f3cb97a759a5a7828885477dec223778056e976cb7e4f767ca2ac76648e65762c248e75bace02750f7479745eaf4e745c885173536bcb71eb99b4718778207123615a70ef6c376f82c8786f37375e6ee445686ee35f316ea18d4e6e6dec266e1a5c066dd249cb6c0f35376bb47ede6baf3b056b6574d46ad8a8916a37526f68f1585d68eb0fc86889bd3267edd98467e8e47167c2031c658b777d6516f4b46367835c62c84bc161f005a85fa94f485f586fb55f39771d5f1e15eb5f0b3dd95e9bff2f5d62ad6f5c85bd6f5c77c2bf5a6eefdf59a5d30259122a2e57b9bcd45747b15b570a7eaf
  | 6, 3 => 0xaf5fa2bfaf21e4cdae24865cadd4b158ad5e171cad5170b7ad3bae9eacecef0cac863826abd47df5a97fe7e6a7e200e5a7aa1ab0a6b22625a577ff1ea46c2177a45ff521a2db24dea0e436fea0ddaacea098ea68a04632eba04514699e63a49c9e5b65639e4d5cec9e3028219bf91df49b6a7e4e9b2e73c9993a8b899829fdfe979cdab19617515093ff4b459218d6d191d9fdc891c6ad2891169fc790156ded8fb1f6188eaacbf78d9067c18ca1daac8be474d88b41d8808af939408ae6b7df899e3d358945e27a893bedf588c639b2884c5fc487f347e487dcf842872a0c1a865a1a0085e2bb1e856721c884fcd2a5848574248454fbe981d5b01781893f64
  | 6, 4 => 0xe1fc8e79e1a9bec7e0e12135df17cb8ade6de949dbd181ccdba43849da5c3b8fd9e8f72dd94a4139d9404111d9089318d8709754d7ac3d46d5dc0291d52a7019d51290ded4e952a3d4d7c08bd490280ed408c484d3421645d1960941d15ae675d0ec48decfbcc97bceff8370cef6bd7cce513c1cce34ca27ccca38edcc6b9c11cc5b3ad3c8185711c6f61cc6c672bd48c63b0f4fc5eda109c5c899a1c4a42e33c47701fcc422d339c2f8c5e0c0fa7a5fbfbc51fdbeed1e15be8d62acbe1c9b2ebe0e781abd6b9d24bd2a1be0bd13cff6bccb9e73bae83a8bb9151fc3b7bec0f1b65eced9b6320a09b56ec685b55a4e2db3e083a7b2728326b1e6ca2cb1b3032b
  | 6, 5 => 0xfe8979d4fcbd715dfc0a8535f9f88efaf9357504f8d7b9f1f75025d5f5c1e1c3f57bf818f4f979c2f44a068af424f299f401d992f22a6cddf228aeb6f20f46a5eeeab952ed6db02be9dbcff3e99e028ce85f24cae7d4cb94e6352d49e62a6f4be601443fe5791616e3587f8ee321409be2e83a8fe2118342
  | 7, 0 => 0xc7a28220c17d9380c14031d0c02c6d90bd12fdb0bc0d08a0b7b83700afbd9f60af343440acd43f10aab51a809d9096d09ab27d408c535f908bb5e7e08b9b339084ac7d90766d1f207486867071b06a206efea0506d1bb8e06b668b406a2691b0683b9bf0662bcf8062751b7060529b205ca8db805c55233057e4243057c9398051ae2ba0519c08604ec71b504e60d04043a422b04306bc7040e5ca103dfbbbe03a42daa037075f903589f770333514c030cc95302f5cc6502e72ec402b4293c028d7eca0253a544023b2f1202164e0a02116d1501c804d1013245ac01142ac90110de3900fa8a5300f8c1d300e948ea0090351b00613ea1005c8c2c0023ed35
  | 7, 1 => 0x184c8f1d18454ad21826641017b1f1c81775a5f61712bf5917004fd616edbee316ca108316c4e8a415c555ee15b4df8115691a61153f1a57153712971534abcd152170c7151b809814f4850c14c17695144474cf1409800913a0be5a1363f21713542e0312eabd0012e846a912b0e1e212a986991271c3a6123909fd121f1f3011d0f8b1118c4606112b41b410a55084108cedc1102a60bd1013e9df0f6223ca0f1cac8c0f11656e0f0a67c00ef2969a0ef01d0c0ebaf9120e80bd940e73136a0e465bdd0e1cc9680debaf2e0de129540de116c00ddd80cc0dd10ae20dcc97c10d8c54d50d8bb4fc0d7a25d00d72fed60d6481e50d1c33200d09b6710c7e686a
  | 7, 2 => 0x236702ea23652a65235347ff233f4b7b232fabc723247aff231b8bc522f4dc6122a9816f224d26ce21bcc22f217ed196216f4bd1214a1157214878cf2140b330213df3fd20ead85220ea64b320dd8687208e0ee320788fb4205a43a02053c5d1204b7c992028fb372017e1021fb992581fb7cc8b1fafd28b1f98ce0e1f899b8d1f86c7e41f791b291ec984b91eb2179d1ea79a7d1e47a04b1dbe549e1dab4daf1da88fbb1d76e7bd1d2a34b11d1b4d1c1cfe88041c8f94911c0fb0121b9e45131b9739241b4f4f561b2a1b441b184ba21a99b3b01a7ea4b51a5ee8db1a4a583119bc685719a760591982ce6b1964766c193e888518f654ba18e8dcc51869384d
  | 7, 3 => 0x2d6425a12d071ca02cc929dc2c8b27a72c859eb52c74526f2c071b9c2bf603502bc881942bc7e4942b8a005e2b4031802b34244c2b30df8f2ae19a892ae0a1192ad65e362aaddf2f2a9d5e432a6469432a27c4f42a06c5c12a03ea6129fc7cac29fb41cd29eb283829e9720629deba5f29dde4ea2983a403296e9f10292d0a1029226b2b28ca36fe287ed53727d82a5a27bda39527ad5378278ed9b7272edf85271d2a4326c347d626a4e7a9263175e02612403d25eba58a25b89ca6258d00d92568180a2560a753255afdcf252f2b79252ace4f2529ba4024f1545524c3a7f824b8cf0f24b5543d248f37002472d4ab2459c9cf23bfe88323a3c36a23943749
  | 7, 4 => 0x3705802736ed612f36ddb69236c58eb536a2da9e366308693661585a3641404a358b58c33579287235274d8c3500a1e234f3e96434d68d1334c74b66348fba6c347272a9345ab6b333f2764433ae898633ad471233826f7d336a91f432ef2c1432ee0245326bc64b324de1463232d0b931fcfd0931d7c8f731cd1c4a31c5f95531b3ba4b31a02ae431984f35313c38bc30fd0b4830cacdcd30b5abcb3034778f30258b1e2ffc75482ff7b87a2f8823db2f3534182eff9d632e8533da2e6eac142e6cc0122e3d15162e36469d2e27fb172e2353a92e0cc5e02dffa5492dea47f82dd64c6b2db79b2f2dadfd892da9a3fd2d9884f02d8519242d6e644c2d673779
  | 7, 5 => 0x401d7b9b401732ea40025df83fd4a0693fd328313fcbd8653fb464903f352b7e3ed921173ed5314c3e403b103e2d079a3e29d6b13e26b45e3e0c398b3dfe63583dc58a483db62f8d3d9719433cfe7bbc3cea84683cb95c583cad51bc3cacf2c93ca333b13c99533d3c4a06d03c1e35183c1b1d873c10e1ed3c015fe63be903ba3bce47133bbb62063bbabf843b6227353b12165e3adbe3ab3a7ddccd3a40db203a351e7a3a2a71273a218efa397b97be3960f5ee394daade3945fbd839443e61392e618c38dcd09238d49159389858d8384d475f383d1feb383c6730381ed65a38045fd13800cd8037fa6f0237bedc283773e23b376c3164374782da372e9e20
  | 7, 6 => 0x495283624950793449205e3448e39f8f48cecad548c74cea48bf6a844888368e48591f3d47e2ad1447bc68df47959f6d477cd6074734c6e846b286c4467c0d4f4656b54246532160463b6e93462dc3dd460bc29645d70f9f45bb241c45b30bca456d38a7455183d5450719f444f189a344ed2ff544ad6e6744a5626c4489a33b448907254486c548443ca0614437a3c3442f2d3f4411d35443f913dc43db310c43922edc438f17a94361f34a4322002242f6487142e6806942e325d342c7cc4f42939bb4428207a1427d6dca42746e80425fd50d41eddf3341d70fd741cee38e41c86f8641a1242d414b0bf6413bce0240a71d3f409ede06409798c340915cd3
  | 7, 7 => 0x535ccda95334e5fc531e5a6352f2285e52dc31de52ac70c7529562f852586d0b523fc59f522a5e815227c60d521bf6f451f4091651e0156d51bc40eb51a0fc485152bc35514ae6b850fe25d750f991d450930e1150872fcb50649d0c5044ee1d502359954fcb43744f9f60904f9d91eb4f8a7e454f5c6f504eeafc7c4ee8a1504e41bcd54e04bd664e02c3b34dc417684d3c07334d387b2f4cf569464cb4ec5e4caf83244ca07d654c96c3e34c28b95f4bdfe6ef4bd8a6094bc8bf2d4b5383734b4c75504ac9c6be4ac48e834aad26eb4a94fee94a9218fc4a82eae24a8043f54a357f2a4a19660649cb09b749bd4d0b49a85d6f499151a0498c5e804981c681
  | 7, 8 => 0x5c2414715c2058195c119a195c09b98a5bf1f12f5bc633535bc1aff75b7e9ad65b48b5cd5b36b4d85b106d935af905bc5ad962665ac7c3ef5aa1f55a5a96f2825a6e9e215a30029159fdd49e59da89f059950c4159942e1c595aeaaa5951b361594eb5f8591924c95900d3ad58eebbc6585e63af584030e4583aa1e65820a4d657b8698357b6c7f9577af230574127de57258ef0571bf3cc5718bfef570a242a56eec641568f65af564df06a5632d05c55edf63855d5e087557c0a0a5578a26455711f9d556b744055677bb255574eb955556c76553faee4552fd42c550aa78c54df3e4554cad220544c7af0541cc95853d2ccfb53c34423537591185372b635
  | 7, 9 => 0x673fab47669ade20668f36cb6678f1276664f9176650d9cf663a77b265dc17ac65d6ab2a65ca458965c52d3d651d05e964f549d664bfd7aa649c3670647f2f72647b952b646e80116469f7f4645dfdf3644d32dc6410b2bd64063a6263fd87e8638465e5637127a16345a16f6313027a628b1b67622efa9a621702b061d162b261c700d661bf04c661905d35617fdbb5614a4f2c61497b9f610f31ef60d99f9b60c6e666607342406041c59760098afc5fe69ce45f9ad7135f941f8d5f2076b75ed0b2265ec6f8e15e9bff2f5e712e4e5e358e3a5dd09b9b5db7feea5d974a875d8986bd5d3e89ce5d364f065ceadeec5cd654d45c6eff7f5c59f0655c4d3a2d
  | 7, 10 => 0x7059c24a6fd929be6f81f3916f76106d6f5ad9326f5099bd6efde6bd6ef09f8b6eedc6ab6eeb66f16e93b71c6e904fff6e8dcc796e4ec5406e0e48506e0a03796dfffe906df0c2de6dcb4ca36d6fb2026d666eac6d5782426d52ecea6d253b926cba9b646c882f616c62900a6c38737f6c2cfa436c1d9f546c18682d6be60f586bcc73d46baf3b056ba758826b657c056b6574d46b6063026b4bbde16b38caa36b33ae376b315bec6b2ef8c96b2edbd56b0bdf7f6aa3b20b6a656c626a3ed2b96a0397d869f3b24e69bfd6786990cd94698cf8b46982556d697308a8696382426959f25f6955fe296915588968b7906c68906bd4688b67e16884a01167df3f59
  | 7, 11 => 0x7a23691a7a1bcf477a1ad7d379fbf4d479c0b02d797bddc17963b2037918dfa57900a1a578fb506d78eed5bc78eb254978d89090787f10657840110277a348cf76cb5edf76c804727641cd40763f000a761fbe0c760166ee75de5ed475d78646757c15b8757b427b7578844e753d9d237511e94074cea91a74a7dee1746609947444550774164ad5740ddb9273edad5573a7ace573a18ccc73868b397385700873811ae573789424736faf3b7360188e7350610b734079ed73322296732fc1817328086d73193a71730ce5c872a7bc1a726a759e72678802724b571c722c488971947caa7183b8c47156e1b771536bb0711cb91470ddb044709d35ab70644b31
  | 7, 12 => 0x850cc07384dd96a184aeea27848574248454fbe98448f02184429ce5843b20bd842c6b7f83f1de89838639b082db924682bce2ea825e76a2825ce8b8824b7ce28237060e8221a4c68217bcd081f48fca81e604b281b4f33f81785d35812f1e62807e4b48807adfad803db63a8025060b7ff3c8af7fd09ba97fb17dbb7fb0f2bf7f4aa3967f1df75d7eeee9bf7ed858f17e24dc547e0903ce7df999f07df66b4f7d56af557d4e3ecd7cf4c2e07cedbf047ce4d6197cbec3257c84e8077c54ad4a7c24edd57c167d947bafe2927ba8bb747b9d69ad7b725d927b49e4237b4336137b2de5a37b231d8f7b014f6d7afd40617af2846f7aac8f4d7a6bd4a37a3fbfe0
  | 7, 13 => 0x900d2dd58ff8c4bd8fad9f5f8fabb5e08f5a41ad8f46e4898e666a878e1f01a08e028cb38dc6c1ce8d1ad4d68cf798978cd8c9c38c9a3c978c91e9898c85317c8c704e9f8c4fc0d18c200d098c1648998bde98928bbd1bfc8b90c8548b8fe09f8b30ce228b2918ca8ae87f848ad3a4768acfd0328a2641d789c4f5be898980428987a09589875e8689610c0d895da1b289565d6289538c11892609d8891950f8890a4ee38901f92b88e0429088ceeab788af3d77889ae865889184d18867d5818811ec498796606f877cfac6877a402187338d5d869e05b08671ac5c866d90b086548c3686540f02863b974685fe10d085f92fff85f0ceb685e9c549854fc4de
  | 7, 14 => 0x9b85f8159b6acce39b11eefb9b02a99c9af49c299a2e885999b78c509979362699715fa099687e63993a8b89993a42ea9902a5ca98fde96c98c226b698b4ad0a9896174398274bf39802e64297fbfdf497cb7a5497cb1e4597c2bb1497a174c6979a17989770735e976766d99758235d9724bbae96d83194968e6b6396628b4e9643fb8f9621db1995df9cd99597cf869512cfce950489d794d72fba94caaeb9946c275993936179932a87919326e80e92f1b84f92c5b5f192a0108f9252db5c9245fa89922a4c8b920f276292004e5491f0c49d918fe3d3917bc31b912ed5e79120287a91169fc791090b3d91036362908f4ee990838e11902cfc4c901802f3
  | 7, 15 => 0xa648c47fa636c8d4a6359b34a6065364a5f71d18a5f4923ca5c4a36da5a50642a4d83195a47edaa3a47c058ca46cee23a42481f1a417a909a4115382a40d109ba3f48e6aa3ed6193a3e3e16ca3d68f06a3a7f6f7a36c5929a33f973ca30de3fba2e65570a2a94d78a26f773ea247b094a23ffcf8a23b7522a22900eea1f3b4e8a1e91c7aa181d8fda15aa869a0ba0d73a08c63d1a078ffeba073a1bda066833ca039956fa02cfc659f864e009f814a4e9f774fc09f5f5ee89ef9d1619ee3cc629ee0cc9d9ed41d539eaf4bf69e750f609e6c96a59e63c0919e58a6c19e14a0af9e03c65f9df9cae89d1f5a0f9cc332399c40ae4c9c25855f9c18a2e59c1440d9
  | 7, 16 => 0xb1eed1ecb1cca9e7b1c647deb1b11ecdb14ac45cb1007491b0ea23f3b0b876d1b0a80f0fb0a6f466b0272785affc4cfcafe6703dafc72d53af8711efaf6a6cacaf2717bdaedb2019aed6d24dae7b25e7ae463e8eae0a0327adea52d7ade0a06fadddeba3ad81ab2ead7950a8ad5e171cac9a0a19ac8d4a8cac41fb49ac3c2466abcdda4aabb9f782abab5aa3aba31b6aab7fc21bab747039ab4d6aa2ab38ee70aab0a21daa98a20eaa6ef983aa5c7cd4aa494e65aa3241b9aa315f39aa14397aa9f04727a9a044d4a9297681a903e65aa8ec3f60a8ca6485a8c153eaa80bcd60a8010dbfa7f96699a7e8fb17a7dbe306a6dff239a6b5b07aa6b0facea69b3c7b
  | 7, 17 => 0xbc8076ecbc719643bc31745dbc2bb970bc207cbabbe49681bbaef544bba4700ebb9bfbddbb96df71bb92ffdfbb280c6ebaea91a1ba88c375ba7743f4ba69b173ba1a06dcba0192a8b9ef58b8b9ed2f65b9de7689b9b116d9b94855ddb94723adb9307575b92b8342b8d07b43b8bf67a7b8b571b5b896314ab8831a24b87e425eb869d37eb7fffb06b7edbd88b7a5259ab78edef5b7078f21b6af49b7b6a98743b678b77ab651a92cb630e7cfb5aa2d9fb59f6a6eb5965660b57e10c2b576ce45b5374793b5282eb2b508f8ebb4ff54d8b4d39458b4c55ba0b4c3e21db4a304a0b4536302b409e4e9b3f53ffbb3d0dacbb3b2543ab2dedc73b2afa037b208cfc9
  | 7, 18 => 0xc6b29aeac68be62ac5f81a96c5ec5f2cc5c1b846c5bdc6f9c5bb8095c5aaae11c573872cc538b4f6c507f400c498b9edc4624078c4423b63c4394845c3dbaaf1c3993a17c388dcf1c37a6b43c329ea4ec30c62e8c2f73149c2f517ebc2af9ee9c274c5ccc25c7cfcc2590856c23e4c57c209d88ec1c794c6c1965639c180f680c17debc3c1712ee8c124079dc1228387c11b3131c0efae25c0e54c10c0caff9bc0c2cc66c0c1e72dc046d471c039d04ac018627dbfc33d6abfaeaed7bf6259bcbf332651bed8876bbed74ce8becd91b6be98fe38be8296b9be7edb57be17ca27bdf5ef6abdbad392bd729bf8bd706852bd5e3df5bd440303bd0b1536bc98b988
  | 7, 19 => 0xceef5149cebdf217ceb62d99ceadde0ace79413ace787eeece4ad035ce3d2434ce1eb758ce0f4bffcdc65d2ecdbd775ccd8f58cbcd873df2cd81d748cd74a52ecd4f1fd7cd2bef0ecd22c954cd060448ccf522f3ccdf9fd3ccd0393eccced479cc5b6b4bcc26dc14cbf525a3cbea9d45cbb7d724cb705d7fcb526b92cb38bd11cac17df6caabfcf8caa15cabca9ecee3ca876553ca864574c9f6f37cc9ea8c69c99786c7c98ae6d8c9463b43c92bc8afc8f33aa1c89477dfc883c211c86cee37c8453473c811cf34c809945fc7ef77bdc7e53a41c7ccd8a1c7c81f81c7b2a0a0c7b25522c7a99a2dc74f430fc73a25b7c720e6cbc7178a34c6c1fcf5c6c1715c
  | 7, 20 => 0xdc9f35f8dc7644ccdc0178bbdbaddb42dba43849db92a115db7d7db0db25438bdab94a89dab3e586dab1cfa5da80fdb6da704ddbda294105d9d5c2f1d9c67952d997d415d98b1c08d96adf5dd959898fd933cb34d9160327d8e19e78d8d74c09d8840ad0d7fc9dc4d7de099ed7b3785ad79f52c8d768c2edd743b827d73f5896d726f30fd70287d0d6e3bdf5d6c6f8ddd6bec015d64f8305d5cfc34ad5c79e67d5612559d508bacdd4ea0417d4b02145d482530ed453d674d43823e3d33d3138d32c1cb8d2de6d40d295bd7fd283c91ad1d17561d1a0a4ddd1763c27d1685d49d0ca1da5d0611855d05ec48cd00ae15bcfb9db81cf16dbc4cefde11acef5f65d
  | 7, 21 => 0xe5e2f4bde5bdc0abe5b96527e5abf109e5ab247de5a3d4dae5a3b845e4c4ed91e4af2167e49c7d86e49264a9e47f8d23e43b5586e41a6f43e3ff960be3a1bae8e3786577e3743037e3587f8ee2ea4e52e2dd835fe29788fbe2913102e28c34dde254b33ae1ef0c22e193f53de17076a4e16b4a0ae15571dbe1430925e13c926be138c8abe0e026b2e09f07a3e08afb25e04f5b11e030bf19e0214a9ae01d66d1e0009cf6df8210aedf5e31b1df58896bdf575d0fdf567410def346c5dedb1413ded480afdecd3e22de8656ebde628d83de6002d5de3de148dde76d57ddd45057dd7bb30add1bb8d8dd1a19d6dd131c61dd07576ddd072af3dccf52a4dcabbe5e
  | 7, 22 => 0xf2658af6f228aeb6f22632c4f2143535f20590c4f1fb46adf1c01a00f1841e73f140d8d8f13e54c0f11c57ebf10bb1f8f0c1ff70f023c18ff00af416efe5197aefd579e7efc0bf40efaea7f3ef897ed9ef6cb9c1ef2c4ba9eed0b7eeee6a88e0ee4bf8f1ee25db36ee1cf646edd4ef6aed4e817fed3b8970ecb7bec1ec79ea45ec748963ebc895efeb7535d8eb689bbdeb4ab0e7eb24901ceadb2105ead6d313eaab8669ea5c8ed3ea55f624ea4ee0faea48c333e9ec327ae9a7d1e6e9763f82e8feffc1e8c15cd3e8816fdae85d9883e8493065e832b51ee812b6f0e79d332be7752a62e74efbbee732a277e710136ee69d68b2e674f5c5e62a6f4be6061202
  | 7, 23 => 0xfe22d815fde0502afdb0a701fd8c2e70fd5bd256fd524e5efd1a9756fc94a001fc76d98afc6c1ab0fc661f1afc4a8ea8fc46b2a5fc43e1a5fc2512d1fc2443bffc140678fbda5676fbc5cca7fb9e52a6fb56270efb4a053dfb3a5b6dfb34881dfb03e1f8fa76edd7fa73bcc6fa3bd091f9ecc352f9d6c24cf9a1e559f9945c23f9119bd1f870af13f8523662f7f7cb08f7ddcddff7d692d8f71c5d18f6e01146f6cb9ebcf6accfe8f66ba48af64fe37cf61fea5ff5febc7af5c1e1c3f5c179bcf55ea6e4f53103aaf4b2b50ef464332ef45c7512f457c975f424f299f40cea4df3bca9c3f395392ff379ffa3f36248e1f2bc7eb7f2ae52d9f2a2f1a6f2863801
  | 7, 24 => 0xffd28b01ff9f3b95ff805b42ff7064bdff2df428ff1f9ed9ff080a6afef4bc78fecdbec2fe86355efe84e19ffe7af69d
  | 8, 0 => 0x154661ab14fa221b14f566e314b9c6cf148bf6d11462bca9145042191439dc231433286513b047101379cd9b132c00b913104e3e12f83c5b12db873b12a84d061211f22111a2a76411448ad51050b23c0e92f28b0e417f3f0e3bbc5e0e24d1280e01e1400de931140de11b130db4c1470cfa1c960ce3a1940cd260b50cc041780c5049be0c3e92340bd7b74b0bd00dad0b2993850b172fa80ad60ace0a6ce5cb08f86c73089539ba0872c606079868f007710613076a49b506638b4b05e0a7e5045af15d0413f7c602385439020de1b801b0605f016dcc22014df15e01045c7a00de250d00cd92f600c1da4c00b084d1008213cc00731478006abfe40046e71f
  | 8, 1 => 0x2aedf6af2ab77d3a2a950ad32a2be57a29860cfb292a725a28aa56f7280a4161275e4f8b275856f026090c9525dabb1225998c782478b27c244f8538242c3cd82410105423f3ea9723d7257f23cfd49523c969c6235b4fbf22e9eb6b228e34cd2239d34321c9c502216ebe182163d27c20b115b520843d31203da2e61f4f14e61eb12ddc1ea597751e9935611e32c8bd1da640a81d90ce5d1d7eef7d1d6fc7331d2354dc1d0dc18d1d068fc41c8006ca1be6619c1bcc21c51bbb5a841b3864871b28d11a1adf64641a68275a1a2beea618d544441866b64a17e28e5a17ded4c91792595d17419b011722cc2d16e6f00316c85a4d1663104316358f38159c4985
  | 8, 2 => 0x3f1d96c23f16798a3f15bd663ed789053eb2da7b3e9dade73e7b4a083e3944cd3daf50223cab3b713c8c6c9d3c34df3a3bb6621b3b9177683b66303d3b6239f53acd28b63ab3211d397e06f83960505639126c7e388dcca53878c85f384527ab383c67303827ee0d37b3d72f379886053751041d367185c235976d0c34ce7dfc34a00cf7348b046b347c531833fc92fb33f2621c338d78363324113b32f9421c328b6f7731e092cf31b3a4e731a832a4319a6640316c405d31695f9d31608b2231068c8b30dc582130c4797b30270e302fe0b9ca2f9ab8592f626d3d2e9f1a022e6eac142e61ab732e402b722cfe8baa2ce5cc8a2c91b97a2c89ff622c34a3f1
  | 8, 3 => 0x5633740755fee27c54d0b2f8549420bb546ba13c543b020354314da953f405c653cb4be35351cf4e533f63ac52df7c0652cf270751f39fd2519ed5545122e713509dfff5502359955022823a4fc6e7994faa22814ef289aa4ee2bc574eac42e24da98e344da8f4434d5ee8f14c6fcf9c4c45d5dd4b9c8d104b20205c4aad6eae4a7578f2496bcee649555fd048a9effc48938a1b4888368e4804d5fc472e7e7747283cfd46d85e8846332378462e98eb45877100452200974510a4ff44e8257944d5a8ca437bd12c435d025842c7cc4f4279d60441d2ba7241a420be41040b2840c863e5408cc3d1406c6b6f406280f64058195240233f1b4003b0793fc26b60
  | 8, 4 => 0x678dbf05677f119867624c80670c5de267082afa66ee380766c6fe0366a025b86669df0d65c7801a65a7f1b465266fab652528ee6502caa064b99d7b648737326462b50a64622438644bc5616410b2bd640412ce63b6c334630997f962024a2361d1a33761c86f056190b62a617824c861051220607c867160658b225fd269615fab27c35f3bbf1d5edbf8195ebb67595eb2743b5e8a1a535e2747415dfabd505d918e7d5cdcb0da5c40c0bc5bcd77f65b9baf7d5b945d275b010d7c5ac0ceba5ab618ce5a9be19e5a583a1159c22dac59b785a359868d985951b36159122a2e58c4358d58c343a45894d29f58808de45844edd0577513cf5718d6e357046115
  | 8, 5 => 0x7ae6790d7ad3bdb17aca48ea7a9692c779c4b23d797bf14579544009793ff9c279061ea478dbb979788a64f777ea4f61779f56d97796625a778056e977623a57773e5d8b76c3ecaf759e6f817492c59d744c5cc7743f0c277415e35273dc2e1472903af67268cf16723fed6571f66380719fd7cf715c1a0770f3e5f970d44f5270c8992a708e54b070644b31705ab8816f4ece2e6f2fff5a6ef8ac436e0c18906db70c7b6d6e766c6d257f696cfcf5106cef759b6c9eb5a46c078e116bd1d05a6bbe689d6b98395b6b6efd486b57cced6ae8ba686a8f7eed6a460a156a19d39f6998abfb69371e0d691c4c0168c0b16068a3ec48680069e867daac3967c29c5a
  | 8, 6 => 0x8da4a0398d9d41278d4494bd8cb9acb98ca1daac8c7af5e38c1f5b428c02962a8be55dee8bdcf9e08b31208a8a5dfa538a225a3f8a05908d8901f92b88e3b4d6889f072c888994d1888972e988553b9e884897f58829c9218811fef18810e0768706f82d86e82959866edea0864bd7ce85b5c98c85544cfb8514c83384fd79cf84cf08ca84abef3184a2e5e68497328f83e2842f83a7478f839a5b0b83530d0e82a0e4678193b2e781893f64811e8cb680cf09a480a60626801d00d07f99ef7f7f3e19877e584fb77e2ce4147dfe730f7dac4b4b7d56af557d458f287d20d78e7d10b4f17ce5377a7ccece6f7c8277537c03ef607b493b557b2de5a37b1cf282
  | 8, 7 => 0xa482445ca332df2fa315ebbba2fe22daa2f89961a219cce5a1f99f92a1943298a0ccfbc8a0a4390aa05d76a8a0120929a002903a9fb5a3069fa6f5999f9478ea9f8a30819f68a8679f60a81b9f161c089eff3b5c9ec092859e3bcc189e27089f9e14a0af9e0f73929d90fc569d34bf6a9cfae44c9c8a990b9c76cc119c4f5c8e9c2d8d1f9be095859b9120009ae4f72e99fc660d99f9873899b818a8995c7e07994468d6993fb8ef98d8ebcf983eef029793c34c97383e08972ac9ef97188d8f96e546a694ca98ed9275bb0c92575625923cdc0f920856149201b64591341b4490a871e5906cd1d19035213a8fc696028f63c2f08ed411f98e8444958e5b5808
  | 8, 8 => 0xbc00cc2dbb9df91bbb9477d8bb354a2ebac8c868babe7ac0b90bd2f0b8e4649cb8c595c8b7ca3328b7b85af0b77eb509b74314f5b73595dfb68033b8b5f3f617b5d464eeb5b1ac12b5303672b4f7d0abb4cd6360b47e50d6b42bd361b3ede505b2c8d7a1b2be76c8b1eed1ecb0dea830b0d076d1b0a205ccb035bc26b02493b6b020f96faf74ec45af260a10af1d0939aee2f3eeae78da55ae19ea50ade15bcfad88bb71acb235f3aca85e22ac08488cac06c499aba741d7ab887303ab5c56b6ab3ba194aab81ef7a9e68176a92eeb01a8ec3f60a869f60ba856acc2a7ed4b39a78fea8da7412e11a71401f5a6efef84a6b9760fa69e6a00a5def07ca55cca38
  | 8, 9 => 0xced11fdccea57d58ce6ba23ace62e738ce2cc8fdccb533a0cc9ff8cacc8d94e3cc464840c9fd13e2c9ca4098c99bcf93c96ef595c95bff45c9351a77c8e7d80ac8b6410cc89c7f9fc888a0d0c8770a04c85a2fcbc81fd3d7c81f031ec6de340fc6d8d35ec67d38bdc66073a5c5c03c17c4c66b10c4abe8d1c48acafcc404dde1c3e7cb06c31187b3c2c75249c2bf3a08c2bcb9dbc29e5fdac2795133c26484bcc1965639c149ce2ac0efa638c0d480debff50283bfe9b94bbfe5cb00bfd55b2dbfb33fd6bfa8576fbf2edc2ebf100d5abed9bcd6bed857f8bea81983be71a00ebe4fa861be0d633fbdd4b347bd392e7ebce2d9c6bc873f25bc6a7a0dbc23e9e1
  | 8, 10 => 0xe599c291e53efb9de45822c9e4435d46e439958fe348632de311e9b8e3016284e2d24b33e2a2ceeee1adf2dee19f0b8ce0c0605de084ee8ce0152f3adf030dccde545d02ddab8c32dda5b298dd84ae39dd778287dcd90103dc887696dc6a7cd2dc6412d0dc480f84dbf056e6db21a509db021685da943fc1da905ee0da41b0e6d9fce9a7d9cab7a8d9a671bad840fac4d8327811d7a911f4d73a36a7d6ce7d0ed6622fb0d64eeca0d5b97e78d58cdd46d4a39d1dd477408fd44210b9d4208965d3c4eec4d3a829acd3833d98d3607d44d283c91ad279f976d17670d6d1706509d0b224b7d09d23cad07e75c4d004750ecffd0e34cf7084efcf6d155acf511c5e
  | 8, 11 => 0xf896f1f4f8154f0df802b2b3f7b9b46cf79cef54f6efe800f6cffd84f699840ff63adbedf606c43af5c1e1c3f57eb712f566aea4f541f297f5081779f4babccef4b1402ff49da91ff410ce99f39b6382f38e5f5bf34cd559f32f362cf32e0685f191ebe5f1578a1bf146191bf08585f2f04f0c7df04a7ac4eff21729ef10c195eee6c193eeb3483feea9ec6cee1bda18ede0aa74ed71a877ed28ea7aecfa7975ec6d350cec0f9158ebc412aeeb7e7db9eb13f301ea9e2ce3e9a79f97e97364a9e8bb30b8e8ac9d5be87f90a4e849cc8ce7d3c92fe7d16286e7cae9a3e79cd046e770f61de70ad7efe69177c2e68949dbe66e16dbe63c48d1e6051f52e5ccaf69
  | 8, 12 => 0xffccff60ff8bf32eff8b4189ff29201cff10122aff061810fef4bc78fe49a1c1fdf1af4ffda2f005fd79f870fd252fc4fcf578c6fcd759f5fc4a8ea8fc37445ffbb4247afb8b5289fb40125cfa660d3ffa379c3afa2d26f0f9e7c7f2f949de1cf8bba07e
  | 9, 0 => 0xf9034649f8a07337f7c0f4dcf5c1e1c3e6e8fb92e0009cf6ddcf75e4d5db65ebcf043061c8e7d80ac1fff3ebc1d182e6c055872ab81f6c9eb7e8f329b1418643af6b4932a85a4709a1649e549ed41d53979e5bba95c6afa98aab6e5f807e4b48805f7c747c18378277cfa2d2757b427b672e5f966151ff5460f664b360d99f9b51f7e0ff51bc40eb4faac72242e3220139d9d4113939be7b388dcca531b3ba4b29120b7428166d1d2675dec51c0587e8154374e00c6f8f7606716fb106379493
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xa408163544201
  | 5, 0 => 0x31aa2100e4440202c40824078c1048080062881800c5105628824060043041c00a4083e20412022088040400000008008288280148107208804018d10080800a4083b1441203
  | 6, 0 => 0xc2282408005044132a2010200141103c688040580314808000000290440203c88804044110080c3420901000000050000000c00000018000000150441200c68804078c104808822010000000006c40824079510080c0062881e44402010000000a00000018822010063484200c68044079510080c0000001001441040000000c000000140000000e1141203c60824020000000b1a2010180000005002822098d10080f2a2010190440202000000059510080c008288290440200ca0824044110080f102090180141100c80824078d00880f2a4010000141100208804084110080b1020901e5440204c688040400000018000000180000005
  | 6, 1 => 0xc6880407913108040000003104402010000000b8c104810822010080000001002822039110080b102090100141103c68804064110080f2a20101800000020000000e00000000002088180000006002822000050440f2220101620412020000000591100804000000290440203c22824080050440f08a090265440201c408240800000008000000363041204002822038c104810822010231441203ca98040384504810000000200000002208804040000001400000036304120300000006c510480c0062881d0480200ca980408005044130062901e000e202ca80c406000000172020902640412000000000c00000018822010265406204
  | 6, 2 => 0xf95300813226210164041203c8988402000000032a0310000000005c88804058d10080c0000002611412030000000a4110080800a0881e5440203c80824080000000f282090100141101c40824000000001f08a09018000000620880401845048108220101654c020400188208004144140000003000c5105208804000000000c0000002800000030000000f8c1048072a201021044020300000000c510480f1820901e4440202c68804078c1048032a20101800c0102c80824078450480400a088180000006c808240195200800000000264041201c40824064110080c0000001904402000000000600000017202090064041200
  | 6, 3 => 0xc6880400411008040000003000000070000000b8d10080f2a2010063440200000822078d10080a826290180000002ca80c408000000100000002640412030028220641100813182090200000005002822080050440708a0902644c42020028220200000014000000380040102c22824084110080c000000163040202c808240800100408002088064041203c4082404000000140000002e20412030000000a0000001f1a4210000000003000000024110080b182090110440203208804060000000b2a03101800000070018a2060000000b1820902630412020000000b91310808000000162041201000000040010440f2a2010200000001
  | 6, 4 => 0x208804040000000b1a20101e2041201c020a404003004080000000800411010000000d8810480f182090162041200c4082404001004131020902000000000020a20a411008132020901800411030000000c0000000c822010163041202002822060031440f08a090190440203000000078001880800a0881e40412020000000800000018000000365041202c80824000000001a8262901e44c4201c888040400504412822090010440202000822079510080f282090100000004c2282406000000088220101e5440204ca80c4060000000882201010000000600080205881048132a6010200000005c22824098031480c0000002e5406201
  | 6, 5 => 0x28262901e2041204c40824040010440c00208800000000120880400000000031a20102654c02010000000c00000014008288280000003002822060010040b1020900e1141204c60824058810480c000000010440201c000c4040000000f1a421006444020200000001845048132a0310200100102
  | 7, 0 => 0xca900400000000148220101000c51030018a2079010480000000020000e102000000020031440c002088180000005c40824021a2008000000000d0441200000822020001840f0860900504c4201000000040e008804002008100002100208804018c104808000000365406200c8988402004144080000002e44402010018a20791100804000000300000005c88804040030040b182090200000007c620a4058d2108032a20100e44c4202c200440595100804000708164440201c8082404000000031a2010000000005a0880400000000180000003800c01040018a2061a210800822010080000006ca880402003004080000002e3440200
  | 7, 1 => 0x822020050441000000029044020200004205950188070a0110050402200c228240195100800000108100084100000000040000840c00a0881800000062088040800000014000000161141204ca900401800188028240100000000070500c4018d10080000208806444020100014200000000068220100e3484200000042059410480b188290100000003ca8804039501880c0000002e3041202c680c4000010440c0000003e20412000000000a000000140000002001411030000000d95200800822010080141103208804060050440000000028000000100282207845048071020100000c5100000822060e018804140110062440200
  | 7, 2 => 0xc600c4040010440f2a40100000000060000000b913008080062881d040a2000000000c000000131a201000000000200188209953008100000001800000050000000800100400006288180000003400804000000000c0000003000000010000000c0050440c00000030000000200082206000000032a201006444020200000005881048080000000000c01042088040384504806826290063484200c680c401952008032820901654c0201002822060050441000628818000000000000007810188000060881e2041200c8082409413008043420100000000060000000800000000000000365406200c60824038d2108031a2010063440201
  | 7, 3 => 0xc6880401901048031a4010006880200c408240200018408002008180000000000000024110080b1020900800401020018a207941048080000003800000060000000b90104800000000300000002c20044018830480322621008480e2010000c204000000171020901000411030000000c0040440a8220100654062010000c209950188072220101000c51030000000a0000001882201006114120000282209950188000000000e3041201c0908400000000148220101000c4104c8880405845048131062900504c1200000822080010440b1820900610c1200000802060050440c006208200040104c608240400100408000000280141101
  | 7, 4 => 0xd8c10480722201016348420020880400000000072a0310080000005c888040395300807102090165480200a098a400000000088220101644402010000c200411008068207100e4041200000042080000001b12201000000000600000001951008041c0110100000006c080c401883048028220900e20412000000000595300810008088100000006000042041a21080180201008380a200c6908400842008031820901634842000000000e0600880000000000000e102208804020050440c822010000002100a08044018450480708a090000002104c2282401885048030a01100000c110300188209840088000020081e3041204
  | 7, 5 => 0x80205412108000000003620412000000000990104804000708210440203000000078450480c346090064440202c688040188104808342090063041202ca08240400008407202090000000005000822000000001400208800000000500282207950188000001082000c5103c80824000000001b102090200141103000802079131080708a09008000000500000009913108080000002000000052088040141028800346290000141103c018a407800188080060880000021030000000c0031440c000000083806202208804040050440c00030811044020000282206005044100003082611412000000000006008800000308162041200
  | 7, 6 => 0xc8988402000184080000000800000000000420641100810000000300000005a08044020030440c0000001000000010000000c0050440f1820900e2041200c4082402001004100000000000c01050028220800000013102090163440200ca80c40041100800000000361141200c42824019010480f0203100104402000000000c00414407282090100000005ca8804018d100800006288180141104c6880403951008001c0110165406200002822060010040f2a201020000000220880402000000080060081000000060028220795100800000000300141101c68804000000001b1a01100000061020018a206003004040000003e00c5200
  | 7, 7 => 0xc22824079010480b10209016140220200080209911008088220100e1141201001002000e01880320209018000000300282200000000140000001e404120000000009413008040003080000000050008220600000003102090003802202000000061a100800006288180000006c6908400001004100062881e2041200c688040190104804002008180000004ca0824059510080710a090000000002208804078c104804000000290440200070044000000840b08a0900001411010000000b901048031820902000000022088040000300408006088180000005c80824040000000000000018000e10100000005413048031a4210000041104
  | 7, 8 => 0xc8880405410188032a20102644c4202001822079010480e822010080041103000000058d0188000000001654c0204c6082403891008030a40100038062000d082400001004100000003e2041200ca08240588100800342090080000004208804040031440c000000280000005c6908401950188040001081e30412030000000c001004100020881e0406202c40044018c40480800a088063041202c68804000e0188088220101e5406201c22824074100880100201000480e2020000000e001044000001081000000050000000c0000000f1020902000411030d100401951008001c01100104402020000000b95300807100310000000000
  | 7, 9 => 0xc2060010440f2201101068402000028220600000010002008180040102000000000000001c00000028000000500082207901048080003081654c0201ca90040188104803102090080000000c4082406000000130a01101000401010d202404003144000000001000c0102a0900401881048100000003800061020000000a000000140000002e14c02010000c20941018800342090000000003a0982401803148000062881e3041202000000040001840f0801100644c4202002822099410480800000026344020000080208005044100020082620412000000000a00000014822010080000006c22824020003840d8020100e5440200
  | 7, 10 => 0x20220241100809002010000000004001802084110080434201016114120120880402000084100020881e4440201c228240380314800822010163440200c68824000010040b1a201006444020100282207901048031a20101800000070000000841100807182090100000005c898840200000014006208265440200c40804000010040b2a20100000c4102000000060010440f2a20100e34412000018a207913108072a20101800000050000000000000008000000165480200ca80c400000000180000003000000060000c2098c504804000000265406200c68804099110080b08a090065406204000000060000000400a088010440200
  | 7, 11 => 0xd1804040010440000a088180000003a090040184504800000308100000003a081c400000000131020902611412002088040541018803106290064402202002822020000001b080110063484200000000040000001c342010050441200c6082402000000131a0110064440201ca80c4039131080b0a4010000000007002822060000001b2a4010065041202c6880400411008032820901000000060000000e1a104800240710100000007c60824018d210800000000180000003c68804020000840b2a03100c150120100282200001044040000002e0484200c60824059510080000a088180006103ca98040384304800000000380006102
  | 7, 12 => 0x28220600000014006208200000002c40824019110080b102090100040103002822098810480c0c0110000002100208804018910080308a090000000005c8082401950188031a2010000040104ca80c4080000001000030816114120100000007910188080062881e2041200ca8804019510081000a0880800c0104001802098c4148040000003630402020000000a000184100000001e548020000000006060088040062082000411030d108400411008008220100e3484200c228240284200800000000000000006208804020030440f2a031006204120200004204005044100000001800c01020001c20800000014000000280000004
  | 7, 13 => 0x8220800104400000308180000002000822040010440c000000162041201c8880403411048031a2010080000006c68804000000001c000108180041100c8988404003004080000000e4041200ca8804021a100808822010000141101c2282401952008018a60900654402030000000a1a1048000020082000c4104000000080000001c0020881904402020000000c003004040003080001411010000000a000000171020900e30412010000000a411008031a20100000000060000c2020010440c000000080002104c6082402411008000020081654402000000000b8c1048083462900000c4104c608040200000002822010000141100
  | 7, 14 => 0xc2004404c53048031020900e20412000000000c12008804000108180141100a080c400000000140000001620412020018a2060050440c0000003601052020000000f8810480b1003100000000050000000b94104808000308180041103c40804018131080800a0880e5406200c8880402001004080020081e20412020002420584404808002008200002102c6908401881048000062881e304120100000006000000040003081d0402200c22824019131080b0a0110010440202c418a4000000000f1820900654802000000000a000000172a0310065406201ca80c40200000017202090065406203ca80c400000084100000003e1141201
  | 7, 15 => 0xc22824020010040c00000020000e10000000003881048000000001e5406204c40824041a1008000000001e3484200a0804403911008072262100e34402030018a2060000001c0000003e2041200000000040000001b1001100654c020100000000001004100000000e2041204c888040594104808346210165440201ca8804060000840d88601010000000600000002120188040000000038022000000000a0000000034a0900000000010000000241100804000000362041200c600c402000000132262100800000026218040241100804000908100012102c2282402000000068220100104402020000000e0050440c0000002e0484200
  | 7, 16 => 0x4200005044031a40100000021040000000a4110080b0a01101614c0202ca80c407410188008220100001411000000420984504800822010006841202c2282400411008130062900611412040020a20a0050440f0082900800c4104c88804040031040b282090100000005c2004405803148032a0310000000000c4082402000000140062881800c41010d20a40400000018002008200000005001002018c10480a8203100d0402200c690840000000013102090000041103c6880404000000172a2010263440200000000060600880800030818000000120880404000000172a6010080000007ca880401845048041c0310000000006
  | 7, 17 => 0x20880405901048080000002000000010000000a001004100000001800411034008040195100803102090080141103c898840400300410000000110440200c6882400000000000001080800000050300440400300408000308200006104208804039110080708a0900800000040000000c003104101401100630412020d0824040000000c000000363041201000000019510080708a0900e3041201ca08240541038800000308200141103c80824000031040b2a0310000002104000000060050440f1820901640412000000000d9530080400010810000e103c80824098d100803008290080000005000000098810480b2a20100e2006200
  | 7, 18 => 0x941018804822010150406200c408240000000010000000084802202c4082404000000180001081e4440201c6880400005044128201100000c51030000000c0000001b1a42100000000060000000a00000010000000300000007ca880403953008071a42100654402000000000d4131480c0000002620412010001c20990104800000000350505201002822020a00880000000028000e102208804018520080318209010000610100000004000000188220100800000050018a2060050441000000020280620000282207850088032a2010000000003000000078d10080308a090000000006c4082406002104000001081e1480200
  | 7, 19 => 0x80209413148000000002e3040201c8880405891008000000003654402000000000c001004032262100e4041200a090840141038803202090200000007000000040000001c0000002800000020d18040400000014000000363440200c408240795100800240310162041202c4182401941048080003081e30412020018020800504410000000100000005c620a4040000000c000000100000000002822080050440f1820901000000040000000b952008031801101620412002088040000008408822010260006200c2282401881048032a03100800000060018a20784504812820910082806200c608240800504400000308181802202
  | 7, 20 => 0xc80824060030440c00010818380a200000000021a1008071a2010050440200c8988403950188000000002e4041204002822039010480f102090180040103c600440400104408000000165440200000000099501880f226210163041200ca80c4020000001082201006304120120880400842008008220100e114120020880406c530480308a0900e1141203090044058c10480b086090000000002c688040641100813102090100000007000000040000000b1820901654402030008220390104803188090080000005c020a4040000840b1820900e54802000020a2038d1008032a4010000000003c4082403800188032a0310200000001
  | 7, 21 => 0xc080c4018830480000a088262041200c6282403410288000000002d0484200c8988402000000080000002644c4202ca9804020e028800000000084802202c89884058810480c00000000000000500282206005044100000000e2002200c6880400003104130a0110000041102ca80c4018910080310209016540620000082200c0100808000000062041200c608240995100800000000280141104000000060010440f22209016010520200000006000000080020082001411010000000b885048000000001d0480200c418a4018c10480800200820000000720880401845048000009080e34402020000c208005044132a2010200000006
  | 7, 22 => 0x208804000050440c346090062041201c2282401950188032a0310250441200c808240995100804000000180000006000000078810481310201006204120000082206001044040060881e3041201000822060000000c0000001800000020000000a0050440c822010106941201c6082408000000140001081e34402030000420841100810000000361141204000000040000841000a088061141201c6908401881048072a20101800c4104c88804041201880b2a20100000000060000000d911008040000002e4441202ca80c4020003840f2a03100644c42020000c20784504800000000300141101ca880403881048080000001e14c0202
  | 7, 23 => 0xc400c4018d200800008288100000003c000c4000000001400a0881e5041202c40824034140480400000010000610082a024059010480f202090000000006c40824020000001800200820000000400000006000000180062881e2041202c69084000030440c0000000000000070000000a00000011002010000000001ca80c407891008000062881e3440200c808240041100804822010100002102208804064110080308a090180000002c228240995200800000000062041200ca9004018d0088032a60102000000060018a20600310404000000286941200c6880405941048080000002e444020100080208001004100000001800c4104
  | 7, 24 => 0xc2098810480800a088200000003ca80c4000001840b2a6010080002102a090040000000018000308190440200
  | 8, 0 => 0x8005044100062880000000040000c2000031040400000020008010000188204000484040007080000c4102000000040001840000208800010510200080202003104100000000800411000008220400008400004008000002100001802020000841000a0880800061000000c20000000000000708000006101000042060010441000010810000000300080206000384040080881000c41010008020400310408000108000006103000802020000840000a088000000004002822080030440000828810000a1000020a20400028400000108180040100000000060000000c0007082000061020000c2000000000c006008080006104
  | 8, 1 => 0x6002104000007080000c510000014200000384040000002000c110000000008005044000000000800000050000c2020003840c00628800004010100000006004144040062881800c0102000802020000840000200810000610200188204004044080020880800401010000000c004044080001082000021010000c20600000010008288080002101002822020004840800010800014110000004202002004000001081800061020001c20000018400000000200002101001882020000840000000020000a100000000080000840c00808808000e102000822040010440c0020880001011010028220000000018000108100000004
  | 8, 2 => 0x822020001841000628800000210000000004000084040080881000401020001c2080000840c000108000000003000000060003840c0000001801411000020a2040000000800600810001210200000006000000100000002000021000000c204001044080003080800401000000c20200018408002088200000003001082000050440000000018000210200000000000000100042080000000020000000c00000004000000200002104000802000003840000010808004010100004202003004040000001800021020018020200018404000508000006101002822060010440400600810000610200000008000184040020881000c5100
  | 8, 3 => 0xc204003044000020880800121010000420400100404000908080006100000042020004840800200808000e10100000006000084080020081000c4104000000060000000c0060880001011010018220600300408002088080041100000042000041440400420800014110100000000000000180003080000c010100000000000184040000002800841000001420000000014002088000040102000000040000840400000028004110200282206000184000001081000061010000420000000010006288000000002000242020021040000400800008010000182200000000100020080000061000018020800000010000708100006100
  | 8, 4 => 0xc202000184040003081800000040001c208000184000003080801011020000000c0010440000000018000610200000008001004000003080800021010008020000414408000000200000004000000060010041000208808000e10000000008000484040000000000021010000c2020000840400030800000e1010008220600210400000108100000004000042000050440400a08808000e10200004204001004080062881800000060020a202000000040001082001411000000c20400414404000000200080100001882020000000c0000002000000030020a204001044080020880000061000000c20800300408002088000000004
  | 8, 5 => 0x18a2000010040800a088000000004000822040040440400000008008410000188202002004000003080000061000001c204000484080000002000021020000c2080010440c00200800004110200004202003144000001080000000060000c20400000010000108000141100000042000010040800010820000e100002822020003840400030810000000300000008003044000040080000401010000c200000084000020881800000050018020800104400000000280000003002822020000840800620808000000400182200003104080000002800021020001c204003144000040080000c01010000000600038400000308000006101
  | 8, 6 => 0x80050440400090810004010000000006001004000020080800401030018a206000184000001080000021000000420800028400000000280000002000000060002840000010818004110000000006002004000042080000021020000c206000184000080880800000030020220200000000000108180105102000000080000840000090808010110200000006000484040000001800c51000000c200000184040000000800c010100000004002004000005080000c01020010820000018408000108100002100000822020000000c00600820004010000000008001004100000002000021000000c20800008404000108100105101
  | 8, 7 => 0x188204001044000001080800c510300080204000184080001080800c41010020a204001004100000001000c11000000c200000184040003080800021000000c2060030040400a08800000610000004202005044000000002000061010028220800028400006008100041100000822020010040000010820000610200004206003104040000001000c41010000420400000010000108000002101001882040000840c006288000000003000000060002840000000020000210000202202000384000060080800401000000000c000084000062880000061010000c200000184100080881000411010008220200310408002088100006102
  | 8, 8 => 0x20a202004144040082881000000050000c200004144080000001800021030000420000018400006088180141100002822080030040800030810000610200080202003104040001080800c01010000420200008400000308200002102000822040000001000010800000000500202204000000100001081000c0101001002000001840c00608800000e1010000c202003044000040080000021040001c20000100404004208000084100000822000010040c0020080000c410400024204000184080082880800c0102000000060050440400000000000610200000008001004000020880001011010018220000300410000308000006104
  | 8, 9 => 0x182206000284000007080800c4101000042040050440000808810004010200082202001004100000001800801000018a2000001840400828808000000300000006000084000003081000411020000c20000200400000308200006100002822000050440400a0881800000030010820000304400000000180006100000802000000840400200808000e1000008020600008400006208100002101000000080000840800200810000e1010001c2040000000c0000002000411010010020000304400000308180006100000822020000000c0003080800061000000000a000000040060880000411020001c200000484040007081800c4102
  | 8, 10 => 0x6000084040003081000021010001c2040010040400200800000000500004202000084080000001801411000000420200000010000308100105102000000080000000c004008000006104000142000000000c0000001800401000000c20000000004000708000000004002822080010040800420800000610200108200000084080020880800c5100000042040003840000010820008010000000006000184040080880800061000001420000018408000000300084100001882020000000c0020080800121020000000a000000100020881000021000000000600104400000000300002101000822000001840c006288000041104
  | 8, 11 => 0x4001044000000002800411010008220600000018000308080006100000802020000840000000000004110400004200003044000080880800021040020a20400000010002008180002102001802020000000c000908080084100000000000004840800070808000210100004200000384040003080000401000000000600300404000708100006102000042040001840400200810004010000000000004144040060080800401000020a20200310408000108000000004000822000000000c0020882000c410400202202000084080000001800061030020220200018404008088100006103000822040004840400a088180000001
  | 8, 12 => 0xc01020000c202003004080003080800021010000c20000008408000308100041100000802080031040400a088080012102000000080001840000628800000000600000008003044000001081000021000008020000038408000000200002100
  | 9, 0 => 0x200000004000000100000000000000020000000c000000100000000000000000000000c000000100000000000000000000000400000000000000000000004000000040000001000000040000000200000008000000080000003000000000000000000000010000000400000000000000000000000800000030000000000000010000000100000001000000000000000000000020000000200000002000000040000001000000020000000000000000000000000000001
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
  | 3 => 5
  | 4 => 50
  | 5 => 190
  | 6 => 482
  | 7 => 413
  | 8 => 159
  | 9 => 13
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 2
  | 5 => 18
  | 6 => 350
  | 7 => 1548
  | 8 => 793
  | 9 => 48
  | _ => 0
def facts : List SliceFact := [(Restriction8.dom, Restriction8.roots, Restriction8.goal, 9), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 9), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 9), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 8), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 8), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 7), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 6), (Restriction25.dom, Restriction25.roots, Restriction25.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 223, 8, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction25.lower⟩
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
private theorem tagChecked_216 : ∀ i, 216 ≤ i → i < 223 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 7 216 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 223 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36)) (range_split (range_split tagChecked_48 tagChecked_60) (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)))) (range_split (range_split (range_split tagChecked_108 tagChecked_120) (range_split tagChecked_132 (range_split tagChecked_144 tagChecked_156))) (range_split (range_split tagChecked_168 tagChecked_180) (range_split tagChecked_192 (range_split tagChecked_204 tagChecked_216)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 5 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 5 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → dat.check 3 i = true := z3_0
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 50 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 2 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 50 → dat.check 4 i = true := (range_split (range_split z4_0 z4_12) (range_split z4_24 (range_split z4_36 z4_48)))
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
private theorem z5_180 : ∀ i, 180 ≤ i → i < 190 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 10 180 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 190 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 z5_84))) (range_split (range_split (range_split z5_96 z5_108) (range_split z5_120 z5_132)) (range_split (range_split z5_144 z5_156) (range_split z5_168 z5_180))))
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
private theorem z6_480 : ∀ i, 480 ≤ i → i < 482 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 2 480 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 482 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48))) (range_split (range_split z6_60 z6_72) (range_split z6_84 (range_split z6_96 z6_108)))) (range_split (range_split (range_split z6_120 z6_132) (range_split z6_144 (range_split z6_156 z6_168))) (range_split (range_split z6_180 z6_192) (range_split z6_204 (range_split z6_216 z6_228))))) (range_split (range_split (range_split (range_split z6_240 z6_252) (range_split z6_264 (range_split z6_276 z6_288))) (range_split (range_split z6_300 z6_312) (range_split z6_324 (range_split z6_336 z6_348)))) (range_split (range_split (range_split z6_360 z6_372) (range_split z6_384 (range_split z6_396 z6_408))) (range_split (range_split z6_420 (range_split z6_432 z6_444)) (range_split z6_456 (range_split z6_468 z6_480))))))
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
private theorem z7_408 : ∀ i, 408 ≤ i → i < 413 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 5 408 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 413 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 z7_36)) (range_split (range_split z7_48 z7_60) (range_split z7_72 z7_84))) (range_split (range_split (range_split z7_96 z7_108) (range_split z7_120 z7_132)) (range_split (range_split z7_144 z7_156) (range_split z7_168 (range_split z7_180 z7_192))))) (range_split (range_split (range_split (range_split z7_204 z7_216) (range_split z7_228 z7_240)) (range_split (range_split z7_252 z7_264) (range_split z7_276 (range_split z7_288 z7_300)))) (range_split (range_split (range_split z7_312 z7_324) (range_split z7_336 z7_348)) (range_split (range_split z7_360 z7_372) (range_split z7_384 (range_split z7_396 z7_408))))))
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
private theorem z8_156 : ∀ i, 156 ≤ i → i < 159 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 3 156 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 159 → dat.check 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_12 z8_24)) (range_split (range_split z8_36 z8_48) (range_split z8_60 z8_72))) (range_split (range_split z8_84 (range_split z8_96 z8_108)) (range_split (range_split z8_120 z8_132) (range_split z8_144 z8_156))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_12 : ∀ i, 12 ≤ i → i < 13 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 1 12 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 13 → dat.check 9 i = true := (range_split z9_0 z9_12)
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
def target (x : Fin 7 → Bool) : Bool := (312082531822700055467283914103917676680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [12, 7]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [13, 0]⟩, ⟨.or, [14, 1]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114825

theorem PEqualNP.Outside.L_meta_114825 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312082531822700055467283914103917676680 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312082531822700055467283914103917676680 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312082531822700055467283914103917676680 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312082531822700055467283914103917676680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114825.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [12, 7]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [13, 0]⟩, ⟨.or, [14, 1]⟩, ⟨.and, [15, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
