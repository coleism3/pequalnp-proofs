import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115061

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
def dom : Nat := 0xf000f000f000f00000000000000000
def goal : Nat := 0xe000a000a000800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (69, 71), (69, 85), (69, 101), (70, 71), (84, 85), (86, 87), (86, 118), (100, 101), (102, 103), (102, 118), (116, 117), (116, 118),
  (68, 71), (68, 85), (68, 87), (68, 101), (68, 103), (68, 117), (68, 118), (69, 119), (70, 119), (84, 119), (86, 119), (100, 119),
  (102, 119), (116, 119), (68, 119)]
def dictW : Nat → Nat
  | 0 => 0xa000a000a000a00000000000000000a000a0000000000000000000000000a0000000a0000000000000000000008000800080008000000000000000005000500050005000000000000000003000300030003000000000000000000000f0000000f0000000000000000000000000f000f00000000000000000
  | 1 => 0xe000e0000000000000000000000000e000c000e000c00000000000000000e0000000e000000000000000000000c000c000c000c00000000000000000c000c0008000800000000000000000c000c0000000000000000000000000c0008000c000800000000000000000c0000000c000000000000000000000
  | 2 => 0xf000a000f000000000000000000000f000a0000000000000000000000000f0008000f000800000000000000000f0000000f000000000000000000000f0000000a000000000000000000000f00000000000000000000000000000e000e000e000e00000000000000000e000e000c000c00000000000000000
  | 3 => 0xf000f000f000000000000000000000f000f000c000c00000000000000000f000f000a000a00000000000000000f000f000a000000000000000000000f000f0008000800000000000000000f000f0000000000000000000000000f000c000f000c00000000000000000f000a000f000a00000000000000000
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
  | 3, 0 => 0xb51874d55874ed1864d4d874d5d874d61854d51274d51c74d35874d52244fc9874a3d874d52074e51874d51674d65074f51474d51874dd1874
  | 4, 0 => 0x1aa31475d518712ea9261d7baa30ebaa4587506a8712034c3853daa30ebaa30e45fea8c3aea8c381754620ebaa30e1506a8c1a6b3461d75461c6baa30e6505187026a8c39541aa30e9ac51875
  | 5, 0 => 0xd51874
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xf59155c7e31b016bc0655925b341ea48a65fe269974d996c867e2e1377c6d88171de7fcf70a7958669cbef2462847199409581bc3c6a28c01bbd35860f1b7fff0ef0099f0b634c2101fa6b39
  | 4, 0 => 0xfd7a5fd7f8e97d9bf3f5398adc1261c8da307fd5cf7750c4c861db23add687209ef5dcd48f81d2da8b13ba7b7f2a7e226f1e47e26b9e6f5c6b82e7943f47bd872aeaf6092388561b15bc8d910b634c21075a12e6
  | 5, 0 => 0xb634c21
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
end Restriction0
namespace Restriction1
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
end Restriction1
namespace Restriction2
def dom : Nat := 0xf000f00000000000f000f000000000
def goal : Nat := 0xe000a00000000000e0008000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1246170260807362054288341569560903680, 37, 101)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xf0f00000f0f00000000000000000
def goal : Nat := 0xe0a00000e0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xf0f0f0f00000000000000000
def goal : Nat := 0xe0a0e0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction4
namespace Restriction5
def dom : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def goal : Nat := 0xe0e0e0a0e0a0e0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (69, 71), (69, 77), (69, 85), (69, 101), (70, 71), (70, 78), (76, 77), (76, 78), (84, 85), (86, 87), (86, 94), (86, 118),
  (92, 93), (92, 94), (100, 101), (102, 103), (102, 110), (102, 118), (108, 109), (108, 110), (116, 117), (116, 118), (124, 125), (124, 126),
  (68, 71), (68, 77), (68, 78), (68, 85), (68, 87), (68, 93), (68, 94), (68, 101), (68, 103), (68, 109), (68, 110), (68, 117),
  (68, 118), (68, 125), (68, 126), (69, 127), (70, 127), (76, 127), (84, 127), (86, 127), (92, 127), (100, 127), (102, 127), (108, 127),
  (116, 127), (124, 127), (68, 127)]
def dictW : Nat → Nat
  | 0 => 0x3030303030303030000000000000000020202020202020200000000000000000101010101010101000000000000000000000f0f00000f0f00000000000000000000050500000505000000000000000000000303000003030000000000000000000000000f0f0f0f00000000000000000000000000000f0f00000000000000000
  | 1 => 0xa0a0a0a0a0a0a0a00000000000000000a0a0a0a0a0a000000000000000000000a0a0a0a0808080800000000000000000a0a08080a0a08080000000000000000080808080808080800000000000000000707070707070707000000000000000005050505050505050000000000000000040404040404040400000000000000000
  | 2 => 0xe0e0e0e0000000000000000000000000e0e00000e0e000000000000000000000d0d0d0d0d0d0d0d00000000000000000c0c0c0c0c0c0c0c00000000000000000c0c0c0c0c0c000000000000000000000c0c0c0c0808080800000000000000000c0c08080c0c080800000000000000000b0b0b0b0b0b0b0b00000000000000000
  | 3 => 0xf0f00000a0a000000000000000000000f0a0f0a0f0a0f0000000000000000000f0a0f080f0a0f0800000000000000000f080f080f080f0800000000000000000f010f010f010f0100000000000000000f000f000f000f0000000000000000000e0e0e0e0e0e0e0e00000000000000000e0e0e0e0e0e0c0c00000000000000000
  | 4 => 0xf0f0e0e0f0f0e0e00000000000000000f0f0c0c0f0f0c0c00000000000000000f0f0a0a0f0f0a0a00000000000000000f0f08080f0f080800000000000000000f0f03030f0f030300000000000000000f0f01010f0f010100000000000000000f0f00000f0f050500000000000000000f0f00000f0f000000000000000000000
  | 5 => 0xf0f0f0f0c0c0c0c00000000000000000f0f0f0f0a0a0a0a00000000000000000f0f0f0f0a0a080800000000000000000f0f0f0f0808080800000000000000000f0f0f0f0505050500000000000000000f0f0f0f0000000000000000000000000f0f0f0a0f000f0000000000000000000f0f0f080f0f0f0800000000000000000
  | 6 => 0xf0f0f0f0f0f0c0c00000000000000000f0f0f0f0f0f0a0a00000000000000000f0f0f0f0f0f000000000000000000000f0f0f0f0f080f0800000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x9c6fffe1f81e128bfffc31033e0fffff801fffc03ffff0000ff
  | 1 => 0xf6dfffff8e39e002000000003fdb3ffffe38e04e3ffff0fc0ff
  | 2 => 0x1fffffffffffffffbffffffff80490000038e30
  | 3 => 0x1000000001e00000000000000000000000000000000000000
  | 4 => 0x900000071c0010000000e00000400000007007b6fffffc71cf
  | 5 => 0x8000000700000200000003803ffbffffffff80490000038e30
  | 6 => 0xf6cfffff8e380a48000330c30024c00001c71f8490000038e30
  | 7 => 0x6000001e00000a48000330c3014900006618602920000cc30c0
  | 8 => 0xf7dfffff8ff9fef9fffff1ff038fbffff81ff831c0000f03f00
  | 9 => 0x6bb0001e77e7ed740003cefcc18e4000781f87b1c0000f03f00
  | 10 => 0xffeffffffffe0f800003ff0001c900007e186039e0000fc3fc0
  | 11 => 0x7d20001ff9c60f820003ff003df000007fe0003e00000ffc000
  | 12 => 0x7fa0001fffe60ff20003fffc3dfe00007fff803f20000fff0c0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x8081201400000a0811012800003f801bfb80000070000f3
  | 1 => 0x5554a8a29c000aaa951453800000000000000007870dc0fb
  | 2 => 0xfff0222010422001fbbbfdf7b8002a225596500005444ab2ca0
  | 3 => 0xfff5776a9a6bfffeaee1534c33ffd5c8aa610cfffa939509315
  | 4 => 0xfffaaa1575c01fff5446ae2847ffe8a8d15708fffabbb54d35f
  | 5 => 0xfffff01ff9011fffe1e3c8fc13ffeaaad5d758fffd555abaeb1
  | 6 => 0xfffcccd9a69c5fff999b34d38bffffffffffffffffffdffffbd
  | 7 => 0xffff071e43609fffbffb77dfbbfff7bfeedbfbfffe777cdb6f3
  | 8 => 0xffff5f5ecfe9dfffe1e3c8fc13fffc3e791fd27fff878f23f04
  | 9 => 0xfffffffffffffffff5f7eefed7fffdfdfb7fafffff979f2bf15
  | 10 => 0xfffff89ffd951ffffe03ff2023fffff37ffe757ffff7fffbff7
  | 11 => 0xfffffabffdd73ffffeefff6d7fffffdcffed8efffff91ffca19
  | 12 => 0xffffffbffff7bfffffeffffd7ffffffc7fff867fffff7fffefb
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x30a193
  | 3, 0 => 0xb246994c2850f4a9c6564aa47194c207194aa07594
  | 4, 0 => 0x2a81a60f5aa26943d5a5d650f5aa0719517081c50f5a9a6562d6f81a48f5aa46992d6a81c64b5aa0699316a91a64f5aa07193d40aa07194b606943d6a81e50f5aa07543d6a95a50e5aa06d43d6c91a50f5b207143d6996050f5aa16943d6e81a50d5
  | 5, 0 => 0xa9a65650f60206942415aa06943ca602068f1c1501a50f1015aa069950b6aa069550f6caa81a50f6aa781a50f6aa07143cb6aa381a50f6aa06943cc6b2a81a50f602a91a50f502a81c50f5aa06943c06baa7da50f6aa06943ce6aa06943c86aa06943c66aea81a50f6aa06943c26aa06993cb6aa695a50f6aa681a64f602a81a64b5aa069440f6aa06944cf6c6a95a50f6aa069444f6b206943cb6cea81a50f6
  | 5, 1 => 0x2a81a2475aa06943c56aa06943c36
  | 6, 0 => 0xaa06943c76aa06943c9602a81a5095aa069950f602a81a3c75aa581a50f60206943c15aa06943cb6aa681a50f6c6a81a50f6
  | 7, 0 => 0x2a81a50f5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x7cd40db0
  | 3, 0 => 0xfd089e31a66a1c3f7be48ba36dff6e01620a57e10beacba8
  | 4, 0 => 0xc844ac91c8449e7fbf738dd3b16829bf8ba0667073ef000172e7eeb76609e25f6153eebb5e64b06e5157bfc24ca1cc1e43f71c1b439c099b397b4f453580da3734d176d529321f54269eacc021e8b91c21dec4571c19e12a01dd5f96
  | 5, 0 => 0xe9dda06ae22e11dace5f7639ccadeb08c5ae9353bbcfecf9b1da4b79b02f7471a9729e1d9ea17dc29ce751d7903b853b8ae9fd4a885ef1ba87fabefd75a6ff2b72431e4e6d8d2aaa657ba9bc6247d0805c247ff556e935b8557c9a2d4e2f3675474a03b244ac407c43922275414f1d063c01907926cb53c8243b515d1f4f62141a23335319f32d7a11a24fe9
  | 6, 0 => 0xfc932020aba10a59a2f65a5694c07b808f22127c786484f46af3056565979f08623a7b923df7bb31
  | 7, 0 => 0x483acc68
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xb3e16fba8ad8014888d98d9a2518126e
  | 4, 0 => 0xfd3f13129c18be9f8de8030182a2e4388110ede672431e4e6ceda7db664e082e5fe28d74518ab0ec4e3374e248aae77a483acc6847c1431e42b49c863e7c38c13ae2ffd739727e8d2cb6dd761ddf620c05711f1c
  | 5, 0 => 0xfc932020dc494d1dca1544eac714f54cc6e7e30cbad802cab7bcc2c2b2541666aba10a59a9a96663a2abffe8a1c00a5aa12c4a529b73878d9aacd91c973b23c895d51e898d72e32d89f46ced828d4e57813f493680283bf07f1791017b78d614799e9b537866900377c9837173cdc9a772799d2a6c4aab156b153fd468ed879f58c75e85556f8e3c54f1cd7750cd6cf74ab574b0483acc6844aac73e3d5a68103445a14d33bb3cae302fd38e2f25a8c72b9af14a29947e5a2875cbb61fe764fc1e6ba7e61ca8e8b41c033da11ad0aeab0e44ed8f03462c2d00aaad3f0096c29c
  | 6, 0 => 0xfbba458beed1d317dc494d1dc3975e74c0ae1d989fe7a2534eedd875483acc683cf3ae0632b7553f2e9e9e152838d03e16c94ea108b0cb05
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x82980403093008048220100424c0201
  | 4, 0 => 0xc51010000000000000006102090000000001848804000031440a1a2010000000000000000024110080000000010000000000180202411008008220100000c010100000004000000040000000c3440200
  | 5, 0 => 0xc200000000040001080000851000000000200000008000308000002100000042000000840000208800000000200000002001044000000000000411000000c2000000840000208800000000100102200000000040040880000000000000c2000000000400200800000e1000008220000100400004288000085100000000000003840000000000000000200000000000000000064880000000020000000400000004000000080000000000000040000000400000008000000100182200000000040000000000000020000000000018400006488000000002
  | 6, 0 => 0x80000000000000020000000000000010000000000000000000000000000000000000000000000000000000000000000000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 23
  | 5 => 35
  | 6 => 10
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 4
  | 4 => 21
  | 5 => 56
  | 6 => 14
  | _ => 0
def facts : List SliceFact := [(Restriction0.dom, Restriction0.roots, Restriction0.goal, 6), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 52, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffff000000000000ffff0000, 16)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction0.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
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
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 52 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 4 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 52 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true := z2_0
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
private theorem z4_12 : ∀ i, 12 ≤ i → i < 23 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 11 12 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → dat.check 4 i = true := (range_split z4_0 z4_12)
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 35 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 11 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 35 → dat.check 5 i = true := (range_split z5_0 (range_split z5_12 z5_24))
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
  · exact fun i hi => z2 i (Nat.zero_le i) hi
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
end Restriction5
namespace Restriction6
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0e0a0e0a0e080e0e0c080e0a0c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320265757102059730301108577278172856320, 13, 77)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0xf000f000f000f000f000f000f000f0
def goal : Nat := 0xe000a000a0008000e0008000a00080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1246170261097508678214430261782773760, 37, 101)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xff00ff0000000000ff00ff00000000
def goal : Nat := 0xea00a80000000000ea008800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f0, 28)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction7.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0xffff000000000000000000000000
def goal : Nat := 0xeaa8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f0, 28), (0xff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction9
namespace Restriction10
def dom : Nat := 0xffff000000000000ffff00000000
def goal : Nat := 0xeaa8000000000000c88800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5192217630372313364192902785269760, 37, 101)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xff00ff000000000000000000000000
def goal : Nat := 0xea00a8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f0, 28), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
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
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def goal : Nat := 0xe0e0e0a000000000e0e0c08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(319019586766684685915109528259484712960, 38, 46)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xf000f000f000f0
def goal : Nat := 0xe0008000a00080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(67555025202708480, 22, 54)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xf0f0000000000000f0f0
def goal : Nat := 0xe080000000000000c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction14.lower
end Restriction15
namespace Restriction16
def dom : Nat := 0xf0f00000f0f00000f0f00000f0f0
def goal : Nat := 0xe0a00000e0800000c0800000c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4886793063879824343034704439541760, 69, 101)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction15.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeaeac88800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xf0f0f0f000000000f0f0f0f0, 28), (0xff000000ff000000ff000000ff00, 8), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction16.lower
end Restriction17
namespace Restriction18
def dom : Nat := 0xf0f0000000000000f0f000000000
def goal : Nat := 0xe0a0000000000000c08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (37, 39), (37, 101), (38, 39), (38, 46), (44, 46), (45, 47), (45, 109), (100, 101), (102, 103), (102, 110), (108, 109), (108, 110),
  (36, 39), (36, 46), (36, 47), (36, 101), (36, 103), (36, 109), (36, 110), (37, 111), (38, 111), (44, 111), (45, 111), (100, 111),
  (102, 111), (108, 111), (36, 111)]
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
end Restriction18
namespace Restriction19
def dom : Nat := 0xff00000000000000ff0000000000
def goal : Nat := 0xea00000000000000c80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction18.lower
end Restriction19
namespace Restriction20
def dom : Nat := 0xff00ff0000000000ff00ff0000000000
def goal : Nat := 0xea00ea0000000000ea00c80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953138925153547608845486851159490560, 41, 57)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeaeaeaa800000000eaeac88800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (33, 35), (33, 49), (34, 35), (37, 39), (37, 53), (37, 101), (38, 39), (38, 46), (38, 54), (41, 43), (41, 57), (41, 105),
  (42, 43), (42, 46), (44, 46), (45, 47), (45, 61), (45, 109), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57),
  (58, 59), (58, 62), (60, 61), (60, 62), (97, 99), (97, 101), (97, 105), (97, 113), (98, 99), (100, 101), (102, 103), (102, 110),
  (102, 118), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110), (112, 113), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (32, 35), (32, 39), (32, 43), (32, 46), (32, 47), (32, 49), (32, 51), (32, 53),
  (32, 54), (32, 57), (32, 59), (32, 61), (32, 62), (32, 99), (32, 101), (32, 103), (32, 105), (32, 107), (32, 109), (32, 110),
  (32, 113), (32, 115), (32, 117), (32, 118), (32, 121), (32, 123), (32, 125), (32, 126), (33, 127), (34, 127), (37, 127), (38, 127),
  (41, 127), (42, 127), (44, 127), (45, 127), (48, 127), (50, 127), (52, 127), (56, 127), (58, 127), (60, 127), (97, 127), (98, 127),
  (100, 127), (102, 127), (104, 127), (106, 127), (108, 127), (112, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127), (32, 127)]
def dictW : Nat → Nat
  | 0 => 0x444444440000000044444444000000003f3f3f3f000000003f3f3f3f0000000033333333000000003333333300000000333333330000000000000000000000003030303000000000303030300000000022222222000000002222222200000000111111110000000011111111000000000f0f0f0f000000000f0f0f0f00000000
  | 1 => 0xa0a0a0a000000000a0a0a0a000000000888888880000000088888888000000008080808000000000808080800000000077777777000000007777777700000000707070700000000070707070000000005f5f5f5f000000005f5f5f5f000000005555555500000000555555550000000050505050000000005050505000000000
  | 2 => 0xe0e0e0e000000000c0c0c0c000000000dddddddd00000000dddddddd00000000cccccccc00000000cccccccc00000000c0c0c0c000000000c0c0c0c000000000bbbbbbbb00000000bbbbbbbb00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaa888800000000aaaaaaaa000000000000000000000000
  | 3 => 0xeeeeeeee00000000eeeeeeee00000000eeeeeeee00000000cccccccc00000000eeeeeeee000000000000000000000000ee00ee0000000000cc00cc0000000000ecececec00000000ecececec00000000eaeaeaea00000000eaeaeaea00000000eaeaeaea00000000c0c0c0c000000000e0e0e0e000000000e0e0e0e000000000
  | 4 => 0xffff808000000000ffff808000000000ffff111100000000ffff111100000000ffff000000000000ffff000000000000ffa0ffa000000000ffa0ffa000000000ff88ff8800000000ff88ff8800000000ff00ff0000000000ff00ff0000000000f8f8f8f800000000f8f8f8f800000000f0f0f0f000000000f0f0f0f000000000
  | 5 => 0xffffffff00000000ffff888800000000ffffffff000000000000000000000000ffffff8800000000ffffff8800000000ffffee0000000000ffffcc0000000000ffff888800000000ffff888800000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x49124c40000000c63020c63c0380004095000000000000f0038e3bdb52d40fffffffce7220ce44000b6cdb33fffffff39ce1f39c3e07
  | 1 => 0x24a922a0000000318dd031831c4ffdfff7ffffffffffe3fffffe3fdb56dd5fffffffce722fce7ce3b5b540000000000ce722f0000000
  | 2 => 0x49324cc0000000c631e0c63c1f8fffff7bfffffffffffffffc7fc7fffbf6affffffffffff0ffc71c449324480000000c631e0c6041c0
  | 3 => 0x8400000000000000038038000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffff
  | 4 => 0xdb56dd5fffffffce722fce7ce3b0004095000000000000f0038e3b0004000000000000000f00000000004000000000000000f0000000
  | 5 => 0x2000800000000001c000001c0fffbf6affffffffffff0ffc71c424a922a0000000318dd031831c4002000800000000001c000001c0
  | 6 => 0x24a92ae0000000318dd031bb1fc002409d00000000001cf0038ffb002400800000000001cf00001c0002008c00000000001c000381f8
  | 7 => 0x24ad2bf0000000318ddf31bbfff24ad22a0000000318ddf31831c424ac0000000000318ddf000000020810200000000300c003003000
  | 8 => 0x71c38f00000000f83e00f83fe0071c38f00000000f83e00f83fe0049324cc0000000c631e0c63c1f849324cc0000000c631e0c63c1f8
  | 9 => 0x7e03f000000000ffc000ffc0000ff53f40ffffffffff220ffc40007e03f000000000ffc000ffc000071c38f40000000f83e00f83fe38
  | 10 => 0x7ffc0000000000ffffff00000007fc3ff00000000fffe00ffffe007e83f200000000ffcc00ffc30007e03f000000000ffc000ffc0000
  | 11 => 0x7ffff000000000ffffffffc0000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x4444880421022423003000000005554aa04a522e4a70c320000000000000000000000000000000000333266518c61d18c1e07
  | 1 => 0x8881108a52980a50618000000007776ee55ad63f5af1e3700000005554aa04a522e4a70c32000000055540004a522e0020820
  | 2 => 0xccc5988e739a2e7361b00000000bbb376dbdef9dbdc7f8700000008881108a52980a50618000000008881108a52980a506180
  | 3 => 0xfffffff444c8924210624238078fffffff222a457108451108924dfffffff000801200004000080480000000ddd5ba8ef7baeef76db2
  | 4 => 0xfffffff777eef75ad67f5af9e7ffffffff777eef75ad67f5af9e7ffffffff777eef75ad67f5af9e7ffffffff777e0005ad67f0020820
  | 5 => 0xfffffffcccd11ae739e2a52e1e8fffffffaaab55fb5add1b58f3cdfffffffaaab55fb5add1b58f3cdfffffff888911aa529c0a50e1c8
  | 6 => 0xfffffffeeefddff7bdf3f7bf3fdffffffffffffffffffffffffffffffffffffff11affffffa52e9e8fffffffcccd99ae739e2e73e1f8
  | 7 => 0xffffffffffffffffffffffffffffffffffffff55fffffffb5afbedffffffffffe000ffffff0020820ffffffff0f141cf83e84b02fa80
  | 8 => 0xffffffff2fbe5ff8bed5f8bfecdffffffff0f1e1cf83e84f83fe80fffffffeeefddff7bdf3f7bf3fdfffffffcccd99ae739e2e73e1f8
  | 9 => 0xfffffffff09ff2ffc148ffd855afffffffff01fe0ffc108ffd0512fffffffff01fe0ffc108ffd0512ffffffff4fde9efa3ee6fa3fef8
  | 10 => 0xffffffffffe000ffffff0020820ffffffffffbfffffffddfffffdfffffffffff1ffcffff8cfffff92fffffffff2bff7ffc559ffd975f
  | 11 => 0xfffffffffffff7fffffffff9f7f
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xaa05514a575524
  | 4, 0 => 0xae8898496ba2285f5a2281e496b964695595c5d5496ba2281a596381e496caa05525
  | 5, 0 => 0x964815490696281f74e6ae589848e696275855269627975526aeaa205526ae58a17ce6ae88a05126ae78a05526ae88a15526ae88a07d2696281e48e696281955269638154906ae58e07ce6ae68a05526ae589a54f6ae88e05526ae58a068e696281f40e6ae58e15526ae589b5126a2281549069626154906ae589548b6ae59155126ae88a07ce6ae589f60e6
  | 6, 0 => 0x2b96261549a58a07d54907ae58955123dc0ae58921406ae58a05520deb96281b5527ae58a055229eb9627d855270258a079549ab962815486702b9648154980ae589524069628154903dc09625524006ae58a051239eb96285548e7ae58a07d239e58a07dd5527ae58a055221c0ae58a02456ae58a055205eb962816552796281549015c09628124056ae58a055349eb96481548f7ae58e055239c0ae58e05526ae58a061549c09628154096ae58a055231eb9628154827
  | 6, 1 => 0x96281549039eb96281548d7ae58a07d539eb962815487702b96281f39a58a0552409796281548511c09628121446ae58a069549e58a05544907ae88a055239c0ae88a05526
  | 7, 0 => 0x258a055241ab96281548e7ae58a055225eb9628155127ae58a07d549eb96281548f702b96255201ab962815485702b9628121580ae58a05496
  | 8, 0 => 0xae58a05526
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xb6744ae5706cab32
  | 4, 0 => 0xf5237fe7e6e1ed23cb3b95d0bc3d15d25ea31c225aa9c59540c50c760aea3b5f
  | 5, 0 => 0xea77d54dea40ed31d6689962d63ce7aed2f6cd17d07d32ecc827069eb7130170b58a4212b5189211ad6996abac80af4b9a732fc48fe00f57818f8d84812cbaff74664dd36e8118f73beedf102d650d3e2aa208b726fa74e61a5698b1196107bb18f8fa0e18a651ad0c0616de0b1085e8
  | 6, 0 => 0xfb9bb22cf3760d3cefb0c7a3efaf99b9ecd2362fe8332172e5bcecc4e2de5b50e030f051db508944da3cbbccd9c3c1a2d8ce30acd1a71e7fd0cf89aec440b303becec5fdbb17b2ebb9bd48c4af529729aee64695ac333286a9e4fe3ea7100393a2a10d4e9c6eeb2998581aeb965dab8c8eaeb0268e82fe727abee6d46e286f556ca9e23668bb60c36665e85f638756eb5d6416735163538a4fc632724f4d38484a3aae7f4656a77b384f1a15056597f3
  | 7, 0 => 0xfb22b802bb08db1da7a04a639abdb23591144770620e363f5bdc141a25d3115022f47fdc05c3d06c
  | 8, 0 => 0xba8fe0f3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x875c859026a982f2
  | 5, 0 => 0xf6dd41d1f0f01717e9615275e2d93c4ed8ce30acd6c8b812d6778871d652dde8d513c94dd1e3980ccca6fbf0c84c0d1cc7f3baf7c3d287dec079b822bef3da09be567a1dbb2e664cbb2a742cba8fe0f3b6d54e3cb508895cb3f009e0b149523dac891796ac1f7128ab081de7aa52749aa6564994a61c72a2a3085f76a180031598d32c6c9273cda89196fa4a8982dbe3859a1ae283d60f898085eb027e3434347a79bc677333f1306feb84c16786dc726578b8de595843ea526a44515174b35b4bdc548e43f121013d3f1bf53bc96cf230dfa42630cdcdd32fed1b7e2eee9a222732fd6a253f1374228b80ed220243821e5ccf741aea949f11e182db06053167
  | 5, 1 => 0xfdbaa915fb22b802fa1afbe8
  | 6, 0 => 0x7cf1fc227a79bc677a136aae786a161374d84604718bed016eb3081d6df3834d6c4289196c1941e16bde434f69bda0c7696f06ca68cd802f65e71fbc62988b5e61f8ccbd60fc85bc5ce2bb3e5ad439c95757b453525ae5e25241a2d44ce824914c0889d549cf3cfa40de6bcb3ef1b8f83c2406903b555e7e365d6c35356b34db33af5dcc3303322332f6e0b03087728c2fde1cf22eccf1242cff8b7e29d296d727ebe45626f4056326e501e025d311502046cd121a3f1ecd19c0536119b53f2e1761e9d615a6ff00149f2daf136434e41356c31c1227c5ef11aac3230fcedc0e0f6349030ddb68fc0d09478209baca1f07512f3505ee353c05ed7011009e74c4
  | 6, 1 => 0xf09b05f6e8333242e77882a0de008087dc4b2d94dab4b8eed935651fd923722bd7e73549d7d8f335d6f4b6b3d48296c9d330ab63cf963466cef96d1bcd4891edc58b5651c513e6bfbf25da50bf09cfc1ba8fe0f3b92d2111b811106bb7fe97f5b797f763b745ad36b72287f5b71efd39b2fafeecb1ab5605b1aa7998ab4ec916a807134ba7a04a63a6f508d7a56304baa4c8bdd7a2a24f87a261d8b3a20d68ada156c845a03bdded9e7993ff9cddc5ba9c461ce59bb856859b9b028b9b1f5312997e20759860833695e4b1629595dff69480f23e9242a45e91f9ee3e8f035d578c1424e18726dd4385d9a3b38557d61e8462aa40830b2e7d7f297c2d7e6a531b
  | 6, 2 => 0xfebf3535fdb8ee7bfcac44e6fba41a77f4c6c3cff40f83b6f1e2c537f1dc9d07f124e8edf0f01717
  | 7, 0 => 0xf21010f8d92d7c52d922681fd40c56a0d00fc450cd4891edc822d3a3c81ff03ec49aec95c00b9db5bb114368ba8fe0f3b09211deb0082ee7a6e5ab9197461c26900c449e89c414e38920ad4484f87f4267743c3c666231c85d0c603f5bb345d659847931550308e737d73f0433a08544333663a232e3d0e3292ac9b8283aa9202069aead16c4dd4411aecbc50f481795004b94bc
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x28a80101d1500203
  | 5, 0 => 0x2088040200000008822010152041201a4082400000000080080081d44402020020020600000000008008080000004a68804054540080000000010000000320880403454008040000000800000000000000a0000000e9a4010080000005a2a00406000000100000001520412010000000a000000100000002d150020000000009491008080000000d4041201000000000020440ea22010100081103000000080000000c000000280100103208804054d100806a22010152041202a688040441100804008008052041201a29004040000000a90209009044020000000004000000169a401010000000400000005481048028a80100d1500201
  | 5, 1 => 0x154041200
  | 6, 0 => 0xc2020000001000030808010010100000006000000000000002800000020000000a002004040000001001001000001420400400400000508080041101000042000040040400010808000000400200200000000100080080800000040000000400000014008008180000005000042040000000800000018004110100080204000000100000000800061020000c2020000000c000308080000003000000080000000c00200808000610000004204000000000080080001001000000000a0000000c0080080000841020000420400100404000000280002101000000080040040c000000180041102000000060000000c000000180100101
  | 6, 1 => 0x20020000104404008008000002102000000080020040800000008000a101000000080040040400000010000a1020008220000000010000000080000003002002020010040400000020000000000000000002004040005080000000040008020400000004004208100000002000142020000840400000020008010100200202000084000080080000000010010820200000000004208100000004000000000001840400030810008410100200202000000100003081000411010000c2020000000c000000180100101000000060000840400000000000000400000002000000100000001001001010000000800008404000308000002102
  | 6, 2 => 0x108080084101000000000040040c0000000800411010000000400210404008008000000002
  | 7, 0 => 0x200000000000000000000000000000020000000600000008000000100000001000000020000000c000000000000000000000000000000000000008000000200000000000000000000000800000010000000000000008000000080000001000000020000000400000010000000200000004000000000000000000000010000000000000004000000080000003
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
def facts : List SliceFact := [(Restriction8.dom, Restriction8.roots, Restriction8.goal, 7), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 7), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 7), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 6), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 6), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 45, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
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
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeaeaeaa8eaaaea880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(320265757102059730301108577278172856320, 74, 78)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction22
namespace Restriction23
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal : Nat := 0xea00a800aa008800ea008800aa0088
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1246170261097508678281985287001211120, 50, 54)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction23
namespace Restriction24
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xeaa80000ea880000c8880000c888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5192217630372313364474373467013120, 69, 101)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction24
namespace Restriction25
def dom : Nat := 0xf0f0f0f000000000f0f0f0f0
def goal : Nat := 0xe0a0e08000000000e0a0c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74566544553830327499919196160, 5, 21)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction15.lower)
end Restriction25
namespace Restriction26
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeaaaea8800000000eaaac888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74567682349004793905062932720, 10, 14)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction25.lower)
end Restriction26
namespace Restriction27
def dom : Nat := 0xf0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0c080e0a0c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction25.lower
end Restriction27
namespace Restriction28
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeaeac888eaaac888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17361641481138401520, 10, 14)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction27.lower)
end Restriction28
namespace Restriction29
def dom : Nat := 0xf0f0f0f0
def goal : Nat := 0xe0a0c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (5, 7), (5, 21), (6, 7), (6, 14), (12, 14), (13, 15), (13, 29), (20, 21), (22, 23), (22, 30), (28, 29), (28, 30),
  (4, 7), (4, 14), (4, 15), (4, 21), (4, 23), (4, 29), (4, 30), (5, 31), (6, 31), (12, 31), (13, 31), (20, 31),
  (22, 31), (28, 31), (4, 31)]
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
end Restriction29
namespace Restriction30
def dom : Nat := 0xff00000000000000ff00
def goal : Nat := 0xea00000000000000c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction29.lower
end Restriction30
namespace Restriction31
def dom : Nat := 0xff00ff0000000000ff00ff00
def goal : Nat := 0xea00ea0000000000ea00c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78918677504442992529097359360, 9, 25)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction30.lower)
end Restriction31
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaeaeaa8eaaaea88eaeac888eaaac888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 3), (1, 17), (2, 3), (5, 7), (5, 21), (6, 7), (6, 14), (9, 11), (9, 25), (9, 73), (10, 11), (10, 14),
  (12, 14), (13, 15), (13, 29), (13, 77), (16, 17), (18, 19), (20, 21), (22, 23), (22, 30), (22, 54), (24, 25), (26, 27),
  (26, 30), (28, 29), (28, 30), (33, 35), (33, 49), (34, 35), (37, 39), (37, 53), (37, 101), (38, 39), (38, 46), (38, 54),
  (41, 43), (41, 57), (41, 105), (42, 43), (42, 46), (44, 46), (45, 47), (45, 61), (45, 109), (48, 49), (50, 51), (50, 54),
  (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (65, 67), (65, 73), (65, 81), (66, 67), (69, 71),
  (69, 77), (69, 85), (69, 101), (70, 71), (70, 78), (72, 73), (74, 75), (74, 78), (76, 77), (76, 78), (80, 81), (82, 83),
  (84, 85), (86, 87), (86, 94), (86, 118), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (97, 99), (97, 101), (97, 105),
  (97, 113), (98, 99), (100, 101), (102, 103), (102, 110), (102, 118), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110), (112, 113),
  (114, 115), (114, 118), (116, 117), (116, 118), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126), (0, 3), (0, 7), (0, 11),
  (0, 14), (0, 15), (0, 17), (0, 19), (0, 21), (0, 23), (0, 25), (0, 27), (0, 29), (0, 30), (0, 35), (0, 39),
  (0, 43), (0, 46), (0, 47), (0, 49), (0, 51), (0, 53), (0, 54), (0, 57), (0, 59), (0, 61), (0, 62), (0, 67),
  (0, 71), (0, 73), (0, 75), (0, 77), (0, 78), (0, 81), (0, 83), (0, 85), (0, 87), (0, 89), (0, 91), (0, 93),
  (0, 94), (0, 99), (0, 101), (0, 103), (0, 105), (0, 107), (0, 109), (0, 110), (0, 113), (0, 115), (0, 117), (0, 118),
  (0, 121), (0, 123), (0, 125), (0, 126), (1, 127), (2, 127), (5, 127), (6, 127), (9, 127), (10, 127), (12, 127), (13, 127),
  (16, 127), (18, 127), (20, 127), (22, 127), (24, 127), (26, 127), (28, 127), (33, 127), (34, 127), (37, 127), (38, 127), (41, 127),
  (42, 127), (44, 127), (45, 127), (48, 127), (50, 127), (52, 127), (56, 127), (58, 127), (60, 127), (65, 127), (66, 127), (69, 127),
  (70, 127), (72, 127), (74, 127), (76, 127), (80, 127), (82, 127), (84, 127), (86, 127), (88, 127), (90, 127), (92, 127), (97, 127),
  (98, 127), (100, 127), (102, 127), (104, 127), (106, 127), (108, 127), (112, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127),
  (0, 127)]
def dictW : Nat → Nat
  | 0 => 0x5555000055550000ffff0000ffff000055550000555500005555000055550000444400004444000044440000444400003333000033330000333300003333000033330000333300000000000000000000222200002222000022220000222200001111000011110000111100001111000000ff000000ff000000ff000000ff
  | 1 => 0x770077007700770077007700770077005500550055005500ff00ff00ff00ff00550055005500550055005500550055003300330033003300330033003300330000ffff0000ffff0000ffff0000ffff0000eeee0000eeee0000eeee0000eeee0000777700007777000077770000777700007777000077770000000000000000
  | 2 => 0x3322332233223322332233223322332222222222222222222222222222222222222222222222222200000000000000001f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f111111111111111133333333333333331111111111111111111111111111111100ff00ff00ff00ff00ff00ff00ff00ff00ee00ee00ee00ee00ee00ee00ee00ee
  | 3 => 0x3377337733773377337733773377337733337777333377773333777733337777333333ff333333ff333333ff333333ff3333333333333333333333333333333333333333333333330000000000000000333333003333330033333300333333003333222233332222333322223333222233332222333322223333000033330000
  | 4 => 0x555555555555555555555555555555555555550055555500555555005555550055554444555544445555444455554444554455445544554455445544554455445070507050705070507050705070507050507070505070705050707050507070505050f0505050f0505050f0505050f044444444444444444444444444444444
  | 5 => 0x707070707070707070707070707070707070707070007000707070707000700070707070000000007070707000000000666666666666666666666666666666665577557755775577557755775577557755557777555577775555777755557777555555ff555555ff555555ff555555ff5555555555555555ffffffffffffffff
  | 6 => 0x9999999999999999999999999999999988888888888888888888888888888888888888008888880088888800888888007777777777777777777777777777777777777777777777770000000000000000777777770000000077777777000000007777000077770000777700007777000077007700770077007700770077007700
  | 7 => 0xaaaa8888aaaa8888aaaa8888aaaa8888aaaa2222aaaa2222aaaa2222aaaa2222aaaa2222aaaa2222aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aa88aa88aa88aa88aa88aa88aa88aa88aa22aa22aa22aa22aa22aa22aa22aa22aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000000000000000
  | 8 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa0000000000000000aaaaaa88aaaaaa88aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 9 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000c0c0c000c0c0c000c0c0c000c0c08080c0c08080c0c08080c0c08080bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb3333333333333333bbbbbbbbbbbbbbbb0000000000000000aabbaabbaabbaabbaabbaabbaabbaabbaaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 10 => 0xcccc8888cccc8888cccc8888cccc8888cccc8888cccc8888cccc0000cccc0000cccc4444cccc4444cccc4444cccc4444cccc0000cccc0000cccc0000cccc0000cc88cc88cc88cc88cc88cc88cc88cc88cc88cc88cc88cc88cc00cc00cc00cc00cc44cc44cc44cc44cc44cc44cc44cc44c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0
  | 11 => 0xe000e000e000e000e000e000e000e000ddddddddddddddddddddddddddddddddccddccddccddccddccddccddccddccddccccddddccccddddccccddddccccddddccccccffccccccffccccccffccccccffcccccccccccccccccccccccccccccccccccccc88cccccc88cccccc88cccccc88cccccc00cccccc00cccccc00cccccc00
  | 12 => 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0e0e0e0e0e000e000e0e0e0e0e000e000e0e0e0e0e000e000c0c0c0c0c000c000e0e0e0e000000000e0e0e0e000000000e0e0e0e000000000c0c0c0c000000000e0e0e0a0e0e0e0a0e0e0e0a0e0e0e0a0
  | 13 => 0xee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88cc88cc88cc88cc88ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00cc00cc00cc00cc00eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0eaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaea00ea00ea00ea00c000c000c000c000
  | 14 => 0xeeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaacccccc00cccccc00eeeeee00eeeeee00eeeeee00eeeeee00eeeecccceeeecccceeeecccceeeecccceeee8888eeee8888eeee8888eeee8888eeee0000eeee0000eeee0000eeee0000eeee0000eeee0000cccc0000cccc0000eecceecceecceecccccccccccccccccc
  | 15 => 0xeeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeeeeeeeee0000000000000000eeeeeeeeee88ee88cccccccccc88cc88eeeeeeeeee00ee00eeeeeeeeee00ee00eeeeeeeeee00ee00cccccccccc00cc00eeeeeeee00000000eeeeeeee00000000eeeeeeee00000000cccccccc00000000eeeeeecceeeeeecceeeeeecceeeeeecc
  | 16 => 0xf0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0e0f0e0f0e0f0e0c0c0c0c0c0c0c0c0f0e0f0e0f000f000f0e0f0e0f000f000f0e0f0e0f000f000f0c0f0c0f000f000f000f000f000f000f000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeecccceeeeeeeeeeeeeeeeeeee0000eeee0000
  | 17 => 0xf0f0e0e0f0f0e0e0c0c0c0c0c0c0c0c0f0f0e0e0f000e000f0f0e0e0f000e000f0f0e0e000000000f0f0e0e000000000f0f0a0a000000000f0f0a0a000000000f0f0a0a000000000f0f0000000000000f0f07070f0f07070f0f07070f0f07070f0f00000f0f00000f0f00000f0f00000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0
  | 18 => 0xf0f0f0f0c080c080f0f0f0f0c080c080f0f0f0f000000000f0f0f0f000000000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f0a0f000f000f0f0f0a0f000f000f0f0f0a0f000f000f0f0f000f000f000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0
  | 19 => 0xfaf8faf8faf8faf8faf8faf8faf8faf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f888f888f8f8f8f8f888f888f8f8f8f888888888f8f8f8f888888888f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f080f080f0f0f0f0f080f080f0f0f0f0f000f000f0f0f0f0f000f000
  | 20 => 0xff00ff00ff00ff000000000000000000ff00ee00ff00ee00ff00ee00ff00ee00ff00ee00ff00ee00ff00cc00ff00cc00ff00ee00ff00ee00cc00cc00cc00cc00ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff000000ff000000fafafaf0fafafaf0fafafaf0fafafaf0fafaf8f8fafaf8f8fafaf8f8fafaf8f8
  | 21 => 0xff88ff88ff88ff88ff88ff88ff88ff88ff55ff55ff55ff55ff55ff55ff55ff55ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff330000000000000000ff11ff11ff11ff11ff33ff33ff33ff33ff11ff11ff11ff11ff11ff11ff11ff11ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00cc00cc00cc00cc00
  | 22 => 0xffccffccffccffccffccffccffccffccffccaa88ffccaa88ffccaa88ffccaa88ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaffaaffaacc88cc88cc88cc88ffaaffaaffaaffaa0000000000000000ffaaff88ffaaff88ffaaff88ffaaff88ffaacc88ffaacc88ffaacc88ffaacc88
  | 23 => 0xffeeffeeff00ff00cccccccccc00cc00ffeeffee00000000ffeeffee00000000ffeeffee00000000ffccffcc00000000ffeeffee00000000cccccccc00000000ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe00000000000000000ffe0ffe0ff00ff00ffe0ffe0ff00ff00ffe0ffe000000000ffe0ffe000000000
  | 24 => 0xfff0aaa0ff00aa00fff00000ff000000ffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffccffccffccffccffeeffeeffeeffeeccccccccccccccccffeeffeeffeeffee0000000000000000ffeeffeeff00ff00ffeeffeeff00ff00ffeeffeeff00ff00ffee0000ff000000ffeeffeeff00ff00ffccffccff00ff00
  | 25 => 0xffff1111ffff1111ffff1111ffff1111ffff0055ffff0055ffff0055ffff0055ffff0033ffff0033ffff0033ffff0033ffff0000ffff0000ffff0000ffff0000ffff000000000000ffff000000000000fff0fff0ff00ff00fff0fff0ff00ff00fff0ffa0ff00ff00fff0ffa0ff00ff00fff0ffa0ff00ff00fff0ff00ff00ff00
  | 26 => 0xffff4444ffff4444ffff4444ffff4444ffff3333ffff3333ffff3333ffff3333ffff3333ffff3333ffff0000ffff0000ffff3333ffff33330000000000000000ffff3333ff003300ffff0000ff000000ffff333300000000ffff333300000000ffff333300000000ffff000000000000ffff2222ffff2222ffff2222ffff2222
  | 27 => 0xffffaaaaff00aa00ffff0000ff000000ffffaaaa00000000ffffaaaa00000000ffffaaaa00000000ffff000000000000ffffaa88ffffaa88ffffaa88ffffaa88ffffaa00ffffaa00ffff0000ffff0000ffff8888ffff8888ffff8888ffff8888ffff7777ffff7777ffff7777ffff7777ffff5555ffff5555ffff5555ffff5555
  | 28 => 0xffffcc88ffffcc88ffffcc00ffffcc00ffffbbbbffffbbbbffffbbbbffffbbbbffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff8888ffff8888ffffaaaaffffaaaaffff0000ffff0000ffffaaaaffffaaaacccc8888cccc8888ffffaaaaffffaaaa0000000000000000ffffaaaaff00aa00ffffaaaaff00aa00
  | 29 => 0xffffeeee00000000ffff000000000000ffffeeee00000000cccccccc00000000ffffee00ffffee00ffffcc00ffffcc00ffffe0e0ffffe0e0ffffe0e0ffffe0e0ffffe0e000000000ffffe0e000000000ffffddddffffddddffffddddffffddddffffccccffffccccffffccccffffccccffffcc88ffffcc88ffffcc88ffffcc88
  | 30 => 0xffffeeeeffffeeeeffff0000ffff0000ffffeeeeffffeeeeccccccccccccccccffffeeeeffffeeee0000000000000000ffffeeeeff00ee00ffffccccff00cc00ffffeeeeff00ee00ffff0000ff000000ffffeeeeff00ee00cccccccccc00cc00ffffeeee00000000ffffeeee00000000ffffeeee00000000ffffcccc00000000
  | 31 => 0xffffffaa00000000ffffff0000000000ffffffaa00000000ffff000000000000ffffff88ffffff88ffffff88ffffff88ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffffff00ff00ff00ffffff00ff00ff00ffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeffffccccffffcccc
  | 32 => 0xffffffaaffffffaaffffffaaffffffaaffffffaaffffffaaffffff00ffffff00ffffffaaffffffaaffff0000ffff0000ffffffaaffffffaa0000000000000000ffffffaaff00ff00ffffffaaff00ff00ffffffaaff00ff00ffffff00ff00ff00ffffffaaff00ff00cccccc88cc00cc00ffffffaa00000000ffffffaa00000000
  | 33 => 0xffffffffaaaaaa00ffffffffaaaaaa00ffffffffaaaa8888ffffffffaaaa8888ffffffffaa88aa88ffffffffaa88aa88ffffffff88888888ffffffff88888888ffffffff11111111ffffffff11111111ffffffff00000000ffffffff00000000ffffffeeffffffeeffffccccffffccccffffffccffffffccffffffccffffffcc
  | 34 => 0xffffffffffffffff1111111111111111ffffffffffffffff0000000000000000ffffffffff88ff88ffffffffff88ff88ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffff8888ff008800ffffffffff00ff00ffff0000ff000000ffffffffee00ee00ffffffffcc00cc00ffffffffcc88cc88ffffffffcc88cc88
  | 35 => 0xffffffffffffffffffff0000ffff0000ffffffffffffffffccccccccccccccccffffffffffffffffcccccc88cccccc88ffffffffffffffffcccccc00cccccc00ffffffffffffffffcccc8888cccc8888ffffffffffffffffcc88cc88cc88cc88ffffffffffffffffaaaa8888aaaa8888ffffffffffffffff8888888888888888
  | 36 => 0xffffffffffffffffffffccccffffccccffffffffffffffffffffcc88ffffcc88ffffffffffffffffffff8888ffff8888ffffffffffffffffffff5555ffff5555ffffffffffffffffffff1111ffff1111
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x15405500000000000000000000000322f00193dc00000000000000002002812a0254000000000000000000780001ee0071c760038e6e05401400400081fffffffffffffc00c88000640000040000002001007801e007800ffffffffffffffe0003fe0001ff80000ff800007f
  | 1 => 0x81f807a03fc07fffffffffffffff003ff0001fc2000ffffc007fffc0fc03d00d401abfffffffffffff801ff8000fe10000e388000719002a00a802a005400000000000000003740001b0800031c400018c902a80aa06a80d5fffffffffffffe00645e00327b801e71d800f39b
  | 2 => 0x81fc07f03fc07fffffffffffffff003fff001fffc00ffffc007fff8056017817e02fc00000000000000006ef80037fe0077ffe003bffe07f01fc0ff01fffffffffffffffc00fffc007fff003ffff001fffe03f80fe000000000000000000000007ffe003fff80000000000000
  | 3 => 0x8e3c78f1c3c787ffffffffffffff07c1ff07e0ffc1f007fc1f803fc71c3c50e1e3c3ffffffffffffff83e0f803f06100f803fe0fc01fe38e1e2870a1e15fffffffffffffc1f07c01f830807c01c407e00c9142850a2828505fffffffffffffe0c805e01407b832001d805001b
  | 4 => 0xdb52ad0b756aeaffffffffffffffce7220c8b900339f38ef22f9cdeda95685a815503fffffffffffffe73910645c8019c88001914400238f1e3c70f1e1ffffffffffffffc1f07fc1f83ff07c01ff07e00fe0858a1e1078a0f000000000000000303be0e81ff80c00ff83a007f
  | 5 => 0x5146855a35686a80000000000000c8320fc8193df20f38ef2079cd8002002812a0254000000000000000000780001ee0071c760038e6c001001400000000000000000000000003c0000f700000000000001ffbf7e7fb9f773fffffffffffffffffc7ff1fe07ffe3f03fc71f87
  | 6 => 0x5b56ad5000000000000000000000ce722fc8b93dc00000000000002da15685ba157400000000000000673900645c8019cf9c01917ce01681aa16d95ab2a0000000000000339003f2280f7ce78e3bc8bc736b40d50b6805500000000000000019c801f91407be7200006450000
  | 7 => 0xdf7efdfbf7efefffffffffffffffcff3ffcff9fff3ff3fff3ff9ffedff57fdbff57fffffffffffffffe73fffe45ffff9cfffff917ffff6dfab7eddfabbfffffffffffffff39cfff22e7ffce7cfffc8be7ffb6ad5ab6ead5d5ffffffffffffff9ce45f91727be73e71de45f39b
  | 8 => 0x493264c913262600000000000000c631e0c798fc318107e31e083c24993264999333000000000000006318f063cc7e18c783f18f3c1e124c993244c98980000000000000318c7831e63f0c6041f8c7820f04952a549152a2a00000000000000631ba06e8d8418c18e21ba0c64
  | 9 => 0xfffbffafdabfb57ffffffffffffffffff0ffffc23ff1c713ff8e323fe1ff87ec1fd8000000000000007fff007fff801ff8e001ffc7001faafeabf2afe5400000000000003ff3743ff9b08ffc31c4ffe18c8ebd7af5d357a6a00000000000001f37fa1febf847cc38e27fa1c64
  | 10 => 0xffffffffdbffb7fffffffffffffffffffffffffffff1c7ffff8e3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6ffedfffffffffffffffffffffffffffffc71ffffe38fffff7ff5fffffffffffffffffffffffffe1ffff847fffffffffffff
  | 11 => 0x493264c933266600000000000000c631e0c798fc318f07e31e783c24990204999030000000000000006318f0600c0018c783f1803c00124c00024cc00000000000000000318c780000000c63c1f80000000495aa5e95faabf00000000000000631bbe6e8dff98ddfff9baefff
  | 12 => 0x7ffffff000000000000000000000ffffffffffffc00000000000003ffe0007ffe000000000000000007fffff8000001ffffffe0000001f80fe03f00fe0000000000000003ff0003ff8000ffc0000ffe0000e3870e1c7870f000000000000001f07c01f03e007c1ff007c0ff80
  | 13 => 0xdb52ad0b502aa07fffffffffffffce7220c8b900339100032288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 14 => 0x24004800000000000000000000000000000e38000071c00002002812a0254000000000000000000780001ee0071c760038e6c00000000900120000000000000000000000000000038e00001c700000000000000000000000000000000000000000000000000000000
  | 15 => 0x2002812a0254000000000000000000780001ee0071c760038e6c001001400000000000000000000000003c0000f700000000000000000000000000000000000000000000000000000000000000000000
  | 16 => 0x400500000000000000000000000000f00003dc0000000000000000200280000000000000000000000000780001ee0000000000000000000000900120000000000000000000000000000038e00001c7000000000048009000000000000000000000000000001c700000e380
  | 17 => 0x803c00f027c04fffffffffffffff0001ff0000ffc00e3ffc0071ff8002002812a0254000000000000000000780001ee0071c760038e6c001001400000000000000000000000003c0000f700000000000000000800a00000000000000000000000001e00007b80000000000000
  | 18 => 0xdb56ad5b756aeaffffffffffffffce722fc8b93df39f38ef22f9cdadab56a800000000000000000000673917e45c9ee000000000000022850a145950b2bfffffffffffffc1900bc0280f70678e3b00bc73702a80aa06a80d5fffffffffffffe00645e00327b801e71d800f39b
  | 19 => 0x204080020404000000000000000001c00700c0000007001c00300000200000020000000000000000000000038000000000000e0000000010000001000000000000000000000001c000000000000700001b6ad5ab6ead5d5ffffffffffffff9ce45f91727be73e71de45f39b
  | 20 => 0x2081020408101000000000000000300c003006000c00c000c00600104081020408080000000000000018060018030006006000600300092a54a922a545400000000000000c63740dd1b0831831c437418c80060818006080c000000000000000003c00e01f800000fc0380078
  | 21 => 0x24015004801500000000000000003180003740000c600000dd00001200a802400a800000000000000018c0001ba000063000006e8000092a54a922a545400000000000000c63740dd1b0831831c437418c84802a009002a00000000000000006300006e800018c00001ba0000
  | 22 => 0xa4bd52f48bd517ffffffffffffff318dff3746ffcc60c7fcdd063f9254a952454a8a8000000000000018c6e81ba361063063886e831909205481220544000000000000000c63000dd1800318300037418004902a409102a20000000000000006318006e8c0018c18001ba0c00
  | 23 => 0x20004000000000000000000000000000000e00000070007ffdffd7ed5fdabffffffffffffffffff87fffe11ff8e389ffc7192bae5ea972a5e55fffffffffffffcdf37c0df9b0837c31c437e18c94bf2af49352a6afffffffffffffe637fe06ebf8418c38e21ba1c64
  | 24 => 0x200000020000000000000000000001c00000000000070000000000100000118000000000000000000000e0000000000703f00000000008000000800000000000000000000070000000000001c0000000000008080420884000000000000000000000e0078001c01c038e018
  | 25 => 0x2040c0230446000000000000000001c00700fc000e07e01c703c00102060118223000000000000000000e003807e000703f00e381e000810300081010000000000000000007001c03f000001c007000c00040000046008000000000000000000380000000001c0fc000e000
  | 26 => 0x2440d027444e800000000000000001cf0700fdc00e3fec1c71fd80122068010202000000000000000000e783807ee00003800e001800010014095012a0000000000000000003c0000f70038e3b001c736000000000000000000000000000000000000000000000000000000
  | 27 => 0x208102042c105800000000000000300c003006000c0ef800c077c0104081020408080000000000000018060018030006006000600300082040810b0416000000000000000c03000c01800303be00301df004102040810202000000000000000601800600c0018018001800c00
  | 28 => 0x24015004801500000000000000003180003740000c600000dd00001200a802400a800000000000000018c0001ba000063000006e800009005401200540000000000000000c60000dd0000318000037400004952a549152a2a00000000000000631ba06e8d8418c18e21ba0c64
  | 29 => 0x24855254ad555a80000000000000318c0f37463dcc6ef8ecdd77cd9242a92a440a880000000000000018c6079ba31ee63060006e8300092054812b0556000000000000000c63000dd180031bbe00375df004952a549152a2a00000000000000631ba06e8d8418c18e21ba0c64
  | 30 => 0x24ad02048a901000000000000000318ddf3006000c60c710c006001256000257e0000000000000000018c6ef80000006377ffe000000092b000122a000000000000000000c6377c00000031831c400000004952a5495d2aba00000000000000631ba06e8d8418ddfe21baefe4
  | 31 => 0x24ad52f48a951500000000000000318ddf3746ffcc60c710dd06321256a9780000000000000000000018c6ef9ba37fe0000000000000092b408122a404000000000000000c6377cc0180031831c43001800495a04095fa0b000000000000000631bbe600c0018ddfff980ef80
  | 32 => 0x4102040830206000000000000000c03000c01800300f00030078001256a97a57eaafc000000000000018c6ef9ba37fe6377ffe6ebbffc92b54bd22a545400000000000000c6377cdd1bff31831c437418c8495aa5e9002a0000000000000000631bbe6e8dff98c00001ba0000
  | 33 => 0x412244c832246400000000000000c031c0c718fc300f07031c783020912260010202000000000000006018e0638c7e000003800e0018104881020cc81800000000000000300c703006000c03c1f8c01e000824408106440c000000000000001806381803000601e0e0600f000
  | 34 => 0x4800000900000000000000000000c600000000003180000000000024993264999333000000000000006318f063cc7e18c783f18f3c1e120098024009800000000000000031800031e0000c600000c780000824489906648cc000000000000018063818e31f8601e0fc638f078
  | 35 => 0x482260c002040400000000000000c601c0c780fc000007001c003024110004919020000000000000006300e060000018c703f18038001208000248c000000000000000003180700000000c6381f8000000090000012420000000000000000018c0000000000631c01c0000000
  | 36 => 0x4902040931206000000000000000c63000c01800318f00e30078002481020498103000000000000000631800600c0018c78001803c001208983248c9918000000000000031807031e03f0c6381f8c79c0f09044c192044c08000000000000018c03818f01f863000e063c0060
  | 37 => 0x4930000933000000000000000000c631e0000000318f07e000000024980004998000000000000000006318f000000018c783f0000000124099124c499880000000000000318c0031e60f0c63c038c79e0309204c892604cc0000000000000018c60018f3078631e00063cf000
  | 38 => 0xdb72edcb732ee67fffffffffffffce73e0cfb9fc339f07e33ef83c24993264999333000000000000006318f063cc7e18c783f18f3c1e124c81024cc81800000000000000318c783006000c63c1f8c01e000926408126640c0000000000000018c63c1803000631e0fc600f000
  | 39 => 0x493264c937266e00000000000000c631e0c798fc318f3fe31e79fc24993264999333000000000000006318f063cc7e18c783f18f3c1e124c81024cc81800000000000000318c783006000c63c1f8c01e00092600012660000000000000000018c63c0000000631e0fc0000000
  | 40 => 0x7003800e24384800000000000000f80000f800003e0e3803e071c03801c007001c00000000000000007c00007c00001f000001f00000124c99324dc99b80000000000000318c7831e63f0c63cff8c79e7f09264c992664ccc000000000000018c63c18f31f8631e0fc63cf078
  | 41 => 0x71c3870000000000000000000000f83e00f81f00000000000000003841c107161c2c000000000000007c06007c03001f077c01f03be01c20e083820e04000000000000003e03003e01800f803000f801800e107040810202000000000000001f01801f00c0018018001800c00
  | 42 => 0xfbd3af0f7d7afafffffffffffffffe7e20f8bf003f9ff8efe2ffcdfde9d787be1d7c3fffffffffffffff3f107c5f801fcffc01f17fe01c70e1c38f0e1e000000000000003e0f803e07c00f83fe00f81ff00e3870e0810202000000000000001f07c01f03e0018018001800c00
  | 43 => 0x71c3870e3c387800000000000000f83e00f81f003e0ff803e07fc07ffdffd7ff5ffebffffffffffffffffff87fffe11fffff89fffff93ef5ebd7df5ebebfffffffffffffff9f8bfe2fcf7fe7fe3bf8bff36f7af5ea000000000000000000001fcfc5ff17e7b80000000000000
  | 44 => 0x71c7875408101000000000000000f83e0ff81f3dcc00c000c0060038e3c3a8000000000000000000007c1f07fc0f9ee00000000000001c70e1c38f0e1e000000000000003e0f803e07c00f83fe00f81ff00e107041c10702000000000000001f01801f00c007c018007c00c00
  | 45 => 0x75ebd7aebebd7d00000000000000f9bfd0ff5fc23e6fff13fd7ff23a01e807521ea4000000000000007cc0007fa0001f371c01feb8e01c71e1d78f5e1ea00000000000003e0f83fe07cf7f83fe3bf81ff36e38f0ebc7870f000000000000001f07c1ff03e7bfc1ff007c0ff80
  | 46 => 0x71e3c7ce3f3c7e00000000000000f83fc0ff1ffc3e0fffe3fc7ffc38f1e3e0000000000000000000007c1fe07f8ffe000000000000001c78e1c38fce1e000000000000003e0ff03e07c00f83fff8f81ff00e3c0001c7e000000000000000001f07f800000007c1fffc0000000
  | 47 => 0x75ef87048a901000000000000000f9bfdff81f000c60c710c006003af600075fe000000000000000007cdfef8000001f37fffe0000001d7b0003afa000000000000000003e6ff7c000000f9bffc40000000ebd8000915000000000000000001f37fbe00000018c18e20000000
  | 48 => 0x75efd7f000000000000000000000f9bfdfff5fffc00000000000003af7c3875ffc3c000000000000007cdfeffc0f801f37fffff03fe01d7be1c3a00e00000000000000003e6ff7fe07c00f980000f800000ebdf0e1d7d70f000000000000001f37fbff03e007cdffe27c0ff80
  | 49 => 0x7803800f00380000000000000000fe0000f800003f800003e000003af7ebff5ffebfc00000000000007cdfefffafffff37fffffebfffdd7bf5ffafaf5f400000000000003e6ff7ffd7ffff9bffc4ff5ffc8ebdfafe9152a2a00000000000001f37fbffebfff98c18e21ba0c64
  | 50 => 0x7e00000fc0000000000000000000ffc0000000003ff000000000003cf9c3879f9c3c000000000000007f1ff07c0f801fc7fff1f03fe01e70e1c3cf4e1e000000000000003f8f803e07c00fe3fe38f81ff00f3870e1e7870f000000000000001fc7c01f03e007f1ff007c0ff80
  | 51 => 0xff53fd0fd03fa07ffffffffffffffff220fff9003ff10003ff88007f1dfc57e15fc2bfffffffffffffffe0f87ff0611ff80389ffc0193f85fe17f05fe0bffffffffffffffff00bfff80f7ffc003bffe0036fc07f01f807f0000000000000001ff8001ffc0007fe00007ff0000
  | 52 => 0x7f57850fc0380000000000000000fff22ff819003ff00003e000003faa0007faa000000000000000007ff9178000001fff9c760000001fd50003f00000000000000000003ffc8bc000000ffc00000000000fc0ff0bfcaff9500000000000001ff801fffc07bfffc71dfffe39b
  | 53 => 0x7eabfaafcabf9500000000000000ffcdd0ffe6c23ff0c713ff86327fabfeaffabff57ffffffffffffffff917fffc9effff9c77fffce6dfd5ff57f00fe0000000000000003ffc8bfffe4f7ffc0000ffe0000feaffaa000000000000000000001ffe45ffff27b80000000000000
  | 54 => 0x7e03f80fc03f8000000000000000ffc000ffe0003ff00003ff80003f01fc07e01fc0000000000000007fe0007ff0001ff80001ffc0003fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ff5fb57f6affffffffffffffffffe1ffff847fe38e27ff1c64
  | 55 => 0x7e07800fc0380000000000000000ffc00ff800003ff00003e000003f020007f2a000000000000000007fe0078000001fff1c760000001f810003f00000000000000000003ff003c000000ffc00000000000fc07f01fc87f9000000000000001ff8001ffc0007ffc7007ffe380
  | 56 => 0x7e07f85fc03f8000000000000000ffc00fffe03dfff00003ff80003f03fc2a400a80000000000000007fe007fff01ee63000006e80001f81fe14000000000000000000003ff003fff80f700000000000000fc0f001fcaf09000000000000001ff801ff000007ffc71dfc0e380
  | 57 => 0x7e83fa0fc83f9000000000000000ffcc00ffe6003ff0c003ff86007fabfeaffabff57ffffffffffffffff917fffc9effff9c77fffce6df81fe17f95ff2a00000000000003ff003fff80f7fff8e3bfffc736fc0ff0bf807f0000000000000001ff801fffc07bffe00007ff0000
  | 58 => 0x7e20000fe3000000000000000000ffc1c00000003ffe07e00000007ffdffd7ed5fdabffffffffffffffffff87fffe11ff8e389ffc7191faafeabf2afe5400000000000003ff3743ff9b08ffc31c4ffe18c8fd07f41f907f2000000000000001ff9801ffcc007fe18007ff0c00
  | 59 => 0x7eac000fc0000000000000000000ffcddf0000003ff000000000003f560002454000000000000000007fe6ef800000063063880000001fa0fe83f20fe4000000000000003ff3003ff9800ffc3000ffe1800fc47f19fc67f8c00000000000001ff8381ffc1f87ffc0fc7ffe078
  | 60 => 0x7eaf820fc0380000000000000000ffcddff806003ff00003e000003f57c102454808000000000000007fe6effc0300063063886003001fab0003fbf000000000000000003ff377c000000fffbfff0000000fd58001f95000000000000000001ff9bbe0000007fe18e20000000
  | 61 => 0x7eaffaffc03f8000000000000000ffcddfffe6fffff00003ff80003f57fd7a454a8a800000000000007fe6effff37fe63063886e83191fabfebc000000000000000000003ff377fff9bff00000000000000fd5f041f95702000000000000001ff9bbff00c007fe18e27c00c00
  | 62 => 0x7fc3ff0fc03f8000000000000000fffe00ffff003ff00003ff80003fe1c387fe1c3c000000000000007fff007c0f801ffffc01f03fe01fabfebffbfff7e00000000000003ff377fff9bfffffbffffffdffefd5ff5ff957f2a00000000000001ff9bbfffcdffffe18e27ff0c64
  | 63 => 0x7fc4000ffc000000000000000000fffe0f0000003ffff8000000003fe20007e00000000000000000007fff078000001ff800000000001ff0ffc3ff0ffe000000000000003fff803fffc00ffffe00fffff00ff87fe1ff87ff000000000000001fffc01fffe007ffff007ffff80
  | 64 => 0x7fc7870ffd787800000000000000fffe0ff81f003ffff8efe07fc03fe3c387fe1c3c000000000000007fff07fc0f801ffffc01f03fe01ff1e1c1220404000000000000003fff83fe07c0031830003001800ff88001ffa800000000000000001fffc1e0000007ffff1d8000000
  | 65 => 0x7fc7ff5ffd7ffa80000000000000fffe0fffff3dfffff8efffffcdbfe3ffaffe1ffc000000000000007fff07ffff9efffffc01ffffe01ff1ffd7f00fe0000000000000003fff83ffffcf7ffc0000ffe0000ff8ffea000000000000000000001fffc1ffffe7b80000000000000
  | 66 => 0xfffead0fffeaa07fffffffffffffffffffc8b9003fffffff2288003ffe0007ffe000000000000000007fffff8000001ffffffe0000001ffbfffff2afe5400000000000003ffff7fffffffffc31c4ffe18c8ffd7ff5ffd7ffa00000000000001ffffa1ffff847ffffe27ffffe4
  | 67 => 0x7ffc000fffc04800000000000000ffffff0000003ffffffc0071c03ffe0007ffe000000000000000007fffff8000001ffffffe0000001fff0003fff012000000000000003fffffc000000fffffff001c700fff8001fff800000000000000001fffffe0000007ffffff8000000
  | 68 => 0x7fff870fc0380000000000000000fffffff81f003ff00003e000003fffc387e01c00000000000000007ffffffc0f801ff80001f000001fff4083fff404000000000000003fffffcc01800fffffff3001800fffa041fffa02000000000000001fffffe600c007ffffff9800c00
  | 69 => 0xfffffffb502aa07ffffffffffffffffffffffffff39100032288003ffffff8000000000000000000007fffffffffffe00000000000001fffe1c3fffe1e000000000000003ffffffe07c00ffffffff81ff00ffff0e1ffff0f000000000000001fffffff03e007fffffffc0ff80
  | 70 => 0x7ffffff480150000000000000000ffffffffffffcc600000dd00003ffffffa040808000000000000007fffffffffffe60060006003001ffffffc000000000000000000003ffffffffffff00000000000000ffffffe000000000000000000001ffffffffffff80000000000000
  | 71 => 0x7fffffffc03f8000000000000000fffffffffffffff00003ff80003ffffffa454a8a800000000000007fffffffffffe63063886e83191ffffffd220544000000000000003ffffffffffff31830003741800ffffffe9102a2000000000000001ffffffffffff98c18001ba0c00
  | 72 => 0x7fffffffc83f9000000000000000fffffffffffffff0c003ff86003fffffffe01fc0000000000000007ffffffffffffff80001ffc0003ffffffff6afed5ffffffffffffffffffffffffffffc71c4ffe38c9ffffffffa07f40ffffffffffffffffffffffffffffe20007ff1000
  | 73 => 0xffffffff957f2a00000000000001ffffffffffffffe18e27ff0c64
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x2a005000000000122600092880082080004100000000000000000015002800000000091300049440041040002080000000000000000000000000000000000000000000000000000000000000000000000000e001800c0060000e60000cc8000036800002d
  | 1 => 0x40008003e01f0028800014800003cb34001e768000000000000000200040008004001440000a400000c1000006100000000000000000100020004002000a2000052000006080000308000000000000000005400a000000000244c00125100104100008200
  | 2 => 0x7f00fc03e01f003ef7001feec00bebb4005f7680000000000000003f807e01f00f801f7b800ff76005f5da002fbb40000000000000001a8034004002000ea980076a200268a000134800000000000000000d401a000000000754c003b5100104100008200
  | 3 => 0x68205003400a007412a04a03101d004c812800900000000000000020000001e30f182808002000000f802be0bc00fc0000000000000010000000800000140400100000050010004000000000000000000005040a0028014004805401406201200190050012
  | 4 => 0x1540aa00000000000001294104922a0890000000000000000000000000000000000000000000000000000000000000000000001e1c3c30f1878c1f05ec1781dd07c017f05e007e000000000000000f0e1e1878c3c60f82f60bc0ee83e00bf82f003f
  | 5 => 0x2aaa5551540aa04a522e48a939929c30c922e1890000000000000015552aa8aa055025291724549cc94e18649170c4800000000000000aaa955400000012948b922a4e6002082000104000000000000000033326669994cca318c3a30c6078c60f038c30787
  | 6 => 0x2aaa55500000004a522e48a939800820800041000000000000000015542aa8aa055025290624548cc94e18249170c4800000000000000aaa95545502a812948b922a4e64a70c3248b8624000000000000005554aaa2a8154094a45c9152732538619245c312
  | 7 => 0x2eaa5551740aa04f532e4ca93993dc34c932e1890000000000000015752ae8aa8554253d57245edcc94ed9649176d4800000000000000aabd557551aa8d2949fd22a5ff4a70c7f48b867e000000000000005554aaa2a8154094a45c9152732538619245c312
  | 8 => 0x46428482311088a729a2a694b029c186c29a0c280000000000000022314061108804529cd1530e5414a4c3414c2610000000000000001111a022885402a94a78a985390a5061e8a6030d000000000000000888101044220114a53014c290052830c05301840
  | 9 => 0x44408082211008a52980a6148029418602980c2000000000000000222040411088045294c0530a4014a0c3014c06100000000000000011102020884402294a602985200a506180a60308000000000000000888101044220114a53014c290052830c05301840
  | 10 => 0x46c285823510a8a769aaa6b4b129d186ca9a8c290000000000000022354069108804529dd3530ed454a4d3414c2690000000000000001111e023885c02e94a7ce985399a5061eda6030da0000000000000088810107ffffff4a53014c29007fefbeffff7dff
  | 11 => 0x6662c4c3311888e739a2e69cb839cd86c39a6c280000000000000033316061988c04739cd1730e541ce6c361cc36100000000000000019988000cc400039ce688100080e7361b0040000000000000000000ddd5aba6ea3551def75ddd7b7377bb6d9775db52
  | 12 => 0x6eead5d0000000ef7baeeebdb9800820800041000000000000000037750001ba800077bdd70200101deedb64080000000000000000001ba03540dd06a83bd0423ba8044ef50512eea822400000000000000d0d1a1a6823411d07509d43b11741b640750db40
  | 13 => 0xffffffffffffff91152a2c8ae55710845111424644224934451256ffffffffffffffc88a95164572ab88422888a1232211249a22892b7fffffffffffffe4440a8822a15504210004508001089200114490000000000000000ddd5aba6ea3551def75ddd7b7377bb6d9775db52
  | 14 => 0xffffffffffffffb93d7a7dcaef57589655594b4ed62e79356573d6ffffffffffffffdd5d3ab8eb475a2d2b172c559ccb4f3c64b179e4bfffffffffffffee0e1c1c70a3851605811602c225839e00581cf01ffffffffffffff7070e0e0000000b02c08b0161100104000008200
  | 15 => 0xffffffffffffffbb957f2ddeeff75ac45959e25756b6597d67b2dfffffffffffffffddd53fa8ee07f02d69172cf49ccb5e1864b3f0c4bfffffffffffffeeea9fd47703f816b48b967a4e65af0c3259f8625ffffffffffffff7700fe03b81fc0b58010b3c0222d682092cf4112
  | 16 => 0xffffffffffffffbbbf7f7c8ae5575ad67f59eb7fc42a69b4455356ffffffffffffffdddfbfbe0000002d6b3facf5bfe00410400020803fffffffffffffeeef5fdf77bbfdd6b597567ad7f5af9e5f59fcf7fffffffffffffff7770fee3bd1fe8b5ac18b3d6332d7cf092cfe792
  | 17 => 0xffffffffffffffbbbf7f7ddeeff75ad67f59eb7fd6be79fd67f3dfffffffffffffffdddfbfbeef77fbad6b3facf5bfeb5f3cfeb3f9efffffffffffffffeeefdfdf77bbfdd6b59fd67adff5af9e7f59fcf7fffffffffffffff777efefbb81fc0b5acfeb3d6ffad786192cfc312
  | 18 => 0xffffffffffffffbbbf7f7d540aa05ad67f59eb7fd29c30c922e1897fffffffffffffdddfbfbe0000002d6b3facf5bfe00410400020803fffffffffffffeeefdfdf77bbfdd6b59fd67adff5af9e7f59fcf7fffffffffffffff777efefbbddfeeb5acfeb3d6ffad7cf3facfe7bf
  | 19 => 0xffffffffffffffc444888a23511aa529c0a714c4294387229c1c347fffffffffffffe220444111888c5294c0538a4014a1c3014e0e103ffffffffffffff1012202889444a9405029c0110a508148a704051ffffffffffffff777efefbbddfeeb5acfeb3d6ffad7cf3facfe7bf
  | 20 => 0xffffffffffffffd155aaae8bf55fb0acd1b356c66c23cb36cd1e76ffffffffffffffe8aad55741ca0e585668d9ab633601e501640f303ffffffffffffff5142828a8e5072d4b602d85a00b50f380b607981ffffffffffffff888d111446a2354a53c54e29c852870f45383868
  | 21 => 0xffffffffffffffd515aa2eaaf557b58551b742466d624d36dd1256ffffffffffffffea8ad517540aa05ac2a8dba12336b002016e80003ffffffffffffff5502aa0aa45522d6a602dd5200b586180b743081ffffffffffffffaa015405502a816b02016e80005ac00805ba0000
  | 22 => 0xffffffffffffffd557aaaeabf55fb5adf3b756e66d63cfb6dd1e76ffffffffffffffeaaad55755faafdad6e8dbab6336b1e79b6e8f3b7ffffffffffffff5556aabaafd57ed6b746dd5b19b58f3cdb7479dbffffffffffffffaaa15545572ab96b5b016ead005ac79c05ba3cc0
  | 23 => 0xffffffffffffffe060c0c3031818e03880e21c88380f8203887c207fffffffffffffeaaad55755faafdad6e8dbab6336b1e79b6e8f3b7ffffffffffffff5556aabaafd57ed6b746dd5b19b58f3cdb7479dbffffffffffffffaaab555d57eabf6b5ba36ead8cdac79e6dba3ced
  | 24 => 0xffffffffffffffe666c0c2235018e739e2e61ca8294b87a2985c207ffffffffffffff333000199a000739cf10200101ce7c3f00800003ffffffffffffff999800088d00039ce788100080a52e1e80400001ffffffffffffffcccd999666b335ce73c5cf39f8739f0fc73cf878
  | 25 => 0xfffffffffffffff777eeefbbfddff7bdf3f7defe7defcff7df7e7efffffffffffffff333666599accd739cf173ce7e1ce7c3f1cf3e1e3ffffffffffffff999b33288d446b9ce78b9e73f0a52e1e8a7170d1ffffffffffffffcccd818666b031ce73c5cc3950739f0fc730f840
  | 26 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff11a88d7ffffffffffff4a5d3d14e2e9a3ffffffffffffffefffffff7fffffebfbffeffffffaffefffbffffffffffffffffffff0f1e1e4062031f07d09f43f115017440510ba40
  | 27 => 0xfffffffffffffff97dfaffcbff5ff8bed5fb5fcefe2ffb37ed7ff6fffffffffffffffcbefd7f45faaffc5f6afdafe77615f59b66afbb7ffffffffffffffe1e3c3cf0e7873e0fa13e87e22f83fe80fa1ff81fffffffffffffff0f1e1e5072839f07d09f43f115817d40590bec0
  | 28 => 0xffffffffffffffff95ff2ffefff7ffc559ffe2577ff65d7fffb2dfffffffffffffffffc07f81fe0ff07fe0847ff0089ffa0a25ffd044bfffffffffffffffe03fc0aa05503ff0423ff8044b580100b740001fffffffffffffffafbf5fd57eabffb7fabfebf9ddad7de6dbabeed
  | 29 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff55caae7ffffffffffff6b5f7416eafb03ffffffffffffffffe3ffcffe7ff3fffe33fffe66fffff92fffffa5ffffffffffffffffabff5fffffffffdbb3ffedaeffefbeffff7dff
  | 30 => 0xfffffffffffffffffff0f2abf41cfffffffe1fa8ad6befb6d85f607fffffffffffffffff8001fff0007fffff8200101ffffffe0800003fffffffffffffffffc000aaf8003fffffc100080b5afbed0400001fffffffffffffffffbffffffffffffffbbffffbffffffeffffffff
  | 31 => 0xfffffffffffffffffffffeabf55fffffffffffffed6befb6dd5f76fffffffffffffffffffffe0000007fffffffffffe00410400020803ffffffffffffffffffebfaafd57ffffffffd7fbbb5afbedb757ddbffffffffffffffffffe1e7fffc39fffffffc3f517ffffffff0ffc0
  | 32 => 0xffffffffffffffe060c0c3031818e03880e21c88380f8203887c207fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff83fc1fffffffffffffff86997ffc312
  | 33 => 0xffffffffffffffe666cccb23591ae739e2e79cfc394f87a39c7c347ffffffffffffff333666511a88d739cf173ce7e14a5c3d14e2e1a3ffffffffffffff999b030ccd60639ce78b9872a0e73e1f8e61f081ffffffffffffffcccd818646b031ce73c5cc3950729f0f4730f840
  | 34 => 0xffffffffffffffe6260003300000e7116204002039cc04c01000007ffffffffffffff3316661988cc4739cd173ce5c1ce6c361cf36143ffffffffffffff9803300cc066039c04039e0040e710110e788021ffffffffffffffcccd999666b335ce73c5cf39f8739f0fc73cf878
  | 35 => 0xffffffffffffffe666ccca23511ae739e2e79cfc294b87a29c5c347ffffffffffffff333606199ac0c739cf1730e541ce7c3f1cc3e103ffffffffffffff9998000ccd00039ce788100080e73e1f80400001ffffffffffffffcc4c0006648001ce22c4080040739c0bc0200000
  | 36 => 0xffffffffffffffe666c0c3335818e739e2e61ca839cf87e3987c207ffffffffffffff3336061998c0c739cf1730e541ce7c361cc3e103ffffffffffffff999b332ccd666b9ce78b9e73f0e73e1f8e79f0f1ffffffffffffffcccd999666b335ce73c5cf39f8739f0fc73cf878
  | 37 => 0xffffffffffffffe666888b33511ae739e2a714e439cf87e29c1c347ffffffffffffff333000199a000739cf10200101ce7c3f00800003ffffffffffffff999b332ccd666b9ce78b9e73f0e73e1f8e79f0f1ffffffffffffffcccd9996663331ce73c5cf39f8739f0d873cf850
  | 38 => 0xffffffffffffffe666cccb33599ae739e2e79cfc39cf87e39e7c3c7ffffffffffffff333666599accd739cf173ce7e1ce7c3f1cf3e1e3ffffffffffffff999b232ccd646b9ce78b9c73b0e73e1f8e71f0d1ffffffffffffffcccd818666b031ce73c5cc3950739f0fc730f840
  | 39 => 0xffffffffffffffff7ffefffbffdfffbff7ffdffeffeffff7ff7ffefffffffffffffffbbbf777ddfeeffbdef9fbef7f3ef7e7fbefbf3f7ffffffffffffffdddfabbeeff57fdef7cfdd7bb9f7bf3fdf75f9dbffffffffffffffeeee545f77caafef7be62a84ccfbdf9fe8aa24ad
  | 40 => 0xfffffffffffffff838f073c29e14f81604fa0b08be0e7803e873c07ffffffffffffffc1c7839e00f007c0b027d05845f061801f430c03fffffffffffffffffbffefff7ffbffffbbfffff6ffffffaffffff5ffffffffffffffffefffdffffffffffbf7fffdfeffffbffffffdff
  | 41 => 0xfffffffffffffff878f0f0000000f83e84fa1f88800820000041007ffffffffffffffc3c7879e1cf0e7c1f427d0fc45f07fd01f43ff03ffffffffffffffe1e3c3cf0e7873e0fa13e87e22f83fe80fa1ff81fffffffffffffff0f1e1e5072839f07d09f43f115817d40590bec0
  | 42 => 0xfffffffffffffff878f0f3d79ebcf83e84fa1f88be9ffa4beaffe97ffffffffffffffc3c7879e1cf0e7c1f427d0fc45f07fd01f43ff03ffffffffffffffe1e3c3cf0e7873e0fa13e87e22f83fe80fa1ff81fffffffffffffff0f1e1e5072839f07d09f43f115817d40590bec0
  | 43 => 0xfffffffffffffff97dfaffcbff5ff8bed5fb5fcefe2ffb37ed7ff6fffffffffffffffe3c7879f1cf0e7e9fc27f0fc45fa7ff01fc3ff03ffffffffffffffebebd7cf5e7af3e9fabbeafee6fa7feb2fabffa5fffffffffffffff5f5ebe0000001f4fd5df57f7300104100008200
  | 44 => 0xfffffffffffffffbfffffe8bf55ffafefffbffffec2bebb6cd5f76fffffffffffffffdfffffe0000007d7f7ffdffffe00410400020803ffffffffffffffeff7ffff7fffffebfb77efff7ffaffedffbffffffffffffffffffff7abff5fbffffff5d9b3f7edaefd6fb6ffdf7dff
  | 45 => 0xfffffffffffffffd7dfaffebff5ffdbfd5ff5fceff6fff37fd7ff6fffffffffffffffe9efd3ff57fabfecbaaffa5a77fb73e9bfeb9eb7ffffffffffffffefffffff7fffffebfbffeffffffaffefffbffffffffffffffffffff7ffffff873c39f5fdfff7fffffc1ff507d0ffc0
  | 46 => 0xfffffffffffffffe7efcfbf3df9eff3fe6ff9ffcbfcfffe3fe7ffc7fffffffffffffff3f7e7c0000007f9ff37fcffe400410400020803fffffffffffffff9fbc3cfcf7873fcff9bf87ea2ff3fff8fe1ff81fffffffffffffffcfc0007e78001fe7fcc0800407f9fffc0200000
  | 47 => 0xfffffffffffffffffff0f2abf41cfffffffe1fa8ad6befb6d85f607fffffffffffffffff8001fff0007fffff8200101ffffffe0800003fffffffffffffffffc000faf8003fffffc100080fdbffed0400001fffffffffffffffffe000557c001fffffe0800405ad7df68200000
  | 48 => 0xfffffffffffffffffffffc000000ffffffffffffc00820800041007ffffffffffffffffff879ffff0e7fffffff0fd45ffffffffc3ff03ffffffffffffffffffc3cff07803fffffff87ea2fff0d32fe18601ffffffffffffffffffe1e7d7fc39fffffffc3f517edfff6ff0ffc0
  | 49 => 0xfffffffffffffffe3ef073f01e00ff1766fe0b28bfcc34c3f861807ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaffd7ffffffffffffffdbffedff5ffdbfffffffffffffffffffffd57eabfffffffffffffdad7df6dbabeed
  | 50 => 0xffffffffffffffff800003fc0000ffc1080400003ff414481000007fffffffffffffff3f7879f9ef0e7f9ff37f0fd45fe7fff1fc3ff03fffffffffffffff9fbc3cfcf7873fcff9bf87ea2ff3fff8fe1ff81fffffffffffffffcfde1e7e73c39fe7fcdfc3f517f9ffd87f0ffc0
  | 51 => 0xffffffffffffffff80ff03fc1fe0ffc108ffe0113ff4144bffa0897fffffffffffffffc07f81fe0ff07fe0847ff0089ffa0a25ffd044bfffffffffffffffe0bfc0ff07f83ff04abff80c4ffd0532ffe8225ffffffffffffffff01fe07f83fc1ff8211ffc0227fe82897ff4112
  | 52 => 0xffffffffffffffffaaf053fc1e00ffd32efe0928bffc34cbf861807fffffffffffffffd50001fe00007fe9970200101ffe1a640800003fffffffffffffffea8000ff00003ff4cb8100080fff0d320400001ffffffffffffffff55fea7f83fc1ffa65dffd2737ff86997ffc312
  | 53 => 0xffffffffffffffffc0ff83fd1fe8ffe988fff4913ff5964bffaca97fffffffffffffffd57fa9fe0ff07fe9977ff49cdffe1a65fff0c4bfffffffffffffffeabfd4ff07f83ff4cbbffa4e6fff0d32fff8625ffffffffffffffff55fea0000001ffa65dffd27300104100008200
  | 54 => 0xffffffffffffffffb8ff73fc1fe0ffd70cffeb19bffc344bffe1897fffffffffffffffcaff97ff7ffbffe2acfff12bbffb2ebfffd96ffffffffffffffffffabff4ff47fa3ffeebbfff6e6fff6db2fffb6a5ffffffffffffffff81ff07fa3fd1ffd311ffe9227feb2c97ff5952
  | 55 => 0xffffffffffffffffbff073fc1e00ffd77ffe0b28bffc34cbf861807fffffffffffffffdf8001ff70007febbf8200101fff3efe0800003fffffffffffffffefc000ff00003ff5dfc100080fff0d320400001ffffffffffffffff7bfefffdffefffaebbffd6bffffcfaffffe7bf
  | 56 => 0xffffffffffffffffbfff7ffc1fe0ffd77fffeb7ffffc34cbffe1897fffffffffffffffdfffbf557aabffebbffff5bff6b536db6ea9ab7fffffffffffffffefffdf0000003ff5dffffadff00208200010401ffffffffffffffff7fe0e7fdfc29ffaefffc16517ffcfbfff0e780
  | 57 => 0xffffffffffffffffd5ffafff9ffcffedd9fff6d77ff7de4bffbee97fffffffffffffffdfffbfff7ffbffebbffff5bfffff3efffff9efffffffffffffffffefffdfffbffdfff5dffffadfffff9f7ffffcf7fffffffffffffffff7ffefffdffefffaeffffd6fffffcfbffffe7bf
  | 58 => 0xffffffffffffffffe60003ff4000fff9ea0400203fff97e81000007fffffffffffffffeaffd7fffffffff6ecfffb6bbffbefbfffdf7ffffffffffffffffff57febfffffffffb767ffdb5dffdf7dfffefbffffffffffffffffffabff5fffffffffdbb3ffedaeffefbeffff7dff
  | 59 => 0xffffffffffffffffff0003fc0000ffffff0400203ffc34c81000007fffffffffffffffff800155f0007fffff82001016b5f7da0800003ffffffffffffffffe3ffcffe7ff3fffe33fffe66fffff92fffffa5ffffffffffffffffcdff97febff5fff3d5fff9fa7fff2fd7fff97a
  | 60 => 0xfffffffffffffffffff0f3fc1e00fffffffe1fa8bffc34cbf861807ffffffffffffffffff87955fa0e7fffffff0fd456b5f7db6c2fb03fffffffffffffffffc000fff8003fffffc100080fffffff0400001fffffffffffffffffe0007ffc001fffffe0800407ffffff8200000
  | 61 => 0xfffffffffffffffffffffffc1fe0fffffffffffffffc34cbffe1897fffffffffffffffffffff55faaffffffffffffff6b5f7db6eafbb7fffffffffffffffffffff0000003ffffffffffff00208200010401ffffffffffffffffffe1e7fffc39fffffffc3f517ffffffff0ffc0
  | 62 => 0xfffffffffffffffff8fff3fc1fe0ffff8cffff99bffc344bffe1897ffffffffffffffffc7879ffcf0e7fffc67f0fc45fffff25fc3ff03ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 63 => 0xffffffffffffffffff0003ff8000ffffff0400203ffffec81000007fffffffffffffffff8001fe00007fffff8200101ffe1a640800003fffffffffffffffff7ffffffffffffff77ffff7ffffffdfffffffffffffffffffffffff1ffe7ff3ff9ffff19ffff337ffffc97ffffd2
  | 64 => 0xfffffffffffffffffff0f3fffe1cfffffffe1fa8bffffffff87fe07ffffffffffffffffff879ffcf0e7fffffff0fd45fffff65fc3ff03ffffffffffffffffffc3caafd073fffffff87ea2b5afbedb617d81fffffffffffffffffe0007ffc001fffffe0800407ffffff8200000
  | 65 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcffe7fffffffffffffffff65fffff4bfffffffffffffffffffffff07f83fffffffffffffff0d32fff8625fffffffffffffffffffff8000001ffffffffffff80104100008200
  | 66 => 0xffffffffffffffffff0003ffe000ffffff0400203ffffffc1000007fffffffffffffffff8001fff0007fffff8200101ffffffe0800003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffbbffffbffffffeffffffff
  | 67 => 0xffffffffffffffffff7f73ffeff4ffffff5deb39bffffffd77f3c97fffffffffffffffffbf97fff7fbffffffaef13bbffffffebbd96fffffffffffffffffffde9ffffbd5ffffffd752dbbfffffff5d5cf5bfffffffffffffffffe545fffcaaffffffe2a84ccfffffff8aa24ad
  | 68 => 0xfffffffffffffffffff0f3fefe14fffffffe1fa8bffe7dfff873c07ffffffffffffffffff879fe0f007fffffff0fd45ffe1a65fc30c03ffffffffffffffffffc3cfffd073fffffff87ea2fffffffb617d81ffffffffffffffffff555fffeabfffffff6eadccfffffffdba3ced
  | 69 => 0xfffffffffffffffffffffc000000ffffffffffffc00820800041007ffffffffffffffffffffe0000007fffffffffffe00410400020803ffffffffffffffffffebfffffd7ffffffffd7fbbfffffffff5ffdbffffffffffffffffffe1e7fffc39fffffffc3f517ffffffff0ffc0
  | 70 => 0xfffffffffffffffffffffeaaf557ffffffffffffed6a6db6dd5356ffffffffffffffffffffff45faaffffffffffffff615f5db66afbb7fffffffffffffffffffff77bbfdfffffffffffff5af9e7f59fcf7ffffffffffffffffffffff915caafffffffffffff8854d3688aa6ad
  | 71 => 0xfffffffffffffffffffffffc1fe0fffffffffffffffc34cbffe1897fffffffffffffffffffff55faaffffffffffffff6b5f7db6eafbb7fffffffffffffffffffffaafd57fffffffffffffb5afbedb757ddbfffffffffffffffffffffd572ab9ffffffffffffdad7dd05babec0
  | 72 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbffffffffffffffff3efffff9efffffffffffffffffffffffff47fa3fffffffffffffff6db2fffb6a5fffffffffffffffffffffff83fc1fffffffffffffff86997ffc312
  | 73 => 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x7ea60b445466248e04647698cb446476a10b44647e260b44547e268f63f46da48b44647e260fe3f4
  | 4, 0 => 0x6d2a5307f232b31529d3f9195989a3c9b88cb1654a4ce84658b3f130821fac29529a3b0fd614da5499888afc6fa68b4465853e9347f1fabf1aa982d1196249a3a9688cafc7ba60b4465661b0c65a232c89f8982d119614cc361947eb166d2a53a8258b3ed265a232bb5347b2d119614da549988aacc421b0b44657e34d345a232c29b46c329195f8f44d1688cacc491688c385662bd347b232bf1c6922d1195f8f34d1688cb127e198b446589bf5345a232b315e993f9195c6a94b13c7eafc4c1688c445
  | 4, 1 => 0x7e38d305a232c7df898410d9614e3549987eacc57a68fa465662a52c6a1fabf1d2983f9195baa94d1fc7eacc4d1e4d83f57e31d345a232c59f89a3e0fd62cda549908cb227ea60b4465662a5347b1fab695296351195b49a3c9b08cafc7c260b44658b3a53075232c5998b9349695b4a94d1ec8cb147ea68b44558b3695e9635ac7d30752d1195f8df4c1688cacc34184b4465893f134821b2c45da652d11962ce86513c8cb0a71aa4ca3f5662a5307f1fabb5809a2d1195c6a94c1687eafc4c168843f5
  | 4, 2 => 0x1167e3a4c84656f2a5347f1fab315e983f9195bea94d1687eb1f7e190b44658b3a5944e232c29986e32919642fc4c1688cacc51248b44657e3a5347b232c51da652d119632fc4c1688cb147e268fe3f5
  | 5, 0 => 0x66301346c2d119a2cda57a589e4668b429527333119a14e754a68fe46686369529a3f919998bf54a68b44668fb3152852d1199d2e354a60b4466853315e9a3f919a14dc54a68b44468a3f1aa9a2d119a2ccc51a4cb44667e3a5305a231099baa94d168843f691429b4a933119a14cc5223cb44668a3f1ee9a2d119a2cfc4c1688c3f6662a4f6652d119a14f654a68ae3c674b79529a2d1159f0cc54a60b446685369347f36119a14cc54a00cc366662a5245a231099e2cc54a68b44568b369529a3e119a14e354a689e3f6662a50a5a23109998b74d1e4d8466852a53458210fda1ccc54a68b4456
  | 5, 1 => 0x8a369529a3f9199989a3c9c0d846679331529a2d119a14cc54998843f68b431b4a94f209998a94c2088436688b30d8652d119a149a3f1c8da366853f1c6982d119998af4d258fe4668fc29b4a933119a2cfc74a60b04668b331526931169a14e254a68b43f68fc51f8662d119a2ca94d1f0e436678331529a2d1159986c32984b44668b451f89a410fda14e971aa4ca466853695e9a3f919a14da549988c4268533150862d1199d2cc54a60fe466853a1529a2d115a14cc4d1fcd83f68b3a1949a2d119a2ccc54a68f83f68533152902d115a2ce954a589c466661e4d8652d119a14cc54a69023f6
  | 5, 2 => 0x80b31529a2d119a2ce954a60ae466853314a652d119998af4c1688c426662a4c85a23109a14ed54994b446685330d865230d9a310a6d2a4cc4668533152912d1159da9a3c9b0b44668b369347a36919a14cc54a80fe3f6853e1529a2a0fd998af4d1fcf24668b379529a410fda28cc54a68fe3f6662a5087f2d119a2d0a6d2a4cc46685369527f32919a14cc58a68b4456853f1529a3f8fda14a939198843667b33152982d119a14cc59a68b44068b429b4af4f209a2ccc549acc43668c42998af4f209a14e354a80b43f66eb31346c2d119a2d147e3a4cc4668a38d529a2d0fda28fc4d168843f6
  | 5, 3 => 0x70b79529a2d0fda2ce9662a4c8466853315e9e3f919a2d0a742a4cc466662bd325a23109a2c9a3d1c8da3667e375449a2d119a2cfc6d260b446685331206c2d119a14e954a68ae4566d2a52c4f231099d2dd54a68fe46686331529e3f919a14e354a69043f674b31347936119a3f144d1d4b4466852a5347f2a0fda2cda54a61043668b3f1d29a3e119a14e354a68fe3f68a3f1be9a2d119a2d0a72aa4cc3f68b331347a368fda2cda54a58cc46685369529a4110da2ce96f2a4cc4668538d6a9a2d101998a93f98cb4466003f1be9a2d1195bca94d168843f674b31529a3d919a14cc549fcca3f6
  | 5, 4 => 0x662a530823f0d9a2ca9499688c3c68b3a152972d119a2ce054a68b43f68b33130752d119a14da57a68b4456853316e6c329199c6cc54a48b446685268e46d2d10da14da54a68fe466662a4d4612d119998a94c1fc8c3668f42998af33119a14da54a68fe3c685369527e33119a28fc74a68fe46679b31529a2d119a2d0a54a68ee3f67e37d345a23109a2cda57a60b44668b331525a230b9a45147ea68b446654a68f4722d10da2cda54998c4466853315266220d9a14e971aa4cc466662a52c4f210fd998a9429f8b446678331346c2d1199989a36184b44668a3f1f09a2d119a2d1474a68ea466
  | 5, 5 => 0x852a5347f390d9a14da54a68fe3f68b331528e2d1199c6a94d258b43f68b3f1b0982d1199f8cc4c1fcb4466852a4fc72330d9a14e554a68fe3f68b4293473369199b4a94d258fe466863315e9a3f919a2ccc54a150436674b79529a3f9199bacc52a68b446654a60fc722d1199c6cc64268b44667e331307e2d119a3f147e2690436685331529a3f8fd998b74b20cfe46674b7d529a2d119a2ce554a589e3f669b31529a2d119a14cc4d200da3668533152a02d115a14cc549f8cc3f68b369529c4d209a2cda57a64b44668b429b4af4d1ad9c6dd54a68b43f67a331529a2d119a28cc36194b4466
  | 5, 6 => 0x8b429d2a930119a28cc57a68fe4668b369527a33119998a94d1ec8c3668b33d52982d119a14cc381b0ca4668b3a5949a2c119a14cc54a68d43f66d2a5347f3c919a2ccc429b4b446685391529a2d0fd9f8cc4c1688c1b670b31929a2d119a3ccc54a4cb44668538d529a2d105998a93f190b44668b369529841119a14e854a68fe46687331529a3f8fd9aacc54a60b4466853695e9a2d111998a94d258fe3f674b8d529627919a14fc6fa68b44667bb3152982d1199f8e34b20cb44668b2a50a722d119a14cc54a68f04368533144942d119a14da54a68d44668b3a1529627919a1ce354a68b43f6
  | 5, 7 => 0x662a5305a210fda14da549948c426852a5347f388fda14cc5aa68fe3b68b3f5b4982d119a14cc58a68fe466853314a9a2d115a2ccc549908c3668b331725f2d119800fc71a60b4465853b4d8652d119a2ca94c208e43668b429b46d33119a2cfc66261043668b431b4a933119a14cc579fcca46685331347f37119a14cc52a40b446685268e46d210d9998a94d1fcf23f66629534792d119a14e358a68b446685369529a411159daa94d1e4b446666268f26c230d9a04cc51268b44666d2a5305a23109a2ccc54a61043f6662a5389a3f919a14cc54a68fe416853a5529a2c115a14cc439b0b4466
  | 5, 8 => 0x85331629a3f8fda2cfc66190b44668b428e46d330d99f8e365268b44668f42998af4f209a14da54a6904446853a598a933115998a9319688c4268b451b4a9331199f8e34d260b44668f33152852d119a14e9661b0ca4668b3315e98410d99dccc52268b44668b3315282320d9a3ecc54a4cb4466853315265210fda14e358a68b43f6853315e9a4110da2d0a661b4cc3f685369529e3f919a2d0a6d2a4ce46666268f66c2d119998a9499688c4267e331347b2d119a2d0a6d2bccc4668b3314e932d119a310a662bccc4668b3a552932d119998a9421688c4268a3f1c6982d1199e0cc52a68b4466
  | 5, 9 => 0x662f5346c2d119a2cfc74a610446666258d8652d119a14a939198b44368532d529a3f8fda2acc57a68fe4668b3315e99410d9a14e954a68ec4668b39552932d0f1a14fd54a68b44568f429b4a9331199f8e36fa68b44668b39552982d0fda04fc71a68b44667e38d305a23109a14a94d224fe3f6852a5347f2b8f1a2ccc499688c39666305529a2d119a2ccc5ba5ca646670b3152932d119a2ca939190b4466
  | 6, 0 => 0x8f42998a94a9688cecc54998c45a23109e14cc36194b446213c2a10cc54a68fe4678b331529a499688cf0a71b3152652d119e310a662bd34821b3bc5c2cc54a68b4467853a1529a2d11884f0e662a5345a210fddeacc54a68f45a233c5a147236998b4467662a534962d1087ef168a331525a230bde2d0a6d269046d1b3c5998c254998b44678f42998b54d16876f16853315e82330d9e3d0a662c5345a233c2998a94f208fc3678b429b4a9331688cf0a662a5205a23109e2d14662a4cc461b3c6214cc4d208da367853d598a94d2086cf1654a692c82390d9e2d0c6d2a534821b3c59987a36998b44678a3d998a94d1688cf16853315e9a410d9e150871aa5345a233c29d2e354a6904467
  | 6, 1 => 0x853315ea94d1fc8cf16853a5529a26919e14cc54a68fe461fbc5a14cc549688c2178f42998a92d1185ef16662bd3496410d9e2cf1662a4cc5a233c7d98a933188b44678f42998a9331186cf168a3315282330d9e3d0a662bd3482233c5a14e954a689c46785331529a2d10882f168a3a5529a2b919e14da54a69047e233c5198af4d1688c4278fc29d0a94d1688cf16853695e9a27919d98b754a68fe79233c5a20cc5ba68a646785331529a2d1187af0a7c3314a9a2d119c010a662bd347f2333317aa94d1fcb44678b3313496411b46cefc71aa534962d119e14cc54a68b448213c29cae154a68b43f78f42998a9489688cf0a71aa5345a230fde2d0a6d2bd34821b3ba5c2de54a68b4467
  | 6, 2 => 0x8f42998a9411986cf0a662a9347e2d119e14cc5aa68b4421dbc5a28fc6d268b446785331629a2d11884f1e853a5529a2b919e2ce9662a4cc62233b31527f3c994b446785331347f361186cf1c853a5529a2c119c0116662a50a5a23333180a94d1fcb446785331529a411f87ef1685369529e41119e2cda54a68b446193c5a14da662a4cc4678b431b4af4d1688cef677331529a2d119e2d14549c8cc5a233c6198a94d1688c3278b429989a411bc6cf23853a1529a2d119e2d147e330cc5a233c29b4a94d1688c3378b451b4a94d2086cf16853a5529a3b919d98c454a692c5a233c299ea94d1f8b44678f42998a9441688cf0a7ab31346d2d119deeef662a5345a233c593496391b4b4467
  | 6, 3 => 0x8b331529a429688cf24853a5529a2c119c011685369526623342998af4d1fc8c36786331529a411f86cf0a662a4cc46210d9e2ccc54a79047a1b3c29d2cc549f8cc46754a68fc7a391688cf0a662bd347f23109d98a94d1688c33193ba5c6dd54a68b446785369529e2d11884f1e852a4e4662d119e2d0a662c534821fbc59d6cc54998b44678fc2998b54d16876f14662a4ca5a23109e3d0a6d2a534821b3c2998a9489688c427662a4fe65309688cf0a662a52a5a23109e00e1662a5345a233c29529a411f8e436786331529a3f9186cf1687395529a2d0fde3ccc549e8cc5a233c59caa94d258b43f77c37598a94d1688cf16853a552952d119e2d0a662a4cc53233b31529a411f8f4367
  | 6, 4 => 0x7bb31529a3d1688cf166f369529a2d119d98c45e2a5345a233b3184a94d1f8b4467853315e9a411f86cf1685331529a1b0b1dbacc54a68fe5a233c5998b854998b446785369529a3f1688cf1f853315266230d9e14f8662a5345a1fbc6a14cc5ba68a64678f42998b74d14c8cf0a662c5345a210fde14e972aa5347f233b31347e3d1b4b44678538d98a94a1688cf1e85330da662d119e14f7662a534821b3c5a14a94f208e43678b43d98b54d16880f0a662a5105a23109e2d146d2bd345a233be198a94d258b44678b3a1529a4b1688cf0a84b31529a2d119e2cde662a4cc5a233c29989a411f8da3678b3c598a64d1688cf0a662a4b446210bde14cc622a53453233c5a14cc5aa7cb43b7
  | 6, 5 => 0x662a4f4662d11884f16662a4c45f2d119e3d0a6d2bd345a233c5a14da54a68cc46785415d2a94d1688cee9662a534963f919e3d0a662a53459233c5a14cc54998bc4678b3317ca9331688cf1d85331529a2c919e14f6662a51e5a233c5a14cf54a6904367853315282331086cf16853313c82368d9e14da54a68fe5a233c29d2e354a68b43f78a331529a3f9186cf0a662c952662d119e14e954a68ae46213c5a14a94d208e63678b369529a411e88cf0a6631152862d119e3f0a662a5105a233bfdc6cc54a68b44678538598a9489688cf0a4d1f8e46d2d119e450a6d2a534821b3b8d98a94d22cb44678538598a94a9688cf1f85331525a230bddd2e354a692c5a233c5e14cf54a68b4467
  | 6, 6 => 0x8533152872d11884f057f331529a2d119e14cc54a68fe5a1fbc2998c354a690436785369529a2791884f1686369529a41119e2ccc54a69047a1fbc29989a2d1186630785331527f329186cf1685331549a410d9e14f766268da5a233c295272331688c42778b31529a3f1688cf0a71b3152662d119e14e9662a5347f1fbc29f0cc54a40b44678fc2998a9411986cf14662a534823f0d9df0cc54a68f25a233c2998a9331688c1b785369529a411086cf1e853316ea933119e2d0a662bd3c821b3c29b4b254a68b44678ab315e9a2d11884f0a662a5347e2d0fde2d0a6d2c5345a233c6614cc54a69043f78b451989a3a9688cf2485331529a410fde2ccf54a68f45a233c5e14cc55268b4467
  | 6, 7 => 0x8b2a534823d1c86cf1685268e46d230d9e490a74b315266233c6214cc549688c2f78b429b4a9331186cee1662a5347a2d119e2d0a67a68da5a233c5a14da57a690446785330da662d11884f16852a934722d119e2d0a662a534821bbc6214cc549988c3678c42998af4d2088cef878331529a2d119e14e970aa53457233c51529a3f1c8b4467852a5347e391686cf1666268f46d230d9e14e36d2a5345a233c29c2cc54a69043678fc29b4a94d2086cf147e331347e2d119d98a94d25904421b3c5a1ccc58a68b446785369529a2d11836f1666268b446190c1e410a67aa5345a233c59cade54a68b43f78138d98a94d1688cf1685369348236919c00cc4d1e4d85a23347d98a93d198b4467
  | 6, 8 => 0x8fc2998b74d14c8cf0a662a5347f230ede2cf1662a5225a233c5a14e954a68b2467853f1aaa94d1688cecc549f8cc622d119e3f0a661b4cc5a233c2998a9481fcb44677b331529a4b1688cf0a7e3dd529a2d119e2ce9662a4f466233b31529a3f188b44678b429989a411b47ef1b853a5529a2b919e14cc55a68b446213c29b4cc54a68fe4678539d529a2d11884f1685395629a2d0fde18da54a68b446213c2998a94d13c843f78b331529e2d11864ee9662a5347f3c919e3d03662a5345a233c29d2a94d1588c4278b451f8d84d1688cf1685369525a230bde14cc5ba68a646213c8a14da57a68b44678a3f1989a3f9688cecc54a68f26c2d119e14c354a68e45a233c2998a94f1688c337
  | 6, 9 => 0x8c429b4a94d2086cf168a33d529a2d119e28cc54998b446213c59347a391b4b44678b331525a230c85ef1654a68b446190c5dbccc54a68fc5a233c29d0b254a68b44678b3315e9a411e86cf166d2a5347a2d119e14cc549688c3317bc29529a2d118663178a3f1989a2d11836ef0662a5347f2d119e2d0a66299225a233b31529a3f984b44678b4293482391b46cf16853695282330d9e14cc3f9b0ca5a233c5998c254a69043678c42998a9411986cf168a369529a41119e2d0c54a6904721b3c29b4af4d1688c4278b42998a92d1408cf146ab31529a2d119e2d0a6d2a534821b3c2998a94d1648c42785331529a3f94c8cf1666269047a368d9e3f0a7e268b453233c51eecc54a68b4467
  | 6, 10 => 0x8533174a9331688cf1e85369529a41119e48e96f2a5345a233c29c8da54a68b44678b3c598a94d2086ce008538d529a2d0fda2d0374aa5345a233c5a14cc54a81043f785331529a410d866f146d2a5345a23109e48f1662a5345a233c59bcd854a68b44678b45198a94d2087eede662a5347f2d119e14e9662a4ca4621380214da54a68fe4668fc29f8a9331688cf16863313482368d9e14e3662a5205a233b313479361688c4276ab4598a94d1688cee3662a534792d119e2cc254a68e45a233c7a14e954a68b04678b3a5529a4b15c8cf16852bd3482390d9e2d0a7e2a534821fbc29c2cc57a68b44678fc29b4af4d1688cf168ab695e9a2d119d98af4d258b446213c5a14e9661b4cc467
  | 6, 11 => 0x6f331529a2d11836f1685331525a2308de28cc54a68b4421fbc59bccc54a44b44678533152913f1688cf168a3f5b49a2d119c01147e38d345a23345a14fc74aa4cc4670042998a94d1fc7ed168a2a53482390d9e2d0a662a4b446113c7a14cf54a68b44678b42998a93315c8cf0a7e2a5345a210fde3d0a662d5345a203c5a14e554a689e3f78b451f8cc4d2086cecc5f2a5347e2d119e2ce96f2a5344f233c29eacc54998b44677838d98a94d1688cf16662a4cc62230d9e06cc54a68b446213c5a14cc57998b446782b31529a4b1688cf1685331528a2d119e14e1662a53459233c59b4a94d259043678cc29caa94d1687ef16662a534821b0c9e2d0c662bd34821b3c9214e554a68b43f7
  | 6, 12 => 0x853a5529a2c11884f0370b31529a2d119e14cc54a20fc5a233c5a14cc54980b44678b429529a411cc8cf1685330b446180bde2d0a4d1688c31183c5a14a94d1608c3f78b429d0a94d13c8cf1685369529a2c919e14e36c2a5345a233c59e2cc4d1b4b44678b3315282331886cf1685369529a23081e3ccc54a69047a1b3c6214da57a68b446791429b4a94d2088cf1e85331549a2d119e14cc54a68fe3c1b3c5198a93f994b446785331527e331186ced469331529a2d119e2ccc54a6904621b3bd9bccc54a68b446785331529e411086cf0c662a5345a230cde2d0a662d5425a203c2998a950168843f78f42998a94d2087ef168a3a598a933119e14cc5baa4fe65233c2998a94d1fcbc467
  | 6, 13 => 0x66301529a2d11884f1666268da622d119e14cc5ba68a446213c5a1acc5aa68b43b7853d598a64d1688cee96eaa5345a23109e3d0a66269046d1b3c59d2de54a68ae4678533152823f1986cf16883a1529a2d119e2ccc5caa4cc5a233b8598a94d230b446785369529a3f9186cf166f331529a410d9e14e354a68b4421fbc29b4a94d2088c42785331529a2d11830f1e853a598a933119e2ca939198c45a233c59b4af4d258b44678f2a5347a391688cef578b31529a2d119e14e971aa5344f233c29b4a94d1fc8c427853316eb44d1fc8cf1654a68e4622d119e14f866268d85a233c2998af4d1688c337853a5aaa94d1688cf168a3315e9a410d9e14f5662a5345a1fbc7a14a94d208e4367
  | 6, 14 => 0x8b429caa9501687ef0a662a5285a23109e14f666291345a233c5a28e554a68b43f78f4293472369688cf0a7e38d689a2d119e14cc57a78b446213c2998b254a690436785331529a411087ef16853a15e9a2d119e14a93f1c8cc5a233c5a16cf54a68b44678cc2998b14d1688cf1e66309529a2d119e2d0a742dd3453233c29d2cc4d1fcd84679242998b14d1688cf1e853315e9a410d9e28fc71a68b446213c5998a942a08b446785331529a3f9087ef0a6d2a534823f0d9d98a94d258fe461b3c59986d33188b44678f331347a369688cf1f852a534752d119e3f0a6d2a53482233b315279329688c427853313479361688cf0a67aa5345a23109d98a93f1e8cc5a233c2998b54d16884407
  | 6, 15 => 0x8b42998a9331187eecc54a68f45a2306de2d0a6d2a53482233c597ca94d1c8b44678fc2998aa4d1688cf0a7bb3152662d119e2ccc54a44f45a233c29f8f854a68b4467852a53482391086cf1685369529e410d9e14e3662a534821b3c5a14e854a68b246785330fc6d331688cf16853a5529a3a919e14cc54a1cfe5a233c5a16cc55268b446785331529a410d836f16853315291410d9e2d0a67aa9345a233c9214cc54a44b44676eb3152a24d1688cf168a3f1d29a41119d98a94d208f4421b3b31529a4b208fc3678b429525a230c45ef168533d529b2d119d98a932984b446213c2998aa4d1688c4278b3317ca94d2086cf0a662dd6a9a3f919e14cc54a68fe52233c7e14cf54a68b4467
  | 6, 16 => 0x8b4295272331186cf168533d52662d119e14cc55a68fe5a233c6214da54a69044678a3a5c6a94d1688cecc4d258fe6c2d119e14cc4d208da421b3c51f8e94d1688c4278b4299ea94d1688cf0a7e38d6a9a2d119da4cc54a68b4460dbc2998af4d1fcb446791429faa94d1688cf16853315288410d9e2ccc549e8cc461b3c3198a94d208843678b451f89a2d1187ef1e85395529a2d0fde2d0a662a5043617bbd5bccc54a68b44678b429b4a9411988cecc54a68fe79230d9e14e9662a4cc46213c5998a92d1185e2d78f3a5bca94d1688cf1685331549b2d119d529a3d1c8b446213c51f0cc54a68b446754a692c7e391688cee3662a5347a2d119e3ecc54a69047a1b3c2998af4d1f8b4467
  | 6, 17 => 0x8b43198a9331186cf166d2a5349641119e2d0a7e2c1345a233c2998a94d1d8b446700429986c329688cd1674b79529a41119daacc54a692c5a233c5198a93f198b44678a3a598a94d1fc8cf1a853a1529a2d119e149a391b4b446213c7a14e854a68b44678fc29b8a94d1688cf1672b3152932d119e3f0a66269046d1b3c29f0cc54a68ac4678b42998a9411987eef7662a534962d119e2d0a54a20e45a233b3184a94d1688c42792429d2a94d15c8cf0a662bd3482210d9e2d0a66244da5a233c7a14cc54a68f0467853f1d2a94d1fc8cf0a7c33152652d119d989a3d1b4b446213b3134963f1b4b44678b3a5529a4b1608cf16662a5228d2d119e14cc54a68fe57233c0998a94d1688c427
  | 6, 18 => 0x8b369529a411e86cf0a74b31527f32919e2d0a662bccc461b3c29b4a94d1688c08766268fe79361688cf14853f1c69a2d119e14cc549b0ca5a233c6198a94d208f43678b451f8e94d1608cf16852a50472330d9e2d0a662a52257233c599ea94d258b44678538598a9331688cf0a662a4ca46210d9e3ecc612a5345a233c5a14da57a78b44678538d98af4d1688cf1f853315e9a410d9e2d15662bd34821b3c5a14da54a69043f7853d598a9489688cf0a74b8d529a2b119e14cc57a68b4460dbc5a14cc54a68ee3678533186a9331688cf16662a5047a330d9e2d0a661b4cc461b3c7d989a3d1b4b44678b43198a92d1185ef1e662a4cc622d119e2d0a662a8cc5a233c5a14e554a69043f7
  | 6, 19 => 0x85369529a2d1087ef0a66268d8652d119e2d0a66208da661b3c29d2e354a68fe46785331529a3f9588cecc5baa534963f919e2d14662a5225a233c5a14e972aa4cc4678b43198a9411986cf1674b31347a36919e14cc54a78fe461b3c7e14fc54a69043678b429b4a94d1608cf0a72aa5345a210fde14e16d2a5345a233c5a14e854a69044676d2a534962d11884f1687331529a410fde18cc57a68b446213c6214a94d208e436774b79529a2d11884f0a71aa5345a23101e2ccc54a692c821fbc29eccc54a68ae4678b2a4f472331688ce008b33152932d119a3d0a662a534821dbc5a14cc579688c2f78b379529a2d1187ef168533162a02d119e28cc54a6904421b3c5a14cc57a79045a7
  | 6, 20 => 0x3f1c6dd54a68b4467
  | 7, 0 => 0x8b429d2cc58a68b44688b42998a94d1dcb4468853316ea94d1fc8c4288b33152823d198b446872b7998a94d1688c42800429989a3f9688c1178536198a94d1688c4288b42998a94d1688c1d80042998c454a68b44678b429b4a94d1688c1c88b42998a94d1688c358853315aa94d1688c1b8853316eb44d1688c42885331529a2d118840688b42998a94d1688c1e88533164a94d1688c2788b3a5cade54a68b44680045a149a391b4b4467853a598a94d1fcb44688b3c5cacc54a68b446800331529a3c9688c42700459bccc4d1688c1170045998c254a68b44678b3a598a94d208f44680045a14cc57a690436700429989a3f1688c1178b42998a94d208b43b88538d98a94d1688c0788b429989a369688c1288b429f2cc54a44b446885331529a2d1180803800459989a3d1b4b4467
  | 7, 1 => 0x85331527f329688c4288b3e598a94d1e8b446800429c6cc4d1688c1178538598a94d1688c0688b429988236998b446800429989a2d118361170037998a94d1688c427853318ca94d1f8b44688b429f2cc54a69043680045a14e554a68b43f78b42998a94d1608c368853a598a94d1688c1b80042998a94d1288c1c78538598a94d1688c36800459d2de54a68b44678b4299acc54a68b44688b429d2cc54a44b44688b429d2cc4d208da4688533168a94d1fcb44688b429d0b554a68b446885331529a411688436885331529a2d118840e88538d98a94d1688c2788533158a94d1688c1c88b429528239198b446885331529a2d1184e1b88b429d0cc54a68b44688b42998a9331688c14800429aacc54a688c1c7853a598b254a68b44688b42998af54a690436885369529a2d11884368
  | 7, 2 => 0x8b42998a94d208b44c80045998a933188b44678b331529a3d1688c278853316aa94d1fcb446800429c2cc54a688c1c78b429f8e954a690446800429f0cc54a68b44678b401cacc54a68b44680045a14e854a68b44678b429a0cc54a68b44688539598a94d1f8b44688538d98b454a68b44688b42998a94d208ae4688b42998a94d2086c2780045a14cc4d1688c0f7853f198b44d1688c4288b429d0a94d168a64688541998a94d1688c42800429c2cc54a68b4277853d598a94d208b4468853316aa94d1f8b44688535998a94d1688c4288b42998a9331688c3688535198a94d1688c1c88b42998af4d208b44688b42998a94d1688c02872b85bccc54a68b4468853f1c6a94d1688c4288b42998a94d1688c058853316eb54d1688c4288b429d2d654a68b446885331529a2d1488c428
  | 7, 3 => 0x853e5eacc54a68b446800429989a2d118501178b429f8e95aa68b44680045a14da54a68b427785331529a2d15c8c4288539598b254a68b446800459989a3d1688c1178b42998a94d168a24688b429f8a94d1688c3f885331529a2d118840088b42998a94d1688c2688b42998a94d1688c2480045a14cc549988c1c78b42998a941198b43688b429d2a94d168ae4680045a14cc4d09c3811785331529a411f88c3688b3a598a94d1e8b44680045a14cc4d2086c11700385bccc54a68b44678b42998a94d1688c29885331529a2d118840d800429d2e354a68b44678b42998a94d1688c1a88b429cad854a68b44688b429f2cc4d1b4b44680045a14cc54998b42778539598a94d1fcb44688b4299ccc54a68b4468853315ca94d1688c42885331529a2d118843488b429d2cc54a6904368
  | 7, 4 => 0x8b429d8cc54998b4468662a534823f1e8b44680042998a94d1084e1c78b42998c654a69043680042998a94d208843670045a14cc5aa68b43b785331529a3f9688c1380042998ac54a688c1c70045a14cc58a68b4467853a598a94d1688c038853d9cacc54a68b446885331529a3f9688c1c88b42998af4d1688c2788533164a94d168a64688539598a94d1688c1b88b331529a2d1186c3288b429cacc54a44b44688b37998a94d1688c1c88b429b2cc54a68b44688b429cacc54a54b446885331529a3f1688c1c88538d98b554a68b44680045a14da54a688c1c78b429b4a94d208b436885331529a2d1186c3388b429f2cc54a68ae468853f198b54d1688c42885331529a2d11884208853316aa94d1688c1b80042998a93f198b446700429d2cc54a68fe467853f1d2a94d1688c428
  | 7, 5 => 0x429a8cc54a688c1c70038dbacc54a68b44678b429cacc54a69043680042998a94d1688c0778b429d2cc54a688c20800429eccc54a68b4467853a5c6a94d1688c4280045a149a23070220b78b4298ca94d1c8b44688538598b754a68b446885331529a2d1588c4288b4299ea94d1688c1288b42998b554a69043680045a14a9331688c0b70045a14cc54a44b44678b429f8e954a68b046885331529a2d11884128852a534823f1c8b44680045a14cc54a686c1278b42998b74d168a64680045a14cc54a54b44678b42998a94d1688c3e80045a149a2d09c220b700331529a3d1688c4278533164a94d1688c1c8853d5d2cc54a68b44688538598a94d168ae468853e198a94d1688c4288b42998a94d1688c3a885331529a2d118840488b429d2cc57a68b44688b42998b054a68b4468
  | 7, 6 => 0x42998af4d1688c42785359a8cc54a68b44688b331529a411e88c36800429529a2d1084e0b78542198a94d1688c428853a598a94d2088c4288b37998a94d1688c3688b429b4a94d168ae46885331529a3f1688c36885331529a2d1182c1588b42998a94d2088c3f88b42998b754998b4468853a598a94d1fc8c42885331529a2d11838158853dd98a94d208b44688b42998aa4d1688c1288541598b554a68b44680045a14cc54a20b44678b39598a94d1e8b44688b42998a94d168b24688533134823f1b4b44688b429b4cc54a69043680045a14cc549688c2f785331529a2d118844088538d98a94d1688c1c88b42998b54d1688c40885331529a2d118361688b429d2e554a68ae4680045a14cc549988c36700429989a23070361178b429b4a94d1688c348853318aa94d1688c428
  | 7, 7 => 0x85331529a2d1308c1b80045a14a939198b446700459bccc54a688c1c78b42998a94d16cb44680042998a94d1f88c1c70042a0acc54a68b446785331529a411f8b43680045a14da54a69043678b331529a3d1688c1c8853315ea94d1688c4288b42998a9331688c1288533164a94d1688c36885331529a2d118843f80045998a93d198b446700459bccc54a68b42770042998a94d1f8b42778b331529a2d118683288b42998a94d2086c1c88b429f8cc4d168a64688b429529a411c88c3688b42998a94d1689246800331529a3f9e4b44678b4299ea94d208b446800429529a23108380b7853315282331688c4280045a14cc54a08cc36785331529a2d118683380045a14e954a68ae4678b37998a94d1688c06885331529a3f9688c3688b429b4b754a68b44680045a14a94d1688c0a7
  | 7, 8 => 0x8b429d2cc54a08cc4680045a14cc5ba68a64678b2a534823d1c8b44688b42998a92d1186c2f80042998b254a688c1c78b42998af4d168a6468853315aa94d1688c4288b429aecc54a68b44680045a14cc36998b44678b429cacc54a68b24688b42998af4d2088c3688b42998af4d1688c3b885411cacc54a68b44688b429f8cc54998b44688538598a94d208b4468853e598a94d1688c4280042998b254a68b42778b42998a94d1688c2a871b7598a94d1688c4288538d98a94d1688c3680042998a94d1fc8c1c785331529a2d1188407885331529a2d12c8c42885331529a2d1186c1b88b34998a94d1688c1c88b429b4cc57a68b44688533186a94d208b44688b429989a411b48c368853d5cacc54a68b44688b42998aa4d208b44688b429cacc57a68b44680042998a94d1fcb4277
  | 7, 9 => 0x8b429b4a94d1688c3f88b429cccc54a68b44688b37998a94d168ae468853a5caa94d1688c4288b42998a94d168981688b40dcacc54a68b446800429529a3f9688c0b78b429caa94d1688c3f88b4293482391b4b44688b331529a3d1688c3680042998a94d118381570045a14cc54a6904347853e5c2cc54a68b44688b33184a94d208b44680045a14da57a68b44678b429b4a94d208b44680045a14cc54a68b2467853315e9a2d118843688b429989a2d11868308662a5347f3c9688c4288b33134823d1b4b446800429529a3f1688c0b700429c6cc54a688c1c785331529a2d1608c4288b42998a94d1688c1988b42998af4d1688c1c88b429d2a94d168b046800429c6cc54a68b42778b429d2e554a69044680042998a94d1684e1b78b429f8da54a68b44680042998a9329688c427
  | 7, 10 => 0x42998a94d1688c137853a5cae154a68b4468853318ca94d1688c42800331529a3f1e8b44678b429529a411c8b43688b42998a9331688c278853a598a94d168843f800429c2cc4d1688c1178b42998a94d168904680042998a94d118501c700429529a2d118360b70042998a94d208fc3670045998a94d1e88c1c70045a06cc54a68b44678b331529a411e8b4368853316ea94d1fcb44688b42998a94d1688c2588b3c598a94d208b44688b42998a94d1688c0980045998a94d1e8b42778b42998b654a68b44688538598a94d1688c2788b42998a94d208b43f885419c6cc54a68b44688b429f2cc54998b44680042964a94d1688c0b70042998a94d1fc8c367853316ea94d1f8b44688b42998a94d1686c1688535998a94d1688c1b88b429b4af54a68b44688b429d2cc54a69043f8
  | 7, 11 => 0x45a14cc57a68b42778b331528233188b44688b429b4af4d1688c36800429989a3f9b0b44670045a14a94d1688c0978b42998a94d1688c1f88b3e5e2cc54a68b44688b42998a94d1186c2088b429989a411b4b43688538d98b754a68b44688541d98a94d1688c4288b42998a94d208a64680045a14cc331688c1178b4299ecc54a68b44688b42998a94d168aa468853316ea94d1688c1b88b429f2cc54a68b43f88b429b4a94d1688c278853e198a94d1fcb44688b42a0ee954a68b44688b42998bb54998b446800429529a3f1c8b44678b429d2cc54998b44688b42998a94d1688c4188b42998a94d1788c2088b42998a92d118682f88b429529a2d1186831800459a4cc54a688c1c78b42998a94d1d4b446885331529a3f1688c1288b429b4cc54a69044688b429b4a94d1688c098
  | 7, 12 => 0x8b42998a94d1688c17885331529a2d14c8c428853e1c6cc54a68b44680045a14da54a690446700429aacc54a68b446785331529a411188436885331529a2d118843b800429529a2d118500b78b42998b54d1688c3b88b429f8d854a68b4468853f198a94d1fcb446800429eecc54a68b446700459529a3d1688c0b78b429f2cc53268b4468853a598a94d208fc4680042998a94d09c381b785331529a3f918843680045a14cc57a688c1c78b42998af4d208b43680045a14da4d1688c1178b42998a94d170b44688536998a94d1688c42800429989a3f1b4b44670045a14e954a68b0467853318aa94d1fcb44688b359a4cc54a68b44680045a14a94d09c380b78b42998a94d1688c0180045a14a94d2086c0b78b42998a94d2086c348853f198a94d1f8b44688b429d2da54a68b4468
  | 7, 13 => 0x45a14cc55268b44670042998b754a68fe4678b42998a94d208bc4688b3317ca94d208b44688b42998b554998b44688b429b8cc54a68b446800429b4a94d1688c4278533164a94d208b44680045a14cc54a69043f7853f198a94d1688c1b885331529a2d1288c1c80045a14cc4d1688c10785331529a2d1188413885331529a2d1188416800429989a23108381178b429d2e554a68b43f80037598a94d1688c4270045a14cf54a68b44678b42998c654998b44680045a14cc5aa68b44070042998a9331688c4278b3c5d2cc54a68b44688541dc2cc54a68b44688538d98a94d168ac4688b42998a94d1688c2b88b42998b754a69043688538598b554a68b44688535598a94d1688c1c800429989a2d1084e1178b42998a94d174b44688533152823f198b44688b37998a94d208b4468
  | 7, 14 => 0x8b429529a391688c1280045a14e9662a4cc4678533188b554a68b44688538598a94d1688c1c88b42998a9411988c36800459529a3d1c8b44670042998a94d168843f78b429cada54a68b446800429529a23070360b78b331529a3d1688c128852a53482391688c42885331529a2d118840c80045a14a94d208e4367853e1d2cc54a68b44688538d98a94d208b44688b42998a94d1e0b44688b42998a94d1688e4688b429b4b554a68b446885331529a411688c1b88b42998a948a08b446885331347f361688c4288b42998b14d1688c3f88538d98a94d1fcb44688b3e5bccc54a68b44688b42998a94d2086c1288b429d4cc54a68b4468662a534823d1688c428853e598a94d1f8b44680045a14af4d1688c0b78b429cacc54998b44680045998a94d208f43678b42998af4d1688c348
  | 7, 15 => 0x8b42998a9331688c1c885331529a2d1309446885331529a3f9688c278853a598a94d1f8b44688b429b4a94d2088c36885331529a2d1308c4288b429fada54a68b4468853313482369688c4280045a14cc4d208da36700429f8e354a68b446700429345a23108220b70042998a93f994b44678b42998a944208b44688b37998a94d1688c27885331529a2f1688c42885331529a3f1688c2788b429f8cc54a69043680045a14cc549688c147
  | 8, 0 => 0x45a14d8662a5345a2340022d0a662a5345a2301a22d0a662a5345a230d839316853a598b754a68b44690045a14e5662a534460e445a14cc54a68b44c2307240116853316aa94d11839116853316ea94d1688c2790045a14e5662a5345a13c45a14cc54a68b446138824011685331529a2d1308d0008b429989a411b4b4468000022d0a4d1688c1105b8022d0a662d5529a2d09e22d0a7e331529a411688d2008b42998a94d178b44688b429cacc54a68b446034c5a14da662a5345a230da4000085331529a2310838f168539598a94d1688c3690000214cc54a68b44213b8022d0a54a6904722d11a0011685331529a2d118190008b429529a2d1184e0b88b42998ae54a68b44613cc5a14cc5aaa5345a230da62d0a662a534822d11825316853f198a94d1688c4090045998a94d208f45a23445a14cc54a68b4460e05a400008b429b4a94d1688ce0085331529a2d11884368
  | 8, 1 => 0x214e3662a5345a233800010a662a5345a2306dc01168533134822d118230008b42998a94d1688c0d80045a14cc572a5345a2340022d0a662a5345a230d222d0a72b316ea94d1688d316853a598a94d208b44690045a14cc54a68bc5a13c45a150874b31529a2d11a62d0a6b331529a2d118392000042998b254a68b44678b429cacc54a68b457234c5a14cc54a69045a2309e401168535998a94d1688d0000042998a94d1fcb44670042998b754a68b4462140022d0a662dd6a9a2d11a22d0a7e331529a2d1608d316853f198a94d1688c279000022cde662a5345a2338022d0a662a534460e05a00116852d5529a2d118170000042998a94d1f8b44678b429f2cc54a69045a23480214cc5aac9529a2d11a0011685331529a2d09c390008b42998a94d208b43688b429d2cc54a68b446024800010a54a68b4462102dc011685369529a2d1186d0008b395bccc54a68b4468
  | 8, 2 => 0x429c6cc54a68b4462140022d0a54a68b4461b02e22d0a72b31529a411688d31685331529a2d1186c3490045a14cc4d1688c2708c45a14cc5aaa534822d11a62d0a74b31529a2d1184f2008b42998a94d1688c1280000214cc54a68b4461438000116662a5347a2d119c011685331529a2d11809116853318ca94d208b4469000022d0a662a534270e380214cc54a69045a2310a000008b42998a94d2086ce0085331529a3f9688c4288b42998b754a68b4460e4c5a14f974b31529a2d11a401168536198a94d1684f000853f198a94d1688c4280045a14fc662d5345a2340022d0a662a534461b0720011685331529a2d118410008b429f8e954a68b44680042998a94d1688c1c0dc45a14cc5baa5345a230ee4011685331529a2d15c8d0008b42998a94d1308c1c80045a14cc54a68b43613c45a14e9662a5345a230fe4011685331529a2d118010008b429529a2d118380b8
  | 8, 3 => 0x8b42998ad54a68b4460e48022d0a72b31345a2304622d0a7e331529a2d1186d2008b42998ad54a68b44680042998b454a68b4462140022d0a7cb31529a2d11a22d0a74b316aa94d1688d3168539598a94d1688c2790045a14cc5baa534460e4000010a66268b44621045e2d0a662d5529a2d1184f2008b42998b754a68b427800429d2cc54a68b4462140022d0a662a5345a1388200116853315ea94d1688d0008b42998a94d1688c3f80000214cc54a688c1c0dbc5a14cc54a69045a2307262d0a7cb9598a94d1688d20085331529a2d11884278000022d0a54a688c1c05b8022d0a662a504662d11a000008b42998af4d1688cf16853316ea94d1688c369000022d0a54a68b42705b8022d0a84331529a2d11a00116853315ca94d1684f0008b429d2cc54a69044688b429f8cc54a68b4460e48022d0a6b331529a2307200116853a5989a2d118230008b42998a94d1688c408
  | 8, 4 => 0x45a14da662a5345a2340022d0a66268b4461b04600116852a534822d118170008b42998ad54a688c1c88b429b0cc54a68b44613cc5a14cc5aaa5345a2307262d0a74b31529a2d1186d2008b42a0ecc54a68b44688b42998a94d1688c3613cc5a14cc5aaa5345a2991a4010a662a5345a231083900085395c2cc54a68b44680045a14cc632a5345a23445a14cc54a68bc5a2309e4010a662a534823f1688d1168541dcacc54a68b44698b429cacc5aaa5345a2348022d0a662a53482230720011685331529a411684f0008539598a94d1688c4280045a14cc4d1688c1c08c45a14cc57aa5345a230da40116853a5caa94d1688d000853316aa94d1688c4288b429d2cc54a68b4460e48022d0a7e331529a2307200116852dd529a2d118170008b429f8cc54a68b42788b42998a94d1688c270e48022d0a662bd345a230da22d0a662a534822d1186d2008b42998a94d168b0468
  | 8, 5 => 0x8b42998a94d1688c168000022d0a662688c1c08b80001168533152662d119e2d0a662dd529a411688d2008b429d2cc54a688c1c8000022d0a66268b42708b8022d0a662a5345a2991a00116853a598a94d1684f0008b42998a94d1184e1c80045a14cc54a6904461b40022d0a662a5345a230ee000008538598a94d1688cf168539598a94d1688c1c9
  | 9, 0 => 0x8b42998a94d1688c1c88b429cacc54a68b44688b42998b554a68b44680042998a94d1688c4270045a14cc4d1688c1178b429d2cc54a68b44688b42998a94d1688c2788b42998a94d208b44688b429f8cc54a68b44688b42998b754a68b44680045a14a94d1688c0b70045a14cc54a688c1c70045a14cc54a68b42778b42998a94d1688c368
  | 10, 0 => 0x45a14cc54a68b4467
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xce20b7a1a6f110329aa408ea864b80fb5fce4afb42ebf15032f11f060ee57858
  | 4, 0 => 0xce90b8f8ce53e001c79b6dbcc113c6aab59bd30cb58c19fbb4f08340b42f8b34b0de786fb09f7222aff85e4badb42550aa5c80dba5be3c1aa451f442a2702846a09943079ee7bfd49a7ee9e99786262d90c3b506900bed9d8beb2f668a24c2298578e36b83aca6167d106d0e7a95c458765607e36d5e7f8c6b1d1c5469ed19f1667870f16484808b6394a760604abc7d58b0900d54e8c27b539797ff520f396c4ef6fb4a47b691404730f10744da482e41cf3b813f61b8aa3c1c52f337020eba36ff6679303c2d9a3036793d2d76b3922d23d2d82c3ebc01296c3438288cf75c24e5958321e61ea413425c0c129f23380fa8dce60ad5c5cb073227ae06f64092
  | 4, 1 => 0xff0c0755f662665cf0df1c8bee9b9cc8ee7eb1ebee76e819eb816f1feb7ddd2deb4bc82be99292f3e8f4ec80e2db7224d84ae6e4
  | 5, 0 => 0x2fdddf7d2f7b37022de25ca82ddbfae42dda80c72b5418af2ad7d8ad2a8eb424294f8918286fa464286ebacf280947c725495b4124fddb3924df8e5a24d9b24c22eaf681225bbee62215fe99213c65fb1e3b44001dfe63f21d7808711cfca9861caa822318c289a1188be98d181001ad179279e916e35b79161eaccf15bcbb301489b223144d592f1347b4881341ea181322a8b812d55f0a11cc7b4911c3bdf711c1f6b1111d5e39111bffcc11155dfc1093bb940ff824d90fc9e6ec0f8dc4600e3fb6ba0d8c33280c4ba2760bd9323d0a48bee309e0b7d108e4f2af085cc2cf085c2ae7083e387408326abb079fb733075c246c02f064cb02a2bd03002c6aaa
  | 5, 1 => 0x685dc229667c96e066758de065e6267c65dd676461630b27614d47616122d5d160a06611607a2eef5d951de45b9724e35b5cf2985aeb2a345ad62cd759715c2959100d2957a5a860574613c5573bfb0655509df25549afbc54995a885484540753c32c625384633c5366c6245359b474520f396c516a07f55103227e4da6cbe64d7e4d9a4d3781e04d2f65324be6be244b7eea994b6440ba4aee6541482bff82467d60544501209344bbc39641eaa20341198559404318cf402d7e113fbb766f3f012c853dd6a6543dc934f43cad992d3aba3b1e3aa5ab8339a8d9d5397f70c938f31c0f36d1b51636cf27ee36b1b6743622527b356ce3c434828ae03352887d
  | 5, 2 => 0xa40292a8a3b22f58a3179d36a2ada42da249f492a1a1c0869f6f2d3f9ece547f9e673b6d9e08f8ca9d8954529d81ba429d0907ff9bb42cfc9b8ebc1d999c0fe2999ac7dc97b94e8d9738e2099619e7fb95423e6b94e069ae94946263937c49b492d374a692a57ca092467104922ef7159131448b90f2a82190dcc3c390201f17901d9a6b8f1d5d638d40645b8cf9dcce8caee9928b7afae48add2c8a8956ae2f88b03aa5875b4b17852d914c85281a3184207c80834dd4fa82c7e5ae7ef188877ab2eb9779c1cf1a7852df9178384dd5782cf0e1771993dc75e2b6dc72c2a3c07247413f6e420f5f6d72b4d66c25a6286bf8e2a96bedd5096bd596d269feb193
  | 5, 3 => 0xd15da97cd0f8ba8ed0a24e37cfd2636ccf754277cf6de249cf3d36c5cea8078bce9dc2e7ce90b8f8ccede852ccead037cc69c07acaf6dbf6c99e03f5c82fe08ec827a5cdc6324092c5c53268c5ba0427c5429d73c434f6bac38635b5c37778fbc3019d82c1fe48fec180128ac0211f98bfc8e2d5bc425c3fbb8173f1bab67d14ba85dbceba448b17b99c3cb1b92e9329b9061d07b767fec1b762db5bb6096291b5dc6d35b5c780f4b53a867bb45cde38b3b346fbb28237adb10970b0b0486c55b04388a6af6acb3faf439807af2720cbaedc19a6ade68fbcadd8c951acce098cac4ad7b9aa85a819a8f2dbf4a83f8260a6be3ad9a62bcb9fa57ce06ea40aac78
  | 5, 4 => 0xffcdc44dff5731b0fe4b3864fd90b3c0fd1f11d7fc50e502fc02fd3afb8f641efa270974f9f57a67f9b9d0e6f94d62d9f8cb5e54f8989f77f4d45f1df415c3e7f4079809f3777128ef39ce92ede66000edba84eded15a221ebc4c68aeb21ade0e911080be8a6b611e85cf952e6e75477e6bab1d2e6893a0ee6593abae5abf630e3179160e2c2f496e20c53fae1e42795e1a4806fe1372196e0d65180e08bdafbde29d7fcdc47576cdc0ee246d8a07c95d7676031d6c6cab9d5a8397ed4b69f3dd3bab89cd292ab1cd261828fd230b21fd1d21d7ed18abd2a
  | 6, 0 => 0x1cb3df511b32c1dc1affb8de1ab756c71aa64c2e199cdbd31951f8cc18b986eb18697a2618055cde177038f81750eafe1749fdd8169cf06c1617a226154c2cb014e2c3b514bae8b4147addbe13c88a4a12b6ede411df141011c1f6b111583d40114ffd101113297110e8b1ab10c9b04c1000b7fd0fc6cd4f0f687b6f0f0463cc0ea074a00e49300e0de130d60dbf23310dba4a530d520c860d44874e0cf9dd5d0a726cd80a4b39a00a2c00e40987045008ee31550745b602071b9cac07186dc9069571f90662c1610630f0d605b40bc005aec253055a649e0508e3fa04f7a88b04b3bdfb047b5810044fe027038e2587030e486102ef2e20028637a20191cbd7
  | 6, 1 => 0x3e4fa4063e227eee3dd6a6543ceaed403cc7d2323cae0d323c8862c3394c1e4338372ca038059cd637f4ee0e379949c4371683df36d714bc358fde3f3557c10a354a5be234da1da4346bad1834454b0933e637d932e507ac32d9857a32bee9b731d251f831b8ee7830de35f3305be62d2fb6439e2e7fbf822e3e68e82cc60aee2b65f30a2b1baea52ada05052a88445d2a7583e229fd86982946dc5527a925c227949bef274d282d273466ce26142b1625f5391825d9f9fb253b98142511b6c424e2859c24b8109523767e902317a3f322d38b9a21fbc78021828a4f216dd25b210b16ec206870bd206351b11eda36871dfbcb561cf984ad1ce477081cc11ec2
  | 6, 2 => 0x5522c8ff54ff5e5454fe528d54f1e38c54be977b548d315f541a945c529bc7185299cc0e5290d2445261ad6050364aa14faa86164f55e68c4f3367164efd7c5e4e8d88bd4e7eb3974e4219a44df990ba4cebf9294cbb8d9e4cb0b53f4c50c5424b39053d4b04b0694a7bc31e4a21ff6b49d8c1e0495b3617495445d049441b5348f3483c489fc3d5489b7c0f489619e247e06d7a47d1545947accb6e474aaeba472c6e6c471e640f471a763846f5f76746d3d57146cc68234574f622450bd1a044c920dd43abb9bc437b05534281418c426008b742405e62419dbc6141713faa40f85ced401d3bda3f9a09c73f938eb73f4245a03eeadf3a3ebe97e23e774e42
  | 6, 3 => 0x699340ba69644b9f695bbccf69187aca68ff9ce368a2eff2687c115368065bb567f04cc867e8e47167592c9b66dba8c265e26794658cd3cc6535d3d864f42aa963d3b5fd636b6cd6635d6ff8632aad09632097016300366862e4a08862587c4261ee84c8607e052460731b106012cd3d60092f025fb97cf25fb0c2f25f931fdc5f707ba15f2e94fa5f10fe085e6d80955e02ad695cedc06d5cc9901b5cb03f6b5c78de345c77c2bf5bc0cc055b1ba7c85acfa4e55a57b5ea5a3667ed5a3457345a1adcf3598308f75944b41558e8caba58b040245858416f57a2c54f57846da55758869b570a055e56c713935670f3d05614581e5604d7a455ae8d8a55859371
  | 6, 4 => 0x82dddbb4826b8b9381dfc70881d9076c81c38a9e819c68318117b5e07f93edcd7eb4c47d7e00c56f7df5c4e57dcea2787dc24cc47d835b9c7d816d807d784dfc7c60c4837bfc15c77ab1ab3c79f22dfc79d821a679a8f732799507fe7942e59978ecbfb0788c8f5778888286785f276877c30dab7667e5ba75ca769675b046457588bf5a744c67ae743a113373f9df3e738b54067312b1ca7260a3a5722adf04713961ae70af0af4702075466f9f1e896f9713e46ee984856eb1160b6e965b876e498bb16e3a1cfb6e2a4a516de0445b6d75e1f46c60a5ca6c191cbb6bb5e5286baf631e6b3c6eeb6b18687d6b0e68936b072f126aa2ab9269dea24769a81c3b
  | 6, 5 => 0x9bd9cc3c9b12a1099ac318089a82222e990eccc598dab10397f6278497dc37fe9738e20996503ec395dce3d095cc21bf95cb79d395c1dcb79562c040954df933945c4a82941778279388acb391d9fdc891ad647e91724d00905dafc790156ded8fa9cfba8f7654fa8f52e19c8f3630398f1b328c8f0f9e398eb68bc18eaf16608e7c1c1f8d098d5e8ce9c9e08c97fff98c2bb8ff8bfff67a8bf8679d8bb5b9b88b41d8808ae581168adf437189c6e29689868e24891eae8a877cf323875b4b17874ee2948669acfe8654e7e685f4691785b9fc59856544c785634fae8504cb9a84c809b984ada346848552d383bd527e83b33c7683aa164c837745fd82edf90f
  | 6, 6 => 0xb943b0b0b940f955b8618809b81290ebb7ca4a9cb69ec67cb68579efb47ef0c9b47407d2b3228ea5b2b1bfa3b2a0a41ab28441a6b273c9fab2439c9fb14e206ab11d5ae2b03e097bafdfe796afc8d5aeaf2917d8ae82ee4fae4658d6ad9ef13cad478799ac6c5455ac4d398fabd47df5abcc7065ab71c286aabd4ec8a9b0d4efa9495ea6a75169fba709e01ea69b8259a6977100a67edbfba657b98ea641d63aa5ea6ff3a4b0b719a4848eb9a4717fb1a46ec5e4a43550dda3b7f626a3708129a319a364a20d99dda1fd7e3aa1aa980aa1778eeea159284aa0fb32a3a0f048bea0ea8a04a0bbe2ad9e949e2c9cf2439c9ce724509cdd734f9c67a57d9c206bdb
  | 6, 7 => 0xd17b141bd13acdd6d12662ccd0e4adf3d0c283c6d0a14520cfe323c8ce44eb0ccdf567fbcd3c19b5cd31761dccc03741ccb9ce84cc6e05cdcc40f607cc0cc5d1cbc28aedca6ae0dfca5184b5c91e6b51c8bdd6ecc8bca03cc7fc8932c7ae2244c79d3f08c77f94f8c715bd73c6522ce9c5738c41c5468e33c50c2d37c4810ba8c45ff874c3ce9d95c29d85bac230cce0c1f69ba1c1b347b7c17d2f79c15873cac12bb75cc12aa823bfe52984bfcb4db3bfbac056bf88051abf797856bf692b44bf4ea42abed258b2be39cda9bdf7b687bd7c882ebd79c1e0bcb8a20abcb48c96bbfdbcd8bbe0b063bbbe7747bad8ab5cba6f9312ba10b4cbb9ec4abbb9a7534c
  | 6, 8 => 0xe84dad35e7d4107fe7d21b80e7a50aa9e79d8ab1e6d41fb4e6b7a8a4e6a948c4e6621812e64ffbc2e63b2eade62dd9cce5f48109e56f9001e53a63d8e4cd624ae4778cffe3db5f92e3d715eae3cc9826e31b39ece316ebbee2b0a791e185e35ce160dcc1e1317bd4e0424fe4dff3e8f6dfcf4ebbdf81e34ddf501e96df0eabbade44c4badd5c8a6edb819071db7bbbfadb292c83daf16f12daca0cfbd9f92a20d9e8f72dd9b24e51d9a4a6dbd99a12b0d988e816d865f438d84be5f1d7fe5076d6f1a1b4d591630cd5107510d4caff4ad499f60dd48c1675d4829c87d3d9e86ad3cc168cd3c10d16d36daae4d346265dd31f43f6d2a9b906d26ce00fd1931a06
  | 6, 9 => 0xfeb9d0f1feb8c7e9fe15e29efde29ca9fcc3ea1afca76953fca021d1fbf0515ffb4a2619fb3ffc2bfabe8b86fa28a2c7f9d878e3f9d5f618f956a6e4f935e2f4f9109a63f90eafbcf890f5ebf823038bf810a998f7e0ca66f7b1a771f721b8caf6b98087f69f0d1bf633d320f5a31a85f509212cf4ff863ef4b9873bf451eabff44e18e3f44d6d89f366487df2cdfdd9f2c4e37df2b4f7a4f28f7351f22a24c2f16eb653f1413d9ef0b3923af096a4e0f050ecd6efa863ceee3cef03edcebf2aedc41b92ed87429bed7e1c71ed7d470decc2162fecb06870ec553062ec081b03eb93c062eb485ed5eb1969baeab2a6c1ea8a7f3dea049d02e99e028ce8996c34
  | 6, 10 => 0xff582d65
  | 7, 0 => 0x1f6ba9c91f31ef861f1830501eae052f1e8bdee31da945201c4e34241b536f0a19b9ac9d19ae387a188822231872bd5d184e3ab71806502417e8ebfa1725a9ad171b134f163db58714f9ce6014896a6d140f0ed4139e3832131112d2124bda2f11b739e311a227a21185bfaa104452cf0eba8bd70e08a63a0de116c00d8be33f0d4b4c280c7e17480c3d61c50bbe5b1a0b1eb70a0aee276e0ac51be10a85081d09b5a3fe08c3dbf708c0f8b9089f9516084f293207ba4afb079ca36f0738107f06b96ee00613710f05b79fab04aee871046ac17f045a842d03a4da88037031be02ef2e2002e72ec40228c48d021d802d020bae4a01c804d100ff3f20001a9246
  | 7, 1 => 0x3c10e1ed3b9802db3b8d934f3aa148663a57c02f39dba33c39bb85c7396b28413960f5ee38dd9cc3386da15a3800f4be37e605ea375ae47735f27805350c99a434c74b663484fe04344342de3341ee5833300dcc32c0e16632a6981d328fd0173232d0b931ff734f319b8e58318a9cad3160f2ae304b17332ff301122f0cbb1b2e4bc83a2e2172702db468492cf8d4fa2b8dea7b2b2bf4762ac391f72a8e908e2a4aaf3a29dde4ea2983a4032923d742291b364b283c256028121b1127f3d4df272bbf1d2719dca5254372e92529ba4024f1dc5024b0c4c3245e6b9323b265cd23652a6522a9816f2212713e20a921e3205a43a0204e2fcc204b7c992013ced0
  | 7, 2 => 0x5bda49ce5bd6d4505adfb81d5adf56c05ab989725a8bb3fb58ea3e4258375ac25820a4d657f5176d57cb8bb3579fa98e564df06a54c64f76541d8d6b53de0a8d53a051c25334e5fc530297df52c8c6de52bd4a0e525ae1b751ece33051af35be5193cd3b5163f06b514b7a635107381c50c5ceda4fb5a7314f9f60904f42ab0b4dccae254d3c07334d00499b4caf83244c36f2d54ab247674aa7a9cc4a73be304a4dc6444a30bd34495c36e14942c6ac48cecad547ec30394445ba5f43eb415442ee105142af236b41d70fd7418dccf4413bce024122dddc40ebbff840609e85401d7b9b40025df83ff2db793fbbdd2b3fb3f2ac3e26b45e3ddf83ac3c687e5a
  | 7, 3 => 0x7b02a50c7af3ea2a7ad7076c7a4b933e7963b20378fc220778d89090788882867810250577bb80ea76ec2765763416e576075a7774fb0b61748c8fda73193a7172cbac767297e21c726d728b71948132713f63e6713b3be570ac46e6702b0ab97020825b6f82c8786efde6bd6e1a5c066df722206de310566d52ecea6d2730ba6cc9984a6bf0de4a6b9ba26969e0932768c6c4ca67d258ff674f6d1566a94fe065dc17ac6525ff0364cad093644d32dc642329d16414bb5563f1019863e121ac633add3a6218a0c46057fb06600f85c960098afc5fc392f65ec3219c5e21578e5d6ccf8e5d466c835d0f280c5ceadeec5c864f945c59d6065c4490c35c300184
  | 7, 4 => 0xa258ea28a0ba0d73a0949754a07c97bb9f2269149f06750f9e4af4399d750f4f9cd6c0c89cb06eaf9c3c9f569aefa0599a87d0fb9a682a41991b27fb98fe7ecb983769ca97f28ed99786fdd3977ee20a96dde1ff9643fb8f9594b38f955f0531950b814e932a879190f9bd078f4a3bfd8f400dd78ddb50cd8cf798978c57893e8b1e2ea28af0aadf8a093cff89ec182b89bbb13c8982ea8f8913fcfe8867d58187c88f2a8707ecb086b604f5860c449285afc4ea83f1de8983a0a94e839416c7837139aa836aaf16821a7a75820d1938816aaaad8122fce580b05374809e2e088079fe0a8056386b7ee37cda7e6926327d36ed6d7cedbf047b725d927b20331b
  | 7, 5 => 0xc507f400c4e4c229c4441e8ac443c15fc4395fc9c3db4fa5c388dcf1c2e4fa1dc27a6b5cc1fbe081c1d5b07cc18e2560c16982abc124079dc0e8554bc08cf551bfc33d6abe681f3bbdd7b282bd706852bd5e3df5bc719643bc32fae8bae9170fb8fa71a1b8cc834db8a560e0b8a1e20bb883ac58b869d37eb861733cb7edbd88b7938941b77051efb689ed4eb678b77ab5a5c65cb562652db53e0986b511673cb487cae2b214861ab10611ebb1007491b0380906b035f229aface793add1d79fadd0c521aca1b544ab747039a9ed9174a92090f2a90a49bea8dc15bda8145feda6dfec6aa69bfac8a60af457a5cadef5a4bdf210a43c5cdba40d109ba4017fa2
  | 7, 6 => 0xe62a6f4be5f9bba0e5eb8390e5e98886e3743037e2977cfee262ecb0e1ce700fe103f9bee031a0fee02656b6df575d0fddd72f66dd838ff4dcce3deedcabbe5edadc5108d9e8f72dd9d5c2f1d97f95aed95d32a2d8dbeb6fd8c96ab0d8c60efbd7ddf75dd726f30fd71c14c8d692a7d6d683c65cd50c2b14d4ea0417d2e9c63fd2e2a991d2caaf44d201bb64d12662ccd009faf1cffdc9aacf540947cef4cfa6ce791e3cce1eb758cd76834ccd2db1dfcd185292ccd0393ecc9bdabbcc8be1b3cc4e9a7ccb526b92cac74a1fca6f3cb9ca2eedacc99dfd20c9463b43c921a108c9007beac8b87687c869666fc7b2a0a0c7a00fa9c61896e8c56f8aa2c538b4f6
  | 7, 7 => 0xffbe21e9ff2b1764fee709f0fdb0a701fc4f595bfb770cf4fb4a053dfb400940faa24f5dfa657bbef9ae877af92803a4f8dbf07df85366aff7280d74f6e01146f6cb9ebcf5b58256f537094af45adee9f3f45f31f366067af3499f4df345ed46f24083a2f10bb1f8efb6a2d1ef3e2a81ee6b6440edcf7893edcdaa5dedc117dbeda77262ed7ad4c9ec857abdec79ea45ec388732eae0dd24ea876784ea6b815ae9f84334e9d0edece9c5e798e8feffc1e8728577e85d9883e832b51ee805f7eae7d4cb94e6ab3c5d
  | 8, 0 => 0x56e422a95575377954b93f23529923c8502359954fcb43744faa22814f82b7604f66692a4b9c8d104b11b40a4b0b20564900857748b221a54489072542ba19c741015d394026722e3ff3b1183cab3b713c2676863c0c633c3b9177683ab3211d3a2fa8e23549db8934b0a7fc33e75136328b6f77317a79d32d6425a12af6f96c2a9d5e4327928d5d2773853723d7257f2342f58f21d7fc3b1eb12ddc1d068fc41cf87dfd1bc10fb61b4f4f561b184ba21986c9dc1866b64a17419b0117004fd616631043149f3611149a30470fbb5b380e4fb8b50e43a6a20da7baf50d7fac5e0c5049be0b2993850a3be3dd08b60375084ac7d903e47f3b023b2f12011295f0
  | 8, 1 => 0xaf74ec45acc67250aba741d7a8ec3f60a82953faa36c5929a2fe22daa0bf54d29f8a30819e1dad089c2d8d1f993fb8ef98e7254597fa38e19793c34c95df9cd99425c85f930dde61923cdc0f92168f8a90034d1b8ff8c4bd8ca1daac8c02962a89b8d589889f072c888972e987aa9b618706f82d8339980b80f3754e7df999f07d27c8ce7c7bb2c47b55b4627af43a037a22df9376c3ecaf74ec57d0737894247363f534718778206f8de9936d257f696cd88bfd6cacef1a6c0f353768fdbfec67624c806669df0d6303779760a608e65fcb1ddb5f9b69385f941f8d5c40c0bc5bfde45e5a4409815a30029159ffe03c5950f1a658dd22bd58b5df2557db691a
  | 8, 2 => 0xfd5bd256fca68050f9357504f79cef54f76ff88df65c08bef2a2f1a6f12580fbf09f62d2efd60c0cef2c4ba9ecdd5995eb1b118ee9763f82e91ee5f9e8160beee79cd046e6ca4e6ce68949dbe3e85e36e1adf2dedd17c87bdce1acd9dc724c46dbaddc7bd6622fb0d32d3fffd17670d6d07e75c4ced11fdccb35c262c4eb4ad0c4ba2247c47e9c4fc2bcb9dbc054da1dc0285a94bf48148cbf2edc2ebc6a7a0db8e4649cb8777ed1b7cad13bb7ae280bb5374793
  | 9, 0 => 0xfc4a8ea8e49264a9e0009cf6d5e99f61bdf5ef6ab8bf67a7b1eed1ec8c85317c807e4b4860d99f9b5152bc35347272a92e27fb1720ead852
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xc73eda86be5537e4aa5bebbe87c93f0779c6920b394ded6d2933b98709a39fd9
  | 5, 0 => 0xff3f782ffecf625ffbcc253df49b01fbed146653e821b4ace4dd495adf2e9855dce6b64cd7c86f08d2be4819d05baf1ecff72cbbcbe775f9c08fd20bbe98a2f6be6ce2adbc97cf29bc39b8dbb97fc8f7b60e887cb4e34bb9adf18f6aac40e0b0a6fee7b3a5d225e8a0c7f6a99e8f9e8990a449128bfff67a8ba30dc187baa67086cc5f787c8af72f76698e0072037a3a6b572cfb69ab5c446733515e56c4e25355ddb89948bd50b346be394535de572923366d0f1957f6e21833caa117fc20bd16a2d6ca10632dc708c7273601c1461e
  | 6, 0 => 0x1a45e51019ba11db19ae387a196661e419048e3017f8842c1792f4631780831c175d886917529ff3166f12cd164139aa1579ba17143920f512fafdf212848dd71271cc7e11b83e3f117a724f111a227010f3ef5e10b2e13610a7d396105bc7611024dfad0ff987da0fa1ef290f88ac1b0f21fb120eb034ea0e655ad10e604fd20d5856150d57725c0d219ca40c7d31ac0c64a4c40bf95a900bd1eda10bc32d4a0b84cecb0ad59ccd0a9b352a0a7875740a4c9eb90a0979e9089ecf7d086771090807b55b077e0f5b074a5b4905ff061d04b4d20a0451b84e040e1b040398bf27038ace32036f556d030a5791023b2f1201a2b8920138daf4004f2fc900173af1
  | 6, 1 => 0x3c2676863b7d86af3ab3211d3a9fb298382ad3d237a973823743e96436c9eab136abc9fd34e5dabf34d2f73e3481c99333ae254a32d010a132cb0358324325a731b4224530b5ba123000730e2fdfb1782f8d76942f4df66b2f3cf0ba2ec8d4412e840d252e2172702b9a5f482b93f6f52ac391f72aa6a44c2a4aaf3a2a17a3aa29d59be02849bee826d05f332688561c2609328125f474d1255f2bd3250471f724ead63724ad39c723a5e35d22995519227a460322511270218eab19217eb66d20eb00b820bfda8c209577a32062095a1fd6307d1e5a78431dc0cf431da90dbe1da559c01d6286cb1d29b8e81c7d7b1c1c7488231c4e34241bebed171be5cb46
  | 6, 2 => 0x50a98f0350811b36502da2004f1d65804f0f39a24eec27054e9e54204e931caf4e3e140b4dd65d114c36f2d54c304d334b89c8164b62ff8c4b0b20564b004ad04ab247674a7578f24a4dc6444a1c34d64a01284c49ff071649f6e971499e6fb14941ba2c4925166448b4427148a7273446ea298c467bcfb446421620462dad0845cf6467456f257d456c30f445429ccd447f4d91442fcc55442cad1843897fe54349e8e54327437442f119c742ba19c7425b312a41e2733c4190f0c440fe034340b9fe3040698335400078113f460a013eca126a3ec3bccd3eb5a1e63e3b1d763e0275cf3dffa4c23de0db9c3ddf83ac3dd2afbe3d7d9c223d555e893cf59f05
  | 6, 3 => 0x6a298ba169d4e77a6890992a68884b39678363386602f3d665e6aee7658b777d658a569b651d05e96516f4b4647cb987642cfe256417013263e5c37e633f4d6762c26ee462421d2f620065f361f005a8615ff51a60fb73f760ba75b0609904d460917ac35f39771d5f1e15eb5ec17ecc5e9bff2f5e951b445e8ab52b5e13b0545da662125d8c0e705d62ad6f5c85bd6f5bd6d4505bce19a25b7af8a45a410eb75a190ec359a5d30258fd33d25826b37057de08fd57cecf5257a8148757a589c45747b15b570a7eaf56fa30e156e422a9569e238856454667562e45f155b3c6995575377954b9d76b53c6c2025321eee452cd7e6c5224539151f18bbd51af35be
  | 6, 4 => 0x883f6fc285b3853f856721c884fcd2a58454fbe9843f247d836f5b6d82cf7e45829e3bdf8282f7978192aef681893f64809b5f5b806df10d80683b7b8066e187801eb2aa7dd8c53e7daf29c67d5d621d7c4c05a67bdcd14e7b7073bb7b35d53779f1512579188f7978f1fc1478a4b736788cf4e877a82924778056e97748efda773c0cf876b347477619540f757b53ea751961a7750f747973d146de73ced9e8735aa150733b06ea7272d5a271eb99b471a4356e718778207172d827713b3be57061654d6fbadedb6f82c8786e9bcebb6e484c916e3652ea6e1a5c066d339aef6d05ec696cc9984a6c0f35376be88b816b367b706ac2bfa96a94f84c6a37526f
  | 6, 5 => 0xa2779814a22d49ffa1b30fcda19e58929ffb85fa9fbeb7859e8094ff9e428a0a9e0369889d48b76c9d34dbc39bbf66239bace9e69b66020c9b3486169afea7df9aeb58359ace06a49abc658a9a673e5d9921ded1983769ca98306a43979cdab1977fbdce976db0f69747a1bc96d319f896c492ab96877780962c92809617515095eb39b39573154c943c5bea942b1fe1940e356f93ff4b45937b2ec593057b179237f4ae91ee66e0916fb51990da0db590ce4938904d8ed79029d7058fd62fb38f66b84c8f5fde198f4ac0698f49aa438eaacbf78e7c50068d9af7a58d7f5a3b8d519daa8ca1daac8c5afd628b99e0ef8b18f13e8b1532d78af0aadf8976fa37
  | 6, 6 => 0xbc1497eebbcbf5e7bbbbc6a7bb7df66aba346b14b9c24c8bb9076d3bb8c57fe4b81c5d00b7fd1c84b7bec0f1b7970028b77a3e53b77602f7b6320a09b5ce917ab4f9a744b4cc846cb4a35ef7b4320db2b417aec2b3caef96b3ca93e9b3bdee82b2be76c8b2aea58db2adbaabb2936c0bb2383864b1bd1bdcb148a25fb1007491b01b4a3dafa243aeaf3d18a7aee5177dad0e5636acecef0cacb93776aca08ec2ac894acdac863826ab97b9d8ab893513ab5b347cab1f3a90aaf3379eaad86d6daac3b516aa828938aa28cea8a9941f00a7bc51a3a71fa0e9a71da0f9a69eed9ba6906c04a60af457a60a6232a5b41371a487c2daa3c5b37aa2e81024a2db24de
  | 6, 7 => 0xddb952f3dd43d6c7dc4c6a72dba43849db6a595dda5c3b8fd9ecc73fd99e3a7cd99da9d1d95d32a2d94a4139d8a297cfd86dca41d7ac3d46d799a914d79298c8d7791a19d733ac9fd6d27df7d5dc0291d53bbbbbd4e952a3d47f64ddd408c484d3e2ffc1d3066f6fd2dafa90d2cd43a0d14d33edd06223b2d009faf1cfdcd521cea3e0e9ce817768ce244310cd18ecafccfe8cebccc9957ccbdaa9fccbc03ea0cb9c0e39cb5641facab990accaac430ac9aea63cc9277c23c6d0b6b3c6b18c61c67a7ebec63b0f4fc5fbf0b1c5da01f8c4788eedc417aa29c391396bc3803d2cc26e37f2c1e5e794c0788db2be7fb024bde4ebacbdbedf54bd949fe9bd05217a
  | 6, 8 => 0xfb3fde74fab2e8d2fa022430f949de1cf9357504f92803a4f8ea0863f7f99cdff7e5ad3df7afb622f75025d5f6062329f5c1e1c3f57bf818f4552498f3b0200ff341fbaef24083a2f0def804f0abbaeaf02d4361efe20768ef3ce9d4eeeab952ee6b572bedf4555fedbf44a1ed90eb51ed8435aced72fa09ed237baeecf41e85ecdd5995ecd6cf4decca1d63eb66b51beb3b9a56ea29faaae821b4ace7d4cb94e7c026fce6db7b0fe6885606e654b08ae62a6f4be5f9bba0e5773ccfe408519fe3f2471fe3587f8ee2ab804ae262ecb0e24bce50e1eb193fe13c951ae110131de103f9bee0e29c46e039e972df17cb8adef2f364de9bfe8dde557693ddde3721
  | 6, 9 => 0xffb6aeccff4d7f76ff35d448ff0a3441feb31d60fe9b7e9efe644213fd85bb9dfd63a1fcfcd81cfefcbd715dfc25822efbca4daffb49b15d
  | 7, 0 => 0x9509f5909289d4c091214980910556d08bb5e7e086488ae084ac7d9083617a90816b3f3080d9cbf078a80050766d1f20748686706d1bb8e06c2c24006a2691b069fe7d6069ccd2e068ac4d60683b9bf067815bf0630ca33060cec320608ea1905e763d105d9f95c05b0601d059437fd057e4243057c9398052670a30519c0860517a4a204e12b2d04d9a7cf04c35522048078c4043a422b03ff196603dfbbbe038b074803669189035b4cad0343c5d502fea29902b4293c02b2cbb502b296f7028d7eca023cc06e023b2f1201a68f340198645101860f620138738b013245ac00ffc1b100f8c1d300e948ea00b1157500a225d6006c31b70023ed35001a5174
  | 7, 1 => 0x122aa1d81208506d118c460611805452117f5d92114536ea1137879a1133c4c6110559af10f4dbf9104340dc0fe0a3c90f8420790f6223ca0f4c6ccd0f11656e0ec9baea0eaf9bbb0e80bd940e7c4e5a0e4f7c740e4418be0e26a0940df644be0debaf2e0dd917640dd10ae20dcc97c10d9fd3b80d72fed60d68ab310d3231bc0d1c33200d09b6710cce7c9c0c9088400c7e686a0c5eecb20c5c6a6e0c5b3b640c45a8e90c17d9380c14031d0c1307800c0684270bdcb1600bc32d4a0bc0d08a0bae6e060b7b83700b79c6a30b761c210b6b23940b4c96eb0b1c5ce60b120a690b0c7ae60ae07abf0a057bbf09cd8b3109ab27d409a62779097c87ef09691087
  | 7, 2 => 0x1a4a583119e1a88d1941ad84190b340f18fc9b9018e8dcc518c24ac518b58a4318b43149186d370f1869384d184c8f1d18367d721823eb4e18107df917fc3a1c17d2c25417c043a317b1f1c8179c48df179630f7175e44311753fd66173f755d171ac1791700f7a217004fd616132d2315e0100e15de658b15a619161594ee9e158f0de71574a7ef1568c524155b2063153f1a57153572be1534abcd152f8380152170c714f4850c149909b71491c99d1486e5fe14614921141a1fba1409800913f56fbb13b7f7f31363f2171362ceb813542e03133f2dfd1320ffba12f9c49e12f8306b12eabd0012e846a912b0e1e212a986991265870a1263c72912459316
  | 7, 3 => 0x244d6ef4243824ce24340aa7241cd5ea23dc58972377a26e235b20ed233f4b7b230e3e0722f3c3cc22d39def22b1cab42269285321bcc22f21b819f9218b67482184d89c217ed1962149abef214878cf213df3fd210c05f220ead85220dd86872096e54220788fb42053c5d12036e845202ba8742017e1021fb992581fafd28b1f899b8d1f86c7e41f79a22f1f791b291f31e4ef1f25c1d81ec984b91ec56b851ea79a7d1ea77ae71e7f65b11e31169d1dd634a01da88fbb1d4ad4ef1d2a34b11d29b8e81d0712211c635de21c3ffaae1c0fb0121bfc68651bfb288a1be6899a1bae486d1b774a1f1b4f4f561afef08b1acca5451aa21ea11a9e9f0c1a99b3b0
  | 7, 4 => 0x2d071ca02cbcf1b62cae01982ca6a8922c8a7e982c859eb52c6d937b2c6086542c071b9c2bf603502bda3aec2bab6e432b8a005e2b7114252b47ddfa2b30df8f2b24a47e2b1a89b62b0e27312afb64332af6f96c2ae19a892abe86a92aaddf2f2a9d5e432a9d36902a6469432a17aa782a0a18f029fc7cac29e9720629e0f8f9298b847d29226b2b28fc424628fc0aa128bbb68f28b6c045289b2dc0287ed53728358608281287a127f25fc927d82a5a27aa1ec327925b50278ed9b7274e78bd26efafd226e9834f26be8b01267c2e56266531b9261c8af825b89ca625aa5d34252ace4f250fe31724fd666824f15455249e80f82497a3f32472d4ab245568a8
  | 7, 5 => 0x359b2128358ebba1358b58c3358b069a3555b8033549db8935360ed435246f1234b43425348fba6c347272a9345ab6b3340ba61e33e1339633ae898633ad4712336a91f43318b477330403b132f6cd5032ef2c1432ee024532972335323b69ef32223f9631fcfd0931d4871731c5f95531b2982a3186f4c6316ef203314651d031219b9230f54be330c77cab3055364d3034778f302d2fc7302671472ffe37072fc686ba2fa944772f702c282f5bbeb62f3534182f211ba02eff9d632ed020992eb786172e8755d02e8533da2e7e54a32e6cc0122e3f130a2e3c15a82e36469d2e2c61b92e27fb172dce262a2dadfd892da9671b2d8519242d6aa2b22d6425a1
  | 7, 6 => 0x3ea95b293e62313f3e54bda83e403b103e3caa643e29d6b13e25899f3df485a33dc58a483db62f8d3d9719433d91b2913d7d9c223d4d6f4e3d3138433cea84683cad51bc3cacf2c93ca85cc53c4a06d03c323a253c015fe63bf49ad63bc36d1b3bc17d5c3bbe0da83b79540f3b59da763b0fa0343abb6e103aa231613a9923f03a7ddccd3a6357ef3a4042773a351e7a39fe99d339dcc4823945fbd839443e613939e7cc392cc30c38dcd0923885e181387d5445387b5923385c6c29384d475f3844973d381ed65a3816e78b37fa6f0237b97ecf377f3dd73777801c375c353236fda6d136f7317136ddb69236d1f13a3687d3b036832b3f3663086935b4163c
  | 7, 7 => 0x47959f6d475281cd4728801846a8a195469c51484656b54246532160464b421b45fb7e4d45e172a345d70f9f45bb241c45b4a58f45b30bca459c001b459b9c314598ab3b459353c6455183d54515633a450719f444c8170c44ad6e6744a5626c4489a33b448907254486c54844848826448231be4438705b442bd06c4411d35443f0c33343922edc438dc5f34350b523434df3a0430ea26e42ba19c742b8eeb142939bb4427d6dca42746e8041f02ca341c86f8641b873c84169b9ab414b0bf6412ccfbe409798c340915cd3408d48c04081ec12401657b240083f7c3fd328313fcbd8653fb464903fae72df3f3a3ff23f352b7e3ee324f73eda31d93ec7cbd7
  | 7, 8 => 0x511de90f50fe25d750abe86050a2e58f50872fcb5044ee1d502359954fcb43744f9d91eb4f9909744f5fcdb84f5c6f504f2638cd4eff65874ec8ec124e4c84dc4e41bcd54e04bd664de9b1ca4db597db4d1125cd4ceea4194cdcc3f34cd604744cb4ec5e4ca07d654c28b95f4c0be7bc4c05c2c14bf7893c4beeed8f4be677ad4bdfe6ef4bdbef4f4bdb2a6a4b64c9ca4b28d3ed4aff6f9f4ac9c6be4a94fee94a8466744a6332564a515b874a2c34084a19660649cb09b749c9643a49bd4d0b4981c681495edbab494e91e24937ed9d491358d148d7b8bd48caeb5f48c74cea4885053e486f84c2486e34074828278648217f2c480b3c7847f2a15e47e2ad14
  | 7, 9 => 0x58b69bff58b17bcf5876e96c586d77265853c8ed583ad9c0583aa1e65811dc8557b8698357b6c7f957b13c3e57af0aec57a8148757744a92577346f95770a0785708ed1a56eec64156e422a956d41fe156a749b2568f65af56751062564cd9c555f33a1155e5f21255c62d1f55c206ff55a4300755753779556b744055556c765541f196553faee4552fd42c552df22c5517486555017adc549ea67654903ca254600145541cc95853ed68e85376edde53483657532fcc97531e5a6352dc31de52d56d0352ac70c7529562f8523ab863522a5e815227c60d521f4091521bf6f452139da251df15d151c2c76b51a0fc48516ed3c65160ced05159570c5152bc35
  | 7, 10 => 0x6065c2ba604d65a16044be6e6041c597600886425fc7d0f35fabe3a65f9ad7135f941f8d5f8ed2ac5f581cda5f4f83bb5f2a66745f29919f5ec6f8e15eae6f565ea254cc5e9bff2f5e82a44c5e712e4e5e49d7685e358e3a5e10a89f5db9dbf95db7feea5d8c0e705d3f84265d38728f5d364f065cbf87f45cbc28765ca8912b5c8c952d5c6eff7f5c2414715c1f8c9b5c12e3305bfde45e5bc633535ba815635ba809a35b80d3265b7e9ad65b36b4d85b106d935aff2b105ad962665ac7c3ef5abe50655a6e9e215a34b43a5a3002915a25fe0e5a25872f5a209ca259e0d13e59c2b41d59950c415967c77a595aeaaa594eb5f8592c1d5f58f584cc58dfecd4
  | 7, 11 => 0x6a656c6269dd5ec969d88746698cf8b4697308a8695fb7216959f25f6946d17b68d87c6168d76e8368aaeefa68a692b16891ae6b68906bd4688b67e167ebd9bf67df3f596759d5796718af8c66d107486678f1276650d9cf65fc820665eaea4965e4294a65d6ab2a658123a4657c0a996560d87f651d05e96517af4e6516003b64f549d664cf69f264bfd7aa647cb9876469f7f464619bf4643bff336410b2bd63e9e48d637127a1635e96656345a16f632821e663222b4762a54f1b626a1cab62652f99623bace4622efa9a621702b061f1641461c700d661bf121c61b8ce0961b0fd02618eb0076173ff88614a4f2c610f31ef60f6c74260d99f9b6068ee2e
  | 7, 12 => 0x7385700873811ae573789424736faf3b7350610b73371ba77333af54733222967328086d73257ecf72ee6e6f72ab921172a7bc1a72a5c0ce7283698d726788027242afdc71947caa714ec67b714b6c8e711a722570ddb044709d35ab7059c24a6f6ea2276f638cd86f5099bd6f4f4a856eedc6ab6eeb66f16ea8e4e26e93b71c6e904fff6e42b25f6e226ce36e0e48506e0a03796dcb4ca36d91d05c6d6fb2026d5782426d3cb6ad6d253b926d07ac776cda73886cbb5ed46cb9a7276cacef1a6c96ba4d6c882f616c38737f6c22e52c6c03ff156bdb45206bcc27db6bc7fa976b38caa36b33ae376b2ef8c96b2edbd56b094eb26ad88d326acc98926a8cb373
  | 7, 13 => 0x7c3804af7bafe2927ba20e8c7b9d69ad7b7ad1117b4336137b1297617af2846f7ac227fc7a90d9387a6bd4a37a3fbfe07a2c43267a23b9c87a2144d67a1bcf4779fbf4d479f9053c79f15125795dd6df7951c4cd7933ddfc7918dfa578eed5bc7888f21a7811327f7799c31a7753b6997739ef277730c8fd770d044476e095df76c804727678cb8e7665b5c676648e65766140c37641cd407640edbf760166ee75de5ed475d9392e75b388a2757b427b7578844e753d9d23752f6612751961a7750ea5217509b92374f6ca9674d29dd974af6ecd747ad4567466099474328f24742c2cc373edad5573d981e473d146de73adfbcd73a7ace573a18ccc73868b39
  | 7, 14 => 0x87c9c2d3877cfac6877a40218738d0358733375086d20c15869e05b0863b97468631f67f8607eae185f0ceb685bc624b85b0b0d7858604a9856917f785013dca84f4e0ac84d688f784a390ab8448f02184429ce5843b20bd843070e184237ae583d9a80483cfb49583a313f3838639b0835a9ccd833b052982db924682cb531f82bce2ea8237060e822bd7c78228e0da8222b19d8217bcd081f48fca81b4f33f810f0119807e4b488077b1548071ab8a803e68d4803c50fd8025060b7fab6d9f7f9e533e7ef261687ee4c4167ecb136b7eb4f5b57e99c12e7e2afdd57e0903ce7ddaefcb7dc8f47b7d7f0bff7d5fabb07d4e3ecd7cbec3257cb256a97c84e807
  | 7, 15 => 0x92ba77ca92a0108f9252db5c92455a42922a4c8b92168f8a920f276291f8d3e891090b3d90838e11905d0c8d902cfc4c900d2dd58ff8c4bd8feec8c28fe33f328fdb5a058fad9f5f8f9c2e938f806c208f49aa438f39a2b98f2312a48eb9d38c8ea0edc58e82fd0e8e666a878e1f01a08e046da48e028cb38e00be788de145938dd70b388d1ad4d68cd9f3918cd8c9c38cada8398ca1daac8c9a3c978c91e9898c85317c8c200d098c1648998b90c8548afbb3008adda8ce8ad3a4768a63fc388a3087448a2641d78a11a2e789c4f5be8987a095895da1b28947b6c4893eb9fa8938ae03892609d888e04290889f072c889ae865889184d18811ec4987d4615b
  | 7, 16 => 0x9c05e97e9bf923369b6acce39b5d07cc9b25860c9b11eefb9afc14f79a5bff619a2e88599a09516f99b00d8b99a79b59998d29c7996b8830993a42ea98ed143198c226b6989617439873d0f4985c75c29858a0729841225b98306a43982c609498274bf39820d5ae97fbfdf497cb1e4597c3145497c2bb1497b750f897aee00f97a174c69793c34c972bb5479724bbae96f733da96e9205996df420496da8aaa96ad804596a0d515967cddc89657cfba960f5be595f023cf95ef952595ebb63895e2937f95df9cd9958d3d09956fb0c1955fedfb94a747a39489e2c9946c27599425c85f94207501941b830293d57681938df7cc93893a0a938453db92e63466
  | 7, 17 => 0xa6433eaea6359b34a6065364a5f71d18a5e7a40da5de66bca5c4a36da5596a14a51acb18a501f599a501b807a4d83195a4c3cf8da49b7b2fa47edaa3a417a909a40f88a4a40562e7a3ed6193a3aca6b3a3a7f6f7a37b5655a372c676a36c5929a34f885fa328d8fda2a94d78a29677b7a262e5b6a259bf8ca247b094a23ffcf8a23b7522a1e91c7aa1be13d7a1b8096aa09cad6fa08c63d1a078ffeba073a1bda066833ca0425836a02cfc659fd0150d9fcf5c0e9fba07899f774fc09f75bedb9f5f5ee89f4cb4df9ef019039ee3cc629ed41d539eb478ef9e63c0919e5849149e4ad3aa9e3520dd9df9cae89d911d709d51689a9d178d7c9cfd31fb9cc33239
  | 7, 18 => 0xae861c38ae5b68c1ae4a3758ae4170ffadee9cb7adea52d7adddeba3adac4067ad81ab2ead7f7afbac8d4a8cac6e05deac3c2466ac376032ac356f4cac236dc9ac1f9ef0abcdda4aabca0e88abb9369eab50fdbcab4d6aa2ab38ee70ab246901ab0f763baad37612aabdc378aa55af2eaa489f89aa14397aa9f4de27a9f04727a9e508eda9c11730a9952a56a973508fa94f3c99a9440a6da90f95a8a9076dbca903e65aa8f688d4a8edab7ba8ec3f60a8ddfeaaa8c43d3da8acc35ea85cfe15a84a7de3a8355e8ba7f53318a7e2625ba7dbe306a7da12c0a7411f92a73e345ea71fa0e9a7057f7ea6f45582a6b0facea686c104a678a189a64eca2ca646af3b
  | 7, 19 => 0xb6ecea39b6d24d1bb6c63b08b6c3cf41b69b3de7b695a470b63fa346b630e7cfb62a4f5bb622de2eb5e91191b5ca053fb59f6a6eb58d5068b58d36cab588a3d8b576ce45b5189f96b5145c6eb4ff54d8b4d39458b4d246c7b4cb5abbb4a304a0b4536302b4412539b426979ab3c9f28db3b2543ab36189d3b32ad6c8b31a21e5b2e580d1b2dedc73b2de81d1b2a1b714b274fd1bb270da5bb23f3350b1eed1ecb1ebc03fb1d92f7cb1c72e4bb1b11ecdb1ae7f6eb1ab36b5b1a50c55b16f96a1b14ac45cb05cb178b0272785afe6703dafdadf79af94d2f8af8711efaf7df278af3ae470af046afbaf0445e2aef50097aedb2019aed6d24daea83e2eae935fd8
  | 7, 20 => 0xc0285a94c018e0d8c0034fdcbff2045dbfaeaed7bf99ed13bf82e43cbef66606beed8ae7bed74ce8bed701adbecd91b6be8296b9be741068be343795be1e59a4be17ca27bdf5ef6abde0fb67bdd9aa67bdbad392bd55d7aebd1cc4adbd0b1536bd00bea1bcc0e22cbcbb153dbc8076ecbc779e29bc6fcd22bc442b1abc4168a7bc2bb970bbe49681bbdfd73ebbaef544bb92ffdfbb852c48bb69801abb664d64bad6ea41ba6c81d5ba2fbfcaba1a06dcb9ef58b8b9ed2f65b9a6091bb96124ecb94d5161b94723adb93efce8b933d3ddb9307575b92b8342b8ecfab8b8bf67a7b8b571b5b889aae2b8831a24b82db93ab7fffb06b7cad13bb7bb2979b78edef5
  | 7, 21 => 0xc882aa57c85a206fc850a07cc84b4898c8453473c843c18ac8125428c809945fc7daad2dc7d58360c7b5225bc79ce800c75c3958c6e2e00bc6e1b54cc6c41137c6c1fcf5c6c1715cc6b29aeac6aa06a8c61fa833c5fbf0b1c5f81a96c5f46d07c5bb8095c573872cc4dc8913c4ba2247c4adb45ec498b9edc4624078c42df26bc4217c1ac41d622dc3dbaaf1c3d1e3bcc3993a17c37549b4c314c0d5c3058ccfc2fa08d1c28be039c283453dc27ccc45c2798a81c274403ac2737a7fc2202a69c218a599c1def2d7c1965639c180f680c17debc3c1712ee8c137e648c10976dcc105550ac0fa442bc0c2cc66c0b867d6c0acac2ac0a9ba69c07a375cc039d04a
  | 7, 22 => 0xd3dd1137d34c090fd32c1cb8d31ff2a9d2fed15ad2e37a68d1f22779d1ef991dd1b9a983d17670d6d1617615d1419ea2d13aec74d0ca1da5d0b9ccfad0aa3c19d076ca1bd0611855d019b764d01521c3d00ae15bcff8e520cfbe9d27cfb9db81cf7ad979cf6dc58ecf35a9ffcf16dbc4cef3967bce79413ace787eeece72b3f3ce575219ce4ad035ce39e91fcdc741a8cdbd775ccdb1ea23cd81d748cd74a52ecd4f1fd7cd0b64bbcd060448ccf6ddbdcc5b6b4bcc460759cbfa0c05cbe4f546cbaab100cb705d7fcb6f4e46cb61ed55cae0a722cac4810ecab0afcfca864574ca736efeca26d134c9e3fc9ac9b2acbac98ae587c92bc8afc9106f86c8c07b0e
  | 7, 23 => 0xdbaddb42dba75233dba43849db92a115db7d7db0db67cffada9b8793da80fdb6da6e2087da3be737da294105d9fd0e39d9de8f33d9c67952d9c46024d9c31aead99da9d1d97d6980d9719bbad958914ed933cb34d91c8635d8f04c83d8ec6917d8925945d7fc9dc4d7e08175d7de099ed7a0665ed79f52c8d743b827d73279e8d70287d0d6fb7634d6e02d5bd6d60847d6c141add6b4b472d69d8361d662998bd6622fb0d5e99f61d5e6ba07d5da7d81d5cfc34ad5c79e67d5c789dbd5ba4eccd5ab314dd59c3c38d59b1c21d569f46ed565579ed5612559d531e277d52fda92d52e9831d508bacdd4b02145d4a4c6ced482530ed43823e3d42e6faad40e53fd
  | 7, 24 => 0xe4b4cb75e49693bee49264a9e48ec779e4877d3fe4717e4ee4560231e3e22f13e3cd897fe3c55cade3bcbcdce3a1bae8e388994fe375b7efe3587f8ee335b583e2f15284e2d3b84ae2a5430fe29814c1e254b33ae2497b21e22347bce1adf2dee1a08c2ee15571dbe1430925e138c8abe105e2abe0f41d39e050d014e040ab67e0311f7fe0009cf6dfe5d65bdf567410def346c5deeb9f71deddbf48dea9d26dde829871de047364de02f07ddde76d57ddcc6fefdd845cdedd7bb30add6bf14edd5a80e8dd3b0621dd3a7868dd1a19d6dd131c61dd07576ddcfb2a8bdc9f35f8dc8f9b14dc724c46dc69e59cdc2b446cdc0178bbdbcf903ddbcb8d38dbaddc7b
  | 7, 25 => 0xee1cf646ed90cb2fed4e817fed4b8663ed3b8970ed0fdd63ed0b9b8bed0b5f32ece79a4decd6cf4decd3438decc5eafbecb7bec1eca0fd3cec748963ec475a7bec300be1ebf7cb4bebcc5557ebc895efeba7fde7eb3cae2deb24901ceb00cce4ea5c8ed3ea55f624ea48c333ea0ecb6ae9ec327ae986e89ee983f19fe9763f82e95ebe51e9475033e9034601e8d7d9e8e8d2789de8c9a407e8c15cd3e89c39d4e85aecb9e8241e89e8202d21e7f3e6d1e7c93317e7b151f4e7752a62e73e94cbe73a5ec4e732a277e6f99355e6da23fee6da0cf9e6c65cabe68ac00be68088d5e674f5c5e66496b9e61ed436e5d63b61e5618d28e538b216e535ef37e507a2b1
  | 7, 26 => 0xf71c5d18f6b2548ef6accfe8f6910a42f68e1bfff6468aebf632c59df60f3460f5cfddf5f5c40723f5c1e1c3f5ab179df59d7b1ff5527f0df4a7a642f464332ef41d5be6f3cb98b0f3a18b39f395392ff38db4bcf379ffa3f36248e1f3380bdcf31ff9f9f2e2dc54f2de18eaf2bc7eb7f2ae52d9f2a2f1a6f2658af6f25b8a2ef23987b5f2143535f1dd7baaf18f1919f16c4873f140d8d8f11c57ebf0d45e45f0c1ff70f07ba89df0786fdaf06555eef0559d3bf023c18ff01ebe1bf00c1648efd579e7efca7bc8efc0bf40efbbeb09efaea7f3efa3682aef7b55b3ef6cb9c1ef66150eef6272f1ef2c4ba9eee7bdd7eed0b7eeeec59075ee9dc694ee4bf8f1
  | 7, 27 => 0xfecd5513fec75f9ffe877309fe620a05fe5d9885fe4d87ecfe39be47fe36b4acfe0e587ffdf7cbdffda3859cfd9fe512fd8c2e70fd5bd256fd530c65fd10abf8fd051fd3fcda3283fcab7947fc94a001fc76d98afc4a8ea8fc43e1a5fc25822efc2512d1fc2443bffc140678fc099cc0fbe055a2fbda5676fbc5cca7fb9e52a6fb56270efb51d8e2fb34881dfb1bb82efaac9a6ffa76edd7fa73bcc6fa488ef3fa2c6a3cfa2b653af9d16c82f9945c23f967e75ff924592ef8c09ca0f8a5edfbf870af13f85ba091f8523662f84dd7daf8496e23f83fcf70f831f83df809a118f7e316d2f7ddcddff7d692d8f7d65d9cf7b99884f7a61b06f7649430f751b170
  | 7, 28 => 0xfff65e39ffd5cb2cffd28b01ff772842ff7064bdff66b70fff576639ff23fc6aff12fdd6
  | 8, 0 => 0x135b70b11350c6a713104e3e12f83c5b12db873b12a84d06125528501211f22111675b7b11448ad510e8788e10b499f81050b23c0f3e57700e92f28b0e417f3f0e24d1280de931140db4c1470d35e6c70cfa1c960ce3a1940cd260b50cc041780c7c5c2c0c3e92340bd7b74b0bd00dad0b82eccd0b1be5f90b172fa80af0fb1a0ad60ace09fa9e2a09ebdb2b095c340108f86c730872c606083e2abb079868f007710613076a49b506d4a1070644431b05e0a7e50414db550413f7c602b61992028c0c57020de1b801b0605f016dcc22014df15e0130edf901045c7a00de6d8100de250d00c1da4c00b084d1008213cc007314780046e71f0037ac0000173af1
  | 8, 1 => 0x244f8538242c3cd824188f4423f3ea9723c969c6237879ae235b4fbf23372a76230adf9f2300b10122e9eb6b22cc87d8228e34cd225ac53f21c9c502216ebe182163d27c20b115b52083192e203da2e61f4f14e61f0a87241eeb40381ea597751e9935611e32c8bd1e0ef70e1d90ce5d1d7eef7d1d2354dc1cbcca2d1c8006ca1c59441b1bcc21c51bbb5a841b3864871b2a1b441adf64641a83070a1a68275a1a2beea61a0191af19617c1918fc9b9018d5444418c00f9218b58a4317e28e5a17ded4c91792595d1722cc2d16e6f00316358f38159c4985158359ff1567d7e4154661ab14f566e314b9c6cf148bf6d11450421913b047101379cd9b137204e1
  | 8, 2 => 0x3827ee0d37b3d72f379886053751041d372c3fc8367185c235f247c435976d0c3507c5e2347c5318345f286033ff95e233fc92fb33f2621c338d78363316b08e32f9421c321f9e9d31e3fe8931e092cf31b3a4e731a832a4319a6640316c405d31695f9d31608b22314651d0310c072831068c8b30270e302f9ab8592f626d3d2e9f1a022e61ab732dc0458d2d21dd342d17b1c32cfe8baa2ce940be2ce5cc8a2c91b97a2c89ff622c34a3f12c2107d92b8df1b82b4031802a950ad32a2be57a299086d829860cfb292a725a290dad422900dfae28b524ff28aa56f7280a4161275e4f8b274ffa9b2625bb48260a344226090c9525998c7824bd5bfd2478b27c
  | 8, 3 => 0x496bcee648e733bc48bed9b248b8297248b258ef48938a1b48685c0e4804d5fc47561d34472e7e7746d85e8846332378462e98eb452200974510a4ff44e8257944d5a8ca437bd12c435d025843078f8a42e6806942dbd62342a55cae429b4c394279d6044179ed884179bcf2411e225140f323c340c863e5408cc3d1406c6b6f406280f640233f1b4003b0793fc26b603f1d96c23f16798a3f15bd663ed789053eb2da7b3e9dade73e7b4a083e3944cd3daf50223cd7defb3c8c6c9d3c6175da3c3cbf563c369c323c34df3a3bfdefc83bfafc1e3b66303d3af1b8743acd28b63a27b2b73a1bee3939e982553960505639126c7e388dcca53878c85f384527ab
  | 8, 4 => 0x5ebb67595eb2743b5dfabd505d918e7d5c51b5f85c3ff5205bcd77f65b9baf7d5b99bfbe5b010d7c5ab618ce5a9be19e5a7166525a583a1159c099e6591d08e259122a2e58c8d45758c4358d58c343a45894d29f58808de45844edd05760eeba570461155651ed8f5633740755fee27c55a3001954d0b2f8549420bb546ba13c543b020354314da953f405c653cb4be353a4418f5351cf4e533f63ac52df7c0652cf270752caad675200b96a51f39fd2519ed554516d1ac95022823a4fc6e7994f96a1804ee2bc574eac42e24e9b85bb4da98e344da8f4434cbc5d704c8dec6b4c45d5dd4b90ba874b71b4164b351fe64b20205c4b185ace4a7578f249f9e127
  | 8, 5 => 0x6e0f76f86e0c18906dd1fc7e6dcb0d2d6db70c7b6d6e766c6cfcf5106c9eb5a46c6a5c636c078e116b98395b6b57cced6b165fc36ae8ba686ac2bfa96abd067b6a9e37a76998abfb69371e0d68a3ec48688bdf69680069e867daac3967c29c5a678dbf05677f1198670c5de267082afa66ee380766c6fe0366a025b86656f2b565c7801a65a7f1b465266fab6502caa064b99d7b648737326462b50a64622438645cca88644bc561641b04216410b2bd640412ce63b8310f63b6c334630997f962d8b2b4620e5e0562024a2361d1a33761c86f056190b62a617824c86141fc0d610512206097cf70607c867160658b225fd269615fb9fdae5fab27c35edbf819
  | 8, 6 => 0x81c9a6768193b2e781893f6480cf09a4805b32b880349195801d00d080056adc7efbdaf17e6c33c77e584fb77e2ce4147dfe730f7dac4b4b7d20d78e7d10b4f17ce5377a7ccece6f7c03ef607b65c4107b493b557b1cf2827ae6790d7ad3bdb17a9692c779d919fc79c4b23d797bf14578cdc72e78bf78cd788a64f777ea4f6177c61958779f56d97796625a77874d4e778056e977623a57773e5d8b771d45f7759e6f81751961a774ea299274a292397492c59d744c5cc7743f0c277415e35273dc2e1472903af67268cf16723fed657212fac571a56517719fd7cf71892d89715c1a07714f526b70f3e5f970d44f52708e54b06f4ece2e6f2fff5a6f1918b9
  | 8, 7 => 0x93b96263932e2af59299023c92575625920856149201b645918d9c9d916943e191341b44912dd936912708dd90f3fe1890a871e5906cd1d19035213a8fc696028f63c2f08f46e4898e8444958e5b58088da4a0398d14f90f8cb9acb98c91e9898c7af5e38c1f5b428be55dee8bdcf9e08ba359878b31208a8aafdb068a5dfa538a225a3f8a05908d8a02fe108912d88688e3b4d68883315c888204a788553b9e884897f58810e076871d45c086e8295986afaf73866edea0864bd7ce85b5c98c85544cfb8514c83384fd79cf84cf08ca84abef3184a2e5e68497328f8454fbe983db4f5383bfafce83a7478f839a5b0b835cdcbc82a0e467827d5e6181dd16ed
  | 8, 8 => 0xa740fcbaa71401f5a6efef84a6c1f16da6b9760fa5def07ca55cca38a4f191e9a4cd230ea4517c53a3a58a7da3577c22a332df2fa315ebbba2f89961a25e27d1a227ae5ca219cce5a1f99f92a1f94084a0f68528a0ccfbc8a0a4390aa0758f3ba0120929a002903a9fffde659fb5a3069fa6f5999f9478ea9f161c089eff3b5c9e3bcc189e27089f9e0f73929d34bf6a9cfae44c9c8a990b9c86e6679c76cc119c4f5c8e9be3c7889b9120009b80417699fc660d99fac0f599f9873899b818a899aa046599a79b59995c7e0798d8ebcf98472a3c983eef029810b0c797383e08972bf8fb972ac9ef97188d8f96e546a69619302194ca98ed944f7e299429c94c
  | 8, 9 => 0xbd1c4877bd0f9ed7bce2d9c6bcd3fec3bc87d7f0bc873f25bc00cc2dbb9df91bbb354a2ebac8c868bac284fababe7ac0b9b91e99b942eb94b8c595c8b82db93ab7dee2b4b7ca3328b7b85af0b68033b8b6032389b5f3f617b5d464eeb5303672b4cd6360b47e50d6b43b8b8cb42bd361b3ede505b3ce74f9b326933db2d2d6a2b2c8d7a1b2be76c8b1eed1ecb132484ab0dea830b0d076d1b0a205ccb035bc26b0354eefaf2bedffaf1d0939aee2f3eeae78da55adfadfd9ade15bcfad88bb71ad7f7afbacb235f3ac3eaf1eac103e19ac06c499ab887303ab66030cab3ba194aab81ef7a9e68176a90f95a8a88e03e5a834aa9da7ed4b39a78fea8da7412e11
  | 8, 10 => 0xcf7084efcf6d155acf511c5ecf2a7924cea57d58ce6ba23ace2cc8fdcd9f8b86cc9ff8cacc8d94e3cc69bd2ccc464840cc0e228bcbecae11ca98b171c9fd13e2c9f737dac96ef595c96d6cb8c95bff45c9351a77c8e7d80ac8b6410cc89c7f9fc888a0d0c85a2fcbc81f031ec80e3117c7b25522c710b930c6b17d96c4f802ddc4da37fbc4abe8d1c4963d96c4214646c404dde1c3f62800c3e7cb06c34a362ac31187b3c2c75249c2bf3a08c29e5fdac26484bcc1e8a94dc1965639c149ce2ac0efa638c0d480dec0a0eae3c089b454c01a211ebff50283bfe5cb00bfd55b2dbfa8576fbf100d5abed9bcd6bea81983be71a00ebe0d633fbdd4b347bd392e7e
  | 8, 11 => 0xe37248aae348632de342017ce311e9b8e3016284e2e760aae2df2e6ae2d24b33e2a2ceeee1ffb00fe0c0605de0930053e084ee8ce0152f3adf46d827df030dccdee2234fde944f64ddb3ec0eddab8c32dd84ae39dd778287dcf5070fdcd90103dcce02e4dcb44a84dc887696dc78aa70dc6a7cd2dc6412d0dc480f84dc0f25badbf056e6db21a509da943fc1da6730a7da41b0e6d9cab7a8d9a671bad92b03e7d8c830d5d840fac4d8327811d7a911f4d73a36a7d6aa8f7dd64eeca0d5b97e78d58cdd46d4a39d1dd477408fd44210b9d3a829acd3833d98d3607d44d279f976d2491cbdd2461d6ed186c1d0d1706509d127b6c5d09d23cad004750ecffd0e34
  | 8, 12 => 0xf5081779f4babccef49da91ff410ce99f3b6c504f39b6382f34cd559f3380bdcf32f362cf1eac91bf1c76d4bf191ebe5f1578a1bf146191bf0b02ae4f08585f2f0764fc6f0559d3bf04f0c7df04a7ac4eff21729ef10c195eea9ec6cee1bda18edfdd747ed71a877ed28ea7aecfa7975ec974d14ec5cb156ec0f9158ec0e68d9ebb2ce38eb960920eb773a4ceb3a2fb7eb13f301eae0c1d8ea4bb160ea0b25a9e9a79f97e97364a9e8bb30b8e8ac9d5be87f90a4e85aecb9e7d3c92fe7d16286e7cae9a3e7b2ef8fe7752a62e770f61de72ff55ae70ad7efe6e2a323e69177c2e66e16dbe65f5231e63c48d1e5ccaf69e53efb9de45822c9e4435d46e439958f
  | 8, 13 => 0xffc21532ff8bf32eff823013ff53bb8dff29201cff10122afe49a1c1fdf1af4ffda2f005fcf578c6fcd759f5fc4a8ea8fc37445ffbb4247afb8b5289fb40125cfa660d3ffa379c3afa2d26f0f9d5509bf949de1cf8154f0df7b9b46cf6efe800f6cffd84f6ae4aa9f699840ff63adbedf606c43af5c32c37f5c1e1c3f57eb712f56b327ef566aea4f541f297f53d9a00f5081cf4
  | 9, 0 => 0xfd8c2e70f9034649f8a07337f7c0f4dcf5c1e1c3e6e8fb92e059f63eddcf75e4d5db65ebcf043061c8e7d80ac1fff3ebc1d182e6b81f6c9eb7e8f329b1a50c55b1418643af6b4932a85a4709a1649e549ed41d539e447629979e5bba95c6afa98aab6e5f805f7c747c18378277cfa2d2757b427b68906bd4672e5f966151ff5460f664b351f7e0ff51bc40eb4faac72242e3220139d9d4113939be7b388dcca529120b7428166d1d2675dec51c0587e8154374e00c6f8f7606716fb106379493
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xc429a4058843481000868838010d1070021a20f8c2048169a8690163550206
  | 5, 0 => 0xc6aa040c0052040a0a42102e4440202ca2024040000000b086090200000006a00804080000001800000035350d202002802060050041000a0082001401030028020800000014000000364540201c028a4074d43480800a20835350d2020000000e004004108220101620412020029a2054010081000868810010d1040021a20e00000018000000380000007c40824038c10480800a008200000007c2a8040380514810000000300084106002802098c5148140000003e4440202ca0824040054041a9a869015450d201
  | 6, 0 => 0xc88804020031041800200826404120400280207855008000000001001051050000000e004344080000003e50c1203c688040200000018000000100000006ca00c4080000000b2860902620412040000000a0050041400a008280000007ca0824080000000f2820902000000040008220400434408000000163440204ca0824098d10080c000000080150106208804058d100808000000380000006c218240800500414000000380140104208804018d50080f222010100000007ca1824098550080f1a2010200150106208804098810480f102090263540203c40824040050040f222010100040104c68804058c104810000000380000002
  | 6, 1 => 0xa005004100000003104402030000000c0050040f0aa0101d0100204000802058d10081302821016344120200000000000000180086881645402010000000d843048100000003800000060028820c00500417282090180000007c808240990104800000000380000001c88824059410480b1a2010190440204c2a804079410480000a0082000000000028020600000018002088100000000208804060000001800a2882620412030000000d8c10480c0000000e3540203c218240600400413282090080000002a020040800000007026210100000004002802060000001800000030010d1072088040000500414000000080140105
  | 6, 2 => 0x208804020000000b2860901d0040204a0080409941048100042083650c1204000000098550080c8220101001401040000000b941048100000003001401040000000e000000000000003e2041204000000079401880f1a20101e3440204c21824098430480f1a8010263440202208804099440480b0aa010262041202ca0824060000001800000036204120420880407940188132020902000000050028020340100813102090200000006c68804060000001b2860900104402040000000e0050040c0060881640c12040028020200500413102090265041204208804058d50080c822010241441202208804080000000f106090265101202
  | 6, 3 => 0x40000001b102090165006204c2a8040740100810000000363440203c81824060000000b182090000140103c2a804099410480c0000003e4441202208804098d50080f1aa0101800000070000000e0000001c000000290440203ca00c4060000000f202090000140101000000098d10080b2003102615402040d0804040000001b2020900e2041203c8a80402005004140000003e20412040028020a41100803280310250040204002022020000000800a008262041204c80824000021041718209020000000620880403883048100000002801051050000000c41100810000000200040104002802098c104804822010080140105
  | 6, 4 => 0xc020a40400104408000000362041201000000060000001c0000003e10c1204002802078101880b222010100000001002802000000001f1020901e24402000020220400000003182090100000004000000059410480b2860901800411020000000a000000080000002e5101201c408240591100808000000261540204c88804059410480f1020902001401010000000590104810000000100000006c82804094010081082201016204120062988406000000170203101615402010020220400000008822010000140104ca182409881048080020082620c1203c2a804078d1008088220100000000020021a20400000008002008263041201
  | 6, 5 => 0xc4110080f0207101000000070000000f94204800000000300000006ca082407944048080000001610c12040028020a0000001b1a2010200140100c80824078d4008130aa0102650c12040000000e0000001c0000003640412040000000585500800008288280000007a00804098550080c000308100041102002802024110080f288090160412202c2a8040600104400000000363440202c8082407941048100000003e40c1200c6880406005004131a2010200000007ca082400004044080000003000000020000000b8550080f1a20101e14c0203c81824060000001c0000002e50412040028020600500400000000380140104
  | 6, 6 => 0xc005004070860901e5101202c6a804064110081082201016500620320880408005004100000001e50412040010820d8550080f1020902001401050000000d40400813280310200000007a00804084110080c000000363500204000000080000001b0860901e2041202c2a804060000001400a008090440202000000040000001e802010200000007c81824078d10080000a008200101101c21824080010040f1aa0100001401040000000c0041440b1aa0101801401040000000600500413280310061540203000000040000000b2020901000000060000000e4110080b0aa0101800000060028020b855008131aa010190440204
  | 6, 7 => 0xc80824060000001f1aa01018000000120880404001044040000002001401030000000d40104803102090180140104c6a80406001004100000003000000060000000b940188132860900e2041204c298040641100810000000300000003ca1824020000001f202090263440203c60824058c1048100000003000000060028020985500807102090210440204002802039430481310209025010020420880408005004172060901e40c12030028020000500414000000380144106ca08240390104800000000100000002c8082404c1300810002088080140100c80824099410480c00a0080e50412020020020800000017202090200140103
  | 6, 8 => 0xe0050040f1a2010080000004000822018550080000a0082e50c1203c2a8040194104810822010000140105000000018d10081320a010263041202208804078041480b2820901620412030000000e00404408000000362041201c8082408005004071020901c34c1202ca202404000000080060881000000060000000c00000007222010090440202c418240800000010000000110440201c2a804099010480b2820901000000060000000ec510480b1aa0101e5006203ca2024020000000322a0100e4440202c2a804020000001f28031009044020220880409941048080000003e2041201c40824080000001e802010200000007
  | 6, 9 => 0x30aa01020014010300000005401008131820901800000010021a20200000018000000380000007c4082408000000080086883800c1102
  | 7, 0 => 0xc21024000050040c000000384802202000000020000001c002088080100104c200440394018804000000300006103c21824000e0088072820900000021000000c2040050040c00a0081904402000000000c00500407206090000000006c080c4058021480318209011044020300000005911008070860901e4440201c2a80403855008030064900000c5103ca00c4039110080b286090000000005ca18240184324800000000300000005ca0824039110080400a0082e1101201c8082404000000131a2010000000006c280440400104408000000380000005c408240641100804002008200002103000000019101880b1a2010000000000
  | 7, 1 => 0x420800500407282090161540201c018a4018d214803282090080140103c6082407940188030aa010000000003000000078c104808000000380000003c2a804018d1008080000002068c12020000000e004344080000000800c1103208804039410480c0000001000000010000000a003144000000003e50812000700c4020a0088000062881e4440202c4880401943048000000001e34402040021a2020000000882201016010d202c6804404001044080000003000000050d080404000000100020080b14412000000000f80414808000000300000005c80824078041480b1a2010180000006c40824020000001000a008200041104
  | 7, 2 => 0xc88804040050041322a0100e3540200000000098d1008000000002800121020000000d9110480b1a20100800411010000000d0d4148083482900e4440202ca00c40340100800822010165006200000000040000001c00a008062440200ca1024000000000b0a0110061101202c2a804060000001400a008200000007002002080010040f20609000180220100004206000084132220100d00412012088040800000018348690110440201a018a4000000001800a008060006200ca0824000010440c0000002e110d2020500c4000050040c0000003001401040000000f8d100800002088064440201000142000030440b1aa0100650c1203
  | 7, 3 => 0xca1024000000001f288090100000007000000080000001b1a20100800c510300280206005004130aa010000002103000000058d100800000000300000007ca00c4000000001b28031020000000700000009855008000020080000000070000000e0000000c000000080000000000000060000000c000000300000000c888040400000018000000162041202ca2024020000000c000000050002201208804021a4048048220101000000070018a2098d0188000000003650412020000000c000000180000002640c12000018a20785500800342090086940201869824058400880b020310000000000ca0824000000001a1a2090164041204
  | 7, 4 => 0xc8082400000000180000003634402020000c2098810480400a0080000000060008020600000003282090080000007c40824021a41480a800310065041202ca1024000000841000000030000000000202202000000158a60901000000050000420800500400000000300000003c6a804061203880710209010000000400000004000184100003081e5101201030044040000001f2803101e44402020000000a0000001c8220101000000030000000f9430481082201000004010200004204004004100080082000c01030000000e000000088220101645402010008220940018806800110063041200000000050d018804002008200000007
  | 7, 5 => 0x28020b9401880322201008694020082a024040000001f1aa01006344020100102201911008040003080104402010000000985500807202090000002104c48804000000001800000038000e102c88804040000000000000018480220100280207810188000000000620412000000000c003004100000003000021020000000e005004100000002650c120007014401051048071aa0100000021020000000e005004100000003868412020000000a000184100c0110000000000ca00c4000030040c00000000000000720880402000000180000003104402000020a204000084000000003614022000000000f84008803282090163440200
  | 7, 6 => 0xf804148040000003068c1200208804058d1008032880901650412010000000e000084072020900650412010000000600038408346090100041100000822000000000b280310080002104ca182403881048118a60900001401050028020800000014000000180000007000000038d00880b1020901d0002201000000081a1008080000001104402000028020980434808006088000002103002802060031440c0000001848062010000420588104807008290110440202c688040441100800008288100006104c88804040000000c000000200000004c6a804000000001f22201010000000400202205941048000000000e3440204
  | 7, 7 => 0x20031440f280310180000004ca00c40388104804002008263440202c2a8040200000010000000262041202002022058d1008002401101000c5104c2a804020032440082201000000000300080208001004100000003e04062002088040000018410008288080140105c898a4040050041000a0081e3440200c81824078d1008060a209016110d2020001c20980324800002088100000007208804039410480c0000002d0012201c6880400005004028082900e34022000028020a00000017006290050006200000042060000001e1a0110100000004c8082402000384100080082634402012088040600500412800110000006102
  | 7, 8 => 0xe0001840000a008180000007000000000e0088080000003868402000018a206000184131a20101800401040000000a0000001f122010000000007c6880401901048040000003800c4104c2a80402000000140000002e40c12000000000d8c1048048220100000000060000000e0000001f222090084806202070044018810480b1aa010000000006ca0824020000001b202090010440200c2a8040600304413284090061002202000000000000001c00000028000e1010008220940314800000108243440201ca18240000500410000000290440204c68804040000000c00a00825000e20000080207915008071a20101800c1103
  | 7, 9 => 0xca00c403891008000000003e50c1200ca00c402000000180001081e51012010d18a400001004130aa0100d0085200002802080000001800a008181802202000802078d100800008088100000007208804040e01880a1a01100e500620000080207891008028020100000000060000000e00000018002088000040104ca0824000000001f1020901a14812000000000e003044080042880435052010021a20441100808000000163440202c81824018550080710209010004010400280207911008088220100801401010700c4000000001c000000080000007000000080000001b0082901640412000000000f94104800000000280000004
  | 7, 10 => 0xf8d1008068005100000000030000000c0000001f286090180006103c20044000000001800608816444120200082208005004172820901635402030000000200000010000108163440200ca182400001004103420901000c4103000802080000001b280310180140104208804030d018804000000300000005c018a4020003840f2220101650412020d21a40400018408000000380012102c8182401943048040000001e34062000000000d8440480b1820900e2440200002802081a1048032820900000401040000c20991500804342010100000004c8a804039410480b0aa0100068412012088040400000002808690080000007
  | 7, 11 => 0xc000000171a409000000610400000008000000071a2010200000007001822030540480400a008180040103001802080000000c000000080000007208804019150080400a0082000000070d08040000000010006088365006201c4880400000000000000003001401000000000800000008000000263440200000822078d01880b202090100140103c40824020031441000000038000000400202204003144030aa01020000000686982404000000040000000e510120200280207855008031020902000000050028020600000008006088265081200002802039030480c0020882000061040d08240000000018000000180041104
  | 7, 12 => 0xd1824000000001434209000480e202c608240000314413286090000000003c68804020030440d9262900650062000020a20a00000010006008180041101000822098c104808000000300006102c221a40584304800000000280101101002802060000001c822010080000002208804020000841000a008000000003c888040384204800000000310440202c68804018d1008031aa010064440201c8082401404048040000002e5041201002002098910080000a0081800411020028020841100804000000165006200c4082407915008040000001000c1101c68824000000000c006288100000002c6a80406000000100000003e5081200
  | 7, 13 => 0x82a0240400000000000308110440201c21824038810480800000010000e104c688040588104808000000100000003001822080000001400a0082000411000000000f941048040000002e5101202c8082407891048000000003e20412040000000d8420480000a0082500c9200c68804058d10080400a008280000007000000060000001f1aa01001044020200000003840088028042900000000050d080400000000181c0110100000004c680440191100804000000380000002c2a804038d10080f28031003248120000080206000000180000002800000060028020800000014822010180000002c68804058d100800822010065041202
  | 7, 14 => 0xca00c402000000040001082000000060000000d855008008220100068c5200c2a804000001840c0000000650062010000000f85500810000000300000005a000c40200000004000000364440202c40824040010040f2880900800000070d28040200000018000000301802200a00824000000000400010800000000720880401901048031a20101000021020000000f8d100800002008200000004000822060000000c002008264540201002002080000001f102090061540200c8182400004004100000003e50412000000000400000007282090000006104c68804018d1008072820902650c12010300440241100802802010010440201
  | 7, 15 => 0xc4082407850088008220101634412020000000e0000840b182090064440201c80824000000841000a0080800000050008220800104403080110100000007c2a804020001840c000000300000007000000040010440b284090065101201c6880405942048000000003620412010008220991100807288090080000000ca1824080000001e8020100e34402000000000d8910080000000028000000300082200000000072020900104402000000000c0001840c0086881434062020000000e1a10480034a0100000401040000000841100808000000280140100c8a8040200018403102090080000007208804018d1008000003080e5041201
  | 7, 16 => 0x182204000000158a6090000000002000802078810480400a008263540200090044020000000800a008200000006ca00c4000000000f1020901650062000000000a000000140000003640c12002088040394018810000000300000007c4082404004004100000001650412020000000c0001840c008008200040103000822060000001c006088364440201c688040594104800000000300041102ca082406000000140000002e1402202ca2024040040440800a0082000401020000000e00100410000000300000007ca202403803248000000003000401030000c204000000180000003635402000000000e0000001b1a0310100140104
  | 7, 17 => 0xca08240000000010000708000000001ca082403800188040003081e44402020000000d4032480000a0081e20412020000000d94018804342010064440201a0080400005004100000002e50412040000000c0000001b0aa010000041104c488040000008408002008265006201c68804058d100807102090264440202ca0824058d10080800a0082620412016498a4000000000424031008000000007004400001004080000000500c1200001882080010040c000000080140104208804020000001f0aa010062041200000000098550080c8220100b14412000000000e005004040000000e44c1202c48804018d100804006088210440202
  | 7, 18 => 0xc21824040050040f0aa010000000007c2a8040380414807222010100006103ca0824060000840b00629000014010500000000000084080000002e2440200ca082401881048040001081104402020000000e00100410000000162402200c018a405940188032220100e40c12000000000c0000000f2201101634402020000000a0031040e802010080006102000000090d304808000708100000000c68804000000001400000028000000700280207400088032201101650c12000000000c005004031203100000000070000000a0050040f284090000000007000000040050040c0020882038062000000000c0000840c00000016010d201
  | 7, 19 => 0x5400088072020900e50c1200ca102401915008040000003800061040000000e0000001c002088180000007c80824000000000800428806154020300004209881048080000003e4041200c88804030d10480680051000000e103c8082408000000130aa0100000061020000000994404808000000363540200c68804058810480800a00820014010400280208005004101c01101000021000000000800000018000000100002104002802079401880000000016500620300000004003104108220100000021040028020940314800822010000040103ca202403943048021a20101640c1203208804098031480308609015000e201
  | 7, 20 => 0x182205940188032860901e3440201208804020000001f0a01100e34402010000000e0000001312a010002806200c28044000000001b288090164440202000000060000000c000000080140103c68804018d10080a80031008000210300280206000000180001081904402020000000e005004040001081434022020000000200100410008008200000007c40824020000001722201010000000300000001941048100001081e344120000004202000000080000003800000010000000e00018413000310110440203208804039110080400a008200000004c68804000e0188081401100000061020000420789100800000000300000000
  | 7, 21 => 0x2802060000001b1aa01000000e102208804019401880c000000290440203002802000001840c0000001001401030000000e0000001f2803100640c12000000000606008808000000200000003ca18240000000008822010100140101000000038810480800000030010110200000007911008071a20100650412020000000c0031440c0062881e040620100000006004004100082881000061030028020b0d0188080007081800000070000000b8d5008030aa010263440202c8a80402000000040000002620412010001c2099010480000a0080e5041200ca00c4018d1048088220100650062010028020994018804000308180006101
  | 7, 22 => 0xc2182408000000180000002e44022010000000b8500880800000000000000700280200001044080000003c35052020000000800414407122010000012102a00044018d100803122010006901201000000060000001c0020081e2041201c68044058d1008130aa0101e0006200000000079110080b122010062540200000000098d100800006288080000006c80824018d1008132020901800000050000000c000000180000003650c1200c4082406003044130aa0100e10c92000000420794104808000000300140105c6a804019430481000000020000000700280207901048080000003e35402030d18a404000000130aa010000000007
  | 7, 23 => 0x701440000404404000000086840201c688040140304800000000364041204208804050d0088040000002d0012201000000080010040f0062901000000070000000c0010440800a0082000000010000000600038410348090100000006000822080000001192629001044020000280208411008008220100e0406202629824018c1048080000002d0081200a000c4000000001800a0082001401050000000e0000000b2220100800c5102c2182400000000180000003800000060000000c0000001400000030480e202002802078d10080c006488050081200ca00c408411008100000002801001040000000d9410480f222010100040104
  | 7, 24 => 0xd85500804000000206905202000822080000001f202090180000006c408240594104810000000384802202001822081a404808000000065041201c010a4001a1048080000002800c5104c6880400000084080062881800000070028020989100803102090100041100002802060e0088080000000801401010018a2040000000c000708180000006000802098400880882201018010d10200000005944048040000002800401040000000f844348048220100000411040001c2078430480b1aa010000012101c688040400018410000000300000007ca082402000184088220100e51012020000420600000017280310000101102
  | 7, 25 => 0x2088040400104413182090265041201000000040000001f2203100801401000000000e000000072220101624402000000000600314404000108262440200030044040050040f0aa0102104402046288240585500804000108200105105c40824020030440b2220101001401030900c4040000000000a0081800401040021a203911008080060082624402000000000c000000072220100800401030000000794104800000000360006202ca20240400000000000000183806202c28044040000000c000000165101202c021a402001004131a2010164402202c4082404000000180000003800c01030020220400400410006088265006200
  | 7, 26 => 0x2088040400000018822010000000002002802081a43480728209006154020000200208005004100000000001401000000c20585500807286090180000003ca1824099110080a800710065041202002802060000000b222010080000006a000c40194104808002008100040104000802080010040c8220100650c1200c010a4018810480400000038014010300280203901048100000003800061030000000e0031440e8020900001401040000c2058810481328809008000000700082206411008080000002e5101201001822078d5008000020081800000030028020a005004100020081801011020000000e00000018000000300000002
  | 7, 27 => 0x2802080000001328031020000210200000005903048030aa01005010d2010000000f940188072860900e44c520200000007800188032880900e5041201a0080409941048020a2090165041202c408240200018400000000380000002c80824000030440f1020900b14c1202000822040031440c0020082000000040000000e0050040f102090100000007000000040000000c000000000040103000000004110080a1a82900800000010000000c0050041322a010080000007c48804000000001c006208186840201001822081a31480b122010065101202000000040000001c8220100800000070000000f903048000000003e5006201
  | 7, 28 => 0x1401040021a2040001841000a008080040103c8a8040391100808008008200140101
  | 8, 0 => 0xe00304404000000300006100000822000041440800608808004010100000006000000040000002000c11020008220000000014002088100002100000042000000840c0003080000121020000c200000000000007080000061010018a204001044100001081000000030008020400324400000708080000007002022040030440c006288200000003000802040000840000a00808000610300080202000084000000001800c1102000000080001840c0060880000000070021a2040002840000828810000a10000004206002144000020080000c510200000006000384100003081000061000000000600018410000000200000002
  | 8, 1 => 0x18a20000100404004088000105101000802020020440000010800000000300280202002144000020081000c11040000c2040000001c008088100041101000802020040440400868810000210400004202000184080000000800000040020a20200008404008688080012102000042000000840400628810000610200000006000184000000002000021010000000600008400006288100000004000142000050040000a008000000004000000080000840800a0082001011010001c204001044080020880001011010000420400000010000000000000007000000080031440000000020000610000000008000484040007080000c5101
  | 8, 2 => 0x82204000184040020080000061010000000000018408000108180041104000822020000000c00628800000000300004204000000000000002000000040000000c0050040000a008180000001000000080000841000200800000e1000000420200100404000108100000003000042020000840800030808000a1000000c2020010440400828810000000700000006000184080042880000000040000c2020010440800628800010d1020018a206001004080007080000c51000000000800028400000708080000003000000060010040c0000002000c11000000000800000018000308180041103000000020001840400010818000e103
  | 8, 3 => 0xc2020000000c0001081801401030000000600028400002088100041100002802000010040800010808000000200082204000184000001081000061010000420000000010006288000000007000000060000000c00648800010d102000242020000001c00a0080001401010010a200003044000000002000401000000c2000000001000070810000610000082202000184100062880000021000000000c000084040080881000401020001c2080000001c00010800010d1020000c20600204400000000180000003000000060000000c00000038010510200000008002144000060881000121020000000600000010000000200002100
  | 8, 4 => 0x8000084000007081000021020000000e005004000080881000000050000000800008410000308100105101000042020000001000648800000e103000000060000000800828810004110200082200000184000003081800c1103000000080000001c0003081000c110000280208001044040009080800021020008020200048404000308000002101000000060004840800200808000e101000000060000001c006288080002102000802040000001c0060880001011010019220000104404002088000000007000042000041440400000018000000400000000002044000062881000000070000c2000000000c000000000000007
  | 8, 5 => 0x80206001004040001081000000060000c200000084000000001000411000000000e000000080001081000000040000000800304400000000100000003001022000003840800628800000000300000006000384000003080000061010000c2020001840400000020000e1040000c20000018404008088100000003000822000000000c0003081000401000000c202000084040020080001051020000000a00000010000000180000004000000060000001c0020082000411010018a2040030440800070800000000400024202000000000001080801051010000000a003244000001080800061000001c20200304410002088180002102
  | 8, 6 => 0x6000184040000000800000060010a200000000080005080000c11020028020800500404000308100002102000042000010440400200800000000400080206000000100003082000c1102000042020041440400628800004010200000008000384080020881001011010021a2020000001c00030800000610000280202000384080009081000851000000000800008408000308200041102000802000000000800000038010510200082204000084040062880000021000020a204000184080000002000021000000000200434404000108000085100000802040031440400010820000e1000001c20200000010006088000006103
  | 8, 7 => 0x802060031440400608808004010000004200003144000062881001401000000c2020032440000000030010d1010000c2000001840c008088100041101000822020000000c00208810000610200000008004044040020080000000030008020000100404006288180006100001822040000840000628818000210000004206000284000000003800c11040000000c0000000c00a00808004110000000006000084080062881000061000000000c00404404000000180101101000000000000840c00828810000000400004200000484040080881000000030021a2040000000c0009080800000030000000e00018400008688100000007
  | 8, 8 => 0xc2060010440000808808010d10200182200000184000003082000851000000c2020021440000628820000000400082200000084040020081000000030010220000018408000108080140100000042060041440800200820010110200182200000184000064880000061010000c20200008400000308000002101000000080001840400050800004110000082202001004000001081000021040000c20400304408000000300000003000042040000001c00000020000210000182204000000180001080800c5100002802020000000c00a00800000a10000192200000000100001080000000050010a200000384000020881800c5101
  | 8, 9 => 0x6002144000007080000000030018220800048404008288080105101000000040001840000628810010510200004206002044000001080000061020000000c000184000060881800061020028020000018408002008080002101000042020000840000a008000006104000042040043440400000018010d101000822040000001000010800000000400000004004044080000002000021020000000200500400000708080006101001822000000001c00010820000e100000042040010040400000018008110000082200001004000000003000121020000c2040041440400a00818000e1020000000600018408000000200040100
  | 8, 10 => 0xc20600314400002088200000004000142000003840400010810000000400202204001004080042880000000050000000e0000001c0060881000401040021a204003144000020080800061010020a2020000000c0000001800021000000c204000184000003082000000030000000600500404006288200002103001922000030440000000020000e1030000c200003244000020080000000040000420200100404000708000002100000042020000001c00000020000210200080204000384040000003800c5103001022000003840800000020004110100182200000184000020880800061010000c20000000004006088000041102
  | 8, 11 => 0xe00100404000000180040100000000040031440800000038000000500004204003044080001080800c51040000000800018408004088000105102000000040000001800a0081800000030000c20800028400000308080000003000802040032440000000018000000300080200000184000000000800000040001c2000000001000200810010d1020000c20400008408002088080140101002802020031440000010810000e10000004208000084040003080801011010000c200000284000003081001051010000000600100404000908100000004000000080000001c0000001800021000018220200104400000108080041100
  | 8, 12 => 0x202202000084100000002000401030000000e00008408000000180000006000242020000001c0062881000000000002420400038404004088000002101001822020001840800010800000e1010000c200001004000007081000061020000c20600018404002008100040100002802000030440c0082880800c91000000000e0000000c0042880000000050020a202005004040000001800021020000420000000010002088000000003000822060000000c008088080002102000000060000000000000018010110100000006000184040003081001011020008220400500404000908080000001000042020001840800010808000e102
  | 8, 13 => 0x70000c20200204400002088180006101000042020001840800208800004010400024204000000100003080000c510000182200000000100060880000021020000420000100400000908080000004000822000010440400628800000610100102200000184000000002800021000000000e000000000020882001401000000420000304400000000180081100
  | 9, 0 => 0x600000004000000080000002000000000000000400000010000000200000000000000000000001800000020000000000000004000000000000002000000000000000800000008000000200000008000000040000000800000020000000200000000000000000000002000000080000000c0000000000000000000000200000000000000180000002000000020000000000000000000000400000002000000040000001000000020000000000000000000000000000001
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
  | 3 => 8
  | 4 => 77
  | 5 => 310
  | 6 => 641
  | 7 => 498
  | 8 => 173
  | 9 => 14
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 8
  | 5 => 52
  | 6 => 590
  | 7 => 1801
  | 8 => 869
  | 9 => 48
  | _ => 0
def facts : List SliceFact := [(Restriction6.dom, Restriction6.roots, Restriction6.goal, 9), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 9), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 9), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 8), (Restriction24.dom, Restriction24.roots, Restriction24.goal, 8), (Restriction26.dom, Restriction26.roots, Restriction26.goal, 7), (Restriction28.dom, Restriction28.roots, Restriction28.goal, 7), (Restriction31.dom, Restriction31.roots, Restriction31.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 293, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction26.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction28.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction31.lower⟩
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
private theorem tagChecked_288 : ∀ i, 288 ≤ i → i < 293 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 5 288 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 293 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split tagChecked_36 (range_split tagChecked_48 tagChecked_60))) (range_split (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)) (range_split tagChecked_108 (range_split tagChecked_120 tagChecked_132)))) (range_split (range_split (range_split tagChecked_144 (range_split tagChecked_156 tagChecked_168)) (range_split tagChecked_180 (range_split tagChecked_192 tagChecked_204))) (range_split (range_split tagChecked_216 (range_split tagChecked_228 tagChecked_240)) (range_split (range_split tagChecked_252 tagChecked_264) (range_split tagChecked_276 tagChecked_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 8 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 8 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → dat.check 3 i = true := z3_0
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 77 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 5 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 77 → dat.check 4 i = true := (range_split (range_split z4_0 (range_split z4_12 z4_24)) (range_split (range_split z4_36 z4_48) (range_split z4_60 z4_72)))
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
private theorem z5_300 : ∀ i, 300 ≤ i → i < 310 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 10 300 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 310 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split z5_36 (range_split z5_48 z5_60))) (range_split (range_split z5_72 (range_split z5_84 z5_96)) (range_split (range_split z5_108 z5_120) (range_split z5_132 z5_144)))) (range_split (range_split (range_split z5_156 (range_split z5_168 z5_180)) (range_split z5_192 (range_split z5_204 z5_216))) (range_split (range_split z5_228 (range_split z5_240 z5_252)) (range_split (range_split z5_264 z5_276) (range_split z5_288 z5_300)))))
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
private theorem z6_612 : ∀ i, 612 ≤ i → i < 624 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 612 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 636 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_636 : ∀ i, 636 ≤ i → i < 641 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 5 636 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 641 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split z6_36 (range_split z6_48 z6_60))) (range_split (range_split z6_72 (range_split z6_84 z6_96)) (range_split (range_split z6_108 z6_120) (range_split z6_132 z6_144)))) (range_split (range_split (range_split z6_156 (range_split z6_168 z6_180)) (range_split (range_split z6_192 z6_204) (range_split z6_216 z6_228))) (range_split (range_split z6_240 (range_split z6_252 z6_264)) (range_split (range_split z6_276 z6_288) (range_split z6_300 z6_312))))) (range_split (range_split (range_split (range_split z6_324 (range_split z6_336 z6_348)) (range_split z6_360 (range_split z6_372 z6_384))) (range_split (range_split z6_396 (range_split z6_408 z6_420)) (range_split (range_split z6_432 z6_444) (range_split z6_456 z6_468)))) (range_split (range_split (range_split z6_480 (range_split z6_492 z6_504)) (range_split (range_split z6_516 z6_528) (range_split z6_540 z6_552))) (range_split (range_split z6_564 (range_split z6_576 z6_588)) (range_split (range_split z6_600 z6_612) (range_split z6_624 z6_636))))))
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
private theorem z7_492 : ∀ i, 492 ≤ i → i < 498 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 6 492 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 498 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 (range_split z7_36 z7_48))) (range_split (range_split z7_60 z7_72) (range_split z7_84 (range_split z7_96 z7_108)))) (range_split (range_split (range_split z7_120 z7_132) (range_split z7_144 (range_split z7_156 z7_168))) (range_split (range_split z7_180 (range_split z7_192 z7_204)) (range_split z7_216 (range_split z7_228 z7_240))))) (range_split (range_split (range_split (range_split z7_252 z7_264) (range_split z7_276 (range_split z7_288 z7_300))) (range_split (range_split z7_312 z7_324) (range_split z7_336 (range_split z7_348 z7_360)))) (range_split (range_split (range_split z7_372 z7_384) (range_split z7_396 (range_split z7_408 z7_420))) (range_split (range_split z7_432 (range_split z7_444 z7_456)) (range_split z7_468 (range_split z7_480 z7_492))))))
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
private theorem z8_168 : ∀ i, 168 ≤ i → i < 173 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 5 168 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 173 → dat.check 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_12 z8_24)) (range_split (range_split z8_36 z8_48) (range_split z8_60 z8_72))) (range_split (range_split (range_split z8_84 z8_96) (range_split z8_108 z8_120)) (range_split (range_split z8_132 z8_144) (range_split z8_156 z8_168))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_12 : ∀ i, 12 ≤ i → i < 14 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 2 12 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 14 → dat.check 9 i = true := (range_split z9_0 z9_12)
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
def target (x : Fin 7 → Bool) : Bool := (312259107945372138058825888821404158088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [14, 8]⟩, ⟨.and, [13, 0]⟩, ⟨.or, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115061

theorem PEqualNP.Outside.L_meta_115061 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312259107945372138058825888821404158088 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312259107945372138058825888821404158088 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312259107945372138058825888821404158088 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312259107945372138058825888821404158088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115061.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [14, 8]⟩, ⟨.and, [13, 0]⟩, ⟨.or, [15, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
