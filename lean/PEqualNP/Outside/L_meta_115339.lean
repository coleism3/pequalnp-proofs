import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115339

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
def dom : Nat := 0xaa00aa
def goal : Nat := 0xa80080
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (3, 7), (3, 19), (5, 7), (5, 21), (17, 19), (17, 21), (1, 7), (1, 19), (1, 21), (3, 23), (5, 23), (17, 23),
  (1, 23)]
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
def dom : Nat := 0xaa00aa00aa00aa
def goal : Nat := 0xa8008800a80080
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(47851476185251840, 3, 35)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xcc00cc00cc00cc
def goal : Nat := 0xc800c800880080
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction2
namespace Restriction3
def dom : Nat := 0xcc000000cc
def goal : Nat := 0xc800000080
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xff000000ff
def goal : Nat := 0xc800000080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(876173328588, 5, 7)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction4
namespace Restriction5
def dom : Nat := 0xff00000000000000000000
def goal : Nat := 0xe800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (81, 83), (81, 85), (82, 83), (82, 86), (84, 85), (84, 86), (80, 83), (80, 85), (80, 86), (81, 87), (82, 87), (84, 87),
  (80, 87)]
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
end Restriction5
namespace Restriction6
def dom : Nat := 0xff00000000000000ff0000
def goal : Nat := 0xe800000000000000a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(308276084001730439550074880, 22, 86)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0xff000000ff0000
def goal : Nat := 0xe8000000a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction6.lower
end Restriction7
namespace Restriction8
def dom : Nat := 0xff00ff
def goal : Nat := 0xa80080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0xff00ff00000000
def goal : Nat := 0xe800c800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction6.lower
end Restriction9
namespace Restriction10
def dom : Nat := 0xcc00cc0000000000cc00cc
def goal : Nat := 0xc800c00000000000880080
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (3, 7), (3, 19), (6, 7), (6, 70), (18, 19), (22, 23), (22, 86), (66, 70), (67, 71), (67, 83), (82, 83), (82, 86),
  (2, 7), (2, 19), (2, 23), (2, 70), (2, 71), (2, 83), (2, 86), (3, 87), (6, 87), (18, 87), (22, 87), (66, 87),
  (67, 87), (82, 87), (2, 87)]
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
end Restriction10
namespace Restriction11
def dom : Nat := 0xf000f000f000f0
def goal : Nat := 0xe000c000a00080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction11
namespace Restriction12
def dom : Nat := 0xff00ff00ff00ff
def goal : Nat := 0xe800c800a80080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (3, 7), (3, 19), (3, 35), (5, 7), (5, 21), (6, 7), (6, 38), (17, 19), (17, 21), (18, 19), (20, 21), (22, 23),
  (22, 54), (33, 35), (34, 35), (34, 38), (36, 38), (37, 39), (37, 53), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53),
  (52, 54), (0, 7), (0, 19), (0, 21), (0, 23), (0, 35), (0, 38), (0, 39), (0, 51), (0, 53), (0, 54), (3, 55),
  (5, 55), (6, 55), (17, 55), (18, 55), (20, 55), (22, 55), (33, 55), (34, 55), (36, 55), (37, 55), (49, 55), (50, 55),
  (52, 55), (0, 55)]
def dictW : Nat → Nat
  | 0 => 0x770077007700775f005f005f005f550055005500553f003f003f003f330033003300330f000f000f000f0000ff000000ff00000000ff00ff
  | 1 => 0xcc00cc00cc00cccc00cc00000000c000c000c000c0aa00aa00aa00aaaa000000aa0000a000a000a000a08800880088008880008000800080
  | 2 => 0xff00ff00a000a0ff00ff00000000ff00c000ff00c0ff000000ff0000f000f000f000f0ee00cc00aa0000ec00ec00a000a0ea00c000ea00c0
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xdd55ffe7c9662cccffe78e3878f0fff81f81fe03fffe001fff
  | 1 => 0xfffdfffffffe3dfeffff9ffe7e6e9fff877983fddfffffe79f
  | 2 => 0x1010000600600201000060018000200000001c000000000000
  | 3 => 0x22aa00183699c88000060c00000880000061806458001e219f
  | 4 => 0x4ccc0061c71e0c8400078c1802a040019b00604260001819e0
  | 5 => 0x7f04007ff8061fc0001ffe00070f8007e07f81c3c001f81f80
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x82250144000012428628600003880f81b400001e000fbb
  | 1 => 0x192756554000056569f2c6000110506410000032cbc6796
  | 2 => 0xfffec72f03e4bfffa9a960d39fffe6d8a9aabffff892020829
  | 3 => 0xffff7ddafebbffffde16bf044ffff34d0e61a7fffbbebe6fbf
  | 4 => 0xffffb6f5e75e7fffffdffffd6fffffeffff5f7ffffdfff9ffb
  | 5 => 0xfffffeffff5f7ffffe1fff044fffff7ffe7fefffff1dfc1f92
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x4e493a4e294b4e094
  | 4, 0 => 0x5a8d52541393d8809b9694b4dab4ad26e5256938bd8b69c1ec5
  | 5, 0 => 0x51ee609416a3d8250526f2816d49bd86605a6c58d6d49bd88604dec5814169bd695b51ed6298167b04150526f7154137b98b50526e6256d49bd87605a6c1856d49bd496b566f6b18137b020505a6f2856d37b58b6b526d625af49bd8a6b4dec589a937b98a604dee6056937b982605a8c1894147b0405b526f611816a3ca25059ec5894149b0605
  | 5, 1 => 0x16a4ca35
  | 6, 0 => 0x5a8f6096d49bd89605a9360d4149bd80505a937954169bd8b50526f731416a4dec5b526f6b1ad49bd8a605a6f6056d49bd826
  | 7, 0 => 0x16a4dec5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xc8e79da5559f2a8d4f16d10b
  | 4, 0 => 0xd7766422ce9be8e8a54d82d87eea69e45e4b998f5b5375d054cb1c4e
  | 5, 0 => 0xff0beff1f7b74e7cf456a2fbf386f2fcf158deeeebabf51de651e19be026f828dd2be475dd2aaf65c3fcb9f3be61c8efab01ce1ba8713beea7aeb9049ceff46a9629fb2c93d12400916af7758aa73466849eb527820e22fa78b5fb5d732ad71f63ffe4d25c45cd6858296af53861757e2cdc78892bc40de72618b57a12b8baa605cfb300
  | 6, 0 => 0xf456a2fbe04f9d8bcd49dd72c1c4e07dbb011d6ea7a1229a8c9fb670893f0aef663c9d7c609f395158e521e754c8bf74
  | 7, 0 => 0x893f0aef
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xfe65ae6afd045f1fea6d6e66b9643489a804a103813460a348d49cac248d78360426aac3
  | 4, 0 => 0xf86a3c3bef650032e960d83de937cd62e08c8ff6d76ae81cd64d40e0cf25370ec6d35399c5672690b4d097d5b0b11005abdd836baabee029a7a1229aa483ec2ea0ddb9b78c9fb670893f0aef86e8abe677cfbb7464dccf3263b3e342472579383f382e2b3d973c8029f495de1b90e795078833b605db6c940419f9ad02b8aa62
  | 5, 0 => 0x990cfa5098ff125797bea50a95ac4ecf8ce9f8428c9fb67089894cc1893f0aef8535879d83a844ee7f60f6197f0150fc77d59f2c77168fc8764a3b0775929515712767ce6a911a75699d48fd663c9d7c65462d43613623f5609f3951603a328c5c5deec55b48cedd5973878158e521e757e8235c54c8bf7450be3cc64f7e54834ece0e9e4c1da90247b1db5044ec796e434b87c3434443f3418bcded32e9bdaa306bf6f3300b256e2caa79ed2b47d230294fc3a526eb023b251acb1624e22c4822677a4c18238afe16c7d6da154f78e214d29df412445d6c122017760dd756310dc280fd0be996110b36ffae08ad93a00888ea900614c2d50292d20c01f5a541
  | 5, 1 => 0xff32268bfeda8090feb1b536fb93cddafb0aa68ffae905daf6708649f63078bbf3e245c1f2cfcd3aefd34d89ef152380ec72a208ea4b7bf5e7abcf66e6b7c899e60625bae44b23e5e3b0490ce37011dce04f9d8bdfe799b0dd1f335fdca206b1dc86ee2fdc14bf87da8ea132d9633519d3e3bd44d373323fd0aa88f3cf8f1e69ced63545cd49dd72ccfe8c3ccce8c49fcad5b5b7c341ae43c1c4e07dbebd1bb4bb011d6eb94964b0b7b85c89b6d39173b619909ab48db23fb2b8e519b12d06beb0732b6cad506484ab78bb7ba935f001a8865e84a7eb646ca7ca3f65a7a1229aa155ccfb9bd03e31
  | 6, 0 => 0xf6708649f3e245c1f2cfcd3aea4b7bf5e44b23e5dc86ee2fbebd1bb4b2b8e519b12d06bea7ca3f6595ac4ecf89894cc17592951565462d435973878157e8235c4c1da902418bcded2caa79ed24e22c480888ea90
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x3004020400000001093008020a40100c14c02006208040400000004000000043480201
  | 4, 0 => 0x10a2020000000c00400808008010100100202c010081000000028000000000180200003144000020082000c0100000000020000000000000000000000500000006000000040000000000c41020000000c0000000400000030000000462080404003004000000001000401020000000200000000006008200000000
  | 5, 0 => 0x20000001000000018000000100000002000000040000000800000000000000400300414000000200000000001002020010040800000000000000200000008000000040000000800000010000000800000004000000000000000000000000030040000000008000000200000000000000180000001800c010000000004000000000000001000c41020000000800300410000000000000004000000040031040800000010000000100000004002004040000001800000040000000c00000008000000100000006000000000030041000000020000000300000000000000040000002800000000000000200000004000000200000006
  | 5, 1 => 0x200000002000000000000001400000018000000000000000003104080000002000000020000000800000008000000200000000000000020000000000000010000000100000002000000040000000000c0100001802080000001000000000000000400080208000000000000002800000050000000200000000000000000000001000000000000000800000008000000200000008000000040000000000000040000000a0000000c006208180000001000000040000000000000000000000000000000002104080000001000801010000000400000000000000280080104
  | 6, 0 => 0x40000000800000008000000000000002000000000000001000000018000000000000004000000040000000800000030000000a000000040000000000000000000000400000008000000200000001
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
  | 4 => 7
  | 5 => 33
  | 6 => 12
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 9
  | 4 => 32
  | 5 => 122
  | 6 => 21
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 5), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 5), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 5), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 24, 5, 56, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 24 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 12 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 24 → dat.tagsOK i = true := (range_split tagChecked_0 tagChecked_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 7 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 7 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → dat.check 4 i = true := z4_0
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 33 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 9 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 33 → dat.check 5 i = true := (range_split z5_0 (range_split z5_12 z5_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → dat.check 6 i = true := z6_0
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
end Restriction12
namespace Restriction13
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal : Nat := 0xe800c800e800c000e800c800a80080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1324055902416102970602832153144197120, 6, 70)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction12.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeae8eac8aaa8aa80
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18374966859414961920, 1, 9)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction12.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xcccc0000cccc
def goal : Nat := 0xc8c800008880
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction15
namespace Restriction16
def dom : Nat := 0xf0f00000f0f0
def goal : Nat := 0xe0c00000a080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction16
namespace Restriction17
def dom : Nat := 0xffff00000000
def goal : Nat := 0xeac800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xcccccccc00000000cccccccc, 30), (0xf0f0f0f000000000f0f0f0f0, 28), (0xff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction17
namespace Restriction18
def dom : Nat := 0xffff0000ffff
def goal : Nat := 0xeac80000aa80
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (1, 9), (3, 7), (3, 11), (3, 35), (5, 7), (5, 13), (6, 7), (6, 38), (8, 9), (10, 11), (12, 13), (14, 15),
  (14, 46), (33, 35), (33, 41), (34, 35), (34, 38), (36, 38), (37, 39), (37, 45), (40, 41), (42, 43), (42, 46), (44, 45),
  (44, 46), (0, 7), (0, 9), (0, 11), (0, 13), (0, 15), (0, 35), (0, 38), (0, 39), (0, 41), (0, 43), (0, 45),
  (0, 46), (1, 47), (3, 47), (5, 47), (6, 47), (8, 47), (10, 47), (12, 47), (14, 47), (33, 47), (34, 47), (36, 47),
  (37, 47), (40, 47), (42, 47), (44, 47), (0, 47)]
def dictW : Nat → Nat
  | 0 => 0xff000000ff00f0f00000f0f0f0f000000000cccc0000ccccaaaa0000aaaaaaaa000000005555000055550f0f00000f0f
  | 1 => 0xffff00000000ff550000ff55
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x90700006301f84800000318003dbe3fffe73f816667ffe71e30f
  | 1 => 0x70f0000f80f80266600063873c130000031c00004554000619ace
  | 2 => 0x1fc00003ffc001edf1ffff39fc0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffff7bf5e77bfffffbd02f380200002102862100000064c30e30d
  | 1 => 0xfffff1efc2f92ffffe6cf3c73cbffff3039e2101ffff5eb67bade
  | 2 => 0x3fffff83ffe111ffffebdfb5fa5
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x986435
  | 5, 0 => 0x97643169764326097430597654360976415
  | 6, 0 => 0x976435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0x5b4fc576
  | 5, 0 => 0xe8e17d1f9d79d66b96da041e3e7953c42db0e584
  | 6, 0 => 0xbae87f66
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xbae87f66b4c96c75ae8b253a143fe452
  | 5, 0 => 0xeea990edd95c5209bae87f66b51fe3feb46c375a8a5c77bb868aee6f7feaea2972f934aa6f910bde688a1d5a513d352250bb3dab501935e83e26afe1247941b119aee6c616b4e2440bab504306727387
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x2b
  | 5, 0 => 0x4005106163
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
def facts : List SliceFact := [(Restriction15.dom, Restriction15.roots, Restriction15.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 4), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 10, 4, 48, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xf0f0f0f000000000f0f0f0f0, 28)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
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
end Restriction18
namespace Restriction19
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xeac80000eac00000eac80000aa80
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5192217631581220737063458250424320, 6, 70)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction18.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0xaa00aa0000000000000000
def goal : Nat := 0xa800800000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f00000f0f00000f0f00000f0f0, 12)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction20
namespace Restriction21
def dom : Nat := 0xff00ff0000000000000000
def goal : Nat := 0xe800c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(205520525280979490323824640, 82, 83)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Restriction21
namespace Restriction22
def dom : Nat := 0xff00ff0000000000ff00ff
def goal : Nat := 0xe800c00000000000a80080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (3, 7), (3, 19), (5, 7), (5, 21), (6, 7), (6, 70), (17, 19), (17, 21), (18, 19), (20, 21), (22, 23), (22, 86),
  (66, 70), (67, 71), (67, 83), (68, 70), (69, 71), (69, 85), (81, 83), (81, 85), (82, 83), (82, 86), (84, 85), (84, 86),
  (0, 7), (0, 19), (0, 21), (0, 23), (0, 70), (0, 71), (0, 83), (0, 85), (0, 86), (3, 87), (5, 87), (6, 87),
  (17, 87), (18, 87), (20, 87), (22, 87), (66, 87), (67, 87), (68, 87), (69, 87), (81, 87), (82, 87), (84, 87), (0, 87)]
def dictW : Nat → Nat
  | 0 => 0xff00ff0000000000000000ff00000000000000ff0000f000f00000000000f000f0cc00cc0000000000cc00ccc000c00000000000c000c0aa00aa0000000000aa00aa0f000f00000000000f000f
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x23aa00307d33008800000c301a16000f60cfb333ff3c71c3
  | 1 => 0x7f0000fff00070f000fc0fc04ccc00c38e3c
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffff7bb5fd77ffff39a1bc35fffeef5f67df000042144142
  | 1 => 0xfffff0fff820ffffcefe4fcaffffbdebbebd
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 5, 0 => 0xd634586ac85
  | 6, 0 => 0x6b195
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 5, 0 => 0xdc68dd699e261cf3
  | 6, 0 => 0x6c83f86e
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xc85b82386c83f86e515aec0d384ed87f
  | 5, 0 => 0xf9a4db8ae1135f3ad8c1cc45d7273340d626dcdfcd260cf5c1c1d8e9ae9c12d3a49aec8891cdf2d87db06afb76cef8546c83f86e680e350b5b97af7b4a039c79394cd38b23010af819debff116fba1ff159cb4ca11ab803c0fd8bc44099e7fa7
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x220
  | 5, 0 => 0x6812412000c3858701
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
def facts : List SliceFact := [(Restriction6.dom, Restriction6.roots, Restriction6.goal, 5), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 5), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 5), (Restriction0.dom, Restriction0.roots, Restriction0.goal, 4), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 7, 3, 88, widthAt, 3, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction0.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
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
end Restriction22
namespace Restriction23
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeae8eac000000000aaa8aa80
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78919881707896124288626917120, 1, 9)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction22.lower)
end Restriction23
namespace Restriction24
def dom : Nat := 0xaa00aa00aa00aa0000000000000000
def goal : Nat := 0xa8008800a800800000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(882703934738548121787575278438973440, 67, 99)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Restriction24
namespace Restriction25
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
end Restriction25
namespace Restriction26
def dom : Nat := 0xff00ff000000000000000000000000
def goal : Nat := 0xe800c8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(1324035698926381045275276563951124480, 101, 117)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction25.lower)
end Restriction26
namespace Restriction27
def dom : Nat := 0xff00ff00ff00ff0000000000000000
def goal : Nat := 0xe800c800e800c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (66, 70), (67, 71), (67, 83), (67, 99), (68, 70), (69, 71), (69, 85), (81, 83), (81, 85), (82, 83), (82, 86), (84, 85),
  (84, 86), (97, 99), (98, 99), (98, 102), (100, 102), (101, 103), (101, 117), (113, 115), (113, 117), (114, 115), (114, 118), (116, 117),
  (116, 118), (64, 70), (64, 71), (64, 83), (64, 85), (64, 86), (64, 99), (64, 102), (64, 103), (64, 115), (64, 117), (64, 118),
  (66, 119), (67, 119), (68, 119), (69, 119), (81, 119), (82, 119), (84, 119), (97, 119), (98, 119), (100, 119), (101, 119), (113, 119),
  (114, 119), (116, 119), (64, 119)]
def dictW : Nat → Nat
  | 0 => 0xfc000000fc00000000000000000000f000f000f000f00000000000000000cc00cc00cc00cc0000000000000000c000c000c000c00000000000000000aa00aa00aa00aa0000000000000000a800a800a800a800000000000000003300330033003300000000000000000f000f000f000f0000000000000000
  | 1 => 0xff00ff000000000000000000000000ff000000ff00000000000000000000fc00fc00fc00fc0000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x19340003c43dc10280001801bb76e7ffcf9cf859b3ffe78e78f
  | 1 => 0x60c0003c03c0099300061c61c08918003063078000000000000
  | 2 => 0xfe00007ff8001c38000fc0fc0376f001e7de7f
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffeeb97cd7ddfffdd72f9afb80002084a04a0000024828628c
  | 1 => 0xffffc73f83f89ffff6df5e75cffffdf7b5fb5fffff9a7439433
  | 2 => 0x1fffff07ff8023ffff1cfe0fe27ffffffffffff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xa9424
  | 4, 0 => 0xa96525a76535a98435
  | 5, 0 => 0xa9653160a96315a965436a9865360a95305a965306
  | 6, 0 => 0xa96535
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x8d78a209
  | 4, 0 => 0xa0094f1569dca7720893554f
  | 5, 0 => 0xb8118edb70c7969641b8606c1b24025b110d3c5905c61df7
  | 6, 0 => 0x18463395
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xe5b17dc9d903e133a27bb96b7e08ca736a1512f723ee5ccc18463395
  | 5, 0 => 0xf20c8371ebef81c0e907a044e7317389d68c272cca93e213c110b2c4bf02a054b7d43003b1be7ef096ff26288a45dd9289b26cad811f588380a3f7637fd197f56eec53f16ab865e0691ebb1966beafac5436e9fc4e00ba8e4aa60e6a4964682c40d154021e034e201ce0c4e41846339517cd1eb216da2bad
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x1878
  | 5, 0 => 0x434310914cfd442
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
def facts : List SliceFact := [(Restriction24.dom, Restriction24.roots, Restriction24.goal, 5), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 5), (Restriction26.dom, Restriction26.roots, Restriction26.goal, 5), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 120, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction26.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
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
end Restriction27
namespace Restriction28
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeae8eac8eae8eac00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338958311018522360474325031204914462720, 65, 73)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction27.lower)
end Restriction28
namespace Restriction29
def dom : Nat := 0xcc000000cc000000cc000000cc
def goal : Nat := 0xc8000000c0000000c800000080
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction29
namespace Restriction30
def dom : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def goal : Nat := 0xc800c800c800c000c800c800880080
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1059228559387725703479026498063302656, 3, 19)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction29.lower)
end Restriction30
namespace Restriction31
def dom : Nat := 0xcccccccccccccccccccccccccccccccc
def goal : Nat := 0xc8c8c8c8c8c8c8c0c8c8c8c888888880
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(271166648814817888394159998451463539712, 3, 11)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction30.lower)
end Restriction31
namespace Restriction32
def dom : Nat := 0xff000000ff000000ff000000ff0000
def goal : Nat := 0xe8000000e8000000e8000000a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1324035698926381045347052683012341760, 22, 54)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction32
namespace Restriction33
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeae80000eae80000eae80000aaa80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953139004072225113288479380256849920, 17, 25)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction32.lower)
end Restriction33
namespace Restriction34
def dom : Nat := 0xaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaa8aa88aaa8aa80
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(12249977906276641280, 1, 9)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction34
namespace Restriction35
def dom : Nat := 0xcccccccc00000000cccccccc
def goal : Nat := 0xc8c8c8c00000000088888880
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(63135905366316899430901533696, 3, 11)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction35
namespace Restriction36
def dom : Nat := 0xf000f000f000f000f000f000f000f0
def goal : Nat := 0xe000c000e000c000e000c000a00080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff00ff0000000000ff00ff00, 24), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction35.lower
end Restriction36
namespace Restriction37
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0e0c0e0e0e0c0e0e0e0c0a0a0a080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(319019586840962221640188233472310046720, 5, 13)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction36.lower)
end Restriction37
namespace Restriction38
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeae8eac800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(18374966855136706560, 33, 41)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction38
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeae8eac8eae8eac0eae8eac8aaa8aa80
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 9), (3, 7), (3, 11), (3, 19), (3, 35), (5, 7), (5, 13), (5, 21), (6, 7), (6, 38), (6, 70), (8, 9),
  (10, 11), (12, 13), (14, 15), (14, 46), (14, 78), (17, 19), (17, 21), (17, 25), (18, 19), (20, 21), (22, 23), (22, 54),
  (22, 86), (24, 25), (26, 27), (28, 29), (30, 31), (30, 62), (30, 94), (33, 35), (33, 41), (34, 35), (34, 38), (36, 38),
  (37, 39), (37, 45), (37, 53), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51),
  (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (65, 73), (66, 70), (67, 71), (67, 75),
  (67, 83), (67, 99), (68, 70), (69, 71), (69, 77), (69, 85), (72, 73), (74, 75), (74, 78), (76, 77), (76, 78), (81, 83),
  (81, 85), (81, 89), (82, 83), (82, 86), (84, 85), (84, 86), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (97, 99),
  (97, 105), (98, 99), (98, 102), (100, 102), (101, 103), (101, 109), (101, 117), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110),
  (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126),
  (0, 7), (0, 9), (0, 11), (0, 13), (0, 15), (0, 19), (0, 21), (0, 23), (0, 25), (0, 27), (0, 29), (0, 31),
  (0, 35), (0, 38), (0, 39), (0, 41), (0, 43), (0, 45), (0, 46), (0, 51), (0, 53), (0, 54), (0, 57), (0, 59),
  (0, 61), (0, 62), (0, 70), (0, 71), (0, 73), (0, 75), (0, 77), (0, 78), (0, 83), (0, 85), (0, 86), (0, 89),
  (0, 91), (0, 93), (0, 94), (0, 99), (0, 102), (0, 103), (0, 105), (0, 107), (0, 109), (0, 110), (0, 115), (0, 117),
  (0, 118), (0, 121), (0, 123), (0, 125), (0, 126), (1, 127), (3, 127), (5, 127), (6, 127), (8, 127), (10, 127), (12, 127),
  (14, 127), (17, 127), (18, 127), (20, 127), (22, 127), (24, 127), (26, 127), (28, 127), (30, 127), (33, 127), (34, 127), (36, 127),
  (37, 127), (40, 127), (42, 127), (44, 127), (49, 127), (50, 127), (52, 127), (56, 127), (58, 127), (60, 127), (65, 127), (66, 127),
  (67, 127), (68, 127), (69, 127), (72, 127), (74, 127), (76, 127), (81, 127), (82, 127), (84, 127), (88, 127), (90, 127), (92, 127),
  (97, 127), (98, 127), (100, 127), (101, 127), (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (120, 127), (122, 127),
  (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xff00ff00f000f000ff00ff00f000f000ff000000ff000000ff000000ff0000003f003f003f003f003f003f003f003f0000ffff0000ffff0000ffff0000ffff0000aaaa0000aaaa0000aaaa0000aaaa00000000ffffffff00000000ffffffff00000000cccccccc00000000cccccccc0000000000000000ffffffffffffffff
  | 1 => 0xf0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00ff00ff00ff00ff00ff00ff00ff00ff
  | 2 => 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f111133335555ffff111133335555ffff0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0f0f0fffff0f0f0f0f0f0fffff
  | 3 => 0x3333777733337777333377773333777733333f3f33333f3f33333f3f33333f3f33333333777777773333333377777777333333333f3f3f3f333333333f3f3f3f333333333333ffff333333333333ffff33333333333333337777777777777777333333333333333333333333ffffffff33333333333333333333333333333333
  | 4 => 0x555555555555ffff555555555555ffff555555555555555555555555555555554c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f00003f3f00003f3f00003f3f00003f003f003f003f003f003f003f003f003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c37373737373737373737373737373737
  | 5 => 0x5f5f5f5f5f5f5f5f00000000000000005f5f5f5f000000005f5f5f5f000000005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a575757575757575757575757575757575555777755557777555577775555777755555f5f55555f5f55555f5f55555f5f55555555777777775555555577777777555555555f5f5f5f555555555f5f5f5f
  | 6 => 0x808080808080808080808080808080807f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f777777777777777777777777777777777777777777777777777777770000000070707070707070707070707070707070666666666666666666666666666666665f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f00000000
  | 7 => 0xa0a0a0a080808080a0a0a0a080808080a0a08080a0a08080a0a08080a0a080808f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8888888888888888888888888888888888888888888888888888888800000000888888888888000088888888888800008888888880808080888888888080808088888080888880808888808088888080
  | 8 => 0xaa80aa80aa80aa80aa80aa80aa80aa80aa00aa00aa00aa00aa00aa00aa00aa00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80000a8a80000a8a80000a8a80000a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000000000a0a0a0a0a0a00000a0a0a0a0a0a00000
  | 9 => 0xaaaa0000aaaa0000aaaa0000aaaa0000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa80aaa0aa80aaa0aa80aaa0aa80aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa00aa88aa88aa88aa00aa88aa88aa80aa80aa88aa88aa80aa80aa88aa88aa00aa00aa88aa88aa00aa00aa88aa80aa88aa80aa88aa80aa88aa80
  | 10 => 0xaaaaaa88aaaaaa80aaaaaa88aaaaaa80aaaaaa88aaaaaa00aaaaaa88aaaaaa00aaaaaa80aaaaaa80aaaaaa80aaaaaa80aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa0000aaaa8888aaaa0000aaaa8080aaaa8080aaaa8080aaaa8080
  | 11 => 0xc0c08080c0c08080c0c08080c0c08080bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3afafafafafafafafafafafafafafafafaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88888888
  | 12 => 0xc8c8c8c800000000c8c8c8c800000000c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000c0c0c0c0c0c0c0c08080808080808080c0c0c0c0c0c0c0c00000000000000000c0c0c0c0c0c00000c0c0c0c0c0c00000c0c0c0c080808080c0c0c0c080808080
  | 13 => 0xcccc0000cccc00008888000088880000ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8cc44cc44cc44cc44cc44cc44cc44cc44cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc008800880088008800c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c888888888c8c8c8c8c8c8c8c8c8c8c8c800000000
  | 14 => 0xcccccccc80808080cccccccc80808080cccccccc00000000cccccccc00000000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c000000000ccccc0c0ccccc0c08888808088888080ccccc0c0ccccc0c00000000000000000cccc8888cccc8888cccc8888cccc8888cccc0000cccc0000cccc0000cccc0000
  | 15 => 0xcccccccccccc0000cccccccc88880000cccccccccc00cc00cccccccc88008800ccccccccc8c8c0c0ccccccccc8c8c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc80808080ccccccccc0c0c0c0cccccccc00000000ccccccccc0c0c0c08888888880808080cccccccc88888888cccccccc88888888
  | 16 => 0xcccccccccccccccc8888888888888888cccccccccccccccc8080808080808080cccccccccccccccc0c0c0c0c0c0c0c0ccccccccccccccccc0000000000000000ccccccccccccccc0cccccccc00000000ccccccccccccc0c0cccccccc88888080ccccccccccccc0c0cccccccc00000000cccccccccccc0000cccccccccccc0000
  | 17 => 0xd5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcfcfcfcfcf8f8f8f8f8f8f8f8fcccccccccccccccccccccccccccccccccccccccccccccccccccccccc88888888cccccccccccccccccccccccc88880000cccccccccccccccccccccccc00000000
  | 18 => 0xe8e8e8e8e8e8e8e8a8a8a8a8a8a8a8a8e8e8c0c0e8e8c0c0e8e8c0c0e8e8c0c0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0a0a0a0a0e0e0e0e0e0e0e0e0e0e0e0e000000000e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0a0a00000e0e0c0c0a0a00000dddddddddddddddddddddddddddddddd
  | 19 => 0xeae8eac0eae8eac0eae8eac0eae8eac0eac0eac0eac0eac0eac0eac0eac0eac0eac0eac0eac0eac0eac0eac0aa00aa00eac0eac0eac0eac0aa80aa80aa80aa80eac0eac0eac0eac0aa00aa00aa00aa00eac0eac0eac0eac00000000000000000ea00ea00ea00ea00ea00ea00ea00ea00e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
  | 20 => 0xeaeaeac0eaeaeac0eaeaeac0eaeaeac0eaeac0c0eaeac0c0eaeac0c0eaeac0c0eaeac0c0eaeac0c0eaeac0c0aaaa0000eaeac0c0eaeac0c0aaaa8080aaaa8080eaeac0c0eaeac0c0aaaa0000aaaa0000eaeac0c0eaeac0c00000000000000000eae8eae8eae8eae8a8a8a8a8a8a8a8a8eae8eae8aaa0aaa0eae8eae8aaa0aaa0
  | 21 => 0xee00ee00ee00ee00ee00ee00ee00ee00ee00cc00aa000000ee00cc00aa000000ececececececececececececececececececececececececececececa0a0a0a0ececececa0a0a0a0ececececa0a0a0a0eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaa
  | 22 => 0xeecceecceecceecceecceeccaa88aa88eecceecceecceeccaa88aa88aa88aa88eecceecceeccaa00eecceecceeccaa00eecceecceac0eac0eecceecceac0eac0eecceecceac0eac0eecceeccaa80aa80eecceeccaa80aa80eecceeccaa80aa80eecceeccaa00aa00eecceeccaa00aa00eecceac0eecceac0eecceac0eecceac0
  | 23 => 0xeeeecccceeeecccceeeeccccaaaa0000eeeecccceaeac0c0eeeecccceaeac0c0eeeecccceaeac0c0eeeeccccaaaa8080eeeeccccaaaa8080eeeeccccaaaa8080eeeeccccaaaa0000eeeeccccaaaa0000eeee0000eeee0000eeee0000eeee0000eeeceeecaaa0aaa0eeeceeecaaa0aaa0eecceecceecceecceecceecceecceecc
  | 24 => 0xeeeeeeeeeeeeeeeeeeeeeeee00000000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeee0000eeeeeeeeeeee0000eeeeeeeee0e0e0e0eeeeeeeee0e0e0e0eeeeeeccaaaaaa00eeeeeeccaaaaaa00eeeeececaaaaa0a0eeeeececaaaaa0a0eeeee0e0eeeee0e0eeeee0e0eeeee0e0eeeecccceeeecccceeeecccceeeecccc
  | 25 => 0xf0f00000f0f00000f0f0000000000000f0f00000f0f00000a0a00000a0a00000f050f050f050f050f050f050f050f050f000f000f000f000f000f000f000f000f000f000f000f000f000f00000000000f000f000f000f000a000a000a000a000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaa
  | 26 => 0xf0f0f0f000000000f0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c000000000f0f0c0c0f0f0c0c0a0a08080a0a08080f0f0c0c0f0f0c0c00000000000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f00000f0f00000f0f00000
  | 27 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f08080808080808080f0f0f0f0f0f0f0f03030303030303030f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0a0a0a0a080808080f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 28 => 0xf3f3f3f3f3f3f3f3f3f3f3f300000000f3f3f3f3f3f3f3f3b3b3b3b3b3b3b3b3f3f3f3f3f3f3f3f3a2a2a2a2a2a2a2a2f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0e0e0e0e0a0a0a0a0f0f0f0f0f0f0f0f0e0e0c0c0a0a00000
  | 29 => 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f888888888f8f8f8f8f8f8f8f8f8f8f8f800000000f8f8f8f8f8f8f8f8a8a8a8a8a8a8a8a8f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f500000000f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f333333333
  | 30 => 0xfafaeaeafafaeaeafafaeaeafafaeaeafafac8c8fafac8c8fafac8c8fafac8c8fafa0000fafa0000fafa0000aaaa0000faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0aa00aa00faf0eac0faf0eac0faf0eac0faf0eac0faf0aa00faf0aa00faf0aa00faf0aa00fa00fa00fa00fa00fa00fa00aa00aa00
  | 31 => 0xfcfc0000fcfc0000a8a80000a8a80000fafafafafafafafafafafafafafafafafafafafafafafafafafafafaaaaaaaaafafafafafafafafafafafafa00000000fafafafafafafafaaaaaaaaaaaaaaaaafafafafafafa0000fafafafafafa0000fafafafac8c8c8c8fafafafac8c8c8c8fafafafa32323232fafafafa32323232
  | 32 => 0xfcfcfcfcf0f0f0f0ececececa0a0a0a0fcfcfcfcf0f0f0f0cccccccc00000000fcfcfcfca8a8a8a8fcfcfcfca8a8a8a8fcfca8a8fcfca8a8fcfca8a8fcfca8a8fcfc5454fcfc5454fcfc5454fcfc5454fcfc0000fcfc0000fcfc0000fcfc0000fcfc0000fcfc0000f8f80000f8f80000fcfc0000fcfc0000ecec0000ecec0000
  | 33 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcfcfcfcfcfcfcfcfcccccccccfcfcfcfcfcfcfcfcfcfcfcfc00000000fcfcfcfcfcfcfcfcf8f8f8f8f8f8f8f8fcfcfcfcfcfcfcfcececececececececfcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8fcfcfcfcfcfc0000fcfcfcfcfcfc0000
  | 34 => 0xff80ff80ff80ff80ff80ff80ff80ff80ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff5500000000ff00ff00ff00ff00ff00ff00ff00ff00ff00aa00ff00aa00ff00aa00ff00aa00ff000000ff000000ff000000ff000000fefefcfcfafaf0f0fefefcfcfafaf0f0fefefcfcfafaf0f0eeeeccccaaaa0000
  | 35 => 0xffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ff00ffa8ff00ffa8ff00ffa8ff00ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff80ffa0ff80ffa0ff80ffa0ff80ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff00ff88ff88ff88ff00ff88ff88ff80ff80ff88ff88ff80ff80ff88ff80ff88ff80ff88ff80ff88ff80
  | 36 => 0xffc0aa80ffc0aa80ffc0aa80ffc0aa80ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ffaaffaaffaaff00ffaaffaaffa0ffa0ffaaffaaffa0ffa0ffaaffaaf0a0f0a0ffaaffaaf0a0f0a0ffaaff80ffaaff80ffaaff80ffaaff80ffaaff00ffaaff00ffaaff00ffaaff00ffaa0000ffaa0000ffaa0000ffaa0000
  | 37 => 0xffc0ffc0ffc0ffc0ffc0ffc000000000ffc0ffc0ffc0ffc0ff80ff80ff80ff80ffc0ffc0ffc0ffc0aa80aa80aa80aa80ffc0ffc0ffc0ffc00000000000000000ffc0ffc0ffc0ff00ffc0ffc0ffc0ff00ffc0ffc0ff80ff80ffc0ffc0ff80ff80ffc0ffc0aa80aa80ffc0ffc0aa80aa80ffc0ff80ffc0ff80ffc0ff80ffc0ff80
  | 38 => 0xffccffc0ffccffc0ffccffc0ffccffc0ffccffc0ffccffc0aa88aa80aa88aa80ffccffc0ffccffc00000000000000000ffccff00ffccff00ffccff00ffccff00ffccff00ffccff00ff88ff00ff88ff00ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00
  | 39 => 0xffccffccffc0ffc0ffccffccff80ff80ffccffccffc0ffc0ffccffcc00000000ffccffccffc0ffc0eecceeccaa80aa80ffccffccffc0ffc0cccccccc00000000ffccffccffc0ffc0aa88aa88aa80aa80ffccffccff80ff80ffccffccff80ff80ffccffccff00ff00ffccffccff00ff00ffccffccf0c0f0c0ffccffcca080a080
  | 40 => 0xffeaffc0ffeaffc0aaaa0000aaaa0000ffe0ffc0ffa0ff00ffe0ffc0ffa0ff00ffddffddffddffddffddffddffddffddffd5ffd5ffd5ffd5ffd5ffd5ffd5ffd5ffccffccffccffccffccffccffccffccffccffccffccffccff88ff88ff88ff88ffccffccffccff00ffccffccffccff00ffccffccffc0ffc0ffccffccffc0ffc0
  | 41 => 0xfff0ffc0fff0ffc00000000000000000fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00ff00ff00fff0ff00fff0ff00ffa0ff00ffa0ff00ffeeffccffaaff00ffeeffccffaaff00ffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaaaaaaaaaaaaaaaaaffeaffc0ffeaffc0ffeaffc0ffeaffc0
  | 42 => 0xfffcff00fffcff00ffecff00ffecff00fffcff00fffcff00ffa8ff00ffa8ff00fff5fff5fff5fff5fff5fff5fff5fff5fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00fff0fff0fff0fff0ffa0ffa0ffa0ffa0fff0ffc0fff0ffc0fff0ffc0fff0ffc0fff0ffc0fff0ffc0aaa0aa80aaa0aa80
  | 43 => 0xffff3333ffff3333ffff3333ffff3333ffff0f0fffff0f0fffff0f0fffff0f0fffff0000ffff0000ffff0000ffff0000ffff000000000000ffff000000000000fffcffccfffcff00fffcffccfffcff00fffcff54fffcff54fffcff54fffcff54fffcff00fffcff00fffcff00fffcff00fffcff00fffcff00fff8ff00fff8ff00
  | 44 => 0xffffaaaaf0f0a0a0ffffaaaaf0f0a0a0ffffaaaacccc8888ffffaaaacccc8888ffffaa80ffffaa80ffffaa80ffffaa80ffffaa00ffffaa00ffffaa00ffffaa00ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffff8888ffff8888ffff8888ffff8888ffff8080ffff8080ffff8080ffff8080ffff5555ffff5555ffff5555ffff5555
  | 45 => 0xffffc8c8ffffc8c8ffffc8c8ffffc8c8ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc0c0ffffc0c0ffff8080ffff8080ffffc0c0ffffc0c0aaaa8080aaaa8080ffffc0c0ffffc0c00000000000000000ffffc0c0aaaa8080ffffc0c0aaaa8080ffffaaaaffffaaaaffffaaaaffffaaaa
  | 46 => 0xffffccccffff0000ffffccccffff0000ffffccccf0f0c0c0ffffccccf0f0c0c0ffffccccf0f0c0c0ffffcccca0a08080ffffccccaaaa8888ffffccccaaaa8888ffffcccca0a08080ffffcccca0a08080ffffcc44ffffcc44ffffcc44ffffcc44ffffcc00ffffcc00ffffcc00ffffcc00ffffcc00ffffcc00ffff8800ffff8800
  | 47 => 0xffffccccffffccccffffccccffff0000ffffccccffffccccffffcccc00000000ffffccccffffccccffff8888ffff8888ffffccccffffccccaaaa8888aaaa8888ffffccccffffc0c0ffffccccffffc0c0ffffccccffffc0c0ffffccccffff8080ffffccccffffc0c0eeeeccccaaaa8080ffffccccffff8080ffffccccffff8080
  | 48 => 0xfffff050fffff050fffff050fffff050fffff000fffff000fffff000fffff000fffff000fffff000fffff000ffff0000fffff000fffff000ffffa000ffffa000ffffeeccffffaa00ffffeeccffffaa00ffffeac0ffffeac0ffffeac0ffffeac0ffffe0e0ffffe0e0ffffe0e0ffffe0e0ffffccccffffccccffffccccffffcccc
  | 49 => 0xfffffcfcfffff0f0eeeeececaaaaa0a0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000fffff0f0fffff0f0fffff0f000000000fffff0f0fffff0f0ffffa0a0ffffa0a0fffff0f0fffff0f0aaaaa0a0aaaaa0a0fffff0f0ccccc0c0fffff0f0ccccc0c0fffff0f0aaaaa0a0fffff0f0aaaaa0a0
  | 50 => 0xffffffccffffff00ffffffccffffff00ffffffc0ffffffc0ffffffc0ffffffc0ffffffc0ffffffc0ffffaa80ffffaa80ffffffc0ffffffc0aaaaaa80aaaaaa80ffffffc0ffffffc00000000000000000ffffff80ffffff80ffffff80ffffff80ffffff55ffffff55ffffff55ffffff55ffffff00ffffff00ffffff00ffffff00
  | 51 => 0xffffffff88888888ffffffff88888888ffffffff80808080ffffffff80808080ffffffff55555555ffffffff55555555ffffffff37373737ffffffff37373737ffffffff33333333ffffffff33333333ffffffff0f0f0f0fffffffff0f0f0f0fffffffff00000000ffffffff00000000ffffffccffffffc0ffffffccffffffc0
  | 52 => 0xffffffffc0c0c0c0ffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaa0a0ffffffffaaaaa0a0ffffffffaaaa8080ffffffffaaaa8080ffffffffaa80aa80ffffffffaa80aa80ffffffffaa00aa00ffffffffaa00aa00ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffa0a08080ffffffffa0a08080
  | 53 => 0xffffffffe0e0e0e0ffffffffe0e0e0e0ffffffffccccccccffffffffccccccccffffffffccccccccffffffff88888888ffffffffccccccccaaaaaaaa88888888ffffffffccccc0c0ffffffff00000000ffffffffc8c8c8c8ffffffffc8c8c8c8ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffff80808080
  | 54 => 0xfffffffff0f0f0f0ffffffff30303030fffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f0aaaaaaaaa0a0a0a0fffffffff0f0c0c0fffffffff0f0c0c0fffffffff0f0c0c0ffffffffa0a08080fffffffff0f0c0c0ffffffff00000000ffffffffeaeac0c0ffffffff00000000ffffffffeac0eac0ffffffff00000000
  | 55 => 0xffffffffffc0ffc0ffffffffffc0ffc0ffffffffffc0ffc0ffffffffaa80aa80ffffffffffc0ffc0ffffffff00000000ffffffffff55ff55ffffffffff55ff55ffffffffff00ff00ffffffffff00ff00fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffffa0a0a0a0fffffffff0f0f0f0ffffffff80808080
  | 56 => 0xffffffffffffffff0000000000000000ffffffffffffffc0ffffffff00000000fffffffffffff0f0ffffffffaaaaa0a0ffffffffffffc0c0ffffffffaaaa8080ffffffffffffc0c0ffffffff00000000ffffffffffff0000ffffffffffff0000fffffffffff0ffc0ffffffff00000000ffffffffffccffc0ffffffff00000000
  | 57 => 0xffffffffffffffffaa00aa00aa00aa00ffffffffffffffffa8a8a8a8a8a8a8a8ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffff8888888888888888ffffffffffffffff8080808080808080ffffffffffffffff3f3f3f3f3f3f3f3fffffffffffffffff3333333333333333ffffffffffffffff0f0f0f0f0f0f0f0f
  | 58 => 0xffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaa0000ffffffffffffffffaaaaaaaaa0a0a0a0ffffffffffffffffaaaaaaaa88888888ffffffffffffffffaaaaa0a0aaaaa0a0ffffffffffffffffaaaa8888aaaa8888ffffffffffffffffaaaa8080aaaa8080ffffffffffffffffaa80aa80aa80aa80
  | 59 => 0xfffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0a0a0a0a0ffffffffffffffffeeeeccccaaaa0000ffffffffffffffffee00cc00aa000000ffffffffffffffffececececa0a0a0a0ffffffffffffffffe0e0c0c0a0a00000ffffffffffffffffcccccccc88888888ffffffffffffffffcccccccc80808080
  | 60 => 0xffffffffffffffffffffffffa0a0a0a0ffffffffffffffffffffffff33333333ffffffffffffffffffffffff00000000ffffffffffffffffff00ff00ff00ff00
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x240150048003800000000000000001c60000ef40001c6000003fe000fffc001fffffffffffffffff0000007ffffff0000007fffffff000124600055550000000000000000000063060f8000001d7475c7a0000003ffffffffffffffffffff0000000000000ffffffffffffff
  | 1 => 0xe3c4181c78606000000000000001fc1fe0c00f001fc1fe07801f803801c007001e00000000000000007f00003f800007f00001fe00008e3c71f1c78383fffffffffffffc1fc1fe0fe0ffc1fc1fe00f803fe07f03fc0fe01fffffffffffffff000fff8007fff000fff8001ffff
  | 2 => 0x268d3474d1919180000000000000c7cc1e63e60fcc7cc1e1078407c92249192444444000000000000031830618c183e3183060410101e020410504080818000000000000001c00600e00f401c0060038007e38f1c7c71e1e1ffffffffffffff07f07f83f83ff07f07f81fe07ff
  | 3 => 0xb6cdb67ffbfffdfffffffffffffce7ce1e73e70fffffe3ffffffc7edb36d9db67fffffffffffffffff39f3879cf9c3f39f387ffffffffb6cdb676d99999fffffffffffffce7ce1e73e70fce7ce1e1878607cda26d19b446644000000000000039f3061cf983e39f306061e101e
  | 4 => 0xb7fdbff6ff99bbfffffffffffffce7fffe73ffffce7fffe1878e3fedb3ffbdb67fff7fffffffffffff39f387ffffc7f39f387ffffff1fb6cffff6d9bbbbfffffffffffffce7ce1fffffffce7ce1e38f8e3fedb36ffdb6667fffffffffffffff39f3879cfffff39f387861fffff
  | 5 => 0x22411504480838000000000000001c1c600e0ef401c1c6003803ffff7ffbffeeeee7fffffffffffffffff8fffffc7fffff8f8e3e381fd977effb2eff7fffffffffffffff3833e7ff1ffff3833e7ffc7fffedf76fbdbee67f7fffffffffffff39ff8f9cffc7f39ff8f861fff1f
  | 6 => 0xdb76dffb6eaaffffffffffffffff39f3e79cfffff39f3e628bfffff6ddb6e7ffffffbfffffffffffffce7cf9e73e7c1ffffffffffffe1db76db9b6effffffffffffffffff39f3e79cf9f0739f3e7ffffffff6ddb6e6dbaaaabfffffffffffffce7cf9e73e7c1ce7cf98a2e28e1
  | 7 => 0xdbfedfbb7faafeffffffffffffff39ffff9cfff0f39fffe28bfff876ffb7fedfeaaeffffffffffffffce7fffe73ffffce7fff8a2e38ffdb77ffbb6efffeffffffffffffff39f3e7fffff0f39f3e7ffffff876ddfffedbaeeeffffffffffffffce7cf9fffffffce7cf98e3e38ff
  | 8 => 0x7e03f00fc03b8000000000000003ffc001ffe0003ffc00038f80001c70e3838e0e0e00000000000000f80f807c07c00f80f800e0038006dbb6dedb7333300000000000003de3df9ef1effbde3df830c0c3fbfffffefffeeeebffffffffffffffffffffffffc3ffffff8e3e38e1
  | 9 => 0xfddbefffbb7f7ffffffffffffffffe3e39ff1fffffe3e39ffc7fffff76fbabeedfdf1fffffffffffffff8f8e7fc7c42ff8f8e7ff1ff002489246491555500000000000000c60c1863060f8c60c19d7475c7bfffffffffeeeefffffffffffffffffffffffffffffffff8e3e38ff
  | 10 => 0xfdffefbfbfff7efffffffffffffffe3fffff1ff0ffe3fffffc7ff87f77fbbfeeffdf7fffffffffffffff8f8fffc7c7fff8f8ffff1ff1ffddbffbfbb7ffefffffffffffffffe3e39fffff0ffe3e39ffffff87f76ffbfeedfff7fffffffffffffff8f8e7fffc7fff8f8e7fffff1f
  | 11 => 0x7fdffef000000000000000000003fffe3fffff1fc00000000000001ff70003fee00000000000000000ffff8f8000000ffff8f800000004b1658d962e6e58000000000000319f0278cf81f719f027e7bf9c7fff7ffaffeffff3fffffffffffffffff8fffffc43ffff8fffffff01
  | 12 => 0x49324989266666000000000000031831e18c18f031831e1e7879f809ab4d4d357575a000000000000031f37798f9b8331f377f5dfd7e1ffdffefffbfffdfffffffffffffffffe3fffff1fffffe3ffffffc7dff7ffbffee00000000000000000ffff8fffffc7fffff8f80000000
  | 13 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffefffffffffffffffffffffffff0fffffffffffff85fffffefffe00000000000000000fffffffffffc3ffffff80000000
  | 14 => 0x400000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0x200000040000000000000000000001c000000000001c000000000000000000000000000000000000000000000000000000000000000b6cdb676d99999fffffffffffffce7ce1e73e70fce7ce1e1878607c000001000000040000000000000000000000003c0000000000001e
  | 16 => 0x22411104480828000000000000001c1c600e0e0401c1c6003803840080040010000800000000000000000700000380000070000000e000200100040000000000000000000001c00000e000001c000000000008000001000000000000000000000070000000000007000000000
  | 17 => 0x200140040003000000000000000001c00000ef00001c0000003f8000000000000000000000000000000000000000000000000000000
  | 18 => 0x0
  | 19 => 0x20010004000800000000000000001c00000e000001c000003800000080040010000800000000000000000700000380000070000000e00000000000000000000000000000000000000000000000000000000000001000000040000000000000000000000003c0000000000001e
  | 20 => 0x22011004400820000000000000001c1c000e0e0001c1c000380380080041010002040000000000000007000003803c007000000e001e020010004000800000000000000001c00000e000001c000003800000800400100020000000000000000070000038000007000000e0000
  | 21 => 0x20010004000800000000000000001c00000e000001c000003800000800400100020000000000000000070000038000007000000e0000020010004000800000000000000001c00000e000001c000003800000800400100020000000000000000070000038000007000000e0000
  | 22 => 0x22411504480838000000000000001c1c600e0ef401c1c6003803fc0890400112020000000000000000070718038000007071800e0000022401004480020000000000000001c1c60000e0001c1c600000380089001011200040000000000000007071800003c0070718000001e
  | 23 => 0x4400000000000000000000000000000000001c70000036ddb6f6dbaaaaffffffffffffffce7cf9e73e7fdce7cf98a2e28ffdb76db9b6eaaaaffffffffffffff39f3e79cf9f0739f3e628b8a386dbb6dddb76666ffffffffffffff39f3f79cf9fbf39f3f7861e18ff
  | 24 => 0x4400000000000000000000000000000000001c7000000000000000000000000000000000000000000000000000000000000
  | 25 => 0x92249092455550000000000000031830618c180231830675d1d70000000000004444000000000000000000000000000000001c7071c00000000000000000000000000000000000000000000000000000000
  | 26 => 0x2081040000000000000000000000c00c00600600000000000000000000001000111140000000000000000000000003c00000071c1c71e000000400000010000000000000000000000000f000000000000078000001000000000000000000000000000000003c00000000000000
  | 27 => 0x2401200000000000000000000000c60000630000000000000000000820411104151540000000000000300300180183c30030075c1d71e2489242491555400000000000000c60c186306008c60c19d7475c0082041010414140000000000000030030018018003003007401d000
  | 28 => 0x2401200000000000000000000000c6000063000000000000000000090048000000000000000000000031800018c0000000000000000002401204480550100000000000000c6000063000f0c60001d740007890048012015400000000000000031800018c000031800075d00000
  | 29 => 0x2488000491000000000000000000c60c180000000c60c18000000009220001244000000000000000003183060000000318306000000002401200480554400000000000000c600006300000c60001d7471c0090048012000000000000000000031800018c000031800000000000
  | 30 => 0x2488000491000000000000000000c60c180000000c60c18000000009220001244000000000000000003183060000000318306000000002488000000000000000000000000c60c18000000000000000000000922001124400040000000000000318306000003c3183060000001e
  | 31 => 0x2489200491000000000000000000c60c186300000c60c18000000009224101244000000000000000003183061801800318306000000002488000491444400000000000000c60c180000000c60c19c7071c00922000124511100000000000000318306000000031830671c1c700
  | 32 => 0x2489240491000000000000000000c60c186306000c60c180000000092248012440000000000000000031830618c0000318306000000002489200491000000000000000000c60c186300000c60c180000000092248012455400000000000000031830618c000031830675d00000
  | 33 => 0x2489246000000100000000000000c60c1863060f80000000000007892249180000000000000000000031830618c183e000000000000002489246491111100000000000000c60c1863060f8c60c181040407892249180000000000000000000031830618c183e00000000000000
  | 34 => 0x2489246491555500000000000000c60c1863060f8c60c19d7475c7892249192440004000000000000031830618c183e3183060000001e2489246491000000000000000000c60c1863060f8c60c180000000092249192440000000000000000031830618c183e31830600000000
  | 35 => 0xfddbeeafbb7f7c7ffffffffffffffe3e39ff1f10bfe3e39ffc7fc02db36d9db677777fffffffffffff39f3879cf9c3f39f387f7dfdf1fb6cdb676d99999fffffffffffffce7ce1e73e70fce7ce1e1878607edb36d9db666667fffffffffffff39f3879cf9c3f39f387861e181f
  | 36 => 0x200100040000000000000000000001c00000e000001c000000000000000000111100000000000000000000000000000000071c1c7000000000000000000000000000000000000000000000000000000003f76fbbbeedfdf5fffffffffffffff8f8e7fc7c7eff8f8e7ff1ff1e
  | 37 => 0x200140040003000000000000000001c00000ef00001c0000003f8000000000111100000000000000000000000000000000071c1c70000200100044446000000000000000001c00000e000001c1c7071f800080040010000800000000000000000700000380000070000000e0
  | 38 => 0x4040000000000000000000000000000000001c00700000080050011111c000000000000000007000003bc00007071c1c7fe
  | 39 => 0x4444000000000000000000000000000000001c7071c00000000000111100000000000000000000000000000000071c1c7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 40 => 0x20010004000800000000000000001c00000e000001c0000038000008004000000000000000000000000700000380000000000000000000200140040003000000000000000001c00000ef00001c0000003f80080040010000800000000000000000700000380000070000000e0
  | 41 => 0x20010004044c40000000000000001c00000e000001c001c73f1c00080040010113100000000000000007000003800000700071cfc700020010004000800000000000000001c00000e000001c000003800000800400100020000000000000000070000038000007000000e0000
  | 42 => 0x24a8010495000200000000000000c60dd80000e00c60dd8000003800890454113131e000000000000000707180383bd007071f1cfc7ff022411504480838000000000000001c1c600e0ef401c1c6003803fc0890454112020e000000000000000707180383bd007071800e00ff
  | 43 => 0x2081040410505000000000000000c00c006006000c00c01d007400082000010400000000000000000030030000000003003000000000024a9256495555700000000000000c60dd86306ef8c60dd9d7475ff892a49592540008000000000000031837618c1bbe318376000000e0
  | 44 => 0x2488000491000000000000000000c60c180000000c60c18000000009220001244000000000000000003183060000000318306000000002488000491000000000000000000c60c180000000c60c180000000090048012015510000000000000031800018c000031800075d1c700
  | 45 => 0x2489246491000100000000000000c60c1863060f8c60c180000007892249180000004000000000000031830618c183e0000000000001e2489200491550000000000000000c60c186300000c60c19d7400000922000124511100000000000000318306000000031830671c1c700
  | 46 => 0x26881004d1008000000000000000c7cc1800e0000c7cc18003800009804c013015600000000000000031f00018f800031f00075de000024a8010495000200000000000000c60dd80000e00c60dd80000038092249192455554000000000000031830618c183e31830675d1d71e
  | 47 => 0x26893464d1008000000000000000c7cc1863e60f8c7cc18003800009a204013451310000000000000031f306003800031f30671cfc70026881004d1008000000000000000c7cc1800e0000c7cc18003800009a204013440200000000000000031f306003800031f306000e0000
  | 48 => 0x26881004d1008000000000000000c7cc1800e0000c7cc18003800009aa04413540208000000000000031f376003838031f376000e00e026213104c455c600000000000000c7c1c063e0e00c7c1c1d77f1f809a24d193455754000000000000031f30618f983e31f30675dfd71e
  | 49 => 0x26ad3574d5800000000000000000c7cdde63e6efcc7cdde000000009ab4d5c112020e000000000000031f37798f9bbf007071800e00ff26ad3004d5d58000000000000000c7cdde63e0000c7cddfd77800009ab00413571118000000000000031f377800038031f377f1c1c7e0
  | 50 => 0x4102080820000000000000000003003001801800300300000000001040820000000000000000000000c00c0060060000000000000000026ad3574d5d5d780000000000000c7cdde63e6efcc7cddfd77f5ffc9ab4d5d356020e000000000000031f37798f9bbf31f377800e00ff
  | 51 => 0x48024009000000000000000000031800018c0000318000000000001200900000000000000000000000c6000063000000000000000000049124889226664000000000000031830218c18103183021e7879c01040820208181800000000000000c00c006006000c00c007801e000
  | 52 => 0x48024000000000000000000000031800018c0000000000000000001200900000000000000000000000c6000063000000000000000000048224109046602000000000000031801c18c00e031801c1e7800381200900240198000000000000000c600006300000c6000079e00000
  | 53 => 0x49300009260000000000000000031831e000000031831e000000001240920248199900000000000000c60c006306000c60c0079e1e70048024009006644000000000000031800018c00003180001e7871c01200900240000000000000000000c600006300000c6000000000000
  | 54 => 0x49324009266600000000000000031831e18c000031831e1e780000124c000249911100000000000000c60c780000000c60c7871c1c70049300000040000000000000000031831e000000000001c00000000124c004249800080000000000000c60c780000380c60c78000000e0
  | 55 => 0x49324980040002000000000000031831e18c18f000001c00000038124c926000000000000000000000c60c7863063c00000000000000049324989262222000000000000031831e18c18f031831e02080838124c926000000000000000000000c60c7863063c000000000000000
  | 56 => 0x49324989260002000000000000031831e18c18f031831e00000038124c926249800000000000000000c60c7863063c0c60c780000000049324980040002000000000000031831e18c18f000001c00000038124c926000000000000000000000c60c7863063c000000000000000
  | 57 => 0x5b76db9b6e80000000000000000339f3e79cf9f0739f3e6000000036ddb6e6dbaaaabfffffffffffffce7cf9e73e7c1ce7cf98a2e28e15b76db904480828000000000000339f3e79cf9f0401c1c60038038524c926249999980000000000000c60c7863063c0c60c7879e1e7e0
  | 58 => 0xfdfbefafbf7f7e7ffffffffffffffe3ff9ff1ff0bfe3ff9ffc7ff81f7efbebefc00000000000000000ff8ffe7fc7fc2ff8ffe00000000db76db9b6eeeeeffffffffffffff39f3e79cf9f0739f3e7efbfbf876ddb6e6dbaaaabfffffffffffffce7cf9e73e7c1ce7cf98a2e28e1
  | 59 => 0x493249c9266667000000000000031831e18c18ff31831e1e7879ff924c927249800040000000000000c60c7863063fcc60c780000001e493249c9260000000000000000031831e18c18ff31831e00000000124c9270010000c0000000000000c60c7863063fc000070000000fe
  | 60 => 0x49324989260000000000000000031831e18c18f031831e000000001200900240199100000000000000c600006300000c6000079e1c70048024009006600000000000000031800018c00003180001e7800001040820208000000000000000000c00c006006000c00c0000000000
  | 61 => 0x4a26515944e6c78000000000000319c1c78ce0ef719c1c7e7bf1ffd28094125019b140000000000000c67000633803cc6700079efc71e4a0250094000800000000000000319c0018ce000319c0000038000124c926249999980000000000000c60c7863063c0c60c7879e1e7e0
  | 62 => 0x4b3659d04480838000000000000319f1e78cf8ff401c1c6003803fd2cd940259b9a000000000000000c67c79e338000c67c79f9ee00004b34004966c4450000000000000319f1e600000f319f1e7c7071c792cd966659a8a8a0000000000000c67c79e33e3c1c67c79882e20e1
  | 63 => 0x6c03600000000000000000000003de0001ef00000000000000000012cd967659b9b9e0000000000000c67c79e33e3fdc67c79f9efe7ff4b3659d96680838000000000000319f1e78cf8ff719f1e6003803fd2cd967659a00000000000000000c67c79e33e3fdc67c7980000000
  | 64 => 0x6d9b6cadb3777400000000000003de3c39ef1e10bde3c39f7c7dc01b00d803601dc000000000000000f780007bc0000f780007df000006c03600900660000000000000003de0001ef00003180001e7800001b00d80120154000000000000000f780007bc000031800075d00000
  | 65 => 0x6dba498495000200000000000003de3df98c18f00c60dd800000381b6e926124400000000000000000f78f7e63063c0318306000000006db8014db7000300000000000003de3df80000ef3de3df8000003f9b08d853611dc0c0000000000000f780707bc03bcf780707df000fe
  | 66 => 0x6dbb6de926666700000000000003de3df9ef1effb1831e1e7879ff9b6edb79255555c0000000000000f78f7e7bc7bfe31837675d1d7fe6dbb6de004000300000000000003de3df9ef1eff80001c0000003f9b6ed8036dddc000000000000000f78f7e7bc0000f78f7e7df00000
  | 67 => 0x6dbb6dedb7777700000000000003de3df9ef1effbde3df9f7c7dff9b6edb7b6dd99980000000000000f78f7e7bc7bfef78f7e79e1e7e06dbb6dedb7555500000000000003de3df9ef1effbde3df9d7475c79b6edb7b6dc00000000000000000f78f7e7bc7bfef78f7e00000000
  | 68 => 0x7003800e00780000000000000003e00001f000003e00001f8000001c00e003801e0000000000000000f800007c00000f800007e0000006fba598df766e600000000000003dffdf98cf8f03dffdf9e7bf9f81bee966134402000000000000000f7ff7e633e3c031f306000e0000
  | 69 => 0x71c38e0e38787800000000000003e03e01f01f003e03e01f807e003f76fbabeedfdf1fffffffffffffff8f8e7fc7c42ff8f8e7ff1ff007ddbeeafbb000000000000000003fe3e39ff1f10bfe3e3800000001c70e3838e1e1e00000000000000f80f807c07c00f80f807e01f800
  | 70 => 0x71c38e4e38787900000000000003e03e01f01f0f3e03e01f807e079c70e3838e1e1e00000000000000f80f807c07c00f80f807e01f80071c38e0e38787800000000000003e03e01f01f003e03e01f807e001c70e3838e1e1e00000000000000f80f807c07c00f80f807e01f800
  | 71 => 0x71e38f4e3c787b00000000000003e03fc1f01fef3e03fc1f807e3f9c70e3838e1e1e00000000000000f80f807c07c00f80f807e01f80071e38f0e3c787a00000000000003e03fc1f01fe03e03fc1f807e381c70e3838e1e1e00000000000000f80f807c07c00f80f807e01f800
  | 72 => 0x73e6090e7ce06200000000000003e1ffc78018e03e1ffc7e0078381cf0e7839e1e3e00000000000000f87f807c3fc00f87f807e0ff80073c39e0e7878f800000000000003e1fe01f0ff003e1fe01f83fe001c80e403901e2000000000000000f870007c38000f870007e0e0000
  | 73 => 0x7003800e007c0000000000000003e00001f000003e00001ff000001cf9e7d79f3e3ee0000000000000f87ff1fc3ffbdf87ff1fe0ff8ff73e79e0e7cf8f800000000000003e1ffc7f0ff003e1ffc7f83fe001cf9e3c39f3e1e80000000000000f87ff1fc07f80f87ff1fe01f8e0
  | 74 => 0x71c38e0e387c7800000000000003e03e01f01f003e03e01ff07e001c70e3838e1e1e00000000000000f80f807c07c00f80f807e01f80071c0000e38000000000000000003e03e000000003e03e0000000001c70e3838e1f1e00000000000000f80f807c07c00f80f807fc1f800
  | 75 => 0x71c38e0e38000000000000000003e03e01f01f003e03e0000000001c70e3838e1e1e00000000000000f80f807c07c00f80f807e01f80071c38e0000000000000000000003e03e01f01f00000000000000001c70e38000000000000000000000f80f807c07c0000000000000000
  | 76 => 0x75c3ae0e38787800000000000003e63e01f31f003e03e01f807e001d72eb8bae5f5f00000000000000f98f867cc7c02f98f867fd1ff0071c38e0e387c7c00000000000003e03e01f01f003e03e01ff07fc01c70e3838e1e1e00000000000000f80f807c07c00f80f807e01f800
  | 77 => 0x75c3ae0eb87d7c00000000000003e63e01f31f003e63e01ff47fc01d70eb8000000000000000000000f98f807cc7c000000000000000075c3ae0000000000000000000003e63e01f31f00000000000000001d70eb83ae1f5e00000000000000f98f807cc7c00f98f807fd1f800
  | 78 => 0x75cb8e0000000000000000000003e63e19f01f00000000000000001d72e383ae5e1e00000000000000f98f867c07c00f98f867e01f80075cb8e0eb9787800000000000003e63e19f01f003e63e19f807e001d728203ae400000000000000000f98f866006000f98f8600000000
  | 79 => 0x75cb8e0eb9787800000000000003e63e19f01f003e63e19f807e001d72e383ae400000000000000000f98f867c07c00f98f860000000075cb8e0491000000000000000003e63e19f01f000c60c1800000001d72e38124400000000000000000f98f867c07c0031830600000000
  | 80 => 0x75cbae6eb97d7d00000000000003e63e19f31f0fbe63e19ff47fc79d72eb9b8e1e1e40000000000000f98f867cc7c3ef80f807e01f81e75cbae0eb97d7800000000000003e63e19f31f003e63e19ff47e001d72e383ae5f1f00000000000000f98f867c07c00f98f867fc1ff00
  | 81 => 0x73c39e0040008000000000000003e1fe01f0ff00001c00000380001c70e3838e1e1e00000000000000f80f807c07c00f80f807e01f800fddbeeefbb7f7d7ffffffffffffffe3e39ff1f1fbfe3e39ffc7fc7bf76fbabeedfdf1fffffffffffffff8f8e7fc7c42ff8f8e7ff1ff00
  | 82 => 0x77cb9e0ef978f800000000000003e7fe19f0ff003e7fe19f83fe001cf9e7d79f3f3fe0000000000000f87ff1fc3ffbdf87ff1ffcfffff73e79f5044808380000000000003e1ffc7f0ffef401c1c6003803fdcf0e7839e1f3f00000000000000f87f807c3fc00f87f807fcfff00
  | 83 => 0x79c3ce0000000000000000000003f83e01fc1f00000000000000001e70f383ce1f9e00000000000000fe0f807f07c00fe0f807fe1f80079c3ce0f38787800000000000003f83e01fc1f003f83e01f807e001e70f3838e1e1e00000000000000fe0f807f07c00f80f807e01f800
  | 84 => 0x79f3cf8f3e787800000000000003f83fe1fc1ff03f83fe1f807e001e7cf3e38f1e1e80000000000000fe0ff87f07fc0f80ff07e01f8e079c3ce0f387e7c00000000000003f83e01fc1f003f83e01ff87fc01e70f38000000000000000000000fe0f807f07c0000000000000000
  | 85 => 0x7dc3ee0eb87d7800000000000003fe3e01ff1f003e63e01ff47e001f70fb838e1e1e00000000000000ff8f807fc7c00f80f807e01f800fdfbefafbf7f7e7ffffffffffffffe3ff9ff1ff0bfe3ff9ffc7ff81e7cf3e3cf9f9f80000000000000fe0ff87f07fc0fe0ff87fe1ffe0
  | 86 => 0x7dcbee0fb97f7800000000000003fe3e19ff1f003fe3e19ffc7e001f76fbabeedfdf00000000000000ff8f8e7fc7c42ff8f8e7ff1ff007dc3ee0fb87f7800000000000003fe3e01ff1f003fe3e01ffc7e001f70fb83ce1f9e00000000000000ff8f807fc7c00fe0f807fe1f800
  | 87 => 0xff77fb9feeffaafffffffffffffffff3e7fff9f07fff3e7fff8a387fb3fd9ff67fe67ffffffffffffffff387fff9c3ffff387fffe181f7e03f00fc07f8000000000000003ffc001ffe0003ffc001fff80001f800003f0000000000000000000fff0000000000fff00000000000
  | 88 => 0x7e23f10fc47f8200000000000003ffc1c1ffe0e03ffc1c1fff80381f80fc13f01fe040000000000000fff0007ff803cfff0007ffe001e7e03f00fc07f8000000000000003ffc001ffe0003ffc001fff80003ff6ffabfedfff1fffffffffffffffff8e7fffc42ffff8e7fffff00
  | 89 => 0x7e26410fc4e60200000000000003ffc1c78c00e03ffc1c7e7800381f894813f1354040000000000000fff07198c003cfff071f5d0001e7e03f00fc07f8000000000000003ffc001ffe0003ffc001fff80001f80fc03f01fe000000000000000fff0007ff8000fff0007ffe0000
  | 90 => 0x7e03f00040008000000000000003ffc001ffe000001c00000380001f80fc0000000000000000000000fff0007ff8000000000000000007e00100fc0008000000000000003ffc00000e0003ffc00000380001f89fc57f13fe0e0000000000000fff071fff83bdfff071fffe00ff
  | 91 => 0x7e03f04fc07fc500000000000003ffc001ffe00f3ffc001ffff1c79f80fc03f01ff100000000000000fff0007ff8000fff0007fffc7007e03f00fc07f8000000000000003ffc001ffe0003ffc001fff80001f80fc03f01fe000000000000000fff0007ff8000fff0007ffe0000
  | 92 => 0x7e88000fd1000000000000000003ffcc180000003ffcc1800000001fa2fd0bf45ff500000000000000fff3067ff9802fff3067fffd7007e83f40fd07fd000000000000003ffcc01ffe6003ffcc01ffff4001fa0fd03f01fe000000000000000fff3007ff9800fff0007ffe0000
  | 93 => 0x7e8bf00fd17f8000000000000003ffcc19ffe0003ffcc19fff80001fa29003f4599100000000000000fff3066300000fff30679e1c7007e8a400fd1000000000000000003ffcc198c00003ffcc1800000001fa20413f4402040000000000000fff306003803cfff306000e001e
  | 94 => 0x7e8bf00fd17fc400000000000003ffcc19ffe0003ffcc19ffff1c01fa2fc03f45fe000000000000000fff3067ff8000fff3067ffe00007e8bf004d1008000000000000003ffcc19ffe0000c7cc1800380001fa2fc03f45fe000000000000000fff3067ff8000fff3067ffe0000
  | 95 => 0x7e8bf46fd17f8000000000000003ffcc19ffe60fbffcc19fff80001fa2fd1bf4400000000000000000fff3067ff983efff306000000007e8bf46fc07f8100000000000003ffcc19ffe60fbffc001fff80079fa2fd1810002040000000000000fff3067ff983e007000000e001e
  | 96 => 0x7e8bf00fd17f8000000000000003ffcc19ffe0003ffcc19fff80001f80fc03f01ff100000000000000fff0007ff8000fff0007fffc7007e23f10fc47fc600000000000003ffc1c1ffe0e03ffc1c1ffff1f81fa2fd1bf45ff540000000000000fff3067ff983efff3067fffd71e
  | 97 => 0x7f13f88fe27fe400000000000003fff021fff8103fff021ffff9c01fc0fe03f81ff800000000000000fffc007ffe000fffc007fffe0007f03f80fe07f8000000000000003fff001fff8003fff001fff80001fc0fe03f01fe000000000000000fffc007ffe000fff0007ffe0000
  | 98 => 0x7f33f98fc47f8200000000000003fff1e1fff8f03ffc1c1fff80381fccfe6011002080000000000000fffc787ffe3c0007070000e00e07f31200fe6554400000000000003fff1e06300003fff1e1d7471c01fcc0443f9802080000000000000fffc780038380fffc78000e00e0
  | 99 => 0x7fbbf984d5008200000000000003fffdf9fff8f00c7cdd800380381fccfe63f99ff980000000000000fffc787ffe3c0fffc787fffe7e07f33f98fe67f8000000000000003fff1e1fff8f03fff1e1fff80001fccfe63f9800000000000000000fffc787ffe3c0fffc7800000000
  | 100 => 0x7fc3fe0000000000000000000003fffe01ffff00000000000000001ff0ff83fe1ffe00000000000000ffff807fffc00ffff807ffff800ffdbfeaffb7ffc7ffffffffffffffffe39ffff10bfffe39fffffc01ff0ff83fe1ffe00000000000000ffff807fffc00ffff807ffff800
  | 101 => 0x7fcbfe0ff97ff800000000000003fffe19ffff003fffe19ffffe001ff0ff83fe1fff00000000000000ffff807fffc00ffff807fffff007fc3fe0fc07f8000000000000003fffe01ffff003ffc001fff80001ff0ff8010002000000000000000ffff807fffc00007000000e0000
  | 102 => 0xfffedb9fffaaaaffffffffffffffffffff9cf9f07fffffe28b8a387fff6d9fffe6667fffffffffffffffffff9cf9c3fffffff861e181f7ffc000fff800000000000000003fffffe0000003fffffe00000001ff2ff83fe5fff00000000000000ffff867fffc00ffff867fffff00
  | 103 => 0x7ffc004fff800100000000000003fffffe00000f3fffffe00000079fff0003ffe00000000000000000ffffff8000000ffffff80000000ffffeeafffff7c7fffffffffffffffffffff1f10bffffffffc7fc03fffffefffeeeebffffffffffffffffffffffffc3ffffff8e3e38e1
  | 104 => 0x7ffc000fff800000000000000003fffffe0000003fffffe00000001fff0003ffe00000000000000000ffffff8000000ffffff800000007ffc010fff800200000000000003fffffe0000e03fffffe00000381fff0003ffe00000000000000000ffffff8000000ffffff80000000
  | 105 => 0x7ffc000fff800000000000000003fffffe0000003fffffe00000001fff0457ffe020e0000000000000ffffff80383bdffffff800e00ff7ffc110fff808200000000000003fffffe00e0e03fffffe00380381fff0403ffe02000000000000000ffffff8038000ffffff800e0000
  | 106 => 0x7ffd200fff800000000000000003fffffe6300003fffffe00000001fff0013fff11140000000000000ffffff800003cfffffff1c1c71e7ffc000fffc44400000000000003fffffe0000003ffffffc7071c01fff0003ffe00000000000000000ffffff8000000ffffff80000000
  | 107 => 0x7ffc010fffc44600000000000003fffffe0000e03ffffffc7071f81fff491bfff55540000000000000ffffff98c183efffffff5d1d71e7ffd246fff800100000000000003fffffe63060fbfffffe00000079fff491811200040000000000000ffffff98c183e0070718000001e
  | 108 => 0x7ffe400fff800000000000000003ffffff8c00003fffffe00000001fff9003ffe00000000000000000ffffffe300000ffffff800000007ffc100fff800000000000000003fffffe00e0003fffffe00000001fff0003ffe00000000000000000ffffff8000000ffffff80000000
  | 109 => 0x7ffe498fffa22200000000000003ffffff8c18f03fffffe20808381fff9263ffe00000000000000000ffffffe3063c0ffffff800000007ffe498044800200000000000003ffffff8c18f0001c1c600000381fff9003fff99100000000000000ffffffe300000fffffff9e1c700
  | 110 => 0x7fff8e0ffff87800000000000003fffffff01f003fffffff807e001fff9263fff99980000000000000ffffffe3063c0fffffff9e1e7e07ffe498fff800200000000000003ffffff8c18f03fffffe00000381fff9263ffe00000000000000000ffffffe3063c0ffffff80000000
  | 111 => 0x7fff8e0ffffc7c00000000000003fffffff01f003ffffffff07fc01fffe383ffe00000000000000000fffffffc07c00ffffff800000007fff8e0fff800000000000000003fffffff01f003fffffe00000003ffffbabffffdf1fffffffffffffffffffffc7c42fffffffff1ff00
  | 112 => 0x7ffff00fff800000000000000003ffffffffe0003fffffe00000001ffffc03ffffe000000000000000fffffffff8000fffffffffe00007fffce0fff800000000000000003fffffffc1f003fffffe00000001fffeb83ffe00000000000000000fffffffcc7c00ffffff80000000
  | 113 => 0x7ffffff000000000000000000003ffffffffffffc00000000000001fffff83ffe00000000000000000ffffffffffc00ffffff800000007ffff98fff808200000000000003fffffffff8f03fffffe00380381ffffc03ffe02000000000000000fffffffff8000ffffff800e0000
  | 114 => 0x7ffffff000000000000000000003ffffffffffffc00000000000003fffffffffeeeefffffffffffffffffffffffffffffffff8e3e38fffffffffb6eaaaafffffffffffffffffffffffffff39f3e628b8a387ffffffdb666667ffffffffffffffffffffffffff39f387861e181f
  | 115 => 0x7ffffff000000000000000000003ffffffffffffc00000000000001ffffffc010000c0000000000000fffffffffffff000070000000fe7ffffff004000200000000000003ffffffffffffc0001c000000381ffffffc00000040000000000000fffffffffffff0000000000001e
  | 116 => 0x7ffffff044008200000000000003ffffffffffffc01c1c000380381ffffffc10002040000000000000fffffffffffff007000000e001e7ffffff040008000000000000003ffffffffffffc01c00000380001ffffffc00000000000000000000fffffffffffff00000000000000
  | 117 => 0x7ffffff044808380000000000003ffffffffffffc01c1c6003803fdffffffc11202000000000000000fffffffffffff007071800e00007ffffff044800200000000000003ffffffffffffc01c1c600000381ffffffc11200040000000000000fffffffffffff0070718000001e
  | 118 => 0x7ffffff495000200000000000003ffffffffffffcc60dd800000381ffffffc00000000000000000000fffffffffffff000000000000007ffffff491000100000000000003ffffffffffffcc60c1800000079ffffffd24400000000000000000fffffffffffff31830600000000
  | 119 => 0x7ffffff926666600000000000003fffffffffffff1831e1e7879f81ffffffe49800080000000000000fffffffffffffc60c78000000e07ffffff4d1008000000000000003ffffffffffffcc7cc1800380001ffffffd04000000000000000000fffffffffffff30030000000000
  | 120 => 0x7fffffffff800200000000000003ffffffffffffffffffe00000383fffffffffeaaabffffffffffffffffffffffffffffffff8a2e28e17fffffffff800000000000000003ffffffffffffffffffe00000001fffffff8e1e1e00000000000000ffffffffffffff80f807e01f800
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x7a01e00f407c0016ce000b6b40016ce0001e5dc000000000000000007ffc000fff0000007ffffdf0000005f7f7def00000000000000000156b0002ad40000016b36378000001554d54b8000000000000000000003ffffff0000000000000ffffffbefefbff
  | 1 => 0x70e1830e1c3041ec17a0e40b981ec17a07901ec8000000000000001c007003800e007b04003d821007b04001f600880000000000000003020c006041800ac10a05608c00ac10a00d802600000000000000003f80fc07f01f000fbf8007def000fbf8001ff77
  | 2 => 0x193264c3264c9863460e31a30e463460e1868607400000000000000448912089122410910288488381091028412101c00000000000000193264c3264c9863460e31a30e463460e18686074000000000000001c3870c3870e107b05e83d82f607b05e81f607ba
  | 3 => 0x193264cbb6cc9863460e31a30e6f76e3e9a6a68740000000000000064c9930c99fff18d1838c68c3918d1839e7e79ff00000000000000193264c3264c9863460e31a30e463460e18686074000000000000006489920c9132418d1028c6883818d102861a101c
  | 4 => 0x197265c32e4cb863568e31ab4e463568e1868e1740000000000000064cddb4c9932618d183deedc7b18d183c71b1c1d000000000000001932edc3265db863460eb5ebce463460e38f8e3740000000000000064c99fcc9933f18d1838c6fdff18d183861b7d7f
  | 5 => 0x3b72edc76e5db96bd78eb5ebce56bd78e38f8e3740000000000000064c9930c9932618d1838c68c3918d183861a181d00000000000000005113f00a007c0012854a1f73c0012850405f59c0000000000000066d99b4cdb32618db8f8c6dc7b18db8f861b9e1d
  | 6 => 0x2a50abf54a157d29938494dff3d29938428b5f79c00000000000000a942a5376a54a4a64e12532701ef6eed2aacaac1000000000000002a50a9454a3ffd29938494c9c0529938479f9e7bc00000000000000a942a5152854a4a64e125327014a64e10a2c28c1
  | 7 => 0x2ad4ab555a952929bbb494ddd0d29bbb428b6bb0400000000000000a9caa7153954e4a65e3a532f294a65e38a2c38d5000000000000002a51bb554a1529299385deddd0d2993852cb4b30400000000000000a943b7152876e4a64e12d7af194a64e10e3e38cd
  | 8 => 0x3b00ec07601d816bc100b5e08416bc10038f8022000000000000000e1c3871c3870e5845a12c22d095845a10e083845000000000000003362cd866c59b14ad58aa56ace14ad58a30d8c37000000000000000a942a5152854a4a64e125327014a64e10a2c28c1
  | 9 => 0x448513f890807e9428314a1f73e9428318607fd9c000000000000011214486242000a50a0c5285042a50a0c618186000000000000000055a7569ab4c892d66c3b6b361ead66c3b964e587000000000000000edcbb71db976e5af5e3ad7af395af5e38e3e38dd
  | 10 => 0x44d513589a802a943ab54a1d50e943ab58606b9040000000000000112dc4b625b006a50b8fd285c6ba50b8fe1819e15000000000000004485bb5890952a942831deddd0e942831aeb6bb04000000000000011215db6242326a50a0c5eedc5ba50a0c679b9e0d
  | 11 => 0x5db776d0000002f76e3f7bb71ec000001040410000000000000000176d8002edb000bddb8f8000020bddb8fa0808210000000000000005db776dbb6cc9af76e3f7bb71eef76e3f9e6e7874000000000000013254c9664a102ad4a8d56a5443ad4a8d63898e01
  | 12 => 0x66c59b1cd891239cb9b1ce5cd0b9cb9b1a6969b0000000000000001bb56ed776a54aef6eed77b7743ef6eed6badaec1000000000000005db776dbb6cc9af76e3f7bb71eef76e3f9e6e78740000000000000176dddb6edb000bddb8fdeedc7bbddb8fe1818610
  | 13 => 0xffffffffffffff8008002001224400004000002100000404101048800000000000001ffdfff7ffb76effffeffffff7bffffefefbfbedd000000000000006ed5bb5dda952bbdbbb5deddd0fbdbbb5aeb6bb0400000000000001bb56ed776a000ef6eed77b7743ef6eed61818600
  | 14 => 0xffffffffffffff912a44a225400042444a21222f042444a00000043fffffffffffffe44a9100895aa0109112884803010911294520018ffffffffffffff912a002225624442444a000029042444a410104cbfffffffffffffe4421108884ab110901008480941090101452412a
  | 15 => 0xffffffffffffffa24800244922450891c000002110891c04101048bfffffffffffffe8822209104cd14220502110284422050186441a2ffffffffffffff993a64e3276edc63464e31a32f463464e596964fffffffffffffffe44a9128895ab510911288488bc1091129452513e
  | 16 => 0xffffffffffffffaa58a9654b376d2993c494c9e152993c469b1a78ffffffffffffffe8922249124cd94224702112384422470186461e2ffffffffffffffa24889244900010891c08448e110891c000000003fffffffffffffe8922201124cc0422470211020042247018640080
  | 17 => 0xffffffffffffffb878e1e70f3e7d6116c4b08b6356116c47921e59ffffffffffffffee1c3871c38f1e5845a12c22d095845a11e087845ffffffffffffffb36acda66d7bf54ad5caa56aef14ad5ca71d9c7fbfffffffffffffecc03301980ee052b040295821052b0401c760088
  | 18 => 0xffffffffffffffb97ae5c72f7ef96356ceb1ab4e56356ce7969e177fffffffffffffee5eb879cbdf9f58d5b3ac22dad58d5b39e487977ffffffffffffffb97ae1c72f7c796356ceb08b4a56356ce7821e157fffffffffffffee5e3979cbcfbf58d5b12c6ad9d58d5b11e5a796f
  | 19 => 0xffffffffffffffbb00ec07603f816bc100b5e08416bc10079f80223fffffffffffffee9e3a79d3cfdf5a65f12d32f8d5a65f11e6c79e7ffffffffffffffba78e9e74f3f7d6997c4b4cbe356997c479b1e79ffffffffffffffee5eb979cbdfbf58d5b3ac6adbd58d5b39e5a797f
  | 20 => 0xffffffffffffffbb48ed27693fe56bd1c0b5e8e516bd1c079f987abfffffffffffffeecabb29d95ff55af152ad78abc5af1529e7e51beffffffffffffffbb2aec07657f816bc54ab5e08c16bc54a79f80263fffffffffffffeec23b09d84ff15af0502d782945af0501e7e41aa
  | 21 => 0xffffffffffffffbb7aede76f7ffd6bd7ceb5ebef56bd7ce79f9e7fffffffffffffffeedebb71dbdffe5af5f3ad7af395af5f39e7e78ddffffffffffffffbb78ede76f3ffd6bd7c4b5ebe756bd7c479f9e7bffffffffffffffeedc3b71db8ffe5af5e12d7af195af5e11e7e78cd
  | 22 => 0xffffffffffffffbb7aede76f7ffd6bd7ceb5ebef56bd7ce79f9e7fffffffffffffffeedebb01dbdfe05af5f3ad782305af5f39e7e0098ffffffffffffffbb7a89276f73656bd7ce8448e916bd7ce619187cbfffffffffffffeede9129dbdab55af5f388488bc5af5f39452513e
  | 23 => 0xffffffffffffffc40910288122469400414a00212940041c701048bfffffffffffffeedebb79dbdfff5af5f3ad7afbd5af5f39e7e79ffffffffffffffffaa58a9654b376d2993c494c9e152993c469b1a78ffffffffffffffeedebb79dbdfff5af5f3ad7afbd5af5f39e7e79ff
  | 24 => 0xffffffffffffffc48d12300122469428714a143180000414505148bffffffffffffff123448c000000a50a1c52850c600000041010400ffffffffffffffc48d100891a2029428714a00002942871c7020803ffffffffffffff123000a246891a50a1c0000084a50a1c30c0c322
  | 25 => 0xffffffffffffffd5ae000ab5c002d66c7a0000082d66c7a82020843ffffffffffffff123448e246891a50a1c52850c6a50a1c71c1c722ffffffffffffffc48d123891a2469428714a1431a942871c7071c8bffffffffffffff123448e246000a50a1c52850c6a50a1c61818600
  | 26 => 0xffffffffffffffd0a14282042852c02c01601602040040150054013ffffffffffffff56bd5aead7ab5b59b1edacd8feb59b1ef5d3d73effffffffffffffd5af56bab5ead6d66c7b6b363fad66c7bd74f5cfbffffffffffffff56bd5aead7000b59b1edacd8feb59b1ee1818610
  | 27 => 0xffffffffffffffd5015402202a82d640016b2004042400155480023ffffffffffffff56bd5aead7ab5b59b1edacd8feb59b1ef5d3d73effffffffffffffd4a5529a94a852d42c316a1612ad42c31d6075813ffffffffffffff42850a2850a14b00b005805808b00b007401d004
  | 28 => 0xffffffffffffffd58d5632212ac6d668716b34358424041554d14abffffffffffffff563558c000000b59a1c5acd0d600000041010400ffffffffffffffd52b54aaa56ad6d6444b6b222f2d6444bd74944fbffffffffffffff5405502a80aa0b590005ac8010b5900075d20008
  | 29 => 0xffffffffffffffd5ae002ab5e246d66c7a0000292d66c7ac3030ccbffffffffffffff56b8002ad7000b59b1e8000020b59b1ea0808210ffffffffffffffd58d563ab1aac6d668716b3435ad66871d74f1cabffffffffffffff563558eac6000b59a1c5acd0d6b59a1c61818600
  | 30 => 0xffffffffffffffd5af123ab5e246d66c7b4a1439ad66c7bc7071ccbffffffffffffff56bc48ead7000b59b1ed2850e6b59b1ee1818610ffffffffffffffd5af1232256246d66c7b4a1439842444b450514cbffffffffffffff56b912aad7ab5b59b1e88488bcb59b1eb4d2d33e
  | 31 => 0xffffffffffffffd5af540ab5ea82d66c7b6b200c2d66c7bd74a0863ffffffffffffff56bd0a2ad7a14b59b1ed805828b59b1ef481d214ffffffffffffffd5af563ab5eac6d66c7b6b343dad66c7bd74f1cebffffffffffffff56bc48ead7891b59b1ed2850e6b59b1ef1c1c732
  | 32 => 0xffffffffffffffd5af56bab5c002d66c7b6b363fad66c7b86061843ffffffffffffff56bd58ead7ab1b59b1edacd0f6b59b1ef5d3c73affffffffffffffd5af563ab5c002d66c7b6b343dad66c7b86061843ffffffffffffff56bd502ad7aa0b59b1edac8030b59b1ef5d28218
  | 33 => 0xffffffffffffffd5af56b2256ad6d66c7b6b363f842444b554d54fbffffffffffffff56bd5ac004891b59b1edacd8fe00001051414522ffffffffffffffd5af56b2244892d66c7b6b363f842440b144c5073ffffffffffffff56bd5ac000000b59b1edacd8fe00000041010400
  | 34 => 0xffffffffffffffd5af56bab5ead6d66c7b6b363fad66c7bd74f5cfbffffffffffffff56bd5aead7ab5b59b1edacd8feb59b1ef5d3d73effffffffffffffd5af56bab5ea82d66c7b6b363fad66c7bd74e1863ffffffffffffff56bd5aead7000b59b1edacd8feb59b1ee1818610
  | 35 => 0xffffffffffffffc48d123891a2469428714a1431a942871c7071c8bffffffffffffff76fddbeedfbb7bddb9fdeedcffbddb9ff7dbdf3fffffffffffffffddbf76fbb7cc9af76e7f7bb73fef76e7f9e6e7877ffffffffffffff76fddbcc9dbb7bddb9fdeedcff18d193d75b5d3f
  | 36 => 0xffffffffffffffe6cd9b3cd980039cb9f1ce5cf1b9cb9f186061803ffffffffffffff9a3668f346cd1e72a5c73952c6e72a5c79e5c7a2ffffffffffffffe68c880cd1b3039ca97084408039ca970e3920a03ffffffffffffff56bd5aead7ab5b59b1edacd8feb59b1ef5d3d73e
  | 37 => 0xfffffffffffffff7efdfb66d7bf7defdfbef7eff94ad5cb75ddd7fbffffffffffffffde3778fbc6ef1f7ba5c7bdd2d6f7ba5c7df7c7aaffffffffffffffe6cd9b3cd9b3679cb9f1ce5cf1b9cb9f1e7979f8bffffffffffffff9b366cf366cd9e72e7c73973c6e72e7c79e5e7e2
  | 38 => 0xfffffffffffffffcfdf3f70e3c7bf53ef5fa9f73d6116857c25f117fffffffffffffff3f7cfc000000fd4fbd7ea7dcf00000041010400fffffffffffffff8f1e3cf1e3c7be13e85f09f427e13e85f827e117ffffffffffffffdfbf7efbf7efdf7bf7efbdfbfef7bf7efdf7f7fe
  | 39 => 0xfffffffffffffffffdffffffbffffffff5fffff7ffffff5ffffffbffffffffffffffff3f7cffe7ef9ffd4fbd7ea7dcffd4fbd7fc9ff67fffffffffffffffcfdf3ff9fbc7bf53ef5fa9f73ff53ef5fe27f917fffffffffffffff3f7cfdc3cf9ffd4fbd7ea7dcf5845b15f497d67
  | 40 => 0xffffffffffffffff8dfe37603f83ffe971fff4b596bc1017dfc1223fffffffffffffffe37f8c000000fffa5c7ffd2d600000041010400fffffffffffffffffffff66d7bf7ffffffffffffd4ad5cb75ddd7fbfffffffffffffffffba7bffffdfffffffad32fadffffffbeecfbf7
  | 41 => 0xfffffffffffffffffdffffffbffffffff5fffff7ffffff5ffffffbffffffffffffffffe37f8ffc6ff1fffa5c7ffd2d6fffa5c7fffc7aaffffffffffffffff8dfe3ff1bf83ffe971fff4b5bffe971fffe1a23fffffffffffffffe37f8dd84ff1fffa5c7ffd2d65af0505f7f45aa
  | 42 => 0xfffffffffffffff7ee892efdf367defdfa8448e93defdfae3938fcbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddbdffffffffffffffff5af5f3df7f7dff
  | 43 => 0xfffffffffffffff8f1e3cf1e3c7be13e85f09f427e13e85f827e117ffffffffffffffe283803c50f00f84b002c20000f84b003e088000fffffffffffffff7efdfbefdfbf7defdfbef7effbdefdfbf7dfdffbffffffffffffffdfbf7efbf7cd9f7bf7efbdfbfef7bf7ef9e5e7f2
  | 44 => 0xfffffffffffffffdfff3ffbffe7ff77efffa9f7bff77effff27fddffffffffffffffff7fb87befff9ffddfbfac22dadfddfbfbec8fb77fffffffffffffffdfee1cfbffc7bf77efeb08b4a7f77efefa23e957fffffffffffffff7f7dffefefbffddfbd7eefddffddfbd7fdbff6f
  | 45 => 0xfffffffffffffffdfff7ffbffefff77efffbbf7fff77effff6ffdfffffffffffffffff7ffdfdcbdfbffddfbffeefdff58d5b3df5b7d7ffffffffffffffffdfff5cfbffefbf77efffbab4e7f77effff6be977fffffffffffffff7ffcffefff9ffddfbffea7deffddfbfffc9ff77
  | 46 => 0xffffffffffffffffaeec0ff5ff83ffed7ab5e08c3ffed7afbfa0a63fffffffffffffffc07f03f80fe0fff0407ff8210fff0407ffe0088fffffffffffffffffee9efffff7ffffffeb4cbeb7fffffefbb3efdffffffffffffffff7ffdffefffbffddfbffeefdfffddfbfffdbff7f
  | 47 => 0xffffffffffffffffaffebff5ff83ffed7bfff6bfbffed7bfffe1a63fffffffffffffffebff8ffd7ff1fffb5efffd2f6fffb5effffc7baffffffffffffffffaffe3ff5ffc7ffed7bfff4bdbffed7bffff1eebfffffffffffffffebbb0bfd7ff1fffb5ead782b4fffb5ebefec3ba
  | 48 => 0xfffffffffffffffffeedcffffffbfffffeb5ebce7fffffefbfbeb77ffffffffffffffffbbb4bff7ff9ffff7ead7a3b4ffff7ebefee3faffffffffffffffffcdff3ff9bfe7fff9f1fffcf5bfff9f1ffff9fabfffffffffffffffebffaffd7ff5fffb5efffdafefffb5effffd7be
  | 49 => 0xffffffffffffffffffffffffc003fffffffffffffffffff86061843ffffffffffffffffffffddbdffffffffffffffff5af5f3df7f7dfffffffffffffffffffffc0fffff83ffffffffe08c3fffffffffa0a63fffffffffffffffffe6cffffcd9fffffff3973e6fffffff9e5e7f2
  | 50 => 0xffffffffffffffe0c1830c180003803881c01c40380388180060003ffffffffffffff83060c1020c18e00e20700710040042058016040fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 51 => 0xffffffffffffffe601980cc000039c8101ce408039c810186000003ffffffffffffff9806601100cc0e72040739020042204059640080ffffffffffffffe4c5931c98b0639438b1ca1c50b9438b1e6079903ffffffffffffff83060c3060c18e00e207007100e00e207801e040
  | 52 => 0xffffffffffffffe68d9a344133479ca971ce54b190881416595168bffffffffffffff9a3668c000000e72a5c73952c600000041010400ffffffffffffffe649992cc933679c91c1ce48e139c91c1e791878bffffffffffffff9806603300cc0e720407390200e7204079e40080
  | 53 => 0xffffffffffffffe6cc000cd980039cb9f000000039cb9f082020803ffffffffffffff9b366cf366cd9e72e7c73973c6e72e7c79e5e7e2ffffffffffffffe68d9a3cd1b3479ca971ce54b1b9ca971e7971e8bffffffffffffff9a3668f346000e72a5c73952c6e72a5c61818600
  | 54 => 0xffffffffffffffe6cd980cd9b3039cb9f1ce408039cb9f1e7920a03ffffffffffffff9b3448f366891e72e7c52850c6e72e7c71c1c722ffffffffffffffe6cd12344922479cb9f14a143190891c14505148bffffffffffffff9b3224b366cd9e72e7c2112384e72e7c38e4e3e2
  | 55 => 0xffffffffffffffe6cd9b344933679cb9f1ce5cf190891c16595978bffffffffffffff9b366cc004891e72e7c73973c600001051414522ffffffffffffffe6cd9b344811239cb9f1ce5cf1908918124949303ffffffffffffff9b366cc000000e72e7c73973c600000041010400
  | 56 => 0xffffffffffffffe6cd9b3cd9b3679cb9f1ce5cf1b9cb9f1e7979f8bffffffffffffff9b366cf366000e72e7c73973c6e72e7c61818600ffffffffffffffe6cd9b3cd9b3679cb9f1ce5cf1b9cb9f1e7979f8bffffffffffffff9b366cf346cc0e72e7c73973c6e72a5c79e58680
  | 57 => 0xffffffffffffffeeddbb7ddb8003bdbbf5deddf1fbdbbf586061803ffffffffffffffbb76edd52cddbef6efd77b77c74a64f15b6d6de3ffffffffffffffeeddbb754b376fbdbbf5deddf1d2993c56db5b78fffffffffffffff9b366cf366cd9e72e7c73973c6e72e7c79e5e7e2
  | 58 => 0xffffffffffffffe6cd9b3cd9b3679cb9f1ce5cf1b9cb9f1e7979f8bffffffffffffff9b366cf366000e72e7c73973c6e72e7c61818600ffffffffffffffeeddbb7ddbb76fbdbbf5deddf1fbdbbf5efb7bf8fffffffffffffffbb76edf76e54aef6efd77b77c7ef6efd6badaec1
  | 59 => 0xfffffffffffffff7efdfbefdfbf7defdfbef7effbdefdfbf7dfdffbffffffffffffffdfbf7efbf7ab5f7bf7efbdfbfef7bf7ef5d3d73efffffffffffffff7efdfbefdc003defdfbef7effbdefdfb86061843ffffffffffffffdfbf7ed9b5efdf7bf7efbdfbfe52b572dd7775fe
  | 60 => 0xfffffffffffffffefdfbffdfbc7bfdbff5fedff3ffdbff5fe27f917fffffffffffffffbf7efff7efdfff6ffd7fb7fcfff6ffd7fedffe7fffffffffffffffe71f9cfce3f7bfd9785fecbc27fd9785ffb1e317ffffffffffffffe3c78f3c78f1ef84fa17c27d09f84fa17e09f845
  | 61 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebffaffd7ff5fffb5efffdafefffb5effffd7beffffffffffffffff01fc0fe03f83ffc101ffe0843ffc101fff80223fffffffffffffffbf7efff7efdfff6ffd7fb7fcfff6ffd7fedffe7
  | 62 => 0xfffffffffffffffffffff76f7fffffffffffffffd6bd7cf7dfdf7fffffffffffffffffffff03ffffe0fffffffff8230fffffffffe8298ffffffffffffffffff56bfffead7ffffff6b363fbffffffd74f5cfbfffffffffffffffffaa53fff54affffffa532721ffffffaaacaad1
  | 63 => 0xfffffffffffffff701dc06603b83dec101ef608414ac10175d80223fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000fffffffffffffffffffe1818610
  | 64 => 0xfffffffffffffff785de1ef0bb83dee931ef7494bdee931f7de1a23ffffffffffffffdc07703b80ee0f7b0407bd8210f7b0407df60088fffffffffffffff701dc0ee03b83dec101ef60843dec101f7d80223ffffffffffffffdc07703b80ee0f7b0407bd8210f7b0407df60088
  | 65 => 0xfffffffffffffff7ef9b3efdf367defdfbce5cf9bdefdfbe7979fcbffffffffffffffdfbe6cead7000f7bf7ef3973e6b59b1ee1818610fffffffffffffff7eecdaefdfbf7defdfaa56aef3defdfaf3dbcffbffffffffffffffddaf76bbb5efdf7b572fbdabbcf7b572fdf671fe
  | 66 => 0xfffffffffffffff7efdfbefdfbf7defdfbef7effbdefdfbf7dfdffbffffffffffffffdfbf7efbf7efdf7bf7efbdfbfef7bf7efdf7f7fefffffffffffffff7efdfb66d7bf7defdfbef7eff94ad5cb75ddd7fbffffffffffffffdfbf703bf7ee0f7bf7efbd8230f7bf7efdf68298
  | 67 => 0xfffffffffffffff7efdfbefdfbf7defdfbef7effbdefdfbf7dfdffbffffffffffffffdfbf7efbf7cd9f7bf7efbdfbfef7bf7ef9e5e7f2fffffffffffffff7efdfbefdead7defdfbef7effbdefdfbd74f5cfbffffffffffffffdfbf7efbf7000f7bf7efbdfbfef7bf7ee1818610
  | 68 => 0xfffffffffffffff871e1cf0e3c7be11685f08b427e11685f821e117ffffffffffffffe007803c00f00f840007c20000f840007e080000ffffffffffffffffefff3ffdffe7fffdfbfffcfdbfffdfbffff9febffffffffffffffffbffcffd7fe0ffff7effff3f6fffb5effff8698
  | 69 => 0xfffffffffffffff8f9e3ef1f3e7fe13ec5f09f637e13ec5f927e59ffffffffffffffff3d7cf7e7af1efd4fad7ea7d4bfd4fad7f89fe45fffffffffffffffcf5f3df9e8003f53eb5fa9f52ff53eb586061803ffffffffffffffe3c78f3c78f1ef84fa17c27d09f84fa17e09f845
  | 70 => 0xfffffffffffffff9fbe7ef3f7effe37ecff1bf6f7e37ecff96fe5ffffffffffffffffe7ef9f3cfdfbef8dfb3fc6fd39f8dfb3fe5bf85dfffffffffffffff9fbe3ef3f7e7fe37ecff09f6b7e37ecff927e5dfffffffffffffffe7e79fbcfcfbff8dfb17c6fd9df8dfb17e5bf96f
  | 71 => 0xfffffffffffffffbfbefef7f7fffebffcff5ffef7ebffcff9ffe7ffffffffffffffffefc7bf3df8ffefaffe17d7ff19faffe17e7ff8cdfffffffffffffffaf9ebef5f3f7fe9bfc5f4dfe37e9bfc5f9b7e79fffffffffffffffebe7afbd7cfdffa6ff17d37f8dfa6ff17e6df9e7
  | 72 => 0xfffffffffffffffbfb8b2f7f7367ebffcfc45ce93ebffcfe19787cbffffffffffffffefe7bfbdfcffffafff17d7ff9dfafff17e7ff9effffffffffffffffbf1efcf7e3ffbebff85f5ffc67ebff85f9ffe337ffffffffffffffec07b03d80fe0faf0407d78210faf0407e7e0088
  | 73 => 0xfffffffffffffffc79f1ef8f3e7ff516c5fa8b637f516c5ff21e59fffffffffffffffefefbfbdfdffffafff3fd7ffbdfafff3fe7ff9fffffffffffffffffbfbefcf7f7ffbebffcff5ffce7ebffcff9ffe377ffffffffffffffefefafbdfdfdffafff3fd37fadfafff3fe6df9f7
  | 74 => 0xfffffffffffffffcfdf3cf9fbe7bf53ef5fa9f427f53ef5ff27e917fffffffffffffff3f78fbe7ef9ffd4fbd7c27d8dfd4fbd7ec9fb67fffffffffffffffcfce1ef9fbe7ff53ef4b08b637f53ef4fb23ed9ffffffffffffffff3e7cfbe7cf9ffd4fb17ea7d8dfd4fb17fc9f967
  | 75 => 0xfffffffffffffffcfdf3ff9f8003f53ef5fa9f73ff53ef586061803fffffffffffffff3f7cffc7cf9ffd4fbd7ea7dcff84fb17f49fd67fffffffffffffffcfdf3f70f3e7ff53ef5fa9f73d6116c57d25f59ffffffffffffffff3f7cfc000000fd4fbd7ea7dcf00000041010400
  | 76 => 0xfffffffffffffffdf1f7cf3e3efbf77e85fbbf467e37e85fd6fe137fffffffffffffff3f7cffe7ef9ffd4fbd7ea7dcffd4fbd7fc9ff67fffffffffffffffcfdf3ff9fbe7ff53ef5fa9f73ff53ef5ff27fd9ffffffffffffffff3f7cffe7ef1efd4fbd7ea7dcffd4fbd7f89fe45
  | 77 => 0xfffffffffffffffdfdf7ffbfbefff77ef5fbbf77ff77ef5ff6ffdbffffffffffffffff7f7dfdcbcfbffddfbd7eefddf58d5b15f5b7d6ffffffffffffffffdfdf7f0000003f77ef5fbbf77c00000104041003fffffffffffffff7c7df3ef8fbefddfa17eefd19fddfa17fdbf84d
  | 78 => 0xfffffffffffffffdfff3f72f7e7ff77efffa9f7bd6356cf7d25f5dffffffffffffffff7ff8fbefff9ffddfbffc27dadfddfbffec9fb77fffffffffffffffdffe3cfbffc7bf77efff09f4a7f77efffa27e957fffffffffffffff7fe4cfeffc99fddfbff2871e6fddfbff9c1e772
  | 79 => 0xfffffffffffffffdfff3ffbffe7ff77efffa9f7bff77effff27fddffffffffffffffff7ffcffeff000fddfbffea7deffddfbfe1818610fffffffffffffffdfff3ffbffe7ff77efffa9f7bff77effff27fddffffffffffffffff7ffcfead7000fddfbffea7defb59b1ee1818610
  | 80 => 0xfffffffffffffffdfff7ffbffefff77efffbbf7fff77effff6ffdfffffffffffffffff7ffdffcfdfbffddfbffeefdfff8dfb3ff5bfd7ffffffffffffffffdfff7cfbffefbf77efffbbf4e7f77effff6fe977fffffffffffffff7ffcffefff9ffddfbffea7deffddfbfffc9ff77
  | 81 => 0xfffffffffffffffffdfff7603f83fffff5fffff7d6bc1017dfc1223fffffffffffffffbf7af3f7efdeff6ffd7d37f09ff6ffd7eedfac5fffffffffffffffdfff7ffbffefff77efffbbf7fff77effff6ffdfffffffffffffffff3f7cffe7ef9ffd4fbd7ea7dcffd4fbd7fc9ff67
  | 82 => 0xffffffffffffffffffefcffffffbfffffff5ffce7fffffffbffeb77fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff76f7fffffffffffffffd6bd7cf7dfdf7fffffffffffffffffff7fffffeffffffffd7ffffdffffffd7fffffef
  | 83 => 0xfffffffffffffffefdfbf0000003fdbff5fedff3c00000104041003fffffffffffffffbc7ef3f78fdeff6fe17fb7f09ff6fe17fedf8c5fffffffffffffffef1fbcfde3c7bfdbf85fedfc27fdbf85fe27e117fffffffffffffffbc7ef3d78fdeff6fe17fb7f09fa6fe17f6df8c5
  | 84 => 0xfffffffffffffffefdfbffdfbc7bfdbff5fedff3ffdbff5fe27f917fffffffffffffffbf7effd7cfdfff6ffd7fb7fcffa6ff17f6dfde7fffffffffffffffefdfbffdfbf7ffdbff5fedff3ffdbff5ffb7ff9ffffffffffffffffbf7efdd3cfdfff6ffd7fb7fcf5a65f15f6d7de7
  | 85 => 0xfffffffffffffffff1ffcffe3ffbffff85ffffc67ffff85ffffe337ffffffffffffffffc7ff3df8ffeffffe17ffff19faffe17f7ff8cdfffffffffffffffefdfbffdfbf7ffdbff5fedff3ffdbff5ffb7ff9ffffffffffffffffbf7efff7efdfff6ffd7fb7fcfff6ffd7fedffe7
  | 86 => 0xffffffffffffffffffffcffffffbffffffffffce7ffffffffffeb77ffffffffffffffffd7ff7ffaffeffffed7ffff5bffffed7ffffecdfffffffffffffffff1ffcffe3ffbffff85ffffc67ffff85ffffe337ffffffffffffffffc7ff3ff8ffeffffe17ffff19ffffe17ffff8cd
  | 87 => 0xffffffffffffffff51fd4fea3fabffd385ffe9c47ffd385fff8a327fffffffffffffffccff33f99fe6fff1c3fff8e39fff1c3fffe189dffffffffffffffff01fc0fe03f83ffc101ffe0843ffc101fff80223fffffffffffffffc00003f80000fff0400000000fff04020800000
  | 88 => 0xffffffffffffffff49fd2fe93fe7ffd1c1ffe8e53ffd1c1fff987abfffffffffffffffcaff2bf95ff5fff152fff8abcfff152fffe51beffffffffffffffff09fc2fe13fc7ffc141ffe0a53ffc141fff906abfffffffffffffffe17f87fc2fe0fffa4c7ffd252fffa4c7fff8688
  | 89 => 0xffffffffffffffff7b992fef7367ffd7cfce48e93ffd7cfe79187cbfffffffffffffffded52bfbdab5fff5f3dac88bcfff5f3f5d2513effffffffffffffff79fdefef3fffffd7c5ffebe77ffd7c5fff9e7bffffffffffffffffdc7f73fb8ffefff5e17ffaf19fff5e17ffe78cd
  | 90 => 0xffffffffffffffff8dfe37613fc7ffe971fff4b596bc1417dfd16abfffffffffffffffe37f8c000000fffa5c7ffd2d600000041010400ffffffffffffffff8cec2ff1bfc7ffe970b5e0a53ffe970fbfb0eabfffffffffffffffdeff7bfbdffffff5f3fffafbdfff5f3fffe79ff
  | 91 => 0xffffffffffffffffaffebff5ffd7ffed7bfff6bfbffed7bffff5efbfffffffffffffffe37f8ffc6ff1fffa5c7ffd2d6fffa5c7fffc7aaffffffffffffffff8dfe3ff1bf83ffe971fff4b5bffe971fffe1a23fffffffffffffffe37f8ff84ff1fffa5c7ffd2d6fff0507fff45aa
  | 92 => 0xffffffffffffffffae882ff5f347ffed7a8440a93ffed7ae3930ecbfffffffffffffffe97fa7fd2ff4fffb4c7ffda5afffb4c7fffd68cffffffffffffffffa1fe8ff43fd3ffed01fff6863ffed01ffff4233fffffffffffffffe87fa3f90ff4fffb407ffda18fff1407fff508c
  | 93 => 0xffffffffffffffffaffc0ff5ff83ffed7bffe08c3ffed7bfffa0a63fffffffffffffffebe68ffd7cd1fffb5ef3952e6fffb5ef9e5c7b2ffffffffffffffffaf9a3ff5f347ffed7bce54b9bffed7be7971ecbfffffffffffffffebbb2bfd7ff5fffb5ead78abcfffb5ebefed3be
  | 94 => 0xffffffffffffffffaffe3ff5ffc7ffed7bfff4bdbffed7bffff1eebfffffffffffffffebff8ffd7ff1fffb5efffd2f6fffb5effffc7baffffffffffffffffaffe3ff5ffc7ffed7bfff4bdbffed7bffff1eebfffffffffffffffebff0bfd7ff1fffb5efff82b4fffb5efffec3ba
  | 95 => 0xffffffffffffffffaffebff5ff83ffed7bfff6bfbffed7bfffe1a63fffffffffffffffebffaffd7000fffb5efffdafefffb5ee1818610ffffffffffffffffaffebfe57fd7ffed7bfff6bfbffc54bfffd56fbfffffffffffffffebffadd95ff5fffb5efffdafe5af152df7f55be
  | 96 => 0xfffffffffffffffffffdcffffffbffffffffebce7fffffffffbeb77fffffffffffffffff7fffffeffffffffd7ffffdffffffd7fffffefffffffffffffffffcdff3ff9bfe7fff9f1fffcf5bfff9f1ffff9fabfffffffffffffffebffaffd7ff5fffb5efffdafefffb5effffd7be
  | 97 => 0xffffffffffffffffc5ff1ff8bfe3fff9b1fffcd4bfff9b1ffff9b23ffffffffffffffff07fc3fe0ff8fffe607fff310fffe607fffe0c8ffffffffffffffffc1ff0ff83f83fff981fffcc43fff981fffe0223ffffffffffffffff07fc3fa0ff8fffe607fff310fff4607fff60c8
  | 98 => 0xffffffffffffffffcdff3fe93fe7fff9f1fffcf5bffd1c1fffd97abffffffffffffffff37fcdda4ff9fffe7c7fff3d65af4705f7f65eaffffffffffffffffcd563ff9aac7fff9f16b3435bfff9f1d74f1cabffffffffffffffff33b4bfe6ff9fffe7c2d7a394fffe7c3efee3ea
  | 99 => 0xffffffffffffffffefff3ffdffe7fffdfbfffcfdbfffdfbffff9febffffffffffffffff37fcffe6ff9fffe7c7fff3d6fffe7c7fffe7eaffffffffffffffffcdff3ff9bf83fff9f1fffcf5bfff9f1fffe1a23ffffffffffffffff37fcffe6000fffe7c7fff3d6fffe7c61818600
  | 100 => 0xfffffffffffffffffdfff0000003fffff5fffff7c00000104041003ffffffffffffffffe7ffbffcffffffff17ffff9dfffff17ffff9effffffffffffffffff5ffdffebffbffffb5ffffd6fffffb5fffffb37ffffffffffffffffc7ff3ff8ffeffffe17ffff19ffffe17ffff8cd
  | 101 => 0xffffffffffffffffffffcffffffbffffffffffce7ffffffffffeb77fffffffffffffffff7fffffeffffffffd7ffffdffffffd7fffffeffffffffffffffffffdffffef3ffffffff5fffff7fffd7c5fffdf7bffffffffffffffffff7ffddbcffffffffd7ffffdf5af5f15f7f7def
  | 102 => 0xfffffffffffffffffea94fffd52bfffffe94c9c87fffffeaab2ab47fffffffffffffffff9933fff326ffffff8c68c39ffffffa69a9a1dfffffffffffffffffe000fffc003fffffe0000083fffffe82020843ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 103 => 0xfffffffffffffffffe44afffead7fffffe21222f3fffffed34b4cfbfffffffffffffffff800bfff891ffffff80000a4ffffffb0c0c332ffffffffffffffffff121fffc003ffffff4a1418bffffff86061843fffffffffffffffffaa53fff54affffffa532721ffffffaaacaad1
  | 104 => 0xfffffffffffffffffee1effffe7ffffffeb08b6b7fffffefb23eddffffffffffffffffffb873ffff1effffffac22d29ffffffbe88fa55fffffffffffffffffe892ffff367fffffe8448e93fffffee3938fcbfffffffffffffffffa20bfffcd1ffffffa1102a4ffffffb8e4c3b2
  | 105 => 0xffffffffffffffffff123fffc003ffffff4a1439bffffff86061843fffffffffffffffffbb7bffffffffffffad7afbdffffffbefefbfffffffffffffffffffeed2fffffe7fffffeb5e8ed3fffffefbfb8febfffffffffffffffffbb0bfffff1ffffffad782b4ffffffbefec3ba
  | 106 => 0xffffffffffffffffff563fffc003ffffff6b343dbffffff86061843fffffffffffffffffd5affffab5ffffffdacd8fefffffff5d3d73effffffffffffffffff123fffe247ffffff4a1439bffffffc7071ccbfffffffffffffffffc48ffff891ffffffd2850e6fffffff1c1c732
  | 107 => 0xffffffffffffffffff9b3ffff367ffffffce5cf9bffffffe7979fcbfffffffffffffffffd5affffab5ffffffdacd8fefffffff5d3d73effffffffffffffffff56bfffead7ffffff6b363fbffffffd74f5cfbfffffffffffffffffd5addbdab5ffffffdacd8fe5af5f3d553553e
  | 108 => 0xffffffffffffffffff9a3ffff347ffffffce54b9bffffffe7971ecbfffffffffffffffffe68ffff000fffffff3952e6ffffffe1818610fffffffffffffffffffe3fffc003fffffffff4bdbffffff86061843ffffffffffffffffffcfffff000fffffffea7defffffffe1818610
  | 109 => 0xffffffffffffffffff9b3fffd123ffffffce5cf9bffffffa6969b43fffffffffffffffffe6cffff000fffffff3973e6ffffffe1818610ffffffffffffffffff9b376f7367ffffffce5cf996bd7cf659597cbfffffffffffffffffe68ffffcd1fffffff3952e6fffffff9e5c7b2
  | 110 => 0xffffffffffffffffffe3cffffc7bfffffff09f4a7fffffffa27e957fffffffffffffffffe6cffffcd9fffffff3973e6fffffff9e5e7f2ffffffffffffffffff9b3ffff367ffffffce5cf9bffffffe7979fcbfffffffffffffffffe6cffff891fffffff3973e6fffffff1c1c732
  | 111 => 0xfffffffffffffffffff3fffffe7ffffffffa9f7bfffffffff27fddfffffffffffffffffffcffffff9ffffffffea7defffffffffc9ff77fffffffffffffffffff3ffffc003fffffffa9f7bfffffff86061843ffffffffffffffffffcf7ffff1efffffffea7d6bffffffff89fe55
  | 112 => 0xfffffffffffffffffffe3fffc003fffffffff4bdbffffff86061843fffffffffffffffffff03ffffe0fffffffff8230fffffffffe8298fffffffffffffffffffbffffc003fffffffedffbfffffff86061843ffffffffffffffffffdfffff000fffffffeefdffffffffe1818610
  | 113 => 0xfffffffffffffffffffff0000003ffffffffffffc00000104041003ffffffffffffffffffffffff000fffffffffffffffffffe1818610ffffffffffffffffffff3fffffe7fffffffffcfdbffffffffff9febfffffffffffffffffff8ffffff1fffffffffd2f6ffffffffffc7ba
  | 114 => 0xfffffffffffffffffffff0012247ffffffffffffc0000414505148bffffffffffffffffffffddb976efffffffffffff5af5e3cf3f3cddfffffffffffffffffffff54a152bffffffffffffd2993852cb4b307ffffffffffffffffffffcc99326fffffffffffff18d183c71b1c1d
  | 115 => 0xfffffffffffffffffffff70e3c7bffffffffffffd6116857c25f117ffffffffffffffffffffd9b5efdfffffffffffff52b572dd7775fefffffffffffffffffffff4493367ffffffffffffd0891c16595978bffffffffffffffffffffc895ab5fffffffffffff109112d553553e
  | 116 => 0xfffffffffffffffffffff7693fe7ffffffffffffd6bd1c17dfd97abffffffffffffffffffffdd95ff5fffffffffffff5af152df7f55befffffffffffffffffffff7613fc7ffffffffffffd6bc1417dfd16abffffffffffffffffffffdc3cf9ffffffffffffff5845b15f497d67
  | 117 => 0xfffffffffffffffffffff76f7fffffffffffffffd6bd7cf7dfdf7ffffffffffffffffffffffddbdfe0fffffffffffff5af5f3df7f0498fffffffffffffffffffff76f7367ffffffffffffd6bd7cf659597cbffffffffffffffffffffddbdab5fffffffffffff5af5f3d553553e
  | 118 => 0xfffffffffffffffffffffefdf367fffffffffffffdefdfbe7979fcbfffffffffffffffffffff346cc0fffffffffffffe72a5c79e58680fffffffffffffffffffffab5ead7ffffffffffffed66c7bd74f5cfbffffffffffffffffffffead7891fffffffffffffb59b1ef1c1c732
  | 119 => 0xfffffffffffffffffffffcd9b367fffffffffffff9cb9f1e7979f8bfffffffffffffffffffff366cd9fffffffffffffe72e7c79e5e7e2fffffffffffffffffffffff5ff83fffffffffffffffed7bfffe1a63fffffffffffffffffffffc50f00ffffffffffffff84b007f098400
  | 120 => 0xfffffffffffffffffffffffff367fffffffffffffffffffe7979fcbffffffffffffffffffffffff54afffffffffffffffffffebadaed1ffffffffffffffffffffffffc003fffffffffffffffffff86061843fffffffffffffffffffffc78f1effffffffffffff84fa17f09fc45
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x3916e563
  | 3, 0 => 0xa0b55105b4722c50e564f0d6cca5b4acb90f65b4f0b556a5b48a39114564f0bc9005b4ccd75429e4722ed0e494e3e653e454d85753c454ccd753c974f0d05245b4e3e41406a4db5753c454c1b916e5b4abb90f65b4a8b51005b4722c50e514e3e41726a4d3d753c454
  | 4, 0 => 0xdce41e88b2daf1f3296231156bae45b2c4b6bc7682c4ea5b5db4521ea62dadae28e44116d7c35b7222cb6b909cb91145b5ccc5212a62daee6b2e44596d6bae459a2cb6b39722ed0e5b5f0d05a0652dae41c8b14396d7014172220b6b7d8a390fe5b5aebd162872daf1f32a6231157af99aea788aba7ae9948c455cbc51c88a2dae66bb3187aa577590712e0b6b798a391165b58a401c87b2dae6642e44413178f998a29c8abc7ccdb93c455b23916c762daee6c8e45c16d7756479a2cb6b99aecc612aa5
  | 4, 1 => 0xe3bd1868b2dae66bb2d87aa978f5d8a2e4d4ae2459649e465c850dc87b2dad766ee43d16d7335d6e2788ab907a21cec5b5ccd5a12652dae6636e44415178f903519c9cbc2a8b51165b5d6575c8b12daeeac8e25c16d7335d4b9948cbc7c81d8d44e5ddb91104f262e0dc8b14396d79f99aea788ab147221cec565f0d01c88b2bac520cd03a96d76d5d329188ab99aea6cca455e3e663e652a2b910e762792578f99c82788ab587221cec5b5e7666ba9e22af1f329e229117c2e44593c94bc7cca789e455
  | 4, 2 => 0xdcd5dc88b2daf1de8bb5c16d72143721e8b6b5d8a3bcf65b5ccd76129e2dadd628e43816d78f5d8a280d4be1e13c9165b5e3e66c89e22af8733903513978f99aea608eb5da1390fc5b5d8c521ea62daee6c8f44596d7336e8a43d52b147230d0e5b5e3e66a8a6262dda28e23816d7336b8a43d54b5d722dd625b5ccdba2909552f87335d4f11577390722e0b6bc7ccd74d44d5e3b4160762daeeb20f34596d628e45ea2cb6b5d9bb91025b5aebd16c762daee6baf45c16d6c8e458a1cb6b147122cb2545
  | 4, 3 => 0x3c380722d4b6bc7789d8ea5b5d3c521ea62dadddc8b14396d785517122cb6bc78a244fa5b57221cec51232e66ba9e4d1156bb377220cb6b647a21cec5b5ccc521ea8532eeabaf35c16d78f99c12788ab5d9a390f65b5e3b9186b82daf869c803296d6bb3d7222cb6bc7d15753c4558a409c87b2dae66ba9e311157335843994b6be1a0b91805b5
  | 5, 0 => 0x9cb910e762d93db8f99b71948c456edd7628fe55a2db515d97391165b6dc57628ef4596db7514712e9165b6e3d7628fe569ddb535d8a391528b68a39176873b16db6b5d6ba2cb6466e3cc5c8bb4596db775d8db91105b6e3e663c652d91580114722ed0e5b5dcd7628e45c16db335da8b51165b6f0d05c88b2d93dabb147122cb6076dd57628f34596db8f99aea64ca456aeb916c762d919b32e44413c8c3c6d9d7628d54596db735d722e0b6466dd61628e24596db339498b91165b6cce4236e44416db755d79a2cb6466ccd76630f3216db4f6e8a355165b6dd57628e2648f1b5f5d8a24d165b6
  | 5, 1 => 0xe3d2dc8ae4596dabb4172389165b6e3d75c8b24596db73848a391165b6aed05c88b4416db21147122cb6596d9576a2d54596db21397221cec5b6dd575c4af4596dabb409f391165b6ccd5a12e44596db6d5d8bb91165b6e7c51c8bb4596db8f90aa1a8ce5b6dd57628d44596dbc3768a390e05b68a340ec753916db335d96c3cca5b6ccd76a0d54596db335d98b9154876ded75c88b2d91db335d8a3bd50656dcdb228e44596db9ee45da2cb6466e3e66dd1455115b335d98b91528b6e3e42a8763516db331472220a83c68a389165b2c93db739089391165b6db575c88b2d91db335d8a3b0ca5b6
  | 5, 2 => 0xdd451c48b2d951b75907122cb6466ccdba29093296db8f99aec3d54476aec51c87b3816db876e98b91165b6dd5769ce24596dbb914722ed165b6e3e6628ef5316db735da1b90d85b6ccc51c8a44596db73648a391165b690c51c8873b16db755d78389165b6e164286e44416db4f5d8a3bcca5b6f0e66bb1435139b331487a99445b6ebe66ba6523115b336e96b91165b6dcd91c88b2d919b74e24596c9e466aec520ce43a96db331487aa0ca4f68a441c8bb4596dbc35d8d391165b6f0e66bb0f4f16db8f99b7451305b6dce4286e44596db8ee458a2c9e3c6ccd1e62e44596db755d8a434c85b6
  | 5, 3 => 0xdb451c8a64596db516e8a391165b6aed01c88b3d16da28d0421d8ea5b6dd57628e254a2db335d72271165b6b7451c8a8459d9bc35d7222cb64a6dcd765ce44596db755d98b89165b6dcd76a8cc4596db336c8a391508b6e3e66ba9e2d915b7390aa391165b6ccd76630f54195b595d721d8b6466dd57628ee4596db6d6e8a43cca5b6aeccdc8873b16db8f99ae9948e456aece228e44596db0d147221cec5b6d4576290f3296db8f5c8a420ca5b6d3c521e652d93db8f6e722c5165b6f0d7668e43e16db33618a391508b6bdc51c88b3d16db715d8a391923c6ccdae290f3296db738e8a341165b6
  | 5, 4 => 0xccdba28df5522db8f99aea78843c6e3e64ca4f23115b4f6e98b91165b6f0e66baf24596db8f99aebf9164d6aeb91628b4396dac8e4439d8b6466b74520ce44596dabb147eb8916596c84520ee44596db6d5d9bb91165b6e3e66bb513516dabb3c98b91165b6e3e66630f5316dabb317222cf45b6dd60228e23816db755da9b2d165b6ccc51c8a64396db4f5d98c3cca5b6e3e6628e453131b7d5d96b91165b68a41dc88b2d93dabae4459ecb6466b6451c8873b16db336e98b91508b6ccc521ea33296dabae46fac5165b6e3b9176b82d919bbae45da2cb6466c8449c8873b16db4f618a391165b6
  | 5, 5 => 0xaec51f6e455a2db331487b714c5b6e6451c8bb4596dabb1470aad165b6f0d75c8b44596dbc398a0391165b6ccd765ce45422db3314722ed0e5b6dd48628e24596db735da6391165b6aec51c8763996db331480a1cca5b6e3e6628652a115b8f99ad391165b6e3e67206523115abb1487b90f65b6dcd76290f3296db1d146821cec5b6dcdc628e44596dbc35d8cb91165b6e7666ba6523115b8f99329188a446e76663ce44596db9b5d8a3f9568b6cce565ae44596db3390aa22cc85b6e3e4228fe55a2db335daa50cc85b6e3d75c8b03b16db335d9db91165b6b2451c8873b16dbc399c8550d45b6
  | 5, 6 => 0xcce4229093296db6d1487994b64f6cce5a5ae44596db8f54662ed165b6dcc5204e44596db335d8a3ecca456e7e66ba6523115b3314722a116506aecfdc88b3d96db335d9bb91105b6aecb5c88b3b16db755d8a389705b6dcd7628d54596db73147222cb6066e3e65c8a6230f1abae24596cb2466dd575c4b82d919b755d8a24d165b6ccc5212652d93db75868a389165b6e3e66bb3155115b735d8a3bd165b6ebe66dd1487aa9b7390a9391165b6ccd769c873296dabb2e7221cec5b6dcdba28e44596dabb546621cec5b6c8551c8873b16db774372220b64f6cccb5c88b2d93dbaf14681d8ea5b6
  | 5, 7 => 0xdd591c48b2d919b4f6d8a391165b6ddd7686e43216db6d5d98c3cca5b6b5c51c88b3b16db335d96b91548b6ccd7628a832915ae3147221cec5b6aeb9162873b16db7590a1b89165b6dd5a228e24593db3390a1b90c85b600575c8b14396d73331722a1164f6d3c51c88b2d941bc31468200ca5b6ccd7663093296dbc3998a43d4c5b68a39176872d93db695d8a351165b6ccd75b86523115b8f99b743d3c5b6e3c51c8bb3e96db75208a389165b6dd64224e24596db735d9a391165b6ccd76290f5518db335d6fa79165b6f0c51c8be4596db335da8b89165b6e4451c8bb4596db8f99aecc5305b6
  | 5, 8 => 0xe3e66a9435316db336d8a391528b6d3d7628652d915b6d5da8b91165b6db5ba62e44596dadd147221cec5b6e3e6682d03296db8d9698b91165b6ccd7692e44591db515d98b91165b6cce5a62e45422db4f317222cb64f6f0d75c88b2d92dabb31722a116766aecddc8763916db336b98b91165b6ccd76290955195b335d8a3bd8c656e05766ee44596db8f9987a98b6466e3d19c8bb4596dbaf99aec3d3c5b6aec51c8b14396db755da1b88d85b6ded76630f3296db75648a389165b6e3c51c8bc4596dafb14721d8de5b6aec5216763196dabae458a1cb6466e0d76a2e44596da28e4702ed165b6
  | 5, 9 => 0xccd7662df5522db735d7a22cb6466e3cdda0763a96daed5d8a389165b6aecd1c8873b16dabb3183391165b6dae4228d74596db8f99aebdd164d6cccc5c8a34596db515d8a391548b6d3e5a62e44596daeee4439d8b6466ccd766ce44596dabb14721ecb63c6d3d7660e44596dbc399ae9948c456aec1dc88b2d919b336b8a391548b6e3e65c89e278f1a28e4439d8b6066ccd76290f54995b1f5d8a391165b6dcc5200e44596db755d89b89165b6dac51ae8b2d93db3390aa3f1165b6ccdba290f3216dbb1788a391165b6dd63628cf4596db8f998a298b6456dedba62e44596daf5147222cf65b6
  | 5, 10 => 0xf0dee80e44596db896b8a391165b6cce4286df3296db8f99aec7cca466aecddc8843b16db335d72275165b6ccc521ea63116db8f99aec513c456e3e65c88b27929a28e46faed165b6d9576a2e44596db8f99aea788c456e3e66baef4f16db876e8a43cca5b6ccd762ee45422db73147222cb6546dce41c88b2d919b75147ab89165b6ccd7660e454a2dabb1471311165b6f0d7629083296da28e45da2d125b6ccd76a0e44596db735da7391165b6aec5214e43d96d801c7ccd753c455dcd7628f44596db336e8a39154876d8c51c8a64596db735d8a428ca5b6ccd75c8a84591db336e8a391528b6
  | 5, 11 => 0xccc51c88827931b7d5d98b91165b6ccd7612652d919acf5d8a389165b6db451c88b2d941aeb5d8a391165b6f0e4280e44596db8f998a258b6456de5762ae44596db33146821cea5b6d6451c8762d93da28e45faed165b68a391768b4396dbc390a1b90f85b6dd5c628e24596db8f1488a45165b6e3e66bae44f115a28dc681d8ea5b6d3d762ee44596dbaf99aebc9165b6ccd5242e24596db21427221cec5b6ebe66bb3187aa9bc34172341165b6dcd7662e44596db8f9987a78b64f6dd5b628e24596db575d9bb91165b6f0d01c88b2d93db8f99b21948c456eed2e28e44596db4f5d7222cb6476
  | 5, 12 => 0xdd451c48b2d819b3314722a14c8b6ccc5212ff3296db336b7222cb6466e3e8aba6523115b6d317222cb64f6d45b228e44596db755d8a388d25b6aebd10e762d919b335d329888c456aec51c8873b96db8f99c847cca5b6dd57660e24596db8f5d8a1a8ce4e68a391167b2d93db335d722790e5b6aec51c8ab4396db8f5d8a1d8d44e6dd5ba28e24596db7590a1b91105b68a405c8873b16db8f99a039116576aed01c8e24596db59908a390ec5b6aed01c88b4416db755d8b389165b6dfd765ee44596db755da6b89165b6ccdba290f54195abb1483a2cca5b6dd58228e24596db73808a390e05b6
  | 5, 13 => 0xf0b91165927919b73218a391165b6e3bd1768b2d919abb42721d8d65b6ccdba28d55422db8590aa389165b6aec9228e24596db835da8b55165b6cce42a8873296db755d9a389165b6aec51c8bb4396db755d9338916466c557628e44116da28e4439d8b6546e3e66290f55141b755d8a3f516416ccc51c8a54596db20e4439d8b6466c8451c88b3d96dadd147222cf45b6aed0e28e43d96dbc35da0b90ca5b6db57628652d915b7590a9b89165b6d3dba290f3296dabb238a389165b6decc5c88b2d93dabb4e7221cec5b6cce423ae24596dabb147a21cec5b6ccc51bea64596dbc35d722d5165b6
  | 5, 14 => 0xebe66290f5316db73868a391165b6ccd0e42e44416db8ed03b1d4b6466ec57674e44596dae1147221cec5b6f0c51c88b2c951b8ee461a2cb6466e3b91768b230f1b335d8a25cca5b6e6c51c8bb4596db8f5d722c4ea5b6db576a2d54596dabb317221cec5b6d4d76290f3216db7b9698b91165b6e3e66ba9e32915b2f147221cec5b6db65a62e44596db4f1472299165b6ed451c8bb4596db8f147a2ed165b6db57660e44596db331468220ea5b6
  | 6, 0 => 0xccd7628e446a2cb6fb9aec51c8ca4596df331484b91165b27bf5f335d9bb91165b7ccd76a9147e22cb6f99aecc5c8df4596df33618a39116622dbeeabb147122cb64f7dae66bae44596c8cf9998b91b88b2d93df8f99aeb91165b25bf1f33548a299165b7e3e662ee44596c9efc7ccd7652e44596debb14723310e762dbe66bb1472389923c7e3e66bb1c6aa2cb6f99aec51dae44596df8f99aec50ca5b10beeabb1472220b63c7e3e66bb14551948afc7ccda628e44596dfc35d7222cb65a233e66bb1487994c65b7ccd7628e454a2cc8f99aec51de843296dfc3bbaec51c8c91e3e66bb147222cb6307e3e66bb517f22cb6fd7ccd7680e44596df8f997222cb64f23bf1f33317222cb6557
  | 6, 1 => 0xe666721147232478fe1ccc51c88b2d941f8f9bb0451c88b2dbd7662e46e22cec5b7c757628e4439d8b6fc7ccdba28ef3296df9b99aec515a652dbf1ebb177222cec5b7b7451c88b3b188b6e00dcd75c88b2d919b33908a425c88b2dbf1ebb147f22cee427dd642bb147122cb6fc7ce57628e43516df8f1472331768b2dbe66bb146821cca5b700575c8873b16c10dbbbf57628e44596df9b99aec5dc88b2dbe66bb1477b79165b7ccd765ae445994b6fc7cce59c88b2d91df8f9990c521e652dbe66bb3187994c45b7e3d7628fe55a2c84f5d7222d0e762d919f8f99aecc5c86a2dbf1ebae4459d8b6477e3e66bb144c194b6f99b7451c88b3196dc015d8a21cec5b06b666bb146e194b6457
  | 6, 2 => 0x6ea28e24596c9edcdd0c51c88b2d93df9b5d8a3f91676213f1f21147f22cec427dcd7628e44596c8cf5d8a3910e762d869faf5d8a390ec752dbf86bb1472311165b7dd57628e264a2cb6fc7d057628d54596dc01c7722ed165b0436e6bb147222cb6187ccc51c8a65122cb6f99aec51beda4596df335d8a43916642dbe66bb51a7b55165b7ccd76a2dc6aa2cb6fc7ccd75de8b23109fc3997222c9e461e3e6628df45994b64f7aec51c8873b16c10f99b74c5c88b3116dfa199aeb91165b23bf3733908a3f916427cce5b27317222cb6fe1e157628fe45909f335d98b9116872db8038f145da2cb60d6e3e6ebb167222cb6f99aec51c8d44596dfc376aec51c88b2dbe672d3172371165b7
  | 6, 3 => 0xccd76290a7218cb6f99aec51c8883896df8f14722ed165b043f5f335d8a3bcca5b7ccdae28e445994b6fc7ccd75aa8b2d935fc39998b91165b27bf8628e4459f0b64f7dd57628e245990b6fc7d0d76290f3296df8f99aec520a652dbe6721146fa2cca5b7ccd7687146f994b6f99aed45aad24596dfc37b8a391167c2dbf1f32e44596ca0467e3e66dd147f22c84fb9aec51c88b3196df8f99aeb91548b23bf1f33618a43cca5b7ccb91c48b2d93c8cf99aecc6590f3296df8f99aec5210652dbd7628e4439d8b60d7f071e28e45da2cb6fbaaec521ae24596df32e445a20b64f233f87335d87994b6467f0d7628e44596c74e008a391b8bb4596db331486391165b27be66bb1486b90c85b7
  | 6, 4 => 0xaed0a28e4439d8b6fbaaec51c48b3816df336e98b9116842dbeeebb1486391165b7ccdba632c7222cb6f99aeb91b88b2d91df9d998a391165b223e66bb1472321103c7e3c51c8bb4596c1afc7aeb9116772d919f33218a391be8b2dbf877f5d98b91165b7f0e66dce44596c8cfc7c8c59c88b3b16df8f99bdd01c88b2dbf1f335d94391165b7e3e7abb1487994b6f9baec51c8df4596dfc7a1aec51fc8b213f87335d8a194b6457ccd7628e4351a0b6fa8aec51c88b3296debb146fa2cec652dbe67211486391165b7006eb21147122cb6dcdd0e4228e44596dc01e1aed01c88b2db75f375d7222cb6467e157628e24596c84fc7aeb91568b2d919f335d8a21cca5b213f86bb147222cb6397
  | 6, 5 => 0xf0d9ebb147222cb6fc7ccd7629043296df155d8a39116762dbf3332e44593c8c3c7f0e672d317222cb6fc7ccd0e28e45316dfc3a9aecc5c88b2dbf87335d6aa2cb6467e3e66dd3187994b6fa1aec51c68b2d909f8fa1aec51de8b2dbe66bb1772371165b7dd451c8e24596c9ef99aec51dce44596df8f99aed11c88b2dbe66dd147221cca5b7dd57628e463a2cb6fba8a39116882d93dfc35da0451c88b2dbf1ebb3a7222cee5b7ebe66290f3296c9efc7d0dba28e44596dfc35da0391167c2dbf1f33618a3bd165b7ccd7662df45994b6fc7cdd7628e43516dfc3908a391167c2dbf86bb438a390f85b7e3e66c314722b4b6f99aec51c8de648f1f335d8a25116882dbf1f33407222cb64f7
  | 6, 6 => 0xdd64228e47122cb6fc78a391768b2d855fc399aeb91164622b803bb14722ed165b6ddd7628fc7222cb6fbac8451c88b4416df755da1c51c8882dbe66bb1471345165b7ebe67211487994b6fe1dd5762ce44596df33218a39116872dbf86bb1472200ca5b7e3e86bb146aa2cb6f99aec51c8e254a2dfc399aed45aa8b2dbeeabb147122cb60e7f0eeac1147222cb6f99aec51c8a945a21f8f147229916762dbf5f335da0b91165b7e5e66c3147222cb6fc7cf57628ef4596df335d98b91c48b2dbd7628e47122cf85b7e3e66ba652d9188af99aec51c8d34596df33908a3f1c88b2dbe66bb317222d105b7ccc51c8873b16c9ef5d8a39116883e16dfc3c2aec512a8b2dbf1f3d6e8a391165b7
  | 6, 7 => 0xaec51c8873b16c8cfc7ccdba62d54596dfc35d8a421c88b2dbe6628e445988b6507006e6bb147222c4cd99b6451c8df4596dc01baaeb89165b04375f335d7222cb4467dd576a7147122cb6fb9aec5214e44596df8f99aec5dfc8b213f87755d8a355165b7ebe66bb3187994b6f99aec7628e24596df8f5d9bb9116762dbe6628df6ba2cb64f7dd602bb147122cb6f99aeb9116642d919f8f99b7451548b213f1f331481b91165b7e157628e44416c78fcbcf57628e44596df8f99aec7e28652db802bae4439d8b6466e3e6662e45322cb6fc7ccd7628e41e0c9c015d8a391167b2db666bb146faa916657dd57628e24596c4cfbaaec51c4cc4596dfc3bab7451c88b2dbee6bb147222cb63c7
  | 6, 8 => 0xdcd7628e46822cb6f99b75aa62e44596df73147237d165b27bee6bb147222cca5b7e3e66bb4a7222c8efbaaec51c48b2d821f735d8a391165b023f1f335da8bdd165b7ebe66dd317222cb6fc7ccd862ee44596dfc399aec5dc88b2dbe86bb147222d0e5b7e3d7628ab45994b6fc7ccd74ca46210f1ebb147221cec632dbeef195d8a391165b7e3e66c3147232478f5d8a42dc8873b16dfc35d92451c88b2db803735d8a390b6186e1576a9147122cb6fc7ccd7682e43296debb1483b91be8b2dbf1f335d95b91165b7ccdba290f6e194b6f99aed5228873296df33147222cc65b27b8038ee45da2cb6466ebdba28e4459d8b6fe1ccd75c88b2d91df8f99cb4c5ac8b2dbeb3335d7222cb6467
  | 6, 9 => 0xf0eeabb147232478fc7cce4228ef3296df335d8dc51c8882dbee721147237d165b7ccdfabae44596c8cf9990c51c8e24596df33147222d085b283f2b33147222cb6237f0e6721147f22c84f9990c51c88b4416dc015d8a390ec5b0d371f3d5d8bb91165b7aec51c88b3b18cb6f9998b9116622d93df8fa1aec515a652dbf1f335d8a3bd92377ccc51c8dc5322cb6f99b6451c88b4396df8f5d8a3e1c88b2dbf1f3d5d8a391923c7e3c5222e45da2cb6fbaaec51c88b3216df33908a39116632db803755d8a22cb60e6e3c51c8bb4596c8cfc7cdb91165b27919f8fa1aec5dc88b2dbf5f335d8a43d54657e3e65c88b2c93c8cfbac6d7628e24596df8f998a3bcca5b27bf5f335da8b91165b7
  | 6, 10 => 0xaec51c8e245a00b6fbaaec9a28e24596dfaf99aeb911652233f86bb14721f0e05b7aec51c88b44200b6f99aec51c8ac4596df8f99aec61c88b2dbf86bb258a391165b7ccd7628fe7122c84fc7d2451c88b2d941f335d9bb91b88b2dbf1f331487994b6507ccd7628fe45a2084f99aec25c88b2d919f33147122cb64f213f1ebb14779d8ca5b7f0d7628fa7222cb6e00f0d7682e44596db335d98b9116632dbf5f336e8a391548b7e3d766ee43b1d4b6fbaaec51c4cb4596df335d8a3911c852dbf87775d8a3f916427aec51c8ab45a10b6f99aec51c88b3c96df8f99c8d55c88b2dbf37435d8a3f916427e3e66dd14722a878fc7d0e4228fe45909f8f99aeca9c88b2dbe66bb1432988b6457
  | 6, 11 => 0xccd7628e44622cb6fe1e1576290f3296df738baec51c88b2dbf1e9714722ed165b7ddd7628e24596c84f99aec51c8aa4598df335d8a255268b2dbf1f32e44596c46227e3d76a9143519cb6fbabf57628e44596df335d97391be8b2dbf33335d8bb91165b7cccc5c88b4216c9ef9998cb1c88b2d93df335d8a391268b2dbf87336e8a43cca5b7cce4228e24596c84fbab457628e24596dfc35da0c51c88b2dbf8628e44596cb24f7e3d76a9143b1a8b6fc7ccdbaa28b3296df335d8a355a88b2db802bb147122cb6596cce5a62e445988b6fe1cce462ce44596df735d8a449c88b2dbe66bb1472321163b7006e628e44596c08dc7ccd7662ef3296df335d8a3a1c88b2dbd7662e4459d8c45b7
  | 6, 12 => 0xe3e66bb1687994b6f5d98cb1c88b3b16df8f99b743cca5b233f8774e44596c9e467e3e66bb277222cb6fdbaec51c8ab4596debb147222cb62f173f1f33608a43cca5b7ccd7618e44596c8ce00dd575c48b2d919b9ba1aeb91165b233f1ebb14722b4ee5b7aec51c8dc3b1d4b6fcdccd8628e44596df8f99aecc5fc8b213f87331472299165b7ccd7628fe45a1884fb9aed0e28e44596df8f99aec521eaa1bbf1f435d8a3f95a8b7f0ebebb144aa2cb6fd2ccd75c88b29119c015d8a3910e7613371e28e45da2cb63c7ccd75be8b3296c8cfe1c8451c88b2d965f8f9998c3cca5b27bf1e28e45da45165b7ccc5212ff7222cb6f99aec51c88b3996df855d8a3918e8b2dbe6628e443994b64f7
  | 6, 13 => 0x71e28e45da2c4cdd7ccc51c88b2d941f755d8a389165b0c38036f5d8a390b6186aec51c8d0439d8b6fcdcf57628e44596df335d8a395c88b2dbd7628e4439d8ca5b7ccd75c88b3116c8efe1aeb91167c2d919f8f99aec51ee8b1f3e66db147222cc85b7f0eeebb144aa2cb6f5d8a3910e762d811ebb1472389165b2cbee6bb147222cd85b7aec51c88b4416cb2fc7ccd7634e44596df8f99b74521eaa2dbe66bb2e7222d0e5b7e3e6723457222cb6f99cb4c5c88b4216df331472220b64f1e3e672d3196391165b7cce4228e443994b6fdde3c51c8bb4596df855da1c51c8882dbf1ebb1472309165b7ccd7628e4439d4b6fe1e15762ce44596df335d98cb5c88b2dbf8733908a255165b7
  | 6, 14 => 0xddd7628e44416c78fc7d1d75c88b2d91dfaf5d8a39116772dbf1f335d8a3f95a3770071f331487a98b6db9aec51c88b2d93df8f99aecc5c86e2dbe66a9147122cb64f7ebe66bb147222c2ee00e3c51c8bb2d861b515d8a391be8b2dbf1f336e8b391165b7ccd7662e443994b6f99aec5dc88b3116df755d8a3899e8b2dbe67211472220b63c7e3e86bb317222cb6fc7ccb914c8b2d919fb15d8a39116772dbf1f334898b91165b7ebd7628e455a2cb6f99aec5116642d909f435d8a39116862dbe66bb1487994c85b7e3e66dd143296c8ae008a391768b4216db335d8a3892a8b2dbf1f339698c3cca5b7f0e66bb377222cb6fc7ccd8662e44596df755d8a389165b233e67155d7222cb6467
  | 6, 15 => 0xe3c51c8bb5722cb6fe1e157628e43516df7390aec51c88b2dbe66bb14722a516657dae6628e44596c9efe1aec51c8c54596df335d7222d085b23bee6bb147222cb60f7ccd7658e44596c8efe1de5762ce44596dfc3baaecc5c88b2dbf5f33317222cb64f7aec51c88b3e1e8b6f99aecde6ae44596df8f9b90c51c88b2dbf1f331e7222cb6457ccdba28e445990b6fc7ccd762cd54596df8f99c3c59c88b2dbee6bb548a391165b70071e28e44596c2adc7b74c5c88b3b16df335d8a43dbe652dbeeabae47122cb6467ccc521edc3296c9efbaaeb9116882d919faf99aec3cca5b233f1f336e8a3bd165b7e3c51c8bb45994b6f99aec51aad34596df8f9eaecc5c88b2dbc51c8df459d8b64f7
  | 6, 16 => 0xdae6721147222cb6f99aec51dedf4596df8b8aaec51c88b2dbf4f4b5d8a391165b7ccd7628e4439f0b6fc7ccb90ca4f230f1f335d8a39110752dbe67195d7222cb6467e3e66e5167222cb6f7daec51c8873b16dfc35da0b9116802dbf1f335d87994b6477ccdba28e46fa2cb6f147222d0e762d93df8f908a390ec6a2dbf1f375d8a3f9164270057629077222cb6dc7cf57628e45522df335d8bb9116842dbf1f335d8e391165b7e3e66bb315522c84fd7ccdb9c88b2d919f8f99aeb91165b253ea2bb147222d0e5b7ebe66bb143296c8af5d8a3910e762d909f855d8a39116642dbd7629127221cec5b7ccd7660e445990b6e008a3910e762d811b335d8a391548732be4228e46fa2cec5b7
  | 6, 17 => 0xccd75c88b3196c8cf99aec5a2ae44596df8f99b7391165b23bf1f33928bb91165b7e3d75c8763a96c8cf99aecddc88b3916df21147222d0e762dbe66bb146fb55165b7dd57628e24596c78f99b6451c88b3196df8f14722ed165b213f5f339698b91165b7ccd76630f6e194b6fd7ccd75aa8b2d919c01c7aec51fcab45b787435d8a3f916427e3e66bb1787994b6f99b74521e653116df335d8a42d16632dbe66bb1472190b63c7aec51c8e24596cb4fe1ccd7628ef3296dfaf5d98b9116762db80228e45da2cb6006006e628e44596c9edc7ccdba28e43516debb147222d105b2d3f1f33228a391165b7e3e66290f72298b6fe1e157628e4648f1f8f908a390d4672dbe66bb147eb8916427
  | 6, 18 => 0xccd7628e4459a0b6fc7ccd762eef4596df335da8d3dc88b2dbf86bae445a00b6467e3e66c3147f22c84f99aed45c8dc4596df735d8a39116702dbf1f335da2b90da5b7e3e66baef3296c8ce00dd57628e245899bc3b4aec51aa8b2dbee6bae46fa2cb6467ccdba62e46e22cb6fc7ccdba2ee44596df8f99aec5dc8ad2dbe6628e45322cc45b70071f335d8a16c42de1ccc521e652d93df335daa45116642dbd7628e4439d8d85b70075e28e45da2cb6c00dce4228e44596db336e8a39116872dbf1f43218a391165b7ebe66bae4459188afe1ccd76a9143516df8f99aec51aa6a2db8038f99ae9948c456e3e66cae44596c8efc7ccb91165827919faf99aed45aa8b2dbdba28e46e22cec5b7
  | 6, 19 => 0xccdb628e47122cb6e00ccd765ae44596dba3998a391165b283f1f335d7222cb64d7dd57628e26822cb6f5d8a390ec753916df336d8a39116882dbeeabb147122cca5b7e3c51c88b3b96c9efd7ccd75c88b2d91df9799aec5dc88b2dbeeabb147122cb6047e3e7abb147f22c84f99aed45c8d24596df33908a3918e8b2dbf1e28e45da2cd85b7aec51c8873b16c9efc7aec51fce455a2df336e8a35516622dbe66871472220b64f7f0e67211487994b6fe1dd48628e44596df735d8a3919c8b2dbf5f335d98b91548b7ebe6e28e44596c9ee00dd57628e22d861b8f99aec65c88b2dbf1f335d98b91543c7e3c51c8ab4596c9efc7ccd76286523115f435d8a389165b213f1f335daab35165b7
  | 6, 20 => 0xe3e4228e4459dcb6fc7d1d7662e44596dc0199aec5212652db787335d98c3cca5b7e3e66bae44596c90fc7ccd76288b210b5f215d8a3910e762dbd7628e4439d8de5b7dcd7628e46622cb6f99aec521ee23296dfaf99aec5dc88b2dbe6628e45322d085b7dcd76a5147222cb6fd7cde4228e44596df8f147222cec5b283f36bb14722ad165b7e3e86c3147222cb6fc7c8451c8ab4596df335d8a3a5be8b2dbf1f335d721948c457ccd75c48b2d91884f5daa451c8873b16df771472389165b27bf87535d8a43cca5b7ddd7628e463a2cb6fbb8a39116882d93df9999aec51de652dbd7628e4439d8d65b7e3e6731407222cb6f99aec51d6e24596dfc3bbaec521e652dbf1f330f3296c9e467
  | 6, 21 => 0x6e6bae44596c10dceccd7628652d915f335d9bb9116842dbe66dd147222d105b7e3e6628652d91488f99aec59c8e24596df335d8a399c88b2dbf1ee75d8a391165b7e3d5228e45da2cb6f99aec59c88b4416dfc3a9b7451c88b2dbe66c11472389165b7e3e6628a64596c84f99aecb9c88b3196df8f998a43d4c652dbe66bb1485a1cca5b7f0eeedd147222cb6fb9c057628e44596dfc35d7222cb659233e66c1147222d105b7e3de228e4459dcb6e00dcd76288b2d835b8f9998b91165b283f1f33143296c9e457ccdf2bae44596c8cfd790c51c88b3b16df8ee4459d89e461e3e66bb1475391165b7e3e7ac3147222cb6fcdaec51c88b3b96dfc3bbb0451c88b2dbe66dd146fa2cca5b7
  | 6, 22 => 0xf0f0abb317222cb6f99aec51be652d8f1f8f99aecc61eaa2dbe66bb147222cb6347e3e66bb327222cb6f998a39116642d93df755d8a3f5c48b2dbe66bb3072389165b700666d7147222cb6de1ddd7628d54596df335d9839116882dbeeabb147122cb6427e3e6721143296c8afbaaec5224e24596df738eaec51c88b2dbf1e62e4459d8b64f7f0e66bb517222cb6fc7ccd762ee4648f1c01ba8a389165b02371f33488a391165b7e1575c8e24596c8cfe1ccdba62e44596dc01147221cec5b27b71f33968a43cca5b7e1575c88b4416c8cf99aeb910e652d919fbfc78a391768b2dbe66bb1473b91165b7dc57628e44596c78f99aec51c8874016df336e8a391c48b2dbf0abb1486391165b7
  | 6, 23 => 0xdd57687147122cb6f99aecc65ee44596df335d8a37db68b2dbf1f32e4459188a447aec51c8873b1c0b6f99c8451c88b3216df855d8a3f1c88b2dbee6bb147222cb60d7ccd76871472190b6fbaaec51c48b2d905f8f99b04c5c88b2dbe66dd6a8a43cca5b7ccd7628fd7222c82fc7ccd7662652d915ebb147237d167b2dbf5f336e8a43cca5b7dcd7628df45994b6fe1cce4228e43516df8f997222c9e4622be66bae44416c8c3c70064228e4439d8b6dacccc51c88b2d93dfafa1c8451c88b2dbe66bb1484b90ca5b7ccd7628ef32988b6fb9aec51c88b2d821f9999b0c51c88b2dbe66bb1471355165b7e3db9c88b3b16c8cfc7ccc51c8aa45941f8f998a3917c8b2dbe66bb1472388d25b7
  | 6, 24 => 0x199aecc5c88b3216debae46fa2cec5b233f5f331472299165b7dd57628e2459b0b6f99aec51c8d94596dfc399c8451c8c91e3f1f331472298b63c7f0e66bae4459488cf99aec51c8e23516df5999c8451c88b2dbf2b335d7222cb6227aec51c8dc55a2cb6fb9aec521ee44596df335d8a391106a2dbea2bb147222cc65b7ccc521e653116c9efc7ccd7662ef4596df535d8a39116642dbf1f336598b91165b7ccd7628e4459d0b6fbbaec51c88b3216debb1472210ec752dbf1f2d317222cec5b7f0eeabb144aa2cb6fceccd75c88b23115f335d8a3915a862dbf333d5d8a391165b7ccc51c8dc4596ca0fe1ddd7628e43516dfc35d8a390f85b1e3e66bb148537cca5b7
  | 7, 0 => 0x71f336e8a22cb60d7e3d7628ef7222cec5b80071ebb144aa2cb6027e3e66bb147222cba5b8e3e66bb147222cb6118e3ebb335d8a3f9164280071ebb14721d8d45b7e3e66bb1487994b6378e3e67015d8b391165b8e3e66bb147222cb61f80071f335d8b22cb60d7e3e66bb147222cbe5b80071ebb142d8601a02700786bb147222cb65a70071f33608a22cb60d70071f33147213c4c1870075e28e44596c9e0270066628e445a1cb64f7e3e66dd147222cb62680071f375d8a39116267e3e66bb147222cb61280057628e46fa2cec5b7e3d7628e4459d8e25b8ebe66bb1472194b63c8e3e66bb317222cb6428e3e66bb3187b90ca5b80071f33317222cb6047ccd7628e445994c65b8ccd7628e445a18b64280071ebb14458981a0270078733144596c1a047e3e86bb14722b5165b8
  | 7, 1 => 0xe3e66288b3296c9e428ccd7628e445a20b63b8e3e66dd147222cb6378e3e66bb14722b4b6378f0e66bb147222cd45b80071f335d8a3f8841870071ebb14721d84c187e3e67115d8a391165b800723335d8a22c4c0d7f0f0abb147222cb60d80057628e445a1cec5b7e3f0b335d8a390d45b8e3e66bb1472315165b8e3e86bb147222cb63c80078733147222cb6037e3ef3335d8b391165b8e4666bb147222cb85b8e3e671d5d8b391165b8e3eeb335d98b91165b8e3e66bb144aa2cb6168e3c51c88b3b16c9e0d8ebe66bb147222cb6588e3e66bb146aa2cb6268e3e66c3147222cb63c8e1666bb147237d165b80071ebb14721a8ce5b7e3e66bb147222cb6168ebe66bb147236d165b8006d7335d8a391165b7e9666bb147222cb6528e3e66bb146aa2cb63e80075f335d98b91165b7
  | 7, 2 => 0xe3e67015d8a390d45b8e3e66c11487b91165b8e3e66bb317222cb64780071f335d8a1a8b60d7e3e6628e44596c9e0a8e6e66bb1445994b6428e3e87335d8a3f916428e5e66bb147222cb6378e3e66dd147222cb60d8dce66bb147237d165b8f0eeabb147222cb63c8e3e66bb4a98b91165b8eb666bb147222cb65a80071f435d8a39116267e3f0b335d8a391923c8e3e66bb167222cb60d8e1666bb147222d0e5b8e3e66bb147222cb63d8e3e6628e97222cb64f8cce02bb147237d165b800666bb146fa2cb60d7e3e66c1147222cb60d8f0f0abb1487b91165b8e3e66bb417222d005b800723335d8a16c300d700003735d8a391165b6e3e66bb147f22cca42800666bb1472374b6187e3e66bb1477a2cb6378e3e66bb146d22cb6428e3e66bb147222cc25b8e3e7abb147222cb63c8
  | 7, 3 => 0xf0e66bb147222cb62480071f335d8a324780d7ebe66bb147222cb6318e3e66bb3145994b64280075ebb144596c1a02700666bb1445a1cb60d700787755d8a391162670071f33147222cb6507e3e9b335d8a43cca5b8e3e66bb146aa2cb60d8ccd76290d72389165b8e3e86bb147222cca5b8ebe66bb147222cb6378e3e66d15d8a43cca5b80066628e47122cb64f700666bb147231d165b70066628e445a20b64f7e3e66bb1472305165b800787335d8a43cca5b7e3e6ebb147222cb6428ccd7628e471325165b80071f37147222cb6047cce3abb147237d165b800727335d8a16c300d7e3d76288b3b194b6428e3e66c3147222cca5b8ebebb33147222cb64f80071ebb167222cec267e3e66bb1687b91165b80071f435d8a390b61870071e288b2d834080270071ec1147222cec267
  | 7, 4 => 0xe3e67135d8a391165b8ebe66bb1472369165b8ccdfebb147222d105b80071e28e43b16c30047e3e671d5d8a391923c8cce3abb147222d0e5b80072333144596c1a047f0eeabb147222cca5b8ebe6628e445994b64f8e3e672d5d98b91165b80071ebb147222cee5b7e3e6628e43296c9e3c800787336e8a391165b70071e28e44596c06027ccd7628e46fa2cb60d8e3dba28e4459d8ca5b800787755d8a390b61870075f33147216c9e18700787335d8b391165b7e3d7628e4459d8b60a80071f33147f22c840470071e28e4459d84c047ccd7628e47122cc85b80075f375d8a391165b70078733608a391165b7ccd7628e445a20c85b8e3ed3335d8a355165b80071ebb14722ad165b7f0e86bb147222cb6428e3e7abb147222cca5b80071f335d8a098300d7ebd7628e4459d8b63c8
  | 7, 5 => 0x71f335d8a43cb62470075ebb14721d8b61870071f43147222cb6047e3e6628e44596cb04f8ccd7628e445a1cb61a8ebe66bb147222cea5b8e3e66bb147222ccc5b8f0f0abb147222cb6188ebe66bb147222cb60980071f335d8b22c4c0d7e3e66bb14721d4b63c800787335d8a355165b7e3e66c3147222cb6428e3e66bb146c22cca5b8f0e66bb1487b90ca5b8e3ea7335d8a43cca5b8e3e66bb145522cca4280071f33317222cb64f70071f33608a22c4c0d7e3e66bb177222cb63780078733144596c9e0d7f0e66bb147222cb635800666bb1445a14b60d7e3e66bb147b391165b80075ebb147222cec267e3e66dd317222cca5b8ccd76290f7237d165b8e3e66bb147232478378f0e66bb1475b91165b800666bb147222cb60f7e3e9b336e8a391165b8e5666bb147222cb6248
  | 7, 6 => 0xf0eeabb147222cb64280071f339698b91165b70078775147222cb6047f0e66bb1477b91165b8ebe66bb317222cca5b8e3e67035d8a255165b800787335d8a390d45b70071ebb317222cec5b70071f335d8a3f916317ccd7628e47122cb6268e3e66bb3172194b63c80071ebb147222c4c017e466b335d8a391165b800002bb147221cec5b6e3ea7336e8a391165b80071f3314458981a0470075f435d8a391165b7e3e66bb167222cb6188ccd7628e445a20b62680071ebb1487994b6027e3e66c1147222cb6188ccd7628e47122cb60e8e3e7abb147222cb6428f0e66bb147222ce25b8ebd7628e4459d8ca5b8e3e66bb1472324780d8ccd7628e445a1cb60d8e3d7628e43b194b63c8ebe66bb147222cb6458e3e9b335d8a355165b80071f335d8a194b64570071f375d8a3904c187
  | 7, 7 => 0xebe66bb147222cb6538cce3abb147222d105b8f0e66290f7222cb64f8f0f0abb147f391165b8e6666bb147222cb635800787335d8a3904c187e3e66bb1472194b645800787335d8a391923c7000038f14722ed165b60071edd147222cb6027e3f0b335d98b91165b8006b3335d8a391165b7f0e66bb1472355165b80075f335d8a22c4c0d70071ebb167222cb60270071f335da8b55165b7ece66bb147222cf05b8e3e66bb317222cb60580071f33144aa2cb6047f0e6628e44596c9e0d80071ec1147222cb6027cce02bb1472389165b8ccd7628e445a14b60d8ccd7628e46422d105b800666bb147122cb60d7e3e7f335d8a391923c80071ebb147216c300170071f335d8a22cb61370071f33142d8601a04700666bb1445a20b60d700666bb147222cc85b7ef666bb1472361165b8
  | 7, 8 => 0xe3d7628e468a2cec5b80071f335d98a2cb60d700666bb147222cb60e7e3e66dd147f391165b8e3e66bb14721a8b6188e3e66bb147222cb62a8f0f0abb147222cb63c8ebe66bb147222cf85b80071f37147216c300470071f335d8a238b60a7cce36bb1472389165b8e3eeb335d8a255165b80071f37147222cb64f7e3e66bb147222cb61c8e3e66bb14721f0b63c80071f33147216c300370071ebb146aa2cb6027e3e66bb317222cb6268e3c51c88b3b16c9e3c8ccd7628e46fa2cb6188e3e6628e44596c9e3180071e288b2d93c1a027e3e66c55d8a391923c8ebd7628e4459d8b6428ebeeb33147222cb64f80075e28e4459d8b6047ebe66bb14722a916658cce3abb1472389165b80071f33147222c4c037e3e66bb14722a8ca3c8e3e6628e44596c9e3780075f335d8a16c300d7
  | 7, 9 => 0xe3e66bb147cb91165b8e3e66bb147f355165b8e3e671d5d98b91165b80071ebb14721a8b6027e3d7628e4459d8b6318ccd76290f72389165b8e3e67235d8b391165b80071f335d8bb91165b70075f375d8a390b61870071e28e44596c08017e3e6628e445994b6508e3e86bb1445994b64280071e28e4459d89e267e3d7628e44596c622e8e6e66bb147222cb6318e3e66bb5172355165b8e3e66bb147222cb6438e3d7628e4459d8b6378e6666bb1477b91165b8f0e66bb1445994b642800666fd5d8a391165b7e3e6628e46d22cb64f80057628e46fa2cb602700787335d8b39116267e6e66c75d8a391165b8ccd7628e47122cb60d8e3e66bb147222cb61380078733608a39116267ccd7628e445a20b60d8ccd7628e46fa2cc65b80071f335d7222cb6477e6e66bb147222cb6378
  | 7, 10 => 0x57628e445a1cb6027e3e6628e44596c8a448e3e66bb147222cb6388e3e66bb147222cb610800737335d8a3f916427e3c51c88b3b194b64f800787855d8a390b6187ccd7628e445a1cc65b80075ebb147222cb60170075f33144596c1a047ccd76290b7222d0e5b8e3e66bb1475a2cca5b8f0e66dd147222cca5b8e3ebb335d8b391165b8f0e66bb147222cb60a8ccd76290e7222d105b80078733147222c4c047e3e6628e44596c9e45800733335d8a391923c7e3e66bb147222cb6338e3ebb33608a391165b800726bb147216c300270071e28e43b16c9e1870072333144596c9e0d7e3e66bb317222cb6378e3e66dd5d8a43cca5b800787855d8a3911626700666bb1484b91165b7e3e6628e44596c9e098e3e66dd147222cb63c80071f335d8a43cca267f0e66bb1474b91165b8
  | 7, 11 => 0x666bb146fa2cca5b7e3e66c1147222cca5b80078b375d8a390b61870071f336e8a390b6187ccd7628e46fa2cb63c800666bb147222cb61a7e3e66bb1487994b6248e3d7628e4459d8ea5b80071f335d8b390b6187e3e66bb14722a91637800722bb14459d8b60d7e3e66bb147222cb62b8f0e66bb147222cb6528e3d7628e4459d8b60980071f33608a390b6187f0e6628e44596c9e188e3e6662e445994b64f8e3e66bb558b391165b80071f336e8a39116267ea666bb147222cb6588ccda2bb1472389165b80071f43147222cb64f7e3e66bb317222cb60d80071ebb147f22cec427ccda2bb147222d105b8f0f0abb147222cca5b8e3e66bb1487aa8ca5b8e3e66bb147222cb6298e7666bb147222cb64580071ebb1472098300270078733147216c300470071ebb147232478027
  | 7, 12 => 0xe3d7628e4459dcb6428ccd76290a7237d165b8e3d7662e4459d8ca5b8e3e66bb147222cb6208e3e66bb1472311165b80071f33142d93c300d7e6e6628e44596c9e4280071ebb167222c4c027e3e66bb1477a2cca5b80071f375d8a22cb60d7d7666bb147237d165b8e3e66bb377222cea5b80071f336e8a43cca5b70078775147222cb64f70071ec1147222c4c027e3d7628e455a2cb6428e3e66dd14722a9165b8e466628e44596c9e0d800666bb1486391165b7f0eeabb1472325165b80071f335d8a3551626700003755d8a389165b600737435d8a391165b70075f33147222cb6037f0e66bb1472194b63c80071f33918b391165b7e3f0b335d8a3f916428e3e66bb167222cda5b80071f33144593c4c0d7e3e66bb167222cca5b8e3e66ed5d8a391165b8e3e6ebb147222cb6268
  | 7, 13 => 0x71e28e445898080270071f335d7222cb6057ebe66bb147222d005b8e3e66bb147222cb6398e3e67015d8a3f91642800666bb147237cb61870071f331472299165b7e3e6628e4459f0b64f80071ebb14459d84c0d7e3e66bb147222cc05b8e3e66bb147222cb61b8e3e6f1d5d8a391165b8ccd7628e47122cb6188f0f0abb147222cb6428e3e9b335d98b91165b8e3e66bb1487994b6428e3e66f7147222cf85b80071f331487994b6047e3d7628fe7222cec428e3e66bb147222cb628800667155d8a391165b7e3e66d15d98b91165b8ccd7628e445994c85b800666bb147237d16267e3e66dd147222cb6248e3e672d317222cca5b8e3ebb335d8a390d45b800787335d98b91165b7e3c51c88b3b16c9e42800786bb147222cf85b7e3e66bb147222cb63a8e6e66bb147f39116428
  | 7, 14 => 0xf0e6628e44596c9e3c8ebe66bb147222cb62480071f335d9bb91165b70071f335d8a22cb60c7e3e66bb407222cf85b8e3e66bb147f22c84378e3e6ebb147222cb60d80075ebb147222c4c02700666bb147222d0e267e3e66bb14721a8ca5b8e3e66dd147222cb6428e3e66dd1487b90ca5b80071f37147216c9e187e3e66bb458b391165b8006eabb1472389165b7e3e66bb147222cb64080071f33167222cb60470071e28e42d86008027006eabb147222d105b70075f335d8a43cca5b7e3eff335d98b91165b80071ebb143b16c300d7e3d7628e4459d8b6538ccd7628e46fa2cca5b8e6d7628e4459d8b642800727335d8a3904c1870075e28e4459d8b64f700666bb147e391165b70071f335da0391165b70071f335d8a39192357e457628e4459d8b60d8e3e66bb177222cb63c8
  | 7, 15 => 0xf0e66bb147222cb6378e3eeb335d8b391165b8007873b5d8a39116267e3e66bb1472200ca5b8ccd7628fe72389165b8f0eeabb147222cb6268ccd7628e445a1cca5b8ccd7628fe7222d105b8e3eeb33608a391165b8e3e66bb147222cb63e8e3e66bb146aa2cb64280075f336e8a391165b7f0e66bb1472345165b80071e28e44596c9e017e3f0b335d8a255165b8e3e66bb147222cb61e8f1e86bb147222cb6428e3e66bae445994b6478e3e66cf5d8a391165b8eae66bb147222cb65980075ebb147216c3002700666bb147221cb6187e3ea7335d98b91165b8e3e66bb147f22c84318e3e87015d8a391165b80071f435d8a22cb60d7ebe86bb147222cb6428e3e66c75d8a3f916428e9e66bb147222cb6538e6666bb1472194b63c8e3e66bb1477a2cb6428e3eab335d8a390d45b8
  | 7, 16 => 0x71f335d8b3904c1870071f3314721a8b6047ccd7628e47122cb63c80071e288b3b16c1a047e3e6628e44596c48238ccd7628e445a20b63c80071f33608a3904c187e3e7abb147222cb63780078733147216c9e187e3e6ed15d8a391165b8e3e86bb147222cb63180075f335d8a355165b7e3e86c75d8a391165b8ebe66bb1487b90ca5b8f0eeb015d8a391165b80066628e46fa2cb6047e3e66bb147222cb61780071ebb317222cb602700787755d8a22cb60d70075f33144596c9e0d7f0e66bb147222cb6318ebe66bb147222cb6358e3e86bb147222cb63780078733147222c9e267e6e66bb14722b5165b8ebe66bb147222cb6598e3eeb336e8a391165b8e3e66bb177222cca5b8e3e66bb147223d165b8e3e871d5d8a391165b8e3e66c3147222cb637800667195d8a391165b7
  | 7, 17 => 0xf0e66bb147222cb60980071f331472324780470075e28e44596c080270066628e445a1cb60470071f435d8a3f916427ebe66bb1477b91165b800786bb147222d005b7e3e86bb1487b91165b8dd666bb147237d165b8e3e66bb1482b91165b8e3e66bb14721e0ca5b8e3e66bb1472324783580071f335d8a3bcca5b7e3e66bb146aa2cb61380075ebb14459d8b60d7006e6bb147237d165b7e3e671d5d8a255165b8e3e66bb317f391165b800787335d8a3f916427e666628e44596c9e3c8e3e66e95d8a391165b80071f33918b39116267e3e66bb1484391165b8e3e66bb147222cb61d80072733147216c30047e3e86bb147222cb60d8cce2ebb147237d165b8f0e6628e445994b64f8e4666bd5d8a391165b8e3eeb335d8a355165b800666bb147222cc65b70071ebb14721d8ea5b7
  | 7, 18 => 0xccd7628e445a20ca5b80071f331487994b64f7e3e66bb144aa2cb60d80075f335d8a3904c187f0f0abb1472325165b8e3e66bb317222cb63c8e3d7628e4459d8d45b8e3e66dd1445994b6428e3e66bb1456994b6428f0ea6bb147222cca5b8ebe3abb147222cec5b800666bb1472388b6187ebe66bb1472355165b8e6666bb147222cb637800666bb1472220b6187e3e66bb147bb55165b8ccd7628e445a20b6198ebe6628e44596c9e0d8ccdf6bb147222d0e5b80071e28e4459d8b60370071f375d8a16c300d7e3e66bb177222cb6428f0e66bb147222cb6458e3e66bb147222cb6258e3e66bb1474a2cb6428e3e66df5d8a390d45b8f0e66bb147222cea5b800666bb1472389162670071f335d8a390b62070071f3314720983004700666bb147222d10267ccd7628e445a1cb6428
  | 7, 19 => 0xe3e66dd5d98b91165b800666f95d8a391165b7e3e86bb147f391164280071f335d98b911626700787335d8a22c4c0d70071e28e42d93c30027e3e66bb147f22c84188ebd7628e4459d8b60d8e3e6628e45322cca5b8e3e66bb147d391165b80071f335da0b91165b7e3e8628e44596c9e428f0e66bb147f39116428e3e6628e44596c9e2480071f33167222c4c047ebe66bb147222cb65a8e3e66bb1482391165b8e3e66bb1477b91923c8f0e6628e44596c9e428e3eeb335d8a391923c8dd666bb147222d0e5b80071e28e44593c4c027f0e66bb317222cca5b80071ebb144596c1a017e3e66bb14721c4ca5b800666bb147122cb6427e3d7628e4459a8ce5b8ccd7628e47122cca5b8ebe66290f7222cb64f8e4666bb1472239165b8e3e66bb146da2cca5b8e657628e4459d8b63c8
  | 7, 20 => 0x71ec1147222cec5b70066628e445a20b6047ebe66bb1474b91165b8d6e66bb147222d0e5b8e3e6ebb147f391165b80071f335d98c3cca5b7e3e66290f72194b64f8ccd7628e46f22cb63c8e3d7628e4459d8b6248e3e66bb31722a9165b80070abb1472389165b7e3e6628e44596c9e358e3e66dd146aa2cca5b80070abb147222d105b700666bb147221cca5b70071ebb147f22c84027e667f335d8a391165b8e6e86bb147222cb642800787335d8a255165b70071f33144596c1a037e3e6628e44596cb24f8e6e87335d8a391165b8ccd7628e46fa2cb60f80071f335d98b90b6187ebe66bb1445994b642800787335d8a16c300d7f0e66bb147222cb6538e3e66cd5d8a391165b8f0eead15d8a391165b80071f335d8a22cb60b7e3e66bb143296c843c800786bb147222cb6597
  | 7, 21 => 0xe3d7628e4459d8b6358e3f0b335d8b391165b80071f336e98b91165b700787375d8a390b6187f0f0abb147222cb6268e3e66bb1487994b62680071f335d8a22cb6167e3e66bb147222cb63680075f33147216c30047e3d7628eb7222cec5b8e6666c55d8a391165b80066628e46fa2cb64f700666bb1472220b63c7e3ebf335d8a255165b8e3e66bb1477994b63c8e3e66bb317222cb6248ebe66dd147222cca5b8e3e66bb147f2b5164280071edd147222cec5b7ebe66bb147222cb60a80075f33147222c4c047ccd7628fd72389165b8e3e66dd1472194b63c80071ebb167222cec5b700666bb147222cb6197e3f0b335d8a43cca5b8ccd7628e47122cb6428e3e86bb147222cb61880066628e47122cb604700722bb144596c1a027e3e66bb1468a2cca5b8ccd7628e445a20b6428
  | 7, 22 => 0xe3e66bb147222cb63f8e3e96bb147222cb6538f0e66bb1472255165b80072733147216c9e18700787855d8a22cb60d7e3e66bb14721a8b6208e3e66bb147222cb6278ebe66bb147222cb6528e3e66bb1672335165b8f0eeabb147222cb6188ebe6628e44596c9e188e3e66bb147222cb62c8e3e6628ef7222cb64f8ccd7628e47122cb64180071f335da8b91165b70071e288b3b16c9e0d7e3e66bb147222cb6148
  | 8, 0 => 0xe3e671d5d8a391165b214f1f7599aec51c88b2d89a40000ebe66bb144596c1afc7ccd7628fe7222cb618900003c399aec51c88b133f1f5d99b457628e44596e78f99c057628e44596c853c7ccd8abb147222cb63c90071f335d8a22cb64206c00001c7aec51c88b2d805c0000e3e66288b2d83408e00e3e66bb1472361165b8e3e66bb147222cca5b06c8038f99aec51c8954596e001c7ccd76290f7222c4d000f0e66bb147222cb63c80075f8599aec51c88b2dc0038f99aec51c85b0c036001c7ccc51c88b2d89809000e3d7628e44596c30028000038f9baec51c85b0c3f1f3f99aec51c88b2d8f2401c7ccd7628e4458981b1c7ccd7628e445994b6379e3e671d5d8a39116652dcf1f8599aec51c88b2d90a40000ebd7628e4459d8b6e00f0e66bb147f391165b8e3e6b335d8a391165b06cf1f5d99aec51c88b2d836401c7cce3abb147216c31000e3e66bb147222cf85b8
  | 8, 1 => 0x3c3998a391165b023f1f5399aec51c88b3296e401d7ccd76290f7222cb700000787855d8a391165b7000038f99aec521e652db80001c78a39116762d93dc01c7ccd7628e44589831000e3e66bb147222d005b80075f335d8a391165b06c71f335d8a43dc88b2d90a401c7ccc521ee44596c09000e3d7628e44596c7802800733335d8a391165b1e471f335d8a391165b21036401c7ccc51c88b2d834091c7d3666bb147222cca5b90071f335d8a391166a2dc71f3368aec51c88b3296e401d7cce3abb147222cb7000f0e66bb147222cca5b80071ebb147f391165b0140038fa6ccd7628e42d86238f99aec51c88b2d908633c7dd667015d8a391165b9000038f998a391165b01b8038fbaccd76288b2d836001c7ccda2bb147216c311c7ccd8ebb147222cb642900003c399aec51c85b0c3f1f335d8a391165b210de401d7cce02bb147222cb7000e3e77335d8a39116268
  | 8, 2 => 0x71f335d8a39116712dc0038f5d8a39116762d89a001c7ccd7628e42f16c31000e3e66bb147222c78268e3e66bb147f39116652dcf1f338eaec51c8c94596e78f99aec51c88b2d90831200e3e6628e44596c300480071f335d8a3f9c85b0c400001c7ccd7628d54596dc01c7ccd76290f72194b70000071f33144596c9e0d7e3eeb3368aec51c88b2dc8038f99aec51c88b2d8d6001c7ccd7628e44822c4d000e3e66bb1464a2cb60d80071f335d8a391165b2cc0038f99aec51165b0682a001c7ccd7628eb7222cb7000e3e66bb147222cf05b80071ebb147222cca5b01400001c7ccdba28e44596df8faeccd7628fe7222cb72000071f335d8b391165b7000038f5d8a390b61801380001c7ccd8228e44596dc01c7d0d7628e44596c85000e3e9b33147222cb60480071f335d8a391165b124003c399aec51c88b2d90a38fc2ccd7628e464a2cb72000071ebb147222c4c027
  | 8, 3 => 0x71f335d8a391165b2d471f336eaec51c88b3296e401c7ccd76288e4596c1b000e3e66bb147222cca2680071f33147f391165b0240038f998a43dc88b2d93e00000e3e66bb147209830e000071f335d8a391923c700003af5d8a391165b0138000199aec51c88b4396df8f99aec51c8ad4596c85200e3f0b335d8a22cb60d80071f1d5d8a39116762dc0038f99aec51c8d54596e38fbaccd7628e44596c31200e3e6628e44596c9e0d8e3e66bb1472325165b06c8038f9bccd7628e42d86200000e4e66bb147216c30fc7e1666bb147222cb6269e3e66bb147222cca5b1e48038f99b057628e44589a001c7aec51c88b2d90805000ebe66bb147222cb6188000038f147222cb6040138038f99aec51dee44596e00000e3e66bb14721a8b6e00e3ebb335d8a39116268000038f5d8a22cec5b06b8038f99aec51c85b1e062001c7ccd7abb144596c1b00000666bb147237d165b7
  | 8, 4 => 0xe3e66bb147222cb62606c8038f99b7451c88b3296e001c7ccd7628e4459084d000e3e66bb147222cb60a8000038f998a3911626023f1f335d8a3911c8b2d83678fc2ccd76290f7222cb7200ebe66bb147222cb63c80071f335d8a3a5c88b2dc0038f99aec51d6e44589a38f99aec51c88b3296c493c7d7666bb147222cb64290071f338eaec51165b06c0038faeccc51c88b2d812001c7ccd7ebb147216c311c7e1666bb147222cb60d90071f335d8a22cca5b21471f338eaec51c88b2d89a40000e3e66bb167222c4cfc7ccd7628e44596c843c9e3e66bb14722a916652dc8038f998a391165b1e01200000e3e66c1147222c4ce000078733147222cb64f7e3e66bb147222cb63c1ac8038f99c0576288b2d836001e1ccd7628e464a2cb7000e3e66bb1472194b61880071ebb147222cec5b06c71f3380aec51c88b2d89a401c7ccd76288b2d8981b1c7ccd7abb147222cb60d9
  | 8, 5 => 0x71f335d8a391b68b2dc0038f99b4576288b2d836001e1cce02bb147222cb70000071f335d98b91165b700003c399aec51165b06bf1f7599aec51c88b3296e401c7dd666bb147216c31000f0e66bb147222cb62680075f335d8a39116652dc00001c78a391165b27809f8fa1ccd7628e44596c85200e3d7628e464a2cb60280071f335d8a22cb60d04c0038f99aec51c8652d8f200000ebe66bb147216c30e00e3eeb335d8a391162680071f335d8a43d165b06c0038f99aec51c88b2d94a38f99aec51c88b3296c85200e3e6628e445994b60480071f33147222cb64f0c400001d7ccd7628e445899f8f99aec521ee44596c4d3c7cce02bb147222cb60d900003335d8a391c48b2db8038f99aec51c85b2106200000e3e6628e42d86008e0000666bb147222d105b70075f5d99aec51c88b2dc71f335d8a3bdc88b2d8f2401c7b457628e4459d8b71c7dd666bb147222cb63c9
  | 8, 6 => 0xe3e671d5d8a391165b0c4f1f8599aec51fce44596e78fa6ccd76290f7222cb7200ebeeb335d8a391165b8e3e66bb147222cb85b06c80001c7ccc51c88b27899f8f99b4576290f7222cb7200e3e66bb1474b90b61880071f335d8a391165b1bc003c399aec521ee44596e001c7aec51c88b2d89805000e3ebb33147222cb64f8e3e9b335d8a391165b06c8038f99aec51c8d14596e001c7ccd76288b2d8601b1c7ccda2bb147222cb60d9e3eeb335d8a391165b2148038f5d8a3f9c88b3b16e001c7dd66628e44596c09000f0e66bb147222cb60d80071f33147222cb64f1e471f335d8a391165b13062401d7ccd7628e44596c850000075f33147222cb6047e3e9b338eaec51c88b2dc8038f99aec51165c2d836001e1cce3abb147222cb71c7e1666bb147222cb61890071f33147222cb64202471f4d99c057628e44596e401c7ccd7628e44596cb1000e3e9b335d8a22cb60d8
  | 8, 7 => 0x787335d8a391165b0c40038f99aecc5c88b3296e001c7ccc51c8c94596c09000e3f0b335d8a390b61880071ebb1487b91165b01400001c7d0d7628e44596df8faeccd7628e44596c4d200e3e66bb144596c780d80071ebb147222cec652dc0038fc2ccd7628e44589a001c7aec51c88b2d83405000e3e66bb147222cb6458000038f5d8a390ec5b0c38038f99aec51c88b3a96e00000e4666bb144596c1ae00e3e66bb147222cb6098e3e67015d8a3f9c88b2dc8038f99aec51fc8b2d83600000e3e66bb147f22c84e000071ebb147222cec267e3e66bb147222cb61806cf1f8599aec51c88b2d8f2401c7ccd7628e46d22cb7000e3e3abb147222cb6028007873368aec51c88b2dc0038f998a39116652d93e00000e3e6628e42d93c30e000071f375d8a391165b70071f015d8a391165b0140038f5d8a39116762d8f2001c7ccd7628e44596c630000071ebb144596c1a027
  | 8, 8 => 0xe3e66bb1445994b60d80071f338eaec51c88b13471f335d8a391165b1e036401c7aec51c88b3b16c85000e3eeb33147222cb64f8000038f147222cec5b02380001c7ccd7628954596df8fbaccd7628e464a2cb72000071f335d8a16c300d70071f335d8a391165b29c0039b99aec51c88b2d90a38f99aec51c88b3296c4d200e3da2bb147222cb6028e3ebb338eaec51c88b2dc80001e1dd57628e44596dc0000ebe6628e44596c9ee00e4666bb147222cb60d80071f3380aec51c88b1340038f99aec51c85b1306200000e3e66bb14458981afc7ccd7628e44596c783790071f335d8a3f9c88b21471f4d99aec51c88b2d86278f99c757628e44596c793c7e1666bb147222cca5b9e3e66d15d8a391165b0c48038f998a391165b2790a001c7cd666bb144596c1b000e3ebb335d8a22cb60d8
  | 9, 0 => 0xe3e66bb147222cb6188e3e9b335d8a391165b8e3e66d15d8a391165b800787335d8a391165b7e3e66bb1487b91165b8e3e66bb147222cb60d8e3e671d5d8a391165b8e3e67015d8a391165b80071f335d8a22cb60d7e3e66bb147222cb6268e3f0b335d8a391165b80071ebb147222cec5b70071f33147222cb64f7e3e66bb1472325165b8e3eeb335d8a391165b80075f335d8a391165b7e3e66bb147222cb64280071f33147222cb6047e3e66bb147222cca5b80071f335d8a390b61870071f335d8a39116267e3ebb335d8a391165b8e3e66bb147222cb63c8e3e66bb147f391165b80071ebb147222cb6027
  | 10, 0 => 0x71f335d8a391165b7
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x7d0215fd
  | 3, 0 => 0xc7db3305af9d9c26a42afc54996d52a8932798d98f9897f2891b06687e12bab17d5039fd781e1aae73d111496fecd40868bd437061c39f325c84e8443f6fa70b3bd606713bb5a1ab2de905bf23e1fc6c12afaa70
  | 4, 0 => 0x90e5be93907a7f4e8b528bf7888d605982f70150812920c6806fdc897fffde967be049627bc033697a5b6d21774b8df576dacb78762514e97610652875f7740b735cf8b7720b2d3472011f8b6ff9aa406e1677436514af3062a87964610266385bc827ed5acc72d6595d9037584abd345527400a536f08e5506814934e5a876a4e4a41484a2eaf7c47434f3b41d7f83d40d5845f40caee7f3fa678d3392cc27c37835cc7345ec2b1315fbfeb310e93242f6963172f1c2b552e7eb9d72df87cb6271460071bccb2131b630b2c18d33b9015c7b0d312560f700f70bdba0d3b80330a656bee09a0470f0891daae07c5a81a06e324f905ff466803fad56203e7c47d
  | 4, 1 => 0xf9cb1fabf961ab79f700468bee912feced4e322ced1276e8eb1d77e6eb18a5efe8a0307ce6b435c5e683659ce63f60d6e5be98d8e3fce11fe1e66c84e10e0068e014028adeafc548dd68afc0dd315c3fdc879b60d7b3ad1ad6c7767ad5e59b65d47bb189d4036a32ce6b45e3cb6a1a1cc9342ebdc4b0f2b2c011e766bb0bf3e1bab0da9eb898018ab67f7973b4fe9877b4848ab8ae7356afab1b4f45aadad276a92fbf3ca673b811a6163fc5a310784c9f4aef399edadca09d7a3f629d467e339d164e9a9c7f78c79827027c974323eb95d08284943353c1
  | 5, 0 => 0x1be2949b1bc2dc1f1b3bf1961ab4cd2d1a9460621a7edbee1a0b3d74198dd4ca18fa2bb318c1e00b175bc5e1165702811508a2ef14dde32814646d56143b31471435ff961404237713c1aa1713804d4512c28554126bcc0a1226271a11e106fc114e07d9112fe47f1079ea121009310f0f7bd3210ecb12a90ebb15120ea98fe10e8acbfd0de9393a0d44f0db0cd22b260c5431c30c2586b30baa3c040aed1a6409d7893d08cd0e2e089eb036070cf6e7070c7d3006f8f7c906bb7ec406ad093f06864e000597f11a04b70dbe04a02e520477c16204633da703fc9f490393e2d10351b899033ee295020bbb96018f71cb011eea6700d8c51b00b4650100b1f212
  | 5, 1 => 0x3faf596e3e627c473e3c036c3e25dedf3c3607203c3032e13c21a66e3bb09b203a9a62e33a22073d3a0a177339fd583039a30df7392709403671717b340f3d9f3324004732f20b8632f033de3177e66231697bbd316666d1311712f830ccf8692fb1ad022f6f05f52f5d654f2f52791d2ed1b0f02dedee082cb963652c1288d52b63b94a2ac0ceaf299fe3ee2926c77028620e932746ca692719b71c26c6d52c25e2237c255d865624d32c912476f350233b13602335010f232b2d0b22e8acf9227c836c21ca472221869c4c214f8cc6214f575d1fbdc5e21f530a8a1f34cc131f22f1921f0caaf31e48fd831e10a03e1de871591d6604ff1d1c6ad61cb6c4a5
  | 5, 2 => 0x6533a7b564c078a4633913b46319b57362d465db62d111b6627193f961b7c7e961ab449360ae542b609dde166037347160240bf2601676ef5f8121575f69572b5edf4ab55dc826235d5c31db5b7b8f815b4ad12a59929a05592b2cd15870f476581bc079580852c257f38dfa57c69b8657b89abc566f655b562c909e558e69e8557d3b0954935727547e188a5439bbb954126dfc538eb1be5372ee3f5304f4ab52abbce8516956d94f7dd3704cbf306f4c8e4be44ab48f9249e7c8ed486794eb4763a692473c29e0471be58f46ee526a46d21f5e45bfdd77447acaa34400530f43dbc46843bcdaca433d2375428481f442365a4b415c85604080aff73fcf5a0c
  | 5, 3 => 0x917525de914bd2d4910e176590c3903e903b1d108f54545d8f44cd698f11cf298e7963b48e0e3fda8def0de68c0cdc148b9ad2408a51ba1a8895941688734d27877168a68761146786b2588186b218e286936da982fe2d51816467ad7fb33c177ef0e12a7eee51287e86ff787dd241277dab1e107cafad767caac85a7be224f67b37cc0b7986ead6795710c578ac8eed785a1fc9784f2cea7824b0ab7818b327780f21ad77ff07227785dd2276e14d45769b421e758357aa7569101473d5e6e673b9b15273634f727034c33e6fd698046f1f8c916ef4da3b6e468a456cecc62f6ce664156c5000316c2ab4046bbfb4c16adca68e68d1237e67e46c1667bada61
  | 5, 4 => 0xb34ebfc1b29334e0b288a3e1b0dbc355b0a3ee76b07d41a0af760336af47a2f6ae5a117cac6743deac413fb8abc5a213ab3b3f82aa78c992aa337d00a934096ca8d4de68a809944ba7f6e56ba738f4f8a612f678a5c2d862a556dbf7a4dd626ea472fa69a391e71aa34d65afa3208944a2c9848da2bb24dba21669cfa1835c4ca08f7a0ca02b6c929fc1ae589f847c3f9e0ef98d9de051529cf3f20d9cdeedf39c49183e9c3400ff9bc45ec99ace9b099ac2126399f32b2698601de197d6516c97a4ab859739a7fe9705887e9705374a96da7852969b9063968cbae0958354d794cb0080949cc1d19497fca2942828fc93daee5993651eed935eb7989281edf8
  | 5, 5 => 0xd5cc4cf1d5bab095d48ed703d46e7237d26ad1ead16b0afbd1481013d11d2244d100f1bfd0019e45cfb529dacf27ed9aced113c8ce578580cd82005ccd45e0e8ccf7745accc7abbecc81c4adcc6500dccc3e6441cc33e373cc180efdcae4df96c9fc38bcc9930ca1c91d8f50c8dcaf7fc6450746c6357886c529facbc4e5d73ec3ebc8b3c2f71052c2ec8088c295ccddc24ffd2ac24a6665c181f85ac0ce1fc2bdf2a389bde2a77dbdb13e62bda683cfbcca0c98bc29dc62bc04e3bebb3deac9ba9b002eb91d6505b91316beb85ec229b81b09c5b76a8d94b767ab05b6f3e89bb5e0dd19b5dc3722b5bad0d3b5aec88db5594e82b556d0a3b468f64fb35e5fc7
  | 5, 6 => 0xf1edbf2af1857612f135ac5af10e6672f05be42cf0551f76efcb4333efb8b6aaef1984baef141fa9ee340839edb759f8ed64c0ececf38817ecd68448ec8fc29fec71ddecec509d7ceaa94817ea961033ea6790dbe9a7be71e996ec2ce97418cce91ccdb2e8c6ebe8e8ab491fe8a985e9e7f5c072e7706e21e6ea580be5e0c636e5a9262be55d3aabe537b891e4f3bfc9e4d35668e4a3d8dde45def5de4585dfde448d22ee354ed5fe3454491e213b01ae205397ce1cbfcacdfa63f4ade03ceabdde7f318dd680396dc508285dc22e556dbfa5645dba10639db819565dab832a7da5319a8d9d6a0bfd9c14df1d98815f2d89fecc3d85919dbd8077d9dd73dd811
  | 5, 7 => 0xffb3a747ffb0c983ff1471d6ff0c6a64fef98d7efec61d24fd93b292fd367d79fd1e3e4dfcfed7f0fce27a17fc165397fbde7b51fbb1d60afadc204cfa1dedcef95413daf628c321f6167d8cf5da1b9af554930cf45d484df408bad4f3d4e8d7
  | 6, 0 => 0x19e5e77a18f661f218eaa88518303e2e1806817d17feaaa317f7f67a17ce12b31720392c1719a71916b3488a1605859a15237b12146496e114635f06144bb0d4142aee0113dd6d0713ad10f01332728612ddf886120358e711a41c721170043910a8342110a76066104a9572103225440f9f0bfe0f5c0cf00e1df1c00d81e0710ca7c2d40bedf6850bb03fbd0b9d53570b0276a50a7bc46a0a510bdb0a207245093a9db3088ecd22084ca1590841c0d3082ca1a707fc4783077684da06fe54c806f3fcba066ed4f003c3fc6b03a4ad9802dc7399029f7dde028baf1d0210a3a1020cbf590207123301c60ac7014776510142210200d819fe0090b4380047a24f
  | 6, 1 => 0x2c2b8a0f2c188a662c09b0cd2b9c0db52b9338742b4931c02b2f68e52b06c37a2afee2172aecfa882ad475d92a9ec74f2a5d1013291990d228ad84e7289a84d52880d107280de5c828009c7f2799ee672607b5a925d2e7c525a598bb25392ef82521ccae2502183224d939ec246c8ea3244c611b23775fed233a3a862300b46c22e561d522cc02b822b5e0f422387a78220b8fb92202c4f821f935bb21bf20fa212a6146211fe3152117c82d20c9eff120a41c3120a06a97209757b82046a10b1fc96f961fbd05661faef6fc1f9bbe821f1cd6a11ebb6d881e81f9001e1778b51d5228321ba5365f1b6a30b51b0acbec1ab9cba71aae5d1d1a3c22261a0171d1
  | 6, 2 => 0x3dced1083d48ad4d3cd4ef7d3cd00f003ca20d943c464a253c2944323c28860c3c0450143bc560313b028a0e3a41f6c63a009f0d396df00e394bb58139386cb63914ba0038d2235038b89f9e389f774238650dbe383863d73817d76337af7ded36d863ea3617fa743609cc4735c8150b34d69c6434cc2ecb341db3d733cf963c33a472fe33794d1d335820f3333e7ea4331e511432a60957329fbc6e328f13f33226092432086b5b320501c031f6c83531b7f7f2319cb8e5317657a9311035ba309ebd413049296c3032fb0530227c342ff709752ff0e8072f3d2f8e2e3d43532de86aa22dcf0b852dc6b6fe2da9748c2da5587e2cab19e22c69bdc22c4220fb
  | 6, 3 => 0x53c12d0753c0477d53968644531745e552a75c6052a5b2c8529b1f3451d63b4850e4a85750d24d225083cfab50216f704fa1b3264f664ffd4e3640a14d905f9d4d6497714d162dd34cb44d4e4be0c2ac4aacf54d49ba095149843fa548cf446748c19dfc47d154594727ef02470ba6c9469401b645e6b60d45b0e156456a399b4503a7da44e230e544af85eb448421534449f28443d52c1d439374e1437c39c84368168b4336ff9042f36e0b42b1a88142a8f1f1427ff6e7426a0b5941f6da4a4167dc6e41517b2a412669a0411960b840b53a7740b44cc7406bf704404351993fc69f173f81034f3f48b7333f3d7b473f3400c23f14d5dc3e434b543dea2690
  | 6, 4 => 0x6a14c3d2699692c0697c4b2168dd719f68333cae67f5345a67b3f950676a6e48674cfa4e66c6b89d65f9832f65ed253465925d4c65504cd86486480563bfbf1a639a4db363941f136312ead4624e090c6197d1ad610f173760f3f50d60ebd23260ae073360a0f0ca603b627b5fd4f6055f784e205ea471615e9389f35e629f275e59355a5e31de455dda68d25db91fc45da92e265d8d07d45d0d2dee5cfb123a5ced1c755ce8565a5ce292895c3c4c215c2f55555ab6e84759c3831659a17b7b59493a325932ca9e592ba20458f1d3f257c5af0157324d6757174fd956fd483e56dcffcb568a144555f0ec4055bc1e935551e8195546a51a53d5e45953c7984a
  | 6, 5 => 0x7f9e33197f6dbfbc7ef5ac6f7ea54d517e4e57be7d60d4877d20d27a7cc53e2c7c4e72b37c2c26127b19ee917a03aa8d79ed004379b3306479ad3f39797d9b8e794d1c6d7937947378f9e65878dc31f277ea799d7721db9577085c2f76fd82d976c2f18776b138bb763ba23475e770b675d21d7e75d02f5b74f6823474f1bde474ccc62f74a5ccc07477fe1b73c292c3739e4a727332bb0272f594d872d9749271867fa070b0147870aa24b470602871705803e3700a53826e4a13a06e34faff6e1ec2ba6e07fdb86d2d91a86d205f546cc6ff3b6cbb83ce6c8c564c6c4e359f6bc48e5d6b7c062a6b2e25136b2330bc6aea65da6aa5ca406a5583a16a436027
  | 6, 6 => 0x9149d3da9148f4d290efbe7290e3cfa4900ed2a88fff75298ff07dc18f6ebd128f67890d8f60d73f8f2f42958ef447898eec4a948ec2cb3c8e18c0118d0fcd1d8cea44548c9739e98c868d108c085adc8b7594f08b5fa4f28b51b06f8b25d5138ad054d38aa009da8a9bbc968a64999a8a3ff99f8a3f47458a12fa1e89eb0f4389cf789e8954a1708921be71891e24b388fe6c3288a571cb883763c68800557c87944e4b873f759a8726167d870abcf48706071886faa64f865255bf863ae9768577f3cc855900e484fc2e8684a143948489a63f845e2423845cf9ae840cb11583f5d24783df3abf82992f6480c8c04c80b33510805638c1801d01b57fcd4c06
  | 6, 7 => 0xa62ea3c3a59d7612a4fdac91a4eccb87a4e089eea416a114a4043c78a3cbfe5aa3ca6c99a3c3f313a382660ea381fbc5a2fdbfa0a2bf1a82a28e6f7ba287f9afa2273abea18b7007a0a9c99ca09798cb9fc677929f8609bf9f5ed6639e5ab2d29d71df1b9d2c37159cbf21839c5ee9ea9c5b973e9bdb02619bbbab489b5ee0569b55f48d9acc51f59ab6db589a61ffbc9a2cd33d99faa3c4998ffb88986a6a2397fe0d6697944b6c9793e0cd971ae1ed9709f16e9703767c96d23d419654b93c9609e88f95df0c5995b71335957443de955989df95588bca952f869c94dbd16f94d7ac0294d5930e94249495940bd413934ac07792b6dc6e92315e3a918d9236
  | 6, 8 => 0xba4b0005ba04289db9fbd4e8b9aba76cb94ac5beb818788cb750556eb71acdccb590081cb5578006b519b9c2b4f4a074b4ae8483b47b18ecb47234e5b458b255b44c5908b39e7f81b3934904b38ea456b36e2977b3497ad5b3236cd1b2cc9fe5b2bf9354b27910bab23fadbab1d1954eb1481075b11d0b87b094b341b0379758afe392bbaf7465e9af2fe2aaaf03e7b3ae283f6bae1a768bae134431adf74b22ad917b66acfbcbdbace292b3acb06b99acaa3fb2ac4d4ca1ac30ba2bac1fbac1abfc7a5babeeee27aba029e7aa99fda8aa85d206aa0a8ad2a93b2a16a8824d18a8750f14a82cdf96a8175eeca7f13f82a7dbf1b5a787bacca73d344da661e923
  | 6, 9 => 0xcf677f17cf661bcecf29d0c9ceef32aece7f03dbce745af0ce39035acddeee45cdae5796cd9937facd67a518cd32fc6fccd633e4ccbf91c0cbc4c5a4cbb24497cbb04112cb8d721dcb5a76eacb4077b8cb1583abcb0ba364caff132acaf1e40cc94f60c7c917a273c9061e77c8bbea92c851061dc6f1b0e2c658d474c529e87dc5294b76c461e88ec3eca1f9c3ea4bd5c3d1650ac36f7084c3537e9cc2fb38d3c2ed9db8c2cd2ae1c26f1afcc2347c97c1f9edd2c197c257c1890705c05bcd69c04c1fb3c0127adebf78e24dbec56a6bbe6a8e90bdc29c21bd98abfdbd9325e5bd0218cbbcfef973bce99ed4bbffc842bba93847bad802b6babc9e39ba5eb976
  | 6, 10 => 0xe27550b3e23943f2e20857d5e16bf68fe0810ccde0209086dfbfe714df6c5679df3a1045def214c9de57bf7ade516d64de216a50ddcbbbcfdda4aff5dd6fa8cadd62284bdd3ec8f0dd3645b7dd22f1a7dcc67308dc685472db7d1678db6c8b52db464d56daacaa27da9a7726d958a470d93aba93d92ec6dfd9192363d906df32d8b16063d836c578d7b672f6d74f2046d73c5d30d6e7940dd6b349dfd6678fb4d5c0e78cd54f08fdd5352569d4f880d4d45d55bad4526994d3e1e21cd3d17566d388f7dad3540eead337fcbad31b057ad2a42765d24d3619d1b1e602d10c562bd0c600f5d0836a45d06a92d9d05bfe37d05ba0acd019b836d016befccfb69dc1
  | 6, 11 => 0xf57ecf65f5287ca9f5214100f50e1684f5091beaf3bf22dbf3a0f344f38391aaf37d6b9ff32ef6b7f31d4383f314f03ef2d9b266f2a930baf242c480f1d02e6ef1b8b80af1453a01eff99509efabc434ef78396fef6d8485ef571ffeeed1b02eed6a5ec8ed673953ed513feced0b0066eca3781cebb05957eb35ad06eaa24dc4ea8aadc3ea6e48caea5811c8ea52a9f3ea2fb714e8bc1a0ee899bc62e84f2943e81b5bbce7d2b665e720ad86e69d10c9e66f941fe66170b5e650e42fe61ae90fe6100c47e5fba4d3e5f7ebffe5b94e2ee562fa87e49a8995e47530a2e450de63e4347ecae4275fcbe3815537e2f4fc79e2c99123e2b1b401e29a724ce2957f64
  | 6, 12 => 0xfff8bf76ffb8f41bfe8d7c56fd359b9efd096d16fcc4cf76fc5782dcfc256b3bfb7ebf53fa708d52fa6a17d3fa665b3cfa5ac734fa504396fa45ae0bfa335ed1fa306ea2f9b5f55bf913abcaf8d40132f8c05e2cf8643a39f78d8dbef73b039ff6c64da9f67d2b26f6560ec6f655c62ff6467552f5d94dc2f5d65c51
  | 7, 0 => 0x16d2d0c71608494515d13bfe15c280ac159bfceb1547f0f514f84d511470215f14161a51141206b113cefc591328050811a1300a1177e96e1174b42a114e8209114a2de111411218110cf504104452cf0fa241fd0ecef9400e48d0fe0e24dd4d0d5934000d135a2c0cd0bf8e0cc4654b0c6239a60b4c96eb0b30d15f0b03ab7d09d2642109b0777e09ab27d4098c9b0c09616aad08ebeb6908af61160885d2af082ef6d9079ca36f0758825b07486867070f36df05b34b1005895f390556dc45043cb8e5042d8b4d03d842e403b055c90357312f02e0900e024fc3e502116d1501b2d6af01361c54010db1e500ea78b000d874bc00c4bf4d00ae0ec50001c484
  | 7, 1 => 0x2e471dae2e36469d2e326c032e0f762f2de57a032dd64c6b2c2d89b22bc220c82b87033b2b5e2f732b4c07f929c6cf97296e9f1029306c52292f519c28436c8f2800d5df27e74cc827942a9627803bb12774510d26db16e726d06fdd26c347d6267441d32673c376261b916f25b74b9d254af51d24ff83c523ef806b23e8287b238d25a6237bd1fb22bf424022b6b12822afef8f2253401021e3414b21a11ebf20eda159201ae8aa1ef066ed1eda787e1ecbb44b1eb50c331ea79a7d1e73bf931e47a04b1e380f421dd29d431dbe549e1ce7e0201ca49c711ae93c3b1a6d21a91a6091e31a41430c1a0f3cc71964766c189b623517d77cdc17538c741729ac27
  | 7, 2 => 0x423907754219080741dfcd5141c6757e41bb1fa341b19066415ad3ad415864f84034656f3fbe9baf3f7b96ec3f5021ff3f31e5fa3f07c4c93eaf67ce3e96e5213e42b90e3dfb27bb3def788d3dd43aa23d9b849b3cff849e3c5554bd3c06989b3bce90753ade25233ada52e23a351e7a397a17073930b48a38d26c8a38b98f9a3846f15f38438ee2382711bd38230e6f381ed65a37bedc283740db6f373f4d16373ee2cd36a8dcda3530074e3508e95334df93e534b625d034031d583342f0c732780144327796fb3265b21f3251609b32283a8131d896dd3148d1de30d1107f30968efd301a56212ff9a9f22fd2b5d52fb933452f7892502eff9d632e916db0
  | 7, 3 => 0x5beac1d55b9226ba5b8df75d5a514b305a209ca25a0ccd275a0978425943766158e3ba865821058b58153cb956ef343d566b5f3755d5e08755a723c55535ca2f54ff5a4854d8b6d254c64f7654b6c1d353d800a353ae8738537091f55305103852d812ba529562f852784fde522d2616522a5e8151a996fd503dc9c6502c59334ffd6f9a4f6dcc6a4f584ad04ec4f7544e7b88354dccae254dc3e0ec4d9c98c74d4b17094cddf17d4c458ebb4c2dd84c4c0e9f784bf6e05a4be24e704bdfe6ef4bd5c6e94bba1dda4baf75c04ad59c3c49eafab84840ca114836b4d4476443bb46e053d9455183d544f189a344aa5a5f43f08b934342faa442ee3b0a4260e6af
  | 7, 4 => 0x71c358f4719d73f2718c78967105529270cb594d70ca857c70b808016fae515f6f81a1656f58996a6f39fd806ee1919b6ec60cb36d1a2faa6caa578a6c5107676c4356656c078c5a6be60f586b88c1a96b5ad8a16b3b0b206b36818a6acbcb736ab5627e69f34ff26948634e68fca85168c4d435688d7176681263f067e68a9767c818c367a3e8d96735c1f9672ce5d867184ca766eb7acd65f8aea26599d632658ba7cd6574750464ee612864c5929563c88cbd63b1d0876363dcb862f103e6629193a561a9c79c6188e9ee61497b9f6129e84160dcf6415fc392f65f9e765d5f5723a65ef951935eaecb145cc0a2775ca68c545c78d19a5c661b4e5c205819
  | 7, 5 => 0x871d6e3a86da2a8b8674af24865be3a185e9c54985b1ddda85b0e42d844a7db083e201db83d6039583cfc251836aaf168313de0382cd52b98212deb981fd201a817304738144164980116c0f7fd3af347f81843a7ecd43277ebf26117eb721637e53087d7e4794cb7e14f8d07dea766a7db4c0717d4e3ecd7d378e457c84e8077c24edd57bfc894c7b577d377b0007fb7a961fa079d7d017798048f9797bddc1794e93027900a1a578eb254978a2755d7857709d7785fc4f7765e07176f750c176ed16b376e807d176648e6575de5ed475b6d92d7511e94075108445742e514573a2c0b673846ad47335d1677331ef75732be1ad72d4494a72c602c072888e25
  | 7, 6 => 0x9a2e88599a2bd8829a234ac899ccaff19994e5f399715fa09906a84c98915270986ecdd19829103e97ee3ae29759dd989739ae399705b74f96a3f1429695e8a8963813dd95f0c3de95d25e9b9588896e94b52e29944d5a5993b5a67e9326e80e92fc4d7c92e5a92292e42b1c92b1189d9295f29b9288733291d6f01191b15cd89166068a9151d8d09114757f90bbd7458f49aff08f17d4578e74f0d88e0d3d198ded55aa8d714ddb8d155a148c7f59e68c495a648c45c0a68c3e19f78c08b5118b60621f8b498e7d8abbea3e8a8ac0178a81fa298a67118d8a4db27089c7470a89beda35897cf791892fc55588dab77388cd5cc588a94dad87c6b11c87772c9e
  | 7, 7 => 0xb11c0c30b0c18e86b0a839c7b03c3777b0329471aff46087af2717bdaf0418b4aef26b64aed6d24dae51e011ad3226c5acdc9899ac460f40abcdda4aab9acc9fab937bf5ab8a40a8ab595ffeaaf4c90aaa6ef983aa5fcbeba9b3d328a9811645a94c78c3a8760445a80bc625a78c2139a750f462a6dff239a6ab782ea6ab4e93a69d69c4a699b08ea6167f4da5d6a2c9a5a26659a4bd4952a48c8b13a42481f1a4155459a4077c7aa3e151f7a364979ca2791da3a18b8626a1824ec5a17b0f91a0c24b67a078ffeba053d3089fe6bd769f81572b9eb945639e83af1f9e38ab729e1661e49d024fc49be6c7699bc75e1e9b5145f49aefa0599aeaff899ad747ee
  | 7, 8 => 0xc7e1d28fc7a00fa9c74f430fc7401577c724712bc7178a34c711e7c8c6687707c650ec4bc64ff258c626b1a9c61896e8c61539abc5a26260c58f8887c55c188ac5451627c4fe6a90c3cba139c3be81c8c2dc3fa6c1e310e5c121153ac11ce4a0c02d10e2bf91417dbf75381dbeec4fedbdf47776bdabfe66bd729bf8bc7261b1bc481b2fbc207a34bbd9f7e3bb998eefbb14b5f3baab7c26ba78f80dba269edbba25041bba1abf5bb938a915b7a2b4dfb743b409b701faaeb6c4f642b651a92cb63e1031b5f28a43b5ee81c4b5ee177bb5dfd923b552177eb474dc22b3da8c89b37372f9b36f44aab33b704cb3262e17b2f6f34ab25e9402b121d001b11ee715
  | 7, 9 => 0xdea158dbde6de949de3fae63dde2f0c7dd834da7dd6675c1dd200cf4dcaac5bfdc7e8504dba951b0db928caedb034263dae6de71d9912cccd92864bbd8c4ae10d8c429ccd7de099ed7aa7271d79f52c8d73f5896d71bfe2fd628f555d5eed05ed5cfc34ad5cbc358d4eb762bd428de0cd3e08a3dd3bf1e8bd39a30c1d35ff2d4d2fa624fd2de39b4d277c3a2d25f6007d19307ccd0a5ce02d0877d15d03df177d02f3625cfe62b3acf781844cf61923acebdf217ce3d2434ce33167dcd56652acd243d13cd0954b3ccb42686cc603454cc21dec1cbe4509bcb9df8b3cb10e7f7ca6f0effca6be033c95efd86c9171aa8c8e3bb46c869666fc7e89eebc7e53a41
  | 7, 10 => 0xf7eb04c8f7c9d63bf766486bf72f0e85f6fca83cf68cd995f5b58256f598b56cf58a2125f4659731f3cb98b0f33f1f02f2d36027f2143535f13e303af0cdd234f0aa037df04a31b4efcb140fefb87351ef3fa993eee3ac29ee740a03ed513249ed47b0b8ecf84eb2ece70090ecd79fc4ec41dbc6ec25b3cdec04f6efebb884d3eb820f27eb136009eadb2105ead6d313eacbcf92ea1adf1ce9f976ece9a7d1e6e9329dd8e931e6d7e88a967ae84993bce77d2e85e75c1abde74efbbee70d12dfe69d68b2e683b1ace669b62ee6678466e666c0e8e50c8290e44b8a08e42d6859e3db5489e3cdc539e3982ef5e381010fe297f344e1ee4aaae1a55b0fe05de1aa
  | 7, 11 => 0xffc209fcfeb8ed24fd84f366fd1a86b8fcf6c979fb899544fb68ef24fb6670e3fa93f833fa501d43fa4fb2fafa2b28f3fa0f0672f978e67ef8dbcb1df88704c5f7ee5fd0
  | 8, 0 => 0x3e86fd5f3d70ba303b6239f53acfb8133a5fe96c365ff35f34b0a7fc349c76be348b046b32116527316c405d31608b222b4031802b3a2f9d2a950ad32a60d84a2867bbc1280a4161275856f0266dffa525b927b025998c7824e19735244f853824407300237910ba2342f58f22eca22921a6b3d3201dca421e463bb11e32c8bd1e0782221d7eef7d1d6fc7331bcc21c51b5c3c4116e6f00314f566e3149f3611141ef26513c7bef81379cd9b12ab2549127c0d191050b23c0e417f3f0e1f197c0de11b130db4c1470d7fac5e0cc0417809facd5b07710613076a49b5075fa7be05495f9e04904645036877210277b60a0189e0420158bbbb008213cc00130228
  | 8, 1 => 0x733dda06725e3fe3721f221d719fd7cf70d44f526e59b6336cd88bfd6c0f35376bbe689d6baf3b056baab2a46a81586f69f1443a69371e0d67daac39678280a965c7801a64b99d7b649c3670648737326462b50a63037797626d93cf61d162b261c86f056190b62a608f9fc2607c86716008b47d5f9b69385c547b085ac0ceba5a3002915a0e934059ffe03c5950f1a658bb51985894d29f58808de457db691a53f405c6521be0d5517b26a4506743715022823a4fcb43744f66692a4eac42e24de870a04c58b0ad4c45d5dd4a86f0f049af714b47ab52bb4798003a453170f544e8257943624dd34284f21b4279d6044112dc843f2c22293f1d96c23e9dade7
  | 8, 2 => 0xa73d9141a6b9760fa5f3a8d1a57cd773a51d3453a4c9dc0ca002903a9f2313169ec092859eb5e4db9d43c23b9cfae44c9cd4a2cb9c8a990b99f946b399b818a89802775195df9cd9956fbdb794ca98ed94c8def093aecf21920856149201b64590b1015490a871e590034d1b8f8285978d9d41278cb9acb98cb225fd8c7af5e38b31208a8b232f738a5dfa538a319f4789b8d589893a5f558873cb318671ac5c85544cfb84abef31848ab93c844c6c5983f8944c83a7478f8339980b819c95a77e54807f7dfe730f7d978a497d20d78e7ceecddf7c7bb2c47bc867277b7473357af43a037ae6790d79b972a677ea4f617723f1b574ec57d07415e352736fb840
  | 8, 3 => 0xe97ecfd2e8f4b42be8160beee70ad7efe65118bbe64ef2dfe4435d46e311e9b8e1597fcfe0c0605ddf79e331de69b789dc9233fddc2abc5cdbb000fddaad9165d840fac4d76a8646d697600fd647bc6bd58cdd46d3833d98d2bcbad8d24735b6d1c6a5d3d1b80ec3ccf0c2f1cb4a3c75c9351a77c90a99a6c8ab97f9c85ea5f9c85a2fcbc7dbda26c7027fbac6d8d35ec6c56eabc6a64b5fc4abe8d1c404dde1c3e7cb06c30fa715c26484bcc094bd65c02b4a30bfa8576fbe71a00ebdd4b347bd87fe90bd633634bce2d9c6bc38718bb969289ab8777ed1b77eb509b6d9903fb2f89cb5afaa3173af05c410aee2f3eead88bb71a9e68176a9482536a9100cf8
  | 8, 4 => 0xfb60cfe1fa379c3afa2d26f0fa17a253f9d04f9cf9727d89f9357504f8154f0df699840ff663edcbf5f6a090f566aea4f5081779f4260e40f3c7705ef3c70615f2cb3e35f12580fbf09f62d2f04f0c7def10c195edb29d47ed71a877ecfa7975ebd223c1eb1b118eea763147ea6ea30aea3d7e83
  | 9, 0 => 0xfc4a8ea8e6e8fb92e49264a9e2f622edd5db65ebcf043061c1d182e6b8bf67a7b7e8f329b1eed1eca85a47099de1a3178e40320b8c85317c6151ff545b48b5cd51f7e0ff5152bc353939be7b347272a92e27fb1728166d1d20ead852154374e006379493
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0x7a6b60880abc6598
  | 4, 0 => 0xfac924ece7d5821cdacbe7ddd2bd9c07cb648fc5b5dc3722ae185166a7832156a2453c6ea02ecdca9d44011d9ab4687a917fc1887628c7527458ba6b7137fad66b8fe091693f77cb68fdc08f628772285ed5f2c254cf75b24e89d94b48b2adaa45fae4943f62dc5f2e29b9af297676ef258ed6ca2419228818555a7c11b58b4a08558bff06f8f7c903d15bd6
  | 5, 0 => 0x303a7be12f7d13962ccc5ea62cbb486a2ae10932280b4d29276fc130273a03cd27062466255f628024fd8fce2238c87c204fc3fa20048dbf1f6881911f63ee621f3ff2e41ebbeefe1e5c64821e2e33521dc93f651b34c88f1aadb8e91a41430c19f908ef1889bd76188811f51839e07f17b5b42d1719a71916f1541a1687c5901606b3dc1564d54612b83f2112b7e659120b833b11f5b895118956cd0da42e4d0d10d3ef0be518e90aabb3a70a0422e009f78335099745ac0994b023079f5d550746b0aa073850e406f2afc8063b3f8105c385840549d94c04f647e404cb218704b490a804644aa402a1258002504ac1015914d6006c2e1e005e196c0024e529
  | 5, 1 => 0x641e80c064127edd6402be9f63fffdd06383d5096174eecf609dbba25ed2ee745e4d52dc5da9851c5a2f6b0759fe8fa759a31fcd58e3ba8656c49fc556ae90fd5675fdb656401155562f8c8c5441277c52333ebe51233cc1502cf8d74f9e0ea74f8aeba54f7edcb34f6db91e4f64c0244f4611a74eb433af4e3988784cf0852d4c2588954c1e75b44bf6e05a4bd028254b3d1e9b4b113a264a4db78f49ca732c48b31e2947eee9dd4727ef0246dbe4ff455df63e424c949141697c8a41567d243fef65923ef0d82f3c2df8503bec41143bbd43303b5914cc39b938d2381534e735a80fa434ba19483398ea43328d6c553269359431c1473a312aef833114bc59
  | 5, 2 => 0x9c97099b9c121a599bb815a49a2cd33d9a0f1c0d98e88ee098ac9f3b97e5994f97ba13239784e43f97335cba96f9bd66958503489401e51a939cb2439283a8ee91adf71b908e96808ffa64648d85607d8b4ce1d38ad36d198a67118d88b71fa487ddab168788a3e78784dbdc8780a02187798bf9870f5e9d86b67bcb866f726584f75b97814d53bb813b29d28038dfa37f05da4c7eeb86357d9c7cd37d918b777d4011317b3c7f077810d86e77af23a673aec5eb73327bda72ade85572463c407077b5227037e36e6ed732926e2f13e16dd860de6cc3eff16b4cc38d69d5f74169d106b96913ba2e67aadf88672a5a9266fb394566e4a4a166de2cd264e88210
  | 5, 3 => 0xcc5f9205cc42accecc1742e9cc04f34dcae8c72cc970f244c88ed0a6c7b37345c7502fcac6f911cac5face3ec5089292c4c5c95fc32d0239c2d3324bc10a5349c0ccec28bfb9a05cbdc29c21bd41ad85bc3402f1bc218fa8bbffc842bbf128e9bb42f29dba975508b94e83f5b92c1562b88674e9b7c9ae9bb604796fb4a1b552b47234e5b462d040b31c3216b308900fb2bf9354b29bb45ab14a98f2af97f761af4728c5ae734f81adceffaeacc70ac2acb882c4acb3bdf2ac045ce1abfc7a5babb38b65aa8c1cbea94cd7c1a8e01999a89f3f50a7c3ce48a7a2a037a79386e7a74ab247a7152326a6d36beaa68fb0d3a59e4129a47ec6099fde26269d81c22f
  | 5, 4 => 0xfc60e8d0fc43a7ddfbfd79cbfb351bfefad248ecf9f33f17f8c491f7f8266d9ef65bdf55f633e0adf630aa7ff616ae26f534cf8cf3e42f77f21be9f1f1d369d2f0640d6deeb02816ee5403ddee2dafd1ec790b4febdab3e6ebda2217eb367f67eb30d7e0eb13a559ea383576ea0afef5e9516f5ce8061486e7a6e0e5e599cd37e4e5cf14e3d4653de14d94afe12ea970e1089a8ee020dee9dffddcb1df8f60f5de695b40dcc83c3ddb2110a8da96c46ada2f7b9bd9fd8131d9e05b41d8d1c164d8a5b12cd88be0aad7d4a54ad725eb9dd61eabc5d597dcccd3c620bad300701cd293b5d6d1fb24afd0fe5b64d0ef034dd0b00756cf661bcecf38ceb0cf310dfa
  | 5, 5 => 0xffd39d4affa8aadaff968413fd1ef2befcb4bd19
  | 6, 0 => 0x9fcb5a109ebbe39098c25d7093e2e610911c5f208f87c3b08f25aa308e0fbe708af6116087480c80823d0830819e26507fe34f207da5f8e07718ca006c123d60699cda6066336c4064fceff064aef620635360c061d8d11061598f305f99ea205cfd90b059774f20587c523054228aa0539aac40532780f04f7a88b04e9926b04b86f2704b17fe604a8948b048677170484651f0480b0c9047ffe3f0462541e04497b37043cbccc03d928e903ad2c1d0393ca11038bf1b70368772103476c5d03362b2c0321d161031649b303110ccd02f3612b02f135e902c364bd02340657022e05fa01d6d68501274d1f010614da0105ef5a00dcdf5d0083610f0053b43d
  | 6, 1 => 0x17846536176270d7173571ab170cf54f16b7fb861678b6a615f3eb451597aa82156ed24e1539bcea1510aaaf14f4850c14ee7b34145908fe13daaabe137e914f137a99f513696e0b1355dab513146fe8128d91f9126f767a126cc73b11d3967410bd674c109f657f1055e101104682100f20a22c0ef4663e0ee340250ee2dead0edc31b60e5bd2a90e3dc13f0ddbff3b0dd8a4110dbab1be0da417fc0d96b09d0d7e63740d135a2c0ceba47b0cc20b880c8d90590c8208f20c7787310c7697b10c7162280c64a4c40c486d4d0c0cdc190bf4aa210beb935f0ba6d4250b481bf40b46e5f30b360f3f0b008a7f0aba13d40aad76d50a78d0300a1600b30a14a526
  | 6, 2 => 0x23b42c9923879c3a23564e10233b19cd230fe75922edf64222e50d2e2255acad22200173213fdd242137058a212e9d3f210f3ed920d51cf520cbedac20a7e77f20931f0520892eff2003af291fad59251f7eb0e21f691c191f68bf5d1f441b7a1f0fada11f0ecfdc1edd42b81ea9f1821e844fb91e8122f01e5c64821e4f64b61e4c22c71dbbd4c61dab55c01d89a1cc1cfc82d81ce96d2f1cc88fb81c18f83d1bca2ae71b51b0c91b4d2e0f1b4845311b19ad591b1743d91adcd8d11aaf07491a987b911a8aa3971a41430c19e633f519e0af6a19df5b0e1984f448194f438f1900e3d418efbc2718bd0214188e96b4188093ae1850270117e37c8617bd63bf
  | 6, 3 => 0x31b98fa3316d272530d1107f30968efd307e7c933057340c2fee91682fd2b5d52f2cd7672ee4ce6a2ecd914a2e995f382e5c32242e577b1e2e2151762db34ee02d8b3af32d8760052d6ef30a2d337e712cf62b692cab45352c2700862c24b19c2c1064822bc220c82bbcec972b9d73942b70c6b82b3b749b2a7da1492a17a3aa2a08457429fe7fce29f2f43129cefa2b29ca4ec6297ef0d6296efff929430ad1293d0f9b293a2e082933663328ad1b8d2887a2c42787d0b82773e7af2741a989265d3e9925fcfeda25386a9d251bd09c24ec9eca24df7ddd24ce831d249da4902462fd8124437c252424cfcf2424b2b223eec9a623d7370723d362c423d026c9
  | 6, 4 => 0x3ad0d9f13acfb8133ac763403a79c8fe3a5fe96c3a3367ed3a292ce93a0a5ae239f109fe39d46f7939ce0c5039cdfc0239c2d629396bb43a38fd3eae38fab12c386f6e8c386c8e223865780738390bba3836873e37f131743736d9923705998a36e5cc6c36b82d77367393a9366b2b5e365ff35f364c7b7f36359b8d3616f8aa360ac3c83605a7bc35f7e03035812d5035638c4c354517ec353cafa13530074e34e8e32d34df93e534cda3a534691bb83450b3c83445ae663406b4cc33e8bc3933a05d293382896a337ac45c336e540f332de29e32dbab9232c4fc7132aec9bc32a836643271e16c3265b21f32505147320becb932069c8231f22f2a31ecc0ca
  | 6, 5 => 0x474905624737db6f472ebb0a46ccf9ce45dc676445a94fcb456d7a3845677858453170f5451b5d964512659644a1399e4467cf9c4438fc9b4408469843e71f724371074843624dd3435b4b4943563561432275b942f119c742ee3b0a42cf1a73429d0d80426c478e4218742241beaf90417670a1413795b74119bda840f9070440f6653a40f14ea740d61ceb40b54c8d40926d81405619ff3fa5e9e93f9edebb3f89a32c3f82fe9c3f55e5d03f5205d13f490a6c3f2d38a23eeb921a3e94cf953e88ea5a3e2f39053e2736863e23ef483de7e5c53de497b43d6b62853d668c8a3d18c47e3d02636f3bf730a23bd5918f3bb530213b964d063afcec1e3adbfabb
  | 6, 6 => 0x521be0d5520afe495200abe9518789a25108e33150fccde7504c6e8f50478ff5503dc9c65021052750141eeb500b0b78500774444fe516de4f6dcc6a4f62467a4f5d7cb94f54a21c4ecea9ae4eb938664e93576f4e6594fa4e2e39ee4e1286dc4dca231a4dc3e0ec4dad96594d4b33ef4c95ce664c84b9514c6fda844c2513214bd5c6e94b5f04e84b4ddfd64b384f154b1ee5fc4b0932354ac53c154a9c44f94a30892b49e2696c49ba90be499d375d497b97044960e88e494ac6ca490532b448ae2af648aae22e48890b194882bac8487b078d4833bbd94806812648067eca47d2980e47c41e3e47ab52bb47931f07477c66714773e3594767fac047616c66
  | 6, 7 => 0x5e91a44b5e53c35c5e1bb6e65e11b3595e0d4dfa5dd43e5c5db5187c5d49da3a5cf7fc5c5cb709a25c9c46535c864f945c49f1815c382a5a5bec6c835bcc7b5c5baaaf935b42bfa15b253f885b240df45ae2cd9f5ac0ceba5a27013359fac44459cc8e7f599d99a95997240559517100593ea8695929d7575897830e58837bb85830f19f57cda1a45798d4d457096bcc5702b6be5696a9e95676b2b05645265c56358b8655fe7e82559be9db55144b1f54f0b1f954d63a4d54acd5b554a0402a548c9fa8541d8d6b54109cf853fa5ba253dabe805323fff552f3661552d8065352b28798529e572d52955511527f8d3f52705e0a5252c5fa522e1c305220fc41
  | 6, 8 => 0x68390cde681263f0680b1eea67eba14b67658134673a45e0672b8a07672a5a9267295ba766b37a416670a17666395c066633d54a66151bea65e4eb5b65dbcc5465d6edba65b239376593034964cbbc09649d446264919a826419033f63ee59b963ebab3e63c88cbd63c5579563c2a82c63a9602b639db526638b12a16364aff3633c9c67633a70b362902cee626741dd62549fcb622c2dff6204ef3c61bbef7f61b984496174eecf616ebe6d612d7813608f9fc2605b045f6051b060604ae86f602adb075ff3bac65fc276335fa2c1735f9109505f9038105f6c676b5f6818c95f4f20625f4372645f3f80e95ee994215ed7d9e55ed06b9d5ebc490e5e952e5d
  | 6, 9 => 0x729a2e3672748c7d7267d1e9725d1954723f5d407228ca877208bac671fad65d71a29657718778207121dfd670d6973770d11e1870bcf72170b8d6e170a7f2b97077a39d70740a5b705f16b1704cfb736fc3bb326fa1b90e6f6116666f48fc066f1e7fb66f07c6f96ed799f36ed5917e6eb1d46d6e864b606e745f806e3635206e2765b96de7b9036da8f16e6d5cff696cb0cbed6c9214836c8696126c0f35376c0184516beb628d6bde083f6baf3b056baa9d5c6ba5bec26b8ea4e26b7873776b72608f6ae4f8f06ac50f9d6ab772f06a9340dd6a8095b56a22d53869aeef2169934874690909ab6906378c6901ed9268f87ec968bbc37c687a3408684a38c7
  | 6, 10 => 0x7e4597ca7e0896057deb84ac7de07b007dab91c27da431f57d8080ce7d7869197d171c0d7c9cdc6a7c84170d7c6061e77c471c5d7c189df27bfd3dbc7be312eb7bade4fd7ba5a7347b786cab7b7473357b08d85f7b05f7c07afdfb087a7f69407a2e435779daa46079d8cda079d821a679b5ca9579835bf67979dfff7962d47178ed936078a0cc0978892b9678654da37842207377b438d477a72d21779fbd3e778056e9771fd6e976fd837676ec399176c55a05767ca2ac767742487675d63b7669806e764c0a82760c7bb575e2eea975ace18375a302237585e584755b34bc75370a9a7500132c743eb56e7410dcf673e29f85738c119a7361333b732883dd
  | 6, 11 => 0x88702423882fc51287e4c4df87d337368773350c8765d3f88764ba9e875b20e6875aa0e68759219786c441c786a72670868daa9d866dcbd6860cfa3285e6e52185d1609d85cf829185c46f7585ad0753859050da856721c88544732f853d3b9284d0564f84be9c52847f05e0840e17ba8404f04884029ab783f9d14e83b24e0283592f87831b1a79830d10fd830009b582d41efa825ddff5825a8a8481ef425e81d8f4c181c5c03d814557cc813e1270811612fe8108e6c280fe645580f000f0808e098b8088f4b08042b02d800f96b37fda6b057fd8b3897fa798b47f7b57037f4eae817f2760ab7f22bf887ee806767ecd43277ec540d57e87c8ec7e50e0ba
  | 6, 12 => 0x94572503945692149438fdad93be184d9393f51493913b4d9354b38693492c9e930a81f092f618d892dea2f092881ec4927d453a92515ab5923aa07091f7132b91f5a9b291b8169291b3c54c916babfa915a1b65913992f79127a2b7911759879110890990b9638990b10154907e41b69079bb1c9017ed3390003b358fdd71718fd6430b8fa7b34d8f8285978f79dd578f4836658edc206b8eac397d8e8977828e6cd5248e69249c8e2cba2b8de932958d241cd88cee7d588ce717e48cb9290b8c9192788c0bef8f8be88d698be6f3788b94471f8b41d8808b3b15cb8b1ba8128add73d28a1910bd89a95807898e714f897cf7918893865d8885871e887913bf
  | 6, 13 => 0xa12b7f46a0fb8c71a07900bea069b35ba0451469a0216beca012c17b9fef535f9fe39c789fbc4ce59fba65459f8e8ef59f41ee559f21cb619ec99be79e90c0039e319b589e20e4089e141ec29e01c9679d3434959d32c44a9d238a899cf526a49ca13f4e9c7745929c724c029bcbfeee9b8d37af9b8474189b41b5059b0fb8149af4d9b29af3217b9aba07249a9d83319a3079749a1d25579989986a99860861997dbff5995597249906a84c98e894d098bf2b7698ac9f3b989fc22b988d8a31986a7a8d9834d72598193d25975b739d9729b72596f6ef0c9695316496693d42963c3b0d96284e76960d31c99588562d94e18ac394b831f294b13d479459fda2
  | 6, 14 => 0xad2f05c7acad46d3ac98ab8fac2e8ebcac07b575ab275235aae32611aac9db5baaa2fc10aa4dac8aaa250c60aa03fa0ea9f8d678a9e8a4aaa9e4ef62a9dbcadea9d9972da9cb3e1fa9a6a2dba996d8e2a98b4affa947d226a934a425a9137454a904d3cca8f06ab4a8e921dda8ccbcbea8c59673a85a0c6fa7f45d97a71f3b27a67e42e1a656f459a63d2b6ea6312a87a6263215a5bd3603a5aa61c6a591aa74a57cd773a564a674a50813a6a5077101a4eaea09a4426dafa40c7c8ca40902eca3f6967ba3d352caa34b87e4a34a4db2a2f33fcaa2ea9daaa2d45d3ca2cde4d3a2ccc014a2ca8355a282471da2459c2da1e05860a1553658a153cb60a12db15e
  | 6, 15 => 0xb7f2c766b7e4d7b0b7cff71eb7aaddefb786fdebb7550222b750c659b74e1d3cb71d3a9cb70e9e32b6f539f8b6d1a2a0b6aa00c3b667dcf0b63c4da0b615b48eb5d2ba01b58abee9b50dd1e3b50bb34cb504d716b481fafab461c2dbb42f4afbb423e63fb3e17f5ab3e083a7b3b53ea4b3aded98b2f71fe5b2cde0c7b2788278b256bfddb2073fdfb1fef3a7b1fc06f4b1be471ab17f452ab12e2a57b10492c5b0e44527b0c40563b092f673b053ff01b04d42aeafeea6b5afe39c56afd230a1af9e9e23af7b8d8aaeff8942aeed3e06aedb0bcfaec884e2ae84dbdfae3e749dae309759ae0da43dadef4415ada2b68fada09c38ad72d554ad542531ad3226c5
  | 6, 16 => 0xc5e35cc6c5e2a7e1c5df4af7c57ee7e6c56ed019c5465084c4e1a558c4c5e403c49e4a61c44de86dc44d0beec4391ff3c4093971c40243cac3fb785ec37f6f54c356afb0c34279fcc3346dc7c31e9031c2905d01c23751adc1f03486c1d2acfcc1aaa522c1a8b0ebc1492004c120b636c0c1bcd7c0799adbc0785802bfc2ab3fbf6754ccbf4b1f1ebed6062abeb71c12beadcbb7be9bd5d8be847dbbbe69f5d2be3f1379be13835bbdf8a62fbdb0a0e0bd963be4bd89f0abbd82f9bebd729bf8bd144660bcc6f6d9bc8e2d39bbec2602bb7e20a0babf1bafbab2f63dbaa8f9ebba760a8eba6981c9b8d9ab77b890641cb87e7d9fb8247d95b817b7cdb7f51dc9
  | 6, 17 => 0xd343067dd318bf07d31217d4d2ba7823d2a85e4bd268c0e9d242bdf2d240fe8cd1d99415d14f12f0d10e222ed0aeb1cdd09221e6d0632de3d03027e8d0209733d00d57f1cfee747fcf59f1e7cf2c8f40cf2b0cc1ced238cecdc26e6fcd56bcebcd55f1a4cd269673cd078d81ccd9a852cc4874e8cc216f79cbfcc8eccbf32418cb830e68cb4a3c75cb1e7868cb0823bfcb021903cae40267ca647443ca577d39ca30277aca20adbdca1558b2ca0c2256c9c888f0c9a78db3c962d239c943e547c8d2dd89c8c6cdd8c8a552a2c84d9f81c8093a17c7d86a91c7938974c760dfe6c74be192c709e3edc6549e2cc61673ccc61539abc610b784c5fc9d6ec5fc62c4
  | 6, 18 => 0xe105752fe0e22022e0bec56ce090121ce0751ee3e0426e86dfe26f9ddfce86fadea8f752de5ea8fddddd224dddb05bd0dd91e1eedd7a075bdd4956fbdd24b1dbdd1b823edd10ce3ddcff5539dcfd2ea3dbf95d57db8bd4c7db1b23cbdb01eb87dafc413ddaf17b95dab3e586da857373da5eb2f0d9cec274d9800af3d96c7040d934f6c2d91de73cd8b65051d8709754d82e99c4d7f2bb2fd7ce7247d7a6ff93d75b95afd7431e7cd738bfafd731c343d71d01a6d7166901d7159617d6d1c911d697600fd691fd93d6795e6dd66e3335d5e71a5ad5c388f7d5a2a677d59a6194d54a8f3cd5090cbed4f8a10fd4d0ac39d49ceeaad455dd31d4208d40d41f0e3c
  | 6, 19 => 0xeb2db079eaf4034aeac94e4beac6ee9de9c28620e984df62e96f16c7e956ed85e93390bee924e028e9240310e8e8d7abe85a7334e80e5cf2e8068c1ae7ff1d80e7f7d38be7dbcd01e7d69087e7c2047be78c2e6ae76fe353e6fe0e09e6e7b19ee6d0b15ee6c8ee29e6c15dcfe687fd0ce669b62ee64ef2dfe647cc78e6423134e6352d49e62e18b2e5d667a5e5c08d56e563dd9fe53bc5a4e505bc80e4e58da6e4b5c358e49f07f2e4886e8de4541731e441578ae43df56de3c8cc15e364ae4ae3587f8ee3421a3be32b7733e30e28e4e2fbe6bee2e507f5e2d17b14e2ba3013e2b947b6e28da06ae22d29b3e20bc501e1b25da9e1ad7f0fe175c084e13b2d99
  | 6, 20 => 0xf5e3a240f5c1e1c3f5683a0cf551f569f50ded00f423a3eef3c7705ef3c70615f3b262b9f3720820f33e5d2bf32d259bf2eea926f2cce83ff282c1fff2403a61f22a24c2f219b913f211cff1f2107e5df210796ff1c1c6a9f1921007f17d94bbf16dc782f162c005f137db60f0d588c1f0a44c0df06fbd6ef0659e60f017830feff7a5e7efecba55efcb140fefa70a3fef3722a3ef114a49ef03cb9bef024fd9eeddd63deec9de11ee8131e8ee356bceedf1694eedb41a77ed668db1ed513249ed37ad7ded3349a0ecf5d78cecc31e0cecafbd77ec790b4fec00b598ebf985c4ebdcaaf2ebdc84a9ebaa124ceb820f27eb6620eaeb57ed72eb4c8a75eb4b2246
  | 6, 21 => 0xffd8abf2ffc3acb5ffc28383ffb74d7eff26bf26ff0ef591fefda06bfe8f45a0fe45b442fe21b5ebfe16e11cfdff9a33fdec852cfdc6d938fd558b83fd43e30cfc42f374fc293f8cfbf268c0fbb2b0f0fba574e7fb9af6d0fa9d3dbafa768b2ffa479b56f9bc3dc7f98050eaf9357504f90df00af90833c2f8e8886cf8db8790f8d5f454f8c938b7f8a09221f85dfc0ff85d8b1af840c2b7f83c90ecf823038bf82038a8f81fae60f8002f82f7fff045f7fb6d57f7e0a60cf7c9312ff7a83b97f7578d19f74f6cb7f74ebbe5f6ca00e3f68080f9f61aa066f5fddc1d
  | 7, 0 => 0x4d594b904c0905904bc960004b4461b04a55039049d7081048d857f0485de5904507e8104349100041bfdb90410f8d7040f5f9e03e1714b03d30a4a03cedbbb03cdb3bd03cba668038a0d92037f8b6503671dca03561b620341381503383665032af73b031acc640303c5ba02ec065502c70b1902c45a5d02c364bd02b79b29029e0587029823e70293f7130291f0ce027df83802728abe026f9482026c19b90258310b02510fa8024ee056024da7e3021d7f2701e44cc101cac8f401c0569e01b56e55016b89ab015e611e010b482200ffc1b100f8c1d300f398c600ef036a00e948ea00946da80090351b005d57c60045179a00438b310040db2e003a4b1b
  | 7, 1 => 0x9bf90ec09a623b509a1db520985e9a6094847d20946e972093d3a0d0931534e09277172091bed09090ca4c408f32d3308e29b7908bb5e7e08aea4ec0883908008816f39085e5c6e0859727d084c8ccc081d8f8507fab07607c4997207c3db0207b3e0e1078d9b75074b5d11073c14fd0701604906eee07a06ebc43106df593606d3316806d2358f06d1bb8e06c2c24006bb0b0606b668b406a7cf5806a5a764069dfb94067323c6066f8a8f065fd3b70650b1ea0637949305d1600005d0a90605d085fc05c5523305bfd8ae05b5e262059437fd056c2e1d0561bd580552bbc70550bee505429d3e05366d1305120f3f04fe854404fc722e04f38ed304eeddb5
  | 7, 2 => 0xdf008fc0de116c00dd8a4110dd895d30db54d5d0da9e74b0d9b85550d8bb4fc0d85dfb30d729d4f0d2dd04f0d2916490d1c33200d1b59f10d1897820d174edf0ccc914b0cbbf7c40cb877220ca5e4930c9299040c8920b90c85e1e60c6135820c3f75ff0c325c530c3074110c2924e70c1e1e630c14031d0c1139b30bf7890b0be789c60be2a5ee0bc5b1920bc548440bbc2a4e0bb6a5af0ba681eb0b965b7a0b8e2c440b7e9ed80b6f1b2a0b52b0bb0b32c3ce0b27d4b00b1e17670af77d890ac657090ab97f200ab009660aa8d89f0a9a1d4d0a84f76d0a6ccce00a523fda0a4fe86c0a3021190a2d50ec0a08dd9609facd5b09f1240609e789c009e502f2
  | 7, 3 => 0x1265cb69123ef822123adca1123994f31237c2ee122d3b4011e6198e11d0f8b1115d7a96115a09c11156df6111049d2310fb4e3a10c811a810b15a6310a02305109cb76c1094954b108cedc1107e8524107e5ada107dfd4f107df181106a620c105eec321059e512105231a81050b23c1049d9481007aea90fdf60620fc5165c0fc190ed0fb7a5f30fa05ffb0f9585250f908e4c0f8389560f7bcae00f74b3680f71eef60f622ec30f3fc1b20f3be64f0f30941a0ef476040ef12a110ed76d720ec2192d0eae93600e88c15b0e80bd940e80639d0e73136a0e5634e50e3e20af0e3c12740e1bd4710e1627570e03822b0e00d5000dfbab0c0df5f33a0df5ae5a
  | 7, 4 => 0x16a86830169f69ed16922d87168dc4a11688441a16851a15167977871643fc681640733a1615da911601cfe615f6b96115f5941d15f1694115e79b2915d8db5615ce7d9315c555ee15bc22f91586a714157ee4c1157bd2ce154374e0151cb664151a9657151966b914ff114d14f4850c14dce16814c6ce8714c1769514bc287014796bb01458a399144a72b8142ef68b141c488813f56fbb13f30bf513e964e313cbdd4713c7bef813baf3de13ac35eb13a2380a136649921349037b1348eb4713489932133de993133d4dbf13338405132c88a9131eb46313180b12131350c6130e143e12ede51712ed567412e846a912bebc7412b64ec91289389712695448
  | 7, 5 => 0x1b117b2e1afae8d81afa74f51ad149021aca57111abf9ef71aaf525d1aac446e1aa54aca1aa26f451a8dbaae1a85062c1a5ee8db1a5b90111a4fee7c1a482b401a3eef1c1a3e6ce01a3907311a0e95f619fd4a7b19e312b119e01e2a19b9ac9d1988ef97197224aa19634af11920441d19087ac11900f4e218f1983d18e44faa18c0090418b7082118a37e39189b5118187c16071876f8da18546a5118454ad21834a04e182b3a96181c94e4181885111808da5c17f1950f17d19f6d1775a5f6174ea8bb173131d11712bf591709ad0e170757131702efe117004fd616edbee316e9554616d97b4416c8d26c16c0df8916c0afdb16bf331b16ba78cd16b19519
  | 7, 6 => 0x214e0295212a13f9212883d22126a346211b92602118d70d20fb7acd20ead85220c055a720b9ca0720ade574209eae92208f30be207c234f205e727a205993e02042032420119c7c1ff7debd1fd58e9a1fcf702f1fafd28b1f791b291f6f56521f2e66891f14d3f91eeffca41ed4ac061ec984b91e8f61481e7f17e01e6d87801e59f2fd1e4e94591e2b81f81d96d1db1d7935ab1d50ed2c1d4b58571d3acbbb1d1e59951d115ff81cf9147f1cda790a1cbc8feb1caf863c1c5313d81c1aa4551c0fcd801c0f44421c0ecc0b1c0a1aed1c0002e81bdac02b1bcb1e011b901e3e1b722ad31b6d6ad91b6806801b5d9b5a1b4f4f561b36ee5c1b1e9fbe1b15113e
  | 7, 7 => 0x266809cf264d9ef02645d550262389d826090c9525ffa77825eba58a25eb9a4f25c20dcf25b89ca6255afdcf2541d71c25401fce2536382b253321d425307645252f2b79250e734624ec22c524e68cb324c3a7f824acbcd424a238a7249ea49f2491363f248ec8c6246080f2245e6b93244073002436a2242430bafd242d3dae241fdd6623f7079b23e1f5b323b8a04d2394374923943489238818e4237c72ba234f98d8234da6f7234663b22307bf3222f4dc6122ed2a9d22ea0a3e22e1507722a3bbcf228381152271f9d5226d7d8d22478b582240cb67223c070c22054d4521ec610221d933fa21d5daf421d5d99421d0b7e82194225821804973217ed196
  | 7, 8 => 0x2bd1ef112bc2e0df2b9e69762b8a005e2b6fe1f42b2345292b0e492d2a9d5e432a9c59e42a66e52d2a600a322a402f702a18bc2f2a06c5c129fea26729fc7cac29fb41cd29f9378229f3057129e9720629e4b49c29d6468729a475cf29a03af92961394b295ab7b0294b29b9293c1405291b364b291addc128d5a61028c3ad6928b1d6b6287b48c82867bbc1284a101a284791a4283cc2242830f4332818958d2816e4aa28166d1d281501572809dcd028030256280201ff27dfa58f27dc2b2e27d923fd27c4d6e327c40c0c278ed9b7278a98822750c8a327449b9d27319b31272edf85271d2a43270b4b6d26fee6dc26e53e4526d9a85026ab32512679ca31
  | 7, 9 => 0x308aa7023080456e30784d3b30461b0f30337f123030a1ca301ac193301a7224301213942fc1e0a32fb8e6dc2f3534182f2416f22eec4e8c2ee6632b2ed020992ecd914a2eacc0e92ea80e0c2e89b63b2e6ccff22e6cc0122e69e5f32e62d14c2e5ded212e585e852e4204292e27fb172e142d542e0cc5e02df8a7ef2dea47f82de9fe032de6c5012dc9482b2db2f85c2da109062d9615e72d8cb9b02d8519242d7e127c2d742d402d740e4f2d39292c2cd063c72cd044172ccdb1ea2c9f40e52c9e4ebb2c8b57de2c859eb52c79cfd82c74526f2c5c146c2c50f7382c41a0912c40e5052c3d76f72c2d1f692c2992f32c245b912c06e3c82c00f7522bd32d32
  | 7, 10 => 0x3447be90344342de343855d734325a693432143b3421a4aa341163a9340f70483402c4603401f3db33f2764433e348ac33cac37433c34c7233b5960933ae898633847d60336a75d5335fc523335176c4334315ad334254473338576c332c539b3324d4e23303deac32ee024532c2277032c02acb32bc1e1b32b14749329723353291bf37328d7b4b328ce8d3328b5c97327ab5d23276ad383255c653324d5c0d323ef19c323564fd321c66a33216261031ea0dee31d4871731bd484f31b7b78c319b8e58319540ff3193c8673174dacb31636878315eff8e3121ba7f311e9a3c311941ae3103762a30fd0b4830eb3fd930e88a6930e0719130cb2147309c79a9
  | 7, 11 => 0x38a7d1113896325a3894c127387d5445386ffb1c385f0678384d475f383a9e02380519fd38013c4b3800cd8037fa6f0237edc88137e605ea37e2097537df62ac37bb321a37a81c2037a246eb37a1635e3772fa90376c3164375f5cdd3759bd6437384d7937302836372e9e2036f417b536f0718836ed612f36da5a0636d8ed8936d7e44436ce973c36ac088336a2da9e369f6bd136935b40367bd5a1367b195c3664eeaa3661fa4d3661585a36588ac4362ff38e361be1fa36097adb35c2282435be875735bd027b3564561135274d8c350c99a434c6247b34b9fdeb34b1aadd349472e3348b046b348967a23484e9a1347272a9346f109c345ab6b3344e40c2
  | 7, 12 => 0x3dd1fe103dd17f6d3da14df23da0bfdf3d9719433d7a9fc83d721bb83d6c9e723d6349763d579abf3d54f7093d4d67523d3584653d24562f3d1ae4b03d1635e23cea84683ce8a0443cc1bad43cad51bc3cacf2c93c9899fd3c5f0fe73c5a9c083c4f9fde3c40272c3c1e34193c1ad6f43c04dab03c0486363c015fe63bdd90943bd152e83b76870f3b7611f43b5f616c3b4ada273b1cb1ca3ae14be13aabe0593aa231613a9a6ebf3a66640f3a3233e03a2974f63a2491223a0d685f39f3b6ab39e7b2e639d9d41139d1ee6039c33ce439a7684f398d370d3976f1273960f5ee3942f8b1393e1a173939be7b393395ba39079e3a38f0170c38ed5b9a38d0c2a8
  | 7, 13 => 0x427e4aff424d2af642495207424790db4241eb9a422a361942277da0421aeadd4200345e41f7d35f41e062a841d70fd741cee38e41cbe2ff41c0898641b7971c41af1de7416a8fa841651e0e413ef6a04120360c4112dc84410effaa410dc2ff40f3274a40ec63bb40e4d03740c42bc640bb4c4740a923ea409f96f44073e3854057eaba403ab1e04037d83e401d7b9b4018e2f5401732ea400bf2203ffecb513ff940e03ff34fdf3fdf5d043fbbe1893fb384a03f8891a93f5d56283f54d7b63f352b7e3ed9c8683ed5314c3ec7cbd73eb3eb7c3e9009083e7581bc3e71f9193e61474b3e3caa643e3940c33e34c47b3e2a400c3e18c6863dff5e2d3deb4091
  | 7, 14 => 0x482b2fb0481002694803dde247c41e3e47ab52bb47a5a77c4792780e47877232478414584780696f475f54fd4759516a4742d46a4730840e470f814d46bf85b846a3b259467c0d4f465c0c8e4656b542465633a246479fa44643b8724640df47463b4175463462034606787a45d70f9f45d425d145bb241c45b6382e45b3b9ae4581a559456d38a7456160ec453170f54501d84f44ff89ed44e2ab7344c34ea544b1e62644a45598448907254483b6c8444fdd7b443e72c3440ee9ca43fc74ce43adc10843a880dc438ff80c438f9852438f17a9436dfdd943624dd34349669a42ab416642aabff942a46c2b429a04c042939bb4428cbdfe4284f21b42833005
  | 7, 15 => 0x4c8ea9ed4c819cc34c6d82334c59069a4c47a3fd4c45d5dd4c428ac44c3773104c30a5d44befa8834bedff3b4be7e8894be6b5654bdd7af14bcf33974bc8bf2d4bbe08174b8c1a7d4b6e75184b6107f94b4a24714b2c9a804b28d3ed4b0f775a4b0b04444b039d2d4b022a174af86fd24aecb7414aeb48004ace5af54ac9c6be4ac0d4ad4abeea564aad26eb4a89e42f4a6d22344a591ae44a44f6704a4478b14a37f1dc4a19660649cb09b749c3c61a49aa65d449955fe1499151a0497501e64965ea2049507934491ea744491e39ea48ed105b48e825e648cff0a748c74cea489e8d68489d33e34886d033487660ff486f84c2483ffd6f483b48524830773a
  | 7, 16 => 0x5094985650872fcb508641435082696e50649d0c502ceca94ffd05514ff268834fe7f2624fcb43744fc1cf864fb997804fb4f2b54f759f684f6ba6234f6022a84f5d7cb94f5d52954f52a6254f430f7e4f1ecf304f004f7a4efd138c4efcb02f4ef444e24ee8c38a4ea7f8da4ea590224e9cfdd14e9a697c4e9076554e8f13034e7690314e763d374e6885d34e538ab14e5293eb4e39534a4e33ffa04e1cd95e4e145f7e4e136a254e0baec04decc0684de6a1cb4ddfc3894dd23c5c4da1b9694d9fc8b94d99e53d4d99cc4c4d6af08e4d57fd844d3fa77e4d3cf5a74d3bd9974d39c3994d1e16e64cfbfe6c4cfbbda24cc97e4b4cc860b74caf83244ca3a781
  | 7, 17 => 0x55e0fee355d34aa255b6d4da55a224fc557d2034556b7440555d455b555ce01655556c76553faee4553cc353552fd42c54fa724954ccf13054c544ae54ac2bc254550c06544c7af05421903754217663541cc958541af3ee5411dbc153d2ccfb53b00f5c539fb70c5393344c538a4210537b357c537a4d1f536ab4bb535ccda9535b62e85350924a534b739d5340cfa9533d7f1f53397151531e5a63530e8c2f5309f417530297df52ce3a2d52a50940528dd2c452871d2552800b7b522ac29d51f7e0ff51ef08eb51ece33051e0107251df107051b6b99151aa14cb51a092345167e68a5166b0b75152bc355144f3e7511f940450e8475c50c2a58750a38721
  | 7, 18 => 0x5b106d935b000e1e5a96f2825a7fbdeb5a5182a95a3f7b9a5a0e93405a047ff659fdbef559e62d8259e17c8959c8cf2059b137c55966aff0594eb5f8592c1d5f59202082591d7cf0591bef805900d3ad58e8083a58e50efb58d5b13c58b98b1858b83f6f58a5211e58a48dba588e816758805b46585ae0a95853dd415839807d58375ac2582fccb2582c8ae85826a7b75817d20b57b6c7f957b6933e57b16441579932c757885876577b44c15766865b5760ea265745cb64572e981e572585645718bfef5708669e56fecba256eac05156e6f74d56cdf8a9569dccda568bb38756526125563ce015563b8848562baab15606a5fa55edf63855e7d72655e1867c
  | 7, 19 => 0x5f7fb1825f7164c15f62d6495f5c84575f57c1f45f263ee25f1db4ec5efe60065efb89055edf2e365edec3ed5ed06b9d5ec50ac75ebc490e5ebbb94a5eb2743b5ea9c6bf5ea0d3125e7f457b5e691a375e51bede5e4bc2695e0233405dfa4c645dab857e5d9f602e5d974a875d8402bf5d754deb5d6803cf5d411d0d5d301c7e5d22bb445d17152d5d12de995d0dffff5d00cc4f5cedb5ce5ce806785ce1188a5cd6c5485cd654d45cc22abd5cbe27385ca399845c864f945c7f7b4d5c71d2d45c4d3a2d5c31f52c5c1b7e4a5c0bc0de5be7b2ba5be2dcc85bca18425bc797c65bc24bfa5bc1aff75bb3b2f65ba815635b9396405b583e615b50ff905b48b5cd
  | 7, 20 => 0x6410bdec63eeece463e3b2ba63d6f79b63d1044863c926c8636e3136636deb8463550b826352b048632a4d406329b0846327249f62ef90f662e3e0f062e2a66062cb6ec362bc4a6662a87bde628eb2db628b1b676279e618626d2d61622d545a62296f19620d8c2e61fe2a8861e3caca61d162b261b50e896190b62a61749a7d61714ef8616d99dc6153c9946151ff54614a4f2c613cf1af613982bf6134fac060e48f4960cc164460c4cf4c60c4728f60acd54e60a38f91608f9fc2608e0a946089e37a60758eba6073424060721b3060658b22604ae86f60324b886027b2cf601d656c60139d0560096d865fd523fc5fb9caa05f9e22345f9c5ee75f941f8d
  | 7, 21 => 0x68b207cc6896ccaa688b67e168879f12687a5d57686801a1685cb3ee6859ec6f67fd164467e0104067df3f5967d22a4c67cad3f167bed975678280a9676d1cb46769241b675dedf1672e5f96672005a2671e3e7266f6cb4966e9f28266c9a84766c5765a6695fa6f669590266691002a666f69b566660a556663b367665ed4cd66531bc166252aff661c5120660ffaa3660f821a660853976605d5406601018465d6ab2a65d0427765b58a7665b32e68658f95d7658abe786588dffb653383e8651d18176517b4f864e6a23064d9fbad64bb05f164b4981364b3041264961e53649411ae6469f7f4645ae4b664599449645832df64507150644d32dc64270f85
  | 7, 22 => 0x6deef8e06de4e67c6de023646db0a4576db0131d6d8ba97c6d827dc56d7d8c946d62b2fa6d5141fa6d4574096d3d54786d3390e56d2733f46d2730ba6d19fb966ceeeb8d6cd0c0e46ca5489e6c9b8d046c8bf2bb6c882f616c6fa2916c6cfcee6c66dffa6c3947aa6c2cf10e6c1b8fff6c03ff156bdfff0e6bcc73d46bb5284f6ba758826ba0e1c26b923b7b6b80ecab6b75171a6b67775a6b4f0a5b6b321a406b2f68696b2edbd56b13e66e6af849be6aef976e6ad56e666abdfcf16aa3b20b6aa1f2d76a8f71836a84ba6f6a5a2c736a5139a26a44f61b69b0f00a69a5f3f8697be69b6968ca9569498a42691558896908816768d2396a68c45daa68b47eb9
  | 7, 23 => 0x73789424736e37ae732883dd732203e8730eaf28730573957302eff272c58df872b0652f729e8d327296f6bd727381b3726a759e7251cbe7723bc38c7237e7ea71d136a871b2ce91719cc06971893d137150fda7713f2db07136ee63710b5c6470fc661870ec8d9070bfd55470b58981708e4f4670740a5b705a6784705182ab70163e1370107cda6fe81ee66fd4c8506fc3bb326fae96e06fac5de16f9c09bf6f912d356f82c8786f7825946f5099bd6f15b0576f0077d86efde6bd6ef894b26ef09f8b6eec4f1e6eeb66f16ee8e4df6edb913f6ed664416ecb958a6eb550d36e983a326e90a3d06e8dcc796e8b44626e8034f96e6e034d6e4e78116e0166c7
  | 7, 24 => 0x796eafdc7963f71a795efe34794d061c78eed5bc78d40b8078d04bc178c4707178a7e1527897aa7a789069c578819aa6785f86fa785ada23784cd742784220737831f95377f257377723f1b576ee691f76ecf90676cb5edf76b27784769c2df57691d6b3764f6fb7764d25a1763e13ed763701327607700f75e56df775dd8ce275d7864675d3485675beeed375bdc22c75a8b81d757b427b7547fee87525d61d751c57a97519ca097500132c74fb877274f7b09c74e5882e74c65fcc74a90ca4749cbb5a745c78057432526573fc55c273fb28e373f936e973dbca9d73c74ae173b2c88573b22ef873ae376e73a18ccc7382259a73811ae57380d116737987b2
  | 7, 25 => 0x7e76caa37e682b717e5304a97e4eda057e2eea7a7e29585f7e15b55b7e0f74597de2a1bb7db450387d9bb8fe7d9ba2f57d9b87b37d978a497d759afd7d5d94707d44d7647d3bf4ef7d2e88387d2d05e77d2bd44e7d1323397d1242987d04b50c7cbec3257caad30f7c8fb23c7c7b25b37c23bad17bc867277bc850357bb775b37baca7c17b7d03097b4336137b2de5a37b2ce48c7afb7c6c7aefbc877adc7c2c7ab42d8c7aa38a6e7aa03ac37aa039ff7a99baca7a9960327a8fc3f67a8f866f7a6bd4a37a493a397a4261d77a2473d17a1dc61d7a1d5bd47a18b9247a0de3a97a0be7da79ffde1579e6672779da257c79c9158079c62ab379c140ca79aa4d0e
  | 7, 26 => 0x838df37783821d328382089983543991834a106983403eb6833ebfe28321d7d982e8721f82cfddd782b53fb582b0203482a79e02827c9890826247e08243a85e823a8bbc822cb1088221a4c6821f2dbd820ad4a68202398e81eb109e81d81b2381b4fce181a1be418194aac7817c7ffc81785d35814195f28123497d80d9fe0180d6236080c0ab6680a99f668093816f807be88a80585b3b803802da80313fd7802126ca80138d12801132df7ff37aaa7fb96ea97fb3d6997fac15717fa99b9f7f9c93f27f8bcac37f8398de7f6a5e357f67de9a7f54265b7f315a127f0d9de67ee7aa617ede74147eb5d7bb7eb288987ea42c0b7e91b32b7e83d9e37e77dbba
  | 7, 27 => 0x88e0429088c76e6c88b8b54288b04cf788a7247188a4afe0888202d488545c548837ae6587fd5bd787fc967e87fc4b2f87fb938087f6db9b87f609b987e09e0787c3573f878129aa8761aacc872dc862870a035486e70f4e86d345e786c9e0f586ba192b869e05b086913996868978dd8678c9788671ac5c8669de958653c0c58649cc00863fa9078630ed8f8601705585df4ce085dacfdb85d8e69b85c832f485aaa8b585a4a73685965b9b857efdee856caf4f856c0a868569b54985544cfb851fa70d84f3a3e484dad8e484c80476849921a88472144284706c2f843538ce84242e9b841987d083fcce0183f1de8983ee021c83d30fb583a55729839d2b43
  | 7, 28 => 0x8dcd482b8d8965618d36f7d88d003d9a8d0028e78cf3ab0f8cdbb1288cc3f5558cc22aa28cbf73998cb357df8cab8de78c9a3c978c8a09208c85317c8c6e4e828c5ae9a48c591bf98c40d7d48c3456048c200d098c0d665e8c00c5668bea26058be6f3788bbd1bfc8bb896518ba398738b8fe09f8b40623d8b30ce228b2862cc8b232f738b1474218b094bf28b05e63c8ac839848a8a55ce8a7c112c8a75a5348a7478398a5952bc8a5866648a54f6fe8a3bfcd68a319f478a1e4fd88a10a5da8a103c2d89f510e789eb87b989da492889d04bf489cdb43289becce089b233f5898a8a0a8989e660895da1b2894963438943bf97891b0ed188e4407288e20a30
  | 7, 29 => 0x93572ab29354b386933f3d60933ef809931d543a92f24b6092f1b84f92c3ea1d92b800e692a0108f9278f0a092772dc09261170b9252b1339220954e921eaa139217048f920b84029201643891f1af7091b3c54c91a49ac791a142fd919e9126919600d6917bc31b9179589c917100a591439cc49139f0c69133f65c91333c7a90e230c690cc71bb90cc0dcf90a09a539092b3a09089697f906127279048d8be9040c77e9038994b9026eef98ff8c4bd8f612e6f8f2d262f8ee23e138eddb7338eda59068ec194808eb92c358eaddcf08e99cdcf8e7b706d8e47c2598e40320b8e3a2e098e24e0a68e1f01a08e0db95d8df737568dee8fcb8de006c58dce65ae
  | 7, 30 => 0x9792d46a97884e9d97846858976766d9974cd2449748c9739726e6789713adb197042fe396f3123496edf95096eae20e96dc520396d8319496d1aac096cc1c6b96ca173b9691be4b967c6660967b4bd796609285965a4894964c974a96462ca29643fb8f9633d3239621db199620808a961637d9960b327c96006bc895dde1dc95da229e95d6d32a95a9182c95a3800c95a2e1619593bd8d95796540956d8d529524d098950ceaab950b814e94e7cbb794d015d394caaeb994c8def094b3b8b29471d26b946d37359448cecb944531af94334f06941337ec9406df9593f265da93dfc97393d0659293a4f62b939e3f0d939b2adf939b1220938f92c8937e4a1c
  | 7, 31 => 0x9cb313d29c81784a9c7516dd9c6a92e59c4bb42a9c25251a9bfb77239bfa8d059bc63a009bbe73419bbb01c89babe06c9b9d00ea9b98f6929b8e48e89b43db479b11eefb9af606529af003c79ab655b39a84535f9a78d5209a3f52ec9a3079749a2d69a29a2bc6da9a1add249a03af5799e546e099c130c199b9919e99b1ad399997d5c899971e03997b16b2997936269977f9a5996e2540996b88309962fd18994f2f3c994a8923993a42ea990cc73099022d6c98fde86998fb55ae98f87dc298f5b91698f4eaea98ea22b498e7582598bb926f98958b3998869346987b4e019878c62998274bf397fd07fd97f5cd6097aebea797ac99f197a2d448979e5bba
  | 7, 32 => 0xa09ca2faa05c6fb0a0494e39a02cfc65a02465faa00554559ff85a4e9ff838679ff2b7f29fc2ce389fb2d6ba9fadce6f9f984d0f9f9500b59f881c3f9f864e009f774fc09f5f5ee89f4bc3419f3d21139f2313169f1a56549f18e6199efdc5319ee2dc6c9ee1db939ed8c1089ed5739f9ed41d539ed10ad89ecb6db69ebd71879eab02529e985e009e7bca129e7032bc9e5a9d419e58a6c19e5677459e14a0af9e03c65f9dfbab1b9df9cae89de1c3029de1a3179dddc9919dba478d9da426819da3013d9d98fb689d8cb99c9d828eb29d7d90299d7b806a9d50603f9d4b33329d38a4c79d2c51e19d1c2d089d06a8d89cd9abee9cc7cbb79cc332399cb6ce19
  | 7, 33 => 0xa5c0afa3a5aa61c6a5a9a59ca5946c5ca59021a5a58bed3da560f510a54136cca528f695a5242da1a4d83195a4c641a4a4bdf210a4a79210a46a4ffca45c4c87a44964c2a444af26a415f54ea40551cda3e59097a3e40ea4a3cd363fa3c4340ca3bc4b50a39c656fa39c1c63a3945b3da3745931a35b8aa4a352a401a3292f8ca2e5d6d2a2d57237a2cc0cdea2a70132a27be308a2791861a26e08cda2608616a247b094a2459c2da1f59860a1f010f0a1e91c7aa1d6e96aa1ce975fa194381aa177b137a16b6f2da1699f70a1677031a1561f31a1553658a14fbc08a1398d10a1395dcfa12b0576a126b424a0f8e305a0dc62baa0db61d2a0c4e1c0a0ba0d73
  | 7, 34 => 0xab4af516ab41a469ab3a8c8cab297591aafa4a70aab844ffaaa7ffd3aa97775eaa8a55feaa57c6bfaa5028d0aa4b8ebbaa365424aa0fdb2fa9f13156a9bd5656a97e2272a92e7d70a91db427a8fd5cf0a8e921dda8dc15bda8d0f3d9a8cf0284a8ca6485a86d5473a85b68e7a85a4709a836fc45a832c37ca7f303b0a7e50ce2a7e20ef8a7d0f710a7aeff50a79c8dd6a78ccd45a77bea8ca7610cbca72876dea725d964a7147dcca6e9d036a6dc491ba6d73421a6c61958a6be61c3a6b5b07aa6aee85aa6949709a68c531aa66ae6eca65f6b5ba6486367a6433eaea6432e94a64051cca6208943a5f90f1fa5f71d18a5f006fda5e775eba5e31cc2a5c33a8a
  | 7, 35 => 0xb0aea915b065f3e5b04c3f50b0272785b010bdbcb00dc4faaff810b7aff3f63eafd9aeadafd047deafc72d53afb2e8e0afb134b8af940361af8711efaf5132edaf4714deaf46aa95af3ac7f6af2fb28eaee9aa78aedb2019aeca9763aec6f31cae96d0c3ae834c9fae830086ae7b25e7ae7a0babae76e895ae737f24ae57e9e0ae556299ae30cb8eae1cfc77ae163ffdadf8ad1badf78f3badd0c521adc8fe8fadb0e000adacbb47ad9e4224ad7c2670ad5e171cad3cf2efad1f98f1acdef75fac99d3b7ac8c89dbac7ab2b1ac67ebf0ac3c2466ac11010aac058458ac04c634abed2536abe00e40abde281dabcc673fabc3ef55ab8e9e86ab68e8abab63c09d
  | 7, 36 => 0xb592e723b588f7a8b562652db5250585b51dadfdb51c605fb5120f55b50b4683b509d6aeb50362e8b503604bb4e6964cb4d39458b4cecba6b4c3e21db4b51984b4993a7fb4571916b41d8f07b4012782b3eae417b3e6c401b3d94386b3d20b51b3cd9f9eb3b450e8b3b1f44cb3905415b3885992b377173ab357d096b34f796cb33b97eab31cb9ccb315ca3db2e48068b2dfd5abb2dedc73b2c31093b2afa037b29e17d5b28d0507b27a1f8ab2785490b272918bb26003fbb2553031b2510211b246498bb2073fdfb1f2fb1bb1eed1ecb1cca9e7b1a07291b1627428b14ac45cb10ea66bb10867edb1007491b0ec5472b0ebb164b0e29846b0c87b79b0b4cf97
  | 7, 37 => 0xb9f199dcb9eaaab4b9de7689b98962d1b97a896ab974e926b961928ab93e38d8b933d3ddb9307575b92610a7b917d08eb910d598b8e88f67b8d07b43b8c6aeceb8c67665b8bf67a7b8831a24b87e7d9fb8707390b86db46eb857f3f8b84bb056b84642aeb81fe489b804f637b7ed31d0b7e8f329b7d5a67fb7cd4b12b7ba3fafb79474bcb78edef5b77f9938b77eb509b7699080b757b192b749180db72c5b48b6f8923cb6f6cdf6b6c7c158b6c48bf9b6bb2de2b6b2824bb6b0e437b6af49b7b6a7c4e4b6a1ade2b69deec8b699bbacb6670079b6418ca7b63edad0b630d7e4b62c7e5eb62c6561b62490f0b6135168b6059683b600dc67b5a07784b5955728
  | 7, 38 => 0xbecd91b6bea4f430bea0ad79be875cddbe69f5d2be5975a3be590b5abe2b11f4be0c13efbde15690bdb73b3ebdafdb39bda31b53bd6d2172bd5e3df5bd5063c5bd339eadbd1a6f0bbd19e36fbd09cf86bd04f0ecbd003727bcf1e001bcdf3112bcc59efebcb6491ebc8a09c8bc89feeabc80bb7cbc8076ecbc754a41bc715644bc45a1b8bc449e1abc38718bbc32fae8bc2bb970bc1f7ec0bbfb7e05bbfb13bcbbcbe9eabbb15464bbaef544bb92ffdfbb70ef82bb48f13bbb48b39abb3097c4bb300f92bb2db9afbb208f05bb066ad9bae2b1e4bad24202bacae69dbabe035aba8918cbba79dcccba788521ba465907ba3b9a41ba3a55f3ba194a24ba0a539c
  | 7, 39 => 0xc37bfd95c36cef63c349dc98c3342998c32c5f4bc323f42fc31bae8bc318f05ec3058caec303f0c3c2ff1229c2fda822c2eaabcbc2e4fa1dc2cd7026c2939f60c2921d0cc2721446c23fa358c23e4c57c22cb739c1d710f1c1d35e3ac1d182e6c1c794c6c1c72f4ac1a8b0ebc1a68b30c19443b8c174a990c16982abc1462583c12d2976c1260dd2c1228387c0fd8e10c0f79332c0f12048c0ee8b07c0e60c09c0d71c7dc0c5e1ecc0c02f13c0b63f2bc0b20827bff0fc02bfe80b22bfe50aeebfdd54f0bfd71181bfd6a738bfb6d69bbfae3aa0bfac1083bf95674abf71b8eabf407605bf2067b0bf20112abf1a848cbf072a84bf06bc48bee81ba1bedd9556
  | 7, 40 => 0xc7244188c71507fbc6fc82f2c6f88d4bc6ed66a5c6ecfc5cc6ce2618c6c1715cc6bdd28ac6b6a2edc6b630fac6b3e8b5c68be62ac67d38bdc66b43d9c665fd05c65e7b4ac65d50aac653eb61c62e748cc6238d78c62377cfc61673ccc60eb46bc5f81a96c5f551aac5ec5f2cc5e2fdb3c5d8f22ac5d88c92c5bb8095c5aaae11c59322f3c58c2198c583fc06c573872cc5700ee2c55721bac5370a06c536c834c5280ce8c51c52f1c505482ec4fd841dc4f2a2b7c4ead1adc4ea6ae6c4e997e3c4b88c1ac4ab47bac48b029bc4859e59c463f503c40622f0c3e7cb06c3dfbe28c3ded0a7c3c91a6bc3c017b5c3b1376bc39670dac3885ea8c385c383c37d09f1
  | 7, 41 => 0xcd09befccd060448cce7a1e6ccd1fc90cc65a17ecc5e7429cc5b6b4bcc4d6bc1cc2d4c8dcc26dc14cc2154ddcc1fbd53cc1ef41acc152caecbf525a3cbe914d6cbc422b2cbc07d98cbbd479bcba75d9acba3252acb9c84c8cb98cd0ccb6d5af6cb4a3c75cb37f659cb04c06dcad9b005caa6a78fca9d74d5ca8523d8ca36f72eca294839c9ef58bac9e8f972c9c926fec9c67527c9b913cac9b8a392c9ada17ec9a5a866c99348fac9874e21c97c50aec9657a82c93f5b55c934e6cdc9263546c9254d91c8ce51b3c8ab97f9c8a3fe85c8a3b69cc894de74c868b967c8453473c822a082c811cf34c80ead54c809945fc7c4a00ac7a99a2dc73f3204c72d905c
  | 7, 42 => 0xd226baa8d226633fd21193a7d20382d2d1fc1d95d1f5416fd1f1e5d1d1ec2686d1d94092d1d5418dd1d2e95ad1d17561d1960941d170c8f1d0cbceb1d0cbaa1bd0bab778d08dae12d08ab963d07f1dc8d0699af7d0487398d0414ddfd0235686d01abbe4d008f837d0068c5dcfdf2ec1cfcf0ba6cfcab849cfbabc96cfb24eb1cfaf6c26cf951ee5cf497608cf1787cfcf16dbc4cf043061cef0940bcee23408cec2b4bacec18a95ce9f09e0ce9072d0ce8dc0f9ce5c8700ce4ad035ce41612bce28cde9ce01a87acdffe884cdf30696cde59355cdb92fb6cdb53daacda2c7dfcd8f58cbcd7d7fb0cd4ef87bcd494f8ecd234318cd1b9846cd1ac706cd185292
  | 7, 43 => 0xd6e3bdf5d6c7cf60d6c6f8ddd6bec015d6aa80acd6a02f6ed69398a1d68e6d68d66dfdbdd664c145d65f4396d647bc50d64294d5d630d475d5e5fee8d5ded2ffd5db65ebd5c8d8f3d5b5dfc0d5b14c86d54dd66bd53dd31cd51f75c5d514bd9dd508bacdd4e730b9d4dae212d4d27876d4c8f3a2d4c8cc0fd4b42ad0d4a96b8cd48e72c2d476233cd46db395d429a1e4d4131fddd4090c35d3f17c97d3ea8d6cd3e0f486d3a3fcb9d39faae0d39a77e5d38ec1aed3833409d37cec36d35e29d3d34e085bd3202078d3148922d30339d4d3015bddd300f093d2bd1f97d28c2cbad2676a31d261a92dd25f440ad24e7079d248ed6cd24009e5d23b69cdd22edb02
  | 7, 44 => 0xdbfbcc9fdbf9ca63dbf4c0aedbaddb42db98dbe6db7bacb2db64d0b1db421b96db28d332db1d1162db190370dae457a3dab76137daad9165daa7bd63da9bc08fda7a2f72da670e99da64b752da261a9dda259d8cda259befda1fd2a1da1f2dfbda1afd91da1a4f61da18e55ad9fecd6bd9d8c495d9b36095d98c1347d975f183d96a980ad9636244d959898fd94ef92cd943f709d92409d4d9032069d8d75822d8cd0124d8af80f0d8a45bb9d89d1b3ed8967328d888650ad8840ad0d87c7193d8723694d871323ad86b1a0ed86122eed84bda6fd8346b1dd81dcfd3d80c5d80d7d162cdd7ceab2bd785f572d7806fa8d7760caed7502641d743b827d706247f
  | 7, 45 => 0xe041727ee038a784e0227bc1e01eb254e01d66d1e0150ee5e006b017dfe5d65bdf83d4d1df4c011cdf421012df3e1846df177f9edef346c5dee3930adece5d97dec62d0fdec6193ddeb173c0deaa9d46dea0ee6bde7dc516de6ea274de69b789de628d83de5b645fde511128de4ab3f3de49910ede478617de31e3dcde0d7302de062b91de05c148ddee0326dde14281ddd24192ddafc13ddd868111dd7bc799dd7bb30add743f75dd3ecab0dd387e0cdd3076e3dd24b1dbdd1bb8d8dd1795b1dd0a4d36dcf06987dcd84a5adccf52a4dcbc3812dcb97b86dca3c5d5dc94df57dc9255efdc86757bdc480f84dc3c6363dc153065dc122370dc07128adc027926
  | 7, 46 => 0xe525e1ade4ffbc24e4ee1fe4e4c42625e4943599e49264a9e48b9de3e46f10c6e450ba4fe3f974bde3e1f3a3e3df5841e3c8cc15e3b96129e3aefb46e3a1bae8e3964863e39049e8e381fb49e3778562e3743037e36f1d17e3671bb9e35dbccbe32f69c9e32ab372e32756ece31e5e53e310747ae3054138e2fbe6bee2f622ede2ee8280e2c470b1e2c33342e2ad7b3ee29d60d1e27faac0e261d956e2324434e21f06fce2191557e21895b3e202aff0e1a06110e196b27be17f2f8ee16eaffbe14f3b31e14d21b9e1430925e139a4f0e134e01ce12e9f5ce124cc4ae1172479e10686d6e10436aae0d910e1e0ad8df9e09e1d00e0640388e05776f1e049007a
  | 7, 47 => 0xe97a8142e9763f82e9753665e926a803e8feffc1e8f4b42be8f05f7ae8df308ee8d5feabe88df456e871dfafe8697e8ee84e05f8e848c255e8470bc5e812b6f0e805f7eae7d4cb94e7d1661fe7c45fe5e7b020a1e7aeb68fe77916eee778d18fe77207b8e76f7546e76ba48fe7653356e74e9554e74be37de7477251e746edfde72d1ea2e70deaece70991c5e7056d71e70490c6e6e8fb92e6e5f581e6e06129e6c10076e6a8f625e6a6beb3e68c310de684754ee67e1f46e65733dfe64ef2dfe64b1f86e64ac108e640bcede632cae6e6064b30e602a5fde5d01f74e5ccaf69e5c81c12e5a3d4dae594b457e57d383fe574ab08e53ec7cae539fdbee5363edb
  | 7, 48 => 0xee52e4ccee43ac85ee42fd46ee2cb59bee25db36ee193f8cee112087ee084a05edd4ef6aedcdaa5dedb91fe0edb7ab4ceda73254ed83200ded7499b3ed6894d9ed4b8663ed474352ed27708aed195cf5ed1152a8ece0f108eccad0e1ecc37f26ecb02e4eecab607cec7480a7ec4fcfcbec4b6791ec4062c0ec3cf6b4ec3ade2aec0ea802ec00b598ebe7c00bebb6a171eb7ed08ceb7ce4bfeb689bbdeb4c0947eb3cf023eb2d3a73eb27b4d7eb24901ceb0ebcaaeb0641bdeae78da3ead7ba60eaa912e5ea9a311dea901380ea5c8ed3e9ec327ae9dac17ae9c5e798e9be0bc3e9a39087e9a32ce8e99f1c5ee9956698e994c9c1e987ccb2e983f9cee97ecfd2
  | 7, 49 => 0xf3978928f371e81cf34e0f4cf34c9c89f33c51d8f3203501f3098556f2fb6128f2dc872cf2cf049df2cb3e35f2b5bc3ef2ae52d9f2a6b244f29e17b1f29a45d0f28ce388f2859af5f2658af6f244a56af238fa07f232379df220aebbf20590c4f203f92cf1fb46adf1f3e52ef1eec54df1df97dff1da161cf198a6b0f18de29af1841e73f169c9b5f166306df0d42d86f0bc978ff0a7f7e2f09fd46bf09f6a22f079dbe6f05f74ecf051b6ccf023c18ff01515d1f01458e2efe62311efe5197aefc72ef2efbc7fa9efbb9e1defb7f138efa883a9efa3a242ef9c280bef6c4695ef5d3ac5ef20763def050a64eef9a2e2eed41867eed34be4eea0a1f4ee92a248
  | 7, 50 => 0xf7c0e2d7f7ba7354f7a7bf88f7999cebf78e2c79f752ef7bf747eaa9f73db8f9f72e9558f7296305f71c5d18f7154e8af7086a9bf6fe80cdf6f9836ff6f00660f6df16f7f6d2895df6cb9ebcf6accfe8f6a8b3a9f6a59789f6733304f66ba48af66678b0f659557ef658d84bf64f5c93f64ae196f63264c6f6236de7f61fea5ff60dd911f60831f4f5fab319f5e1f387f5df8decf5c94f6df5c1e1c3f5be595ef5aed3e7f59d39eaf581b33af57f0903f5792c5ef5603195f55b0122f5517bc6f543253ff50cc7bcf4fc7fb9f4ef4994f4df36d5f4c768b6f492d11cf48f6582f46c2485f45771e4f449880ff436d3baf40950dbf3f85accf3e7c20ff3a398a4
  | 7, 51 => 0xfc4a8ea8fc411ee5fc2ba854fc22ac5bfc1ff13dfc140678fbfe3977fbe58444fbc8bf2cfbb2719afbb13faffb9e52a6fb9b32dafb9a2ff7fb91bd0bfb9152c2fb77e7ccfb34881dfb2e1c65fb12a328fb10e926fb07d295facadc56fab70887faa24f5dfa9a436ffa5e47fafa481972fa43b801fa3ba229fa2b653afa17e2bef9fef4f2f9faa058f9f8dd78f9ceb2cef9c54892f99ae7f8f9945c23f9892df6f9836268f974b4fbf9684bb0f96331a9f962c017f9550ebcf9380f81f9357504f90df00af90d33e0f90987e2f8f65aabf8e3db6af8ba415bf8a07337f89eca3af862f6a1f85a25f9f8431ae9f82f0b58f8232866f819aa5af7fcc46cf7ef0d24
  | 7, 52 => 0xffec19dbffdf6673ffd9a38effd28b01ffbe21e9ffb96feeffb43dacff9f3b95ff8f3dfcff832e9eff805b42ff65bcd2ff5aa023ff501a17ff301c25ff2df428fefb8611fef95ee3fef63af0fee1f253fedad864fe94f320fe940106fe78cbfffe749f39fe5cf675fe4227cffe1890c3fe16e11cfdd4ba7efdcd3df7fdbe9d66fdb15ba6fd8fec55fd6c73cefd5bd256fd1d00effd1a9756fd132785fd046c4dfd02ae43fd007859fceb6635fcda3283fcbd7447fca8f492fc9d48b1fc8fe840fc8695edfc76d98a
  | 8, 0 => 0x8f86c7308950e43087a92bd0872c606085e1272084ac7d90836a7ac082ff145079868f00793278c0709cbf7068f62ed0686559d066a8eaf06638b4b061a0db805e9753405e0a7e505bdf1830577d0a3053728e705114632050a336704fe9eb404fd302204d3586904bf360b049e3ca7049d6dc804885890045af15d0454a631043f37c40414db550413f7c603eb217b03e47f3b03d23f1803cd63e2033be0eb032e794b032b33c2030ff8a002883e7f02545a1202432c680238056b01b0605f016dcc22015e611e0156cd3a014df15e010ebc1c01045c7a00ebb82900dcdf5d00d800c300b899dd00b084d1007a2d7a0046e71f0040588900173af10002033f
  | 8, 1 => 0x151966b914fa221b14b9c6cf149687ca148bf6d114556bda14504219141b836f140be64413ea649a13e3525113b04710138ec9f91386f6e3137204e1131c22af1310d67013104e3e12db873b12a84d0612552850121bd8ed1211f22111d1d88811d01b4311cd3e73118ff68a11448ad511137f0210b02d28104df31a103832a41024013e0fbb5b380f74b3680ef2c3240e92f28b0e43a6a20e4076d70e24d1280e01e1400de931140d77857f0d6516340d2ca1b70cfa1c960cf4bbe50ce3a1940cd260b50c5fb4c20c5049be0c3e92340bd7b74b0ba1486e0b2eb5770b2993850af608e90ad60ace0a643ae40a3be3dd09fa9e2a0971c0a8092b8f9c08f960ef
  | 8, 2 => 0x1d7e0a4a1d625d581d2354dc1d1706e01d0dc18d1d068fc41cf87dfd1cd92ebb1cd1a3d41c8b86661c8006ca1c25709f1c1aea371c10c6ce1be6619c1bc10fb61bbb5a841bba68451b4f4f561b4d2e0f1b3864871b2f53181b2a1b441b28d11a1b184ba21afb66c31adf64641ad129241a68275a1a3925431a2beea619f3583919c6c4dc1988ef971986c9dc19678fbd195342a3193d86ec18ddccbc18d5444418a750cd1884d9661866b64a182206541814e4f417e28e5a17d98272179cf8941792595d178c4f2f1775a5f61751f796174287f917419b011722cc2d17004fd616e7228116c85a4d1663104316358f38158359ff155f3bce154aae47154661ab
  | 8, 3 => 0x2813a7c127c86ce027928d5d27738537275e4f8b270e153b2625bb4826219fd7260a344226090c9525f302ce25eba58a25dabb1225d63f4c25c20dcf251dd746250381c424eed12a24bd5bfd2478b27c2440c9282437f8d6242c3cd8240bb98023f3ea9723d7257f23c969c623af8a2f237cc374237879ae235b4fbf234d99a22329bea7231d76192307ac9e2300b10122fca62922e9eb6b22dad41a228e34cd2209d19c21d7fc3b21cbe98421c9c502216ebe182163d27c2147529c20b115b520843d31203da2e61fef64261f4f14e61eeb40381eb12ddc1eae64c41e9935611e35f3271e342a0d1e083b981dcbe20e1dc33c5f1da640a81d9b03cf1d90ce5d
  | 8, 4 => 0x328b6f7732102d4f31e092cf31d5c51331b3a4e731a832a4319a664031695f9d314ad6b631068c8b30270e30301cac023017632b30068a912fe0b9ca2fc4d3552fc44b4a2f9ab8592ee6632b2eb09cc82e9f1a022e6eac142e61ab732e44fff12e3f82422e06a5692dbf11ab2d90117c2d61a0772d0605d62cfe8baa2ce940be2ce5cc8a2c91b97a2c89ff622c7b3ab82c74526f2c6534b12c34a3f12c2ea6ad2be5a4bb2b8df1b82b57d1a32b00ede02b005f242afe8f892af4fe912ab77d3a2a9d5e432a6808182a2be57a2a1580362a13ccc429d4001429b4e67429860cfb295570fc28ed15c028b524ff28b359ff28aa56f7289e0c9c287f3dc8284791a4
  | 8, 5 => 0x3c7b23013c3cbf563c369c323c184fef3c1289173c0c633c3bae0abf3b9177683b871b053b7d958c3b38d1943b15cef03acec12c3acd28b63ab3211d3a944df23a50f01e3a38b3513a2fa8e23a1bee393a17dd903a05752039f6b43839e358e539e2ee9c3976f1273960505638f278a938e726bc38c5fb0b388dcca5388c1fed3878c85f384d59d3384527ab383c67303827ee0d37b3d72f37a253e13751041d372c3fc836eb9195367185c23612228835f247c435976d0c3504ed1c34d0a83334a4f2d034a00cf734831c413477f59b340a3bd033fc92fb33f442a833f2621c33e75136338d7836333e00b93316b08e32f9421c32f7e1ba32e1b0b032ceb8d4
  | 8, 6 => 0x48b221a548a9effc48939e914888368e485f14ef4827d8a54804d5fc47e94ede4747e3be472e7e7746f3dea746d85e8846332378462e98eb45f771e245877100452200974510a4ff4489072543df43f54399162f4396e01d437bd12c435d0258431eface42e6806942e35aba42c7cc4f42a55cae42868dda42296d1b41d2ba7241a7ca55418ae39e416b837c4162fc2c41557511410fe8db410dc2ff41040b2840f323c340d8975140d1e0f140c863e5408cc3d14070ae34406c6b6f406280f640233f1b3fc26b603f16798a3f15bd663ef082153ed789053ec290b83eb2da7b3e7b4a083e3f48e83e3944cd3e1548593de670fd3d43d3a53cab3b713c8c6c9d
  | 8, 7 => 0x54b93f23549420bb546ba13c5462a0c0543b020354314da953fd039a53f6f41853dabe8053cb4be35351cf4e533f63ac52791923521d7e825200b96a51f39fd251a5873e519ed554516c8299513fcb92513db7ef51354d685111f170509dbce6507a085d504dc238502359954fc6e7994faa22814f82b7604ee2bc574ed0450c4ebd91194e86407e4e5a13424e2b20424e2aa5dd4e0de0c54da98e344da8f4434d25b47e4cd27fc54cbf75814c8dec6b4c6fcf9c4c6f1d974c58ec8d4bdba01e4b9c8d104b90ba874b11b40a4a6d22344a4f86e14a36c1004a1938b349e94c6949bfd68b49b3f3ec49845fa8496bcee6495f937549037f754900857748bed9b2
  | 8, 8 => 0x5fab27c35fa4d81e5f941f8d5f7e74245f7d64a05edbf8195ebb67595eb2743b5e8a1a535e2a63615e2747415d918e7d5cdcb0da5c40c0bc5c31bbaa5bcd77f65b9baf7d5b6a4c3e5b6696ce5b010d7c5aff28a95ab618ce5aa291025a9be19e5a7e44335a5e36e45a583a115a4fd32e5a376bf659d5f68759c56d2059c22dac59c099e659b785a359a1cb1259614797595b672e591d08e258dd22bd58d3d77258ca6a1f58c4358d58c343a4585579655844edd0582119da580f5fc257edc10f57e926fa578b0a865760eeba5718d6e35704611556bb0f8256743fb25633740755fee27c55c4acfe5594c6a355702b01555a86205539458554d6727354d0b2f8
  | 8, 9 => 0x6a27a2076a1fb53f6a19d39f69edbb7d694c78ac691c4c0168f6bca16875487e67c29c5a678dbf05677f119867624c80670c5de266ee380766c6fe0366a25c4a66a025b86669df0d66367391661c51206615b0be6552dbfb65266fab6502caa0649363da64622438644bc561643090c86410b2bd640845a563edbcfd63d9eb8963b6c33463adfcdd639e7987638bafba6373ede56351126d633a14946332ef67631ce2926313027a630997f962cdb43562af83a562a76eed6264b51e6231f3bb6203ae7862024a2361d650cc61d1a337617824c8616628526105122060fb2eb960f664b360e46fcf60df28fb6097cf70608ee3986079009c60658b22602079f2
  | 8, 10 => 0x752b97037498fe97749859317492c59d7469e82c744c5cc7743f0c2773dc2e1473789424736897a972edec7072903af6728589767268cf16723fed657212fac572018d4271c7b22471a5651771925a9871877820718696437179741c715c1a07714f526b713dd4087107995e70f3e5f970e0aa5870c8992a708e54b070644b316f8de9936f4ece2e6f2fff5a6f2c5a3f6f1918b96f08fe476e0f76f86e0c18906db70c7b6db28c726d743f776d6e766c6d3f51516d257f696cfcf5106c9eb5a46c89e82c6c2e5f6b6c078e116ba31fb96b98395b6b8e49d56b5f18506b57cced6af849be6ae8ba686ae3be766ae257ff6ac4f2876ab7d1e46a8d91556a460a15
  | 8, 11 => 0x8193b2e7817e227c80f3754e80eba09a80d3927180cf09a48077f7d0805b32b880494b6a801d00d0801132df7f674bda7efc41e87eeda17b7e584fb77e2ce4147e0f74597dfb273f7dac4b4b7d51b0c97d5127667d10b4f17ce5377a7ccece6f7c8277537c05a95d7c03ef607bd2882e7b9df8407b803d507b7aea557b55b4627b493b557b2de5a37b1cf2827ad3bdb17aca48ea7aa6ecf27a97de4a7a9692c77a467e047a37fe817a22df9379c4b23d797bf145795cbf0079061ea478dbb979788a64f7787eed3e7849c160784884eb783b872478166bf177ffad0777b7dfe27796625a778056e977623a57773e5d8b76c3ecaf764dc62c75e033d17537ad5b
  | 8, 12 => 0x8c91e9898c8dea528c65284d8c1f5b428c085e7d8c02962a8be55dee8bdcf9e08b78b7538b1896188b15e4418b0ee9708aafdb068a83d4e18a6a54a78a225a3f8a05908d895d95898901f92b88e3b4d688c5758988ad97d0889f072c888972e988553b9e884555a2883b79bf88205e4a8813bdbe8811fef18810e07687c3b2dc8795a579877f784a8706f82d86edc97886e8295986aff2b386777c02866edea0865afeb985f0f54b85ef373885b5c98c85480ab08514c83384fd79cf84d29ce484cf08ca84a2e5e68497328f847e8d678454fbe9842f0dc184270551841cbc7d8410cc4583530d0e82abde0182a0e467827c9890824c06c981ff527c81a8ce8d
  | 8, 13 => 0x995c7e07993fb8ef990e1f1698d8ebcf9838f0c69822655197fa38e19793c34c975135ef97383e08972ac9ef97188d8f96e546a6960fd34d960a7eb895f304e1958e88339580fe8b95341da39517c59f94fcd59894f7792d94c3cbe194a22905948f9e40944f7e2993b9626393a68aae934af00d932e2af59322a3da930dde619309a8f89299023c928bb82392575625923cdc0f9205fc56918196919161bb3c915b0a6b91341b44911ec37f90f3fe1890d52f44906cd1d19067db2a903f45249035213a8ffb37228ff8c4bd8fc696028f8fdc3b8f84cd5a8f6b8ff88f63c2f08f46e4898f08bce68e8444958e5b58088e0f950e8de9b9878da4a0398d4494bd
  | 8, 14 => 0xa2fe22daa2f89961a268a012a22a26a8a227ae5ca219cce5a2197813a1f99f92a1eb070ea18eb68aa0f68528a0ccfbc8a0bf54d2a0a4390aa0926301a06f0b52a0120929a01080109fffde659ff6874a9fe10f919fe0b6309fcbe7bd9fb5a3069fa6f5999f9478ea9f8a30819f8186e09f60a81b9f19213d9f161c089eff3b5c9eefbff99e75c76d9e5a9d419e3bcc189e27089f9e14a0af9e0f73929d93f85a9d5b89a39d43d7dc9d40370f9d34bf6a9c76cc119c4f5c8e9c2d8d1f9b99ca9f9b9120009b8474189b4e3c859b4242899b13d1849ae4f72e9abcb7279aba07249a8aff769a2d69a299fc660d99f9873899c0a1549997d5c89982eaf0998160d8
  | 8, 15 => 0xae6cc2dcae5a6d11adf24027ade15bcfadc1c528ad882832ad37e7e6acc67250ac103e19ac08488cac06c499abe0c65eaba741d7ab9bab8fab887303ab3ba194ab38d87dab2a3094aab81ef7aaa63c4eaa595a22aa3fce94aa2d017caa242e2ca9df1707a9b8eda8a9a565eaa97efeaaa963e5a7a946866da9015c32a8ec3f60a8c88608a874d702a869f60ba8667fefa83a5d7fa7ed4b39a7cfcdd5a7a4a166a78fea8da7412e11a740fcbaa71401f5a6ff0ddca6efef84a6aacc1fa69993e6a670b501a63c6279a5def07ca5abefc4a569f1a2a55cca38a553adc8a532ab16a46e416ba46a4ffca4517c53a427e2a9a41dea36a36c5929a3688471a315ebbb
  | 8, 16 => 0xb9e80642b9b91e99b9788e31b942eb94b909d4f7b8f31f33b8e4649cb8cff9d9b8c595c8b8c4cdf5b7ca3328b7b85af0b7ae280bb74314f5b71feed7b711c482b68033b8b6273fdab61c1934b5f3f617b5d464eeb597cbb4b54842c6b5303672b4cd6360b4c15736b483d830b47e50d6b476c6dbb42bd361b3efe003b3ede505b381a6b7b3270dbab2f024d0b2d2d6a2b2c8d7a1b2be76c8b2b407ceb1eed1ecb1da5124b17ca0f9b17b00d7b0dea830b0d076d1b0a205ccb079e8efb06fe557b06ec013b06e6befb035bc26b0354eefb02493b6aff810b7af74ec45af49d023af347d0eaf260a10af1db489af1d0939aec735f9ae913105ae78da55ae733f92
  | 8, 17 => 0xc4214646c4012b05c3f62800c3dcf01bc3da6541c3d7592cc3d095ffc3645ed2c31187b3c2d2af48c2c75249c2bf3a08c2bcb9dbc29e5fdac2738eeec1b73913c1965639c1905bbcc149ce2ac0efa638c0e63171c089b454c053e708c01a211ebfe5cb00bfe0fc02bfd55b2dbfb33fd6bf90143abf48148cbf2edc2ebf100d5abf07f4bcbed9bcd6bec66fd8bea9e6f3bea81983be833bb1be6c7009be55b070be4fa861be0d633fbde8fa0cbd4c5e7cbd392e7ebd2c63efbd0f9ed7bd013231bcfff9b9bc873f25bc6a7a0dbc00cc2dbba33fefbb9df91bbb9477d8bb477f8abb3ae4b3bb354a2ebb2a57afbacfcfa2bac8c868bac7849dbabe7ac0ba0ef1d9
  | 8, 18 => 0xcffd0e34cf7084efcf511c5ecf3ad4e5cf043061cef68fb3ceecdc4fced11fdcce9ded2ece95a019ce6ba23ace2cc8fdce234b17ce173fdecd9e00d8cd34de20cd0614c9ccb533a0cc9ff8cacc8d94e3cc868244cc69bd2ccc464840cbdc946ecbda1862cb97c632cb926da4cb35c262cb0e91b5caad4a3acaa1a423ca320a93c9fd13e2c9f2e714c99bcf93c96ef595c9657a82c95bff45c8f2feb0c8988117c888a0d0c8770a04c81f031ec81b3b03c7f73e72c7cc73b7c7b25522c78b1d3ec76c50f9c74d3fa8c6de340fc6b6a2edc6800fbec67d38bdc66073a5c512e76cc4f802ddc4eb4ad0c4c66b10c4b0145ac47e9c4fc46c3167c4285bd0c425493c
  | 8, 19 => 0xda41b0e6d9d37b9fd9cab7a8d9a671bad95d8adad93e8c61d91cca71d90e440bd8f342b7d8b9f75fd84e36bed8327811d8184186d7f3cbbed7da7904d7a911f4d7a0ffbbd73a36a7d6ce7d0ed6622fb0d65cc860d64eeca0d5efb305d5e4be76d5c621c1d5b97e78d561d31cd53dd31cd537e7d6d511b8b5d4b5409dd477408fd44210b9d4208965d41d3cbcd405a20ed3b929aed3607d44d32d3fffd2e92712d2be7d27d2b3c9f8d283c91ad28110d4d279f976d275a6bbd24594e7d1ec2686d1e2c1d5d1d2e95ad1b141b7d1ab700dd1a9542cd17670d6d1706509d128a8add127b6c5d103437ad0cb39fad0c31960d09d23cad07e75c4d0362e71d004750e
  | 8, 20 => 0xe6051f52e5d4b461e5ccaf69e53efb9de4dc7b0ce4bda4a7e49f07f2e478f815e46a47cce45822c9e44c1f91e3e85e36e3c15f9fe396119de35fc063e348632de3016284e2d24b33e2a2ceeee24bfa0be1f99565e1bfd48ce1bce15be1adf2dee19f0b8ce1818708e16ac8b6e16a250ce1531603e10b600ce0bec56ce0ad8df9e084ee8ce0291c28e0152f3adfdc89dbdfd71a47dfce86fadfb3be4fdf030dccde2c994edda5b298dd84ae39dd778287dd5f3c9add17c87bdcf776f5dcbb1790dcb44a84dc957bb0dc796054dc6a7cd2dc6412d0dc480f84dbf056e6dbaa70badb9cb090db34783ddb21a509db163872db021685daaed263da943fc1da905ee0
  | 8, 21 => 0xf08585f2f0764fc6f061ee99f04a7ac4eff21729efd60c0ceee46e8feece37fceeb3483feea04ff0ee85c37eee4528b4ee1bda18edfdd747ede0aa74ed83200ded28ea7aec723957ec5cb156ec53250eec0f9158ec0e68d9ebef9a05ebd968fbeb7e7db9eb391cdaeb2631ebeb13f301eac06f9aea73f7f8ea43cb30ea2a6018e9e891b9e9c78d06e9bc3b74e9a79f97e9763f82e97364a9e91ee5f9e9137b26e8e80eabe8bb30b8e89cf02be87f90a4e8696b27e829176ae815290be8131133e7d3c92fe7d16286e7b2ef8fe7a85513e79cd046e7752a62e770f61de734dc04e6e16d9be6ca4e6ce69177c2e68af3d9e68949dbe66e16dbe63c48d1e6378773
  | 8, 22 => 0xfb974956fb8b5289fb3d9e85fb3c6364fb0a1c8ffab4de0bfa660d3ff9f8dd78f9dc023ff976364bf974b4fbf957efe3f949de1cf922f2b5f8d49b18f8bba07ef896f1f4f7ca8876f7ba4903f7b9b46cf79cef54f7988980f76ff88df75eae62f6efe800f6cffd84f65c08bef6434438f63b8bf0f63adbedf606c43af5c1e1c3f57eb712f57b8747f5793a14f55cf908f547d686f541f297f521ac97f4bf6639f4babccef4b962fbf4b8a790f4b1402ff49da91ff4547f45f4350797f410ce99f40563c6f3e69ccbf3dacbb1f3d45af6f39b6382f36bd5bdf353d06df32f362cf2e325eaf2aa1284f2857fe8f20c0586f1fcaee5f1da161cf191ebe5f1578a1b
  | 8, 23 => 0xffb82d63ffacafdeff8f3dfcff8bf32eff823013ff53bb8dff29201cff10122aff08b58aff061810fef4bc78feca0ee2fec437b4fe6c91c6fe49a1c1fdf1af4ffdc35b6efda37936fda2f005fd9a9d90fd68515efd5bd256fd510901fd252fc4fcf578c6fcd759f5fca68050fc4a8ea8fc37445ffc1f0c10fc00e577fbb4247a
  | 9, 0 => 0xfd8c2e70f9034649f8a07337f7c0f4dcf5c1e1c3f29a45d0e0009cf6ddcf75e4c8e7d80ac1fff3ebc055872abdf5ef6ab81f6c9eb1418643af6b4932a1649e549ed41d5399433ad8979e5bba95c6afa98aab6e5f807e4b48805f7c747c18378277cfa2d2757b427b68906bd4672e5f9660f664b360d99f9b51bc40eb4faac72242e3220139d9d411388dcca531b3ba4b29120b742675dec51c0587e806716fb1
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x29280103d3500207
  | 4, 0 => 0x151434814006488280100109c42824074d40081f0a40102d2500207a29804130920481e8264902b2481207a29804134940081e8a8010380151106a6a0040ec921481d9242903a1481207a2a0040f513248228a80103e3480205a2980413852008159240903d2500207a6a0040f803248169280103e1151206c899240a000000269a80103d3500207
  | 5, 0 => 0xc690840000410408008008380000009c298040c0052040c0082081545092050021a20f8850480c0000001d44c9205a6a0040f4d40081c000000380151108a2a0040e0000001c00a8883000000090020a20f51300818000000480000009a2a0040f893008140000000d44c5206000000120041441f1082900800000090021a20e0031442400a888400000007a6a0040f44434812a2629030010d109002002120040041c0086884d14c02090021220e0000001c0080083801411050019220e0000001c00800838015110800000012003144240064883e500a2040010220e0000001c0080084e34842010000000e0000001f008690180151108
  | 5, 1 => 0x3513248140060084e44c02050020a20e0000001c0000003800000070000000f885448180000003d15002070000000e004104080042081544c92060020a20e00324420000000080000007000000120054441b1a42100d04c92050000000e0040041c0000003e21412030000000a0040041c0000003d1500207c69084020020041400a208200000009c4a80408000000268264902d44c5206002882080000001c000000480000009c898040b8530081400a888400000001c298040a0000001e8886900d10c5201002a2211845248129a80103e44c0205c42824074d40081c0000004801001090021a2060000001c0080083a1484200
  | 5, 2 => 0x2002120000001c0000003a1484202000000120052040c0000004e114d20400288206000000250a42100d35002070020020f9121080400868838010d104a6a0040e0041441c008688480000007c42a240c005444180000004e2151206002a220d514348140062884800000070020a20e0052040d0a42100d3500207002002120041441f1a4210053500207a2a0040e000000240000004801051070000000f0421080800a4882001091070019220f943148040064883801051070000001384544810000000480105107002a22115130081800800838010d1040000001351424814000000380000009001802120000001f106290000000007
  | 5, 3 => 0xa0a004060000001f10a890300000007c22a240c000000250a42101001001030018a212003004240000004800c51090000000e0000001c0060084e00c9205a898a40c0041441c008688480151106a6a0040f4d40081c004008280000007a6a0040e00000004008688380000009c298040a00544418006008480000009409004074540081c0000004d44c92060020a20f4d40081e8a80103801051070020020e0000001e9a80103d44c0206caa00406000000270a60102e21412030020020e0043441ea26490400000007a6a0040f4540081c0000004801001090000000e0032441c0040883800000070028220b912108040000003e44c0205
  | 5, 4 => 0x20020e0000001c0080083801091070020020e0000001f1082900d35002070000000e0032441c00000048010d101002a2210005444180082883e3484201a2a0040e000000272242100e5105201000000120000001c0000003e34852050000000e0000001c000000480000007001802120030040f10a89030010d1010000000600544418008008380151108002a2210000000240082883800000090020020f4d40081f22a4103000000070020a20f4540081f1260103544c0206a2a0040f88314802a26010300000009c298040a0000001f0a6010280085107c22a240d513248171a82101800000010010a20f8d2108110240101e44c0205
  | 5, 5 => 0x90020021200544418008688480000009
  | 6, 0 => 0xc420a4080040041c00a0883000000090020a20e005444180080082000000070020020e0021441400800838000000100000008000000240000000a0480204c420a4074140080c0000001000000040000000e00000010000000380151106002a220a005444180080083a14842030028220d9420080400000038000000200292208000000140000004d3500207c22a240400000004008288380000001000000080000002708a8901001001040000000f8810080000a2080e5406204c69084080040041c008288380000003c69084058d008808000000041084202c68044040021441400a8882800000090000000e0000000f10a090180084102
  | 6, 1 => 0x18a2120000001c00800838008510500208205952008129080100e4402203c42824054141080a9a8010380000001000000120040041c008288380000004002a220b81210810000000480000007c890840788544809024010180085105002a22118d21080f224210180000004a890840400504414000000380000007002a220c0041041aa284900634022030000000f88544808000000480000001002002120040041f10a090180000003c680440600000024006008280148103c40824060000001f1a42100e4402203c42824060000001c0000003801441030020020e000000271a4210080100104002a220c0000001f2a4010200000008
  | 6, 2 => 0x10a20a0041441c000000380000001c4282406000284040000003800000070000000e00504418008008180100103000000120000001c0000003000000050019220d8420480c0000001e2141203c690840400544408008208362151200000000078450480c0000000801051070028220a0000001c00a8883610812020020a20f88414804000000263484201c40824094820080f2020901000000050010a20a005044140000001001001070000000e00324418000000100000007c69084020000001c0000004a1484202c89084078420480c0000004c108420200000002000000080080083e1109203c428240400000024008208162141202
  | 6, 3 => 0x18a21200000024000000480000007002a220a0000000c0042080000801030000001200000008000000480000007002002120031441aa28690000000009002002080000001c0000003e2141202c42824060041441c0000004e11412030028220a00000018006288280000007002a22040000002400a20821044020200208206000000131a4210210440202000000138854480308a090100100107429084058420480c0000003611412030020020e0000001c008008380151106c22824040000002400428828000000700200212000000240000004e540a202c69084040040041c000000380151106a8a084040000002710a090180000009
  | 6, 4 => 0xc69084060000000c0080083800000060000000a0000000c0000004800c9106a20804060000001c0080082214842020020a20e00544417226010280000009c6a084040000002400a8884515002070028220d8420480f08a0901e15482010018020c0054441800a4081801481030020820400510410008008380100107c690840784204808000000000000001000000080051040c00a2081800000090000000e005444180042882800c5105409004080000001c008208300000009000000138d2108080080883001001030000000e00544417084090180100103c8908406000000240000003800000070018a20a85210810008288380000009
  | 6, 5 => 0x2a220c000000240000003800000010000000e005044171062900621512020000000e0000001c000000380100107c89004058454480b2a4010265081203c690840600000018000000480000004a6a0040f881048080000002800841020000000e0000001c000000080000004000000080050441400a088280084102001082014d40081c0000004d1100204000000120000001d024010200000009ca9004060000001c0000003644842040021a20e004004100000004634842020018a20d9520080c0000004d0504202429084058450480f08a090100000001c420a40794210805024010100000006c42a24040000001f1a4210063484201
  | 6, 6 => 0xb8420480f2242102000000090020020e004004271a01101e340220300108209412108080000004800000070018a20d881008071a4210000000009000000120000000c00a208200000008000000020000001c0000003800000070020020e0000001f10a890100141103000000120000001f08a0901800c5105000000138854480b2a40100800000070018a20b8d210804006488300000007c22a2404000000240000003e2151202c69084080041441c0080083801001070020a20e0052040c000000200141106002a2210002144140000003801411050020820c00000024000000300100109002882078d2108000000003a1484200
  | 6, 7 => 0x14202000000240000003904402030028220a00314414008008380000009002a22040000001c0082883800000050000000e000000271a42102001511020000000f88314800000000480141106c898040a00000012888010263484203c210240600000024004208100105109ca2124060000001c0000003e3484202000000138d00880c008008200144101c68044040041041800a888462105201002002139100880c00a08836114120282108404852108031a4210000151106c40804000000001400648838694820100000005883148000000003801001070000000e00544418000000080141105000000060000000c0080083e1141203
  | 6, 8 => 0xf88100800008208321484204c428240600510410008488200000009c88044080000002400400818000000900200206000000240062884e2141203c42824060043441c0000003801001040000000e0000000c0000000800000070020020e00300414000000380000007002a221000000024000000380000007c690840400000012a28010130002200002a22118850480f0a6010280000007000000080000001c0000003001511050000000e00544408000000380000004c69084040041041800a088280105107000000135141080b226010280105101002082040000001c0000000d05002030000001200000010000000380151108
  | 6, 9 => 0x20020e000000140000004a148420400108201952008080080083800c5109002082040000000c000000480000009c6804404005444180000004e45482010028220c000000131a42101d210020300000004000000240000003e5406204a220040600544418000000200000005429084060000000400a208200100107c69084060000001f1020901621412030020a20f88504808000000380000005002002128120080c000000200000004c21024078420480c000000380100107c89084080000001c000000480000007002a220c00544420000000480000007a6a0040e00400424000000400000004c680440800314424008488080141100
  | 6, 10 => 0x138841480a9040101904402020000000e0040042708a090100000009000000120000001c0042880a04802030000000e00544423224210180100107002902060041441f1a4210000000007c69084088120080c006008280144103000000080000000c0000003000000070028220a0000001c00a088280000009ca8804040030041400a2080d35002070000000e0000001c00420810000000900000005441008040000004e1141202c2282406000000132a40100801511050020020f8d41080f08a0901e2105204000142020000001ea28490163402204c8908408000000240000004e35042020018a213910088131a4210080000007
  | 6, 11 => 0x2a220c002104080000003e3484201a0908404852108040000001800000010000000f8841480c0000003800000090028220b8841480c00a888300100104000000120040041c006288300151105001082020000000400a2082210402020000000800000010008008480000009c2282407885448000082883e3504202429084080040041c000000480141106c22a240000000012a284900001411060018a20d84424808000000480000009000000138854480b08a0901800000074290840600544408008008180000009c22a240485210803108290200000009c420a4074d40081c0000001800000070020a20e000000240000003e4406202
  | 6, 12 => 0x409004040032441f10a8901644842044090040591210804000000100000007c22a240400544414000000380000003002002138841480c004288280084100000000120041441c000000380000003c6908404005444180042882800000070000000384204810000000263484202c69084060040041f1a4210180085105208804080000001c0000002000000030000000f8810480c0000000001511050020021200000004000000261081203c69084000000002000a8883001511060000000f885448180000004800000060000000e0000001c000000380104106c22a240d4121080800a8882800851050019220e000000240062884e1081204
  | 6, 13 => 0x42908402002144140080084800c51060028220a0000001c0000001611412034290840200000018006008280141105409004078841480400000038000000700200206003144140000002e21052010000000e000000271a42102000000090000000200504418000000400148103002a22100000000c006008000000007001082054410080400820800014410300000006000000128280101800c510500000013912008080042081001511020020020e005104040000003d104020300000002003144150a4210265084203002a220c005104100080084e21412020000000b8450480c0042080801441040000000e000000272242100e3484202
  | 6, 14 => 0xc89084020030041400a888400000009002a220d885448000082080001511080018a20a00000027004290080000007c22a240000544420004288280100107c21024060050441b088490180000009000000120000002000a888362151202c6908404002144140000003a0480203c22a240c005104100000003800c9106000000000000001c0082883800000040018a213800288040000003801001070010820191210810000000480000007c69084040040041c0080082000000070000000a000000272240101634022020000c2020040041c00a8883611412030019220c0000002710a890100000003000000020000001708a890100100107
  | 6, 15 => 0xc69084080040041c00a088280000006c2282406003144190240101e34842020000000e00504417102090100000009000000120000002710a890100100107000000080000001f08a890100000008000000038850480d0a42101611412030018a2120040441b08a090100000007002882080000001f2242101e51052030000000a004004131a42101800000010028220a0000001c0000002001051070020a2095142480b1a42101e34022030028220a005444180000004e34842040000000085210805024010161141203c42824060000001f2201101e34022030000001200504418008008380000004000000120000001c000000080141106
  | 6, 16 => 0xc4282406003144140000000800000040019220f845448080000004800000090000000e0000000b10a8903000c9106a8908404000000272260102800000090020020e0050441800a88835450d205a41004020054441800a88840000000900000006005104128280101801001070000000e00000024008008480000007c42a2404000000250a42102644802020000000d9101880000000020010010400282207884148100062882800000080000001200504414000000200084104000000139121080400a8881000000070000000e0041441c0042882801001070020a20e0000000b10a0901000000040000001200000024000000400000007
  | 6, 17 => 0x20020e0000001c000000080000009000000020000000c0064883e3484202ca10a4074840080c000000380151106000000120054441400a888351100201000000099502880000a8882800000070020820d910188080082883801511050000000c4110080f1a4210100000009c810a405912108100000004e2141203002a220a0000001708a0901e34842020021a20e0000001c0000001000000000020020e000000240000004c1084202208804080000001ea2869006348420400000008003144240000004800000090028220a0000001c000000380000004002002120054441800000020000000700000010000000240082883d0500203
  | 6, 18 => 0xc40824080000001c0000001e34022030028820200400424004208080000007000000108521081310a0901000c9106000000098d21081000a888300000004c880c404000000272242101e1109203002a220c0000001c000308080000007002a220d4d40081c000000263402203a22004098d21080c00a088280000007000000120000001f2201101800000070000001200300416a242101001001070000000c0031442400a888410440203002002078850480c00a4081e11412030000000f884148100000003801051070028820784204808008008380000005002822040000001c000000180000007002a22100000002400a888280141102
  | 6, 19 => 0x78d00880c00a8884611512020020a20e0040041c008208300000007409004079100880c0000004801511050020020e000000050a42100000000070000000e004004240000003800000010000000e005444140080083e3484203c81024040000001c8220102611092030000000e00000024000000380000007c000c4020032441f10a0901644062000000000e0000001c0000003904402020018020a0000000b2a05101801051070000000c0040041c0000000e21412020000000a0000001c0000003800000070000000c0000001c00a8883001411050000000800000024008208300000006409004068120080c00a888361081203
  | 6, 20 => 0xc2102406000000000000003634842004290840400000024000000180000007002a220c0000000c0000002650842010018a212005104071a42100e35042030000000f9510080c000000180000003c22a24000000001f10a0901000000070028220d8d2108040060082e4406202ca9004080000000c000000480000007002a2200000000080062882e44c02050000001395018810006488380000004429084078854480800a888353500207000000098d2108090a4210100100107c89084020000001c0000002000000090020a20e000000240000004801001040000000200544417224210200104106000000120041441c008008200000009
  | 6, 21 => 0x3144180000004e20c5200002822060032441800a088290440203c2282406841008080000003800000090028220a0000001c0000002000851050010a20a00000027224210180085105c22824040000001c00a2082000000070000000d8420480c0000001a14842020000000a0000001c0082883d350020700282205950188100080082000000070000000d885108040082883e51092030000000f912008090a42101001511060018a20c000484040000000e1141203c420a40200214416a284901001001040000000000000027108290241084202
  | 7, 0 => 0x5444080000003800000060020a2021a2008040000003801001040b014402005444140042081e1081200000000020050440f10a09010000a101c418a4000000001e0805100621512000010a2080002840c000000380000009c69084000050441aa28690000000007002822060000001c000000000000007821804000000001d0a42100001451040020020e0000001c008208100000007c6908401845448031a4210180151105002902020021040ea2601000000000700108204000000040000003801411030000000e0000001e8880100801441030000000c0000001f2a2010180002103002a22040050440a828210000000004
  | 7, 1 => 0x24204000000270840901410c0200000000020000001c0000003858022010000000c002004100000004800000078000c4020000001a884210080000007002a220400544400008088200000007ca80c4000000002400a2082000000010020020e000000180000003800000050001420800000018000000000151102c880c4000040041c240110000109101a881c4000000001c0003081800000074290840000000008000000400000006000000120000000c0000004000121030020a20e004144071a01100000000080000000ac00088000000004d0406200002922080000001c00000026244020000100204000000150a421008000a101
  | 7, 2 => 0xa41100800000000380085104000000010021080710629006114120342908400004104180000004800000070900c4000000001f2a40100800c01000000001200000014000000300080102000000120000000400a0881000000090000000e0000001c008208100000005c00144000000001c0000002801411020000000e0054440908201000000000600200204c00188003442100e34022000000000988504808004208180000009a0a08400000184080000002d44402000000000b4143480000a0882000000060000000a0000002400000048000210200080204000184100042881e34842000000000a00504414000000380000007
  | 7, 3 => 0x288209912108040000000d10022010000000e0000002400000038000000700282206003004000000002800000050000000e004004131a42101e10122000000c20400210400000b082000000020000000e0040040d8042100621512020000000c060088001c0510000000005c69084020000840b1a42100000000070000000200200408000000380000009208804000000001c2c03100800000050000000d9101880a820910061151202c22824000020040b0062900001091010000000a000000140000003000000020010220741018802084210100000007002082040001840b22031010000000500000013412108000000003d450d200
  | 7, 4 => 0x138002880400a888300100103c680440000000020006008280000003c42824000000001c000508100141102a09084018d21080800a888161151200000000120000001c0000004800000000028220a000000240000003801441040000000e00000014000000400000001c42824000000001f08a090100101104c418a400004244080000003000000050018020a000284040000002e34842000000000e0000000c000000300000007000000118440480000a8884000000050000000e0000001c0000004a10402000000000800000004008208100000003000000058d210804002008180000005000000120000001c000000380000004
  | 7, 5 => 0xf00028804000000163484200002002080000001d024010100000009820144000020040d0a42101801011060d0804020000001710629005040a200c22a24000000840c0000003800000090002420780314803000710000000005000000080000001d024010161081200002822040000001c000000000000007001082040000001c0000004b000a2000000001200504400000000400141102a88044000000001f088490080000007000242040000000800a888300000007000142038442480c00a088200000009c42a240000000024000000280000007c69084060000001c0003080800061000010820600000018000000380000009
  | 7, 6 => 0x120000002400a888280151105002a220b800388000082080000000050000000c004004100009080001001070000000e000000240040881800811030000000e000184100000000000000070000001200000020000000380006103429084000000001c0000003800851040000000a00000002a20310000100107c418a400004244080000003000000040000000c0040040c0000002d4441200c42824000000840c00a8882e54802000000000f884148040000003801511060000c2098420480000000040000a10100212204000000240000001800841010000000b885448000082880001001030000000a0000001e826290000000006
  | 7, 7 => 0xe0000000c00a8882800401040000000b88414804000000200000001000242020000001c0000000620c52000000000f8d2108080000004801041020000000f514348000000000e34842010000000f8d2108040080083a1484200000000120050440c00a888300000005000000040021040e82649000008010300000007513008000082881a04802020000000e0040040c0009081800000090000c20544008806a24210000000005c42824018420480000800838008510100000000000000240005082214842000b01440200000026a22090000000009001082040010440c0003081210802000000001284200800000000380000001
  | 7, 8 => 0x4206000484080082881000000050000000e0000001c000000280000006a2014403912008080040081000021030000000400000000000b0820480e2000000c2020000001a82201000000000700000002000184100000003801511020028220a0000000c0000003b00802000000000f9120080b120310061081200000000060000001c00000038015110200000013040288000080083e5440200001082040000000c0000003000000040000000e00048408004088180000007c890840600314414000308010440200c69084038d210807220310000000009c2282400005044080000003000000060001420700018804000000380000009
  | 7, 9 => 0xc2060000001c0000003800121010020820d4400880400a888063484201600804000000001b1a42100000000030000000400504414000000300000008000000120050441400000018015110600000000411008000005080e348420000080204005444140000004800000070000000d845048000000001800000070000000b885048000000001e100a2000000000e004004100000004800000070028220600000000000000280141100000000139501880000000038000000882102400002104000000003e34842000000000a1604880400000028000000805004402005044180000003800000000000001000000024002008180084100
  | 7, 10 => 0xc208411008000000003621512000000000c00000024000000380000007002002060000001e820910061141200c420a4020005841308409000000a1030000000988434800000000100000004000000080000002208601000000000800282205845448000000003e11512000010820800100408004008180000000409004000052040e826010002806201600804000021040f00849008000000900200208000000140003081c000a201c69084000000002000a8883000000050000000e0000001000420816110d200a08144000051040c00a208250505200a090040000000024000000380000007000000100021041000a888000006103
  | 7, 11 => 0x1082050930080308a89010000210400282206003004140000003d0485200c22a24000000001000a08810000610200000010000000140000003d4509202000000135143480000a208080000007002822040600880400a88820014110542908401410088000000000544c02000000000c0043440000000048010010300000010000000000000004800000070000000d514248080000003510062010000000e00000014000b082000000070000000a00018412884010080100109002002060050440e88091008000000503004400000000240000001801041000000000c000284040000003d11092010000000a0000001c000000280000007
  | 7, 12 => 0x200206000000250a4210000104102002122074101880000000013004020000004209510088001401100e20412020020a209441008071082900800000050000000e00300414004208100000005000000080000001c0005082620c5200000242060021441400000038000000900000013512008031020901000000090000000a0050440c24011005440e2000000001200000024000000280000003c40824000000001f1a4210080000001c418a400000000140000003001511020020a204000000080000004621512020001420400028410000000380000006000042060000840c0000002e21512000010820400048412004290080148103
  | 7, 13 => 0x2822000041041b224010000000001a090840085210800000000400000009a09084018841480000a208200000006000000128120080c24031005100a20140900400c00188000000003e5480203000000061a21080000a8881000000096010840000000018000000380002103a081440000000020000000080000004002122080000001c0000004800000070000000200504401082010000000007000042040000000c000000100108102820804000001840f224010000000006208804000054440b08a090000006104000000040000000c00000048015110200000008005044140000003000161048218040000000014000000286884200
  | 7, 14 => 0xf8d00880d0240101800000090000000d51008800000000380000001002a2205414108080000003e3484203000042060000001c008008380000009c6804400000284000000003e204120200000008004244100003081644022030010820141410808000000380000002001082000000001c0080084800c5105c690840200204410000000380000007002022040000001c00000030000000800080208000384000000002e3484200001082078d2108080000004e34022000000c2095130080000000010000000400108208005104040000003000000090000000400000026a2011005450d2000000000a00414403224010000000003
  | 7, 15 => 0x120000001f10a0900001511040020820c0000001c000000280000005c42a2400005444080000004800000070000000e005144100000004801411050010020800000014006008000000002002082060000001c0000004a1484201001082059101880b08a890000000002c69084000041441c00000038000a103c0212400000000180000000e44842030000000e00000018002088100000007050044020000001b0860900000000090018a20a0000001c00000038015110640900400000184040000004800000076010840084200804000000190440202a88144000000001c0000003000c0105000000000000001c000000180006101
  | 7, 16 => 0x82108400000000200000004828062010019220000000020000000380002102000000101a100802a28490000000009002022078d210800240510080000007000000120042040c000000400000009002082040000001800a088300012103c418a400000184000000004001001040000000f513008000082081634842020000000f5131480000a0881a14842000000000a0000000c0062882800000030d1084000041440c0000003000021000000001200000004000000280105102a88144000050440c00a8882800121030000000ac00288000005081e54402000028220a0000000c00a088000000007c020a4000000001c000000286840200
  | 7, 17 => 0xe0000000b2242100801451040000000e0000001f1062900000000070000000d803148000020081e20412000000000a0000001c00000040000000700282204120088040080081800c51050000000e0000001400000038000000400108200000000040000004000000080000000800028412a24210161141200a20244020054440800a088280080102000000120000001c0000003801481030000000e00000014000000200000001000000040054441800a8882800000020000000e000084101c0110000144103000000120000001c0000002644062000000000b91200800000000100000007c690840200410408000508162105201
  | 7, 18 => 0x3412008002403100800000070010a2080050440c0001081800000070000c2058831480000000040000000740900400000000200000002800000080000000d912008000000003000000040000000f88544800000000480000005000000060000001c0000002c10842000000000f912108040000004000061040700c4000021040000a8881000000070000000a0000001708a890000002103c428240151324803004290000000003002822060040041f10a8900001091030000000e0000001c0000001001001030020020e0000001c000000480000007000000120001840b2242100e3484202c880c4000000001c000000480100107
  | 7, 19 => 0x120000001e828210040006201000000138d2108040000004800c0105a0a0040751424802826010000000004001082040000001c000000180000007a080c40012038800004288162440200000042080041440710a090000000003000142078850480c000508000000009000142020000001c000000486880200000000120002840c004008180080103001082080000002000000014100a200000000120000001c00a8882801051040020020e0000001c0080082000021030010020800000018000000300000006000142094100880000a088180006101002002060050440c0000003800121040008220800000024008008200000001
  | 7, 20 => 0x601004000004840f2a03100e2151200c21024000020040b084090180000005002882080000001400a0881000000060000000e0040041c000000380141105c420a4020001840f08a890000000007c42824000000840f0042900504062000000000e000000140003082000c01050000c2028521080400000046540620000200208000000190240100000000030000000a00000018000000300000007821024000000001c00a0883001411030000000e85210804000000380012104000000120040040f0082900800000090000000a000000130009100e20c52000000000400514410008008200000005a881440000000018000000180000007
  | 7, 21 => 0x282201410488000000004e11412000010a20a1a210804000000480000007000000061a2108000000002e1081203002a220400504414000508100006103c408040000000020000000180000009420804020000001c2460100410c92000010820951424802826010054485200002882080031440000a0881801411030000000e0000001c000000100151100c418a401912008080000003801411000000000c0042441000000020000000700014200000000180000002d05002030000000a00048410000000300109102a881440000544408000000380080103001002078810480d8005100000000070001420600048408000000280000009
  | 7, 22 => 0xc89084020050440c008008180000009429084020021040c00000038000000909014403510288000000003801051030000000e000000180000003001411020000000c0000001f224010000000007820804004110080c000308200000003000142060000001c3440100621052010000000a12028800000000000000005002922080050440ea242900000000070000000e0040040c0000004b00852000010a206000000110a4210080000002000142040054441400a088100000001c4082406000000240000004d05092000018020a0000001c0c011000000000700080209912008002c80100800841040000000e0021440c000308180100103
  | 7, 23 => 0xa00214408000000380000006001802018854480000050820000000500000004000000240005081634022000000000f4440080400000020014110500000013512048032a40101001511000020a2060000001c0042082644802000000000e000000240000002001411020000001200000010000000380000007c021a4018d2108040001080000000050000000400008408000908080151105ca900400000000140064880104402000000000f91210804342010080141103c2282401884148000001081000000060000000e0041041b220310000000005000000040000001b08a0901800000070028220a0040040c000508000141103
  | 7, 24 => 0x42908402000000000000002000000070000000e000184010a42100800061040002420200504408000000280000007c420a4020000001ea260100000000090000000e0000002400050818000000900000012000000240000003800000070000000e0042440c008208162105200a0a08400000000000000003800000070000000e00544414004008200104102000142040000000800a8883410c0200000000120004841000000048014110560108400000284080080084800841020000000c000000140005081c100a20000000006000000140000004800000096001440104200800000000000000007000000120000000ea28490161141200
  | 7, 25 => 0xca9004020000001c008008180000009c0014401800488050240101800000030000001200000024000000480151102002a22040000001c00a4080801001070000000a0000001c00a88830000000742908404005044080082883868842010000000e000284000000004001511000000000e0000001c0084880000000010000001200000000000000280000007421004019121080710a8900000000050000000c0051041000a0882e2040200002082040000840c0000001058022010000000951304800000000380000008002a2211413008010240100000000070020820400314414008088180085104820044000000001f08a890000000009
  | 7, 26 => 0x1082080002840c00428804100a2000000000e0040041ea26010050504202000142060000001800a888100104100c420a406000284040000003600c92000018020b89018800004008262101200000142040010040f004290000000009c418a4000050440c0001081800121040000c202000284100000003858062010000000e0001841000000048000a103000000120001840400a2080800c010500000013040188000000003800c01000000000e0000001400000032048020200024207881048000000003e10c9200001082060000001f2a051005040e200002a220400048410008008180084100000802080000001ea28490021484202
  | 7, 27 => 0xc40824060000001000000018000000300000012004104080082083000000070000000f8d008808004208000144104c69084000040041c0009081000000060000000c8521080800a888300151102c20144018d0088080000003e4406200c8908402000000141c01100000000050000000e0000001c0000000800000090010020600210404000000380000007000000120000001c0000001e1081202c69084060004840c004288280144104000000078841480400050800000000500108202000000260842100544402000000000a00000024000000280141102000042060000000c0000003e2041200c21024000000001c0000004e4484201
  | 7, 28 => 0x10020788544800008008180000004a880c400000000081c031000000a1020000000a000184080060082800000030000000600510410000000280000009c22a240100028804000108100084100000000120010040c0005081001001030000000c1a1008040000003858022010000001200000018000000380100109c690840000000014000000480000009002a220c0000001c0084881d0505200000000060021440c0080081801011030000000e000000200005081801051040000000e0000001c008008180000009c89004000041041a82821000000a1020020020e000000240000003e34022020000001200000024008088200085102
  | 7, 29 => 0x6000000083440100800000070000001216028804004208200000009c018a40000000014004208100100109002882038d0088080000002000000084090040180414802a203100000000090000000e0000001d8003100000061030020820c005244100082081000000020000000e0000001d0240100001041000000000e0000001400000048000000709014400002144080000004d11002010000000e0041441c000000480000005c8900404c0028800004008100149104600044000040040c008008180000000000000138810080400000028000000200282205414108000000003800000050000000e0000001c000000480000009
  | 7, 30 => 0xc00000026000310080000007c22a24015142480000000038000000900208204002104100082081000000070001420200100406820310000000006002a22040000001c000000480000009002a2204852108032a051000000000400024202000000180000003d44062000000000a005444140080083800000090018020a0004840aa242100000000070020020e000000140000004800000096000c40000000010000000280000006c41824000004840000030810000000400000012005044190a4210080000007002a2204000284080084881800000090000000e0a00880000a8881510402010010a2040000001000a4081e4406200
  | 7, 31 => 0x28220c0000001c00000028000000180108402004104000000003d100a201000000120000001400000028010d10000080209412108002460100000000090000000e0000001c0000001800c01050000000a000000140005080800000030000000c0050441414031000000a1030000000c00100408000000380000005000000100000001000a088280141105ca9004000000001c000000021040200002922080000840c00000038000000900000004000000100000001000c01000000000e8120080000000020000000900000012004004102c01100e21512000000000a0000001c000000280000005000142060054440b084090000000003
  | 7, 32 => 0x28220400000010000308200000005002a220000210404000000480144103002a2204005444080000003000000010000000e0001840c00600828000a104000000120000001c0005082000000060000000e0000001c000000480000007000000060000001f10a09010000000500000004160188050240100000841010020a2080040040e08011006440620000000006000484040020881000121010028220a00000010000000380000003000000060000001c2c0910080151102a89084010420080310a0901624402010000000a00400410000000480000007000242020054441710a890100100103a8a124040000001c0000003e2041200
  | 7, 33 => 0xa0000001d0840100a148420300000010000000100000003800000080000000a0000000c0000003c10062000000000b84204808000000280084103000000120000001f10869000000000600202205950288000000003800000040020a2060000001c0000004e1109200800144038420480b088490000000002000142060000001ea262900000000080020a20e000000180000004800000090000000a0000000ea20510000100103ca880400000184072240100644842010018020a00504414008208100000007000000020000001400000020000a103002122060000001c00a4081801001030020020744008804008488080000006
  | 7, 34 => 0x2082000000001c000508000000007a89024000000001c00820810008110300000012000000160005100800c01050002c208005044180003080204802000020020f0430080000a0880600852010000000e0000001400000020000000703004402005044031a4210180000002002882080021040c0060082e2141203c4282404852108040080083800000020000000000214414000000100104106a200c4020040041e8282100001411060000000e0002840b0884900e1141203000000080000002400000048000000200282204c00288000000004e11092000000000180414802a240900000000060000001151434802888490080104102
  | 7, 35 => 0x58d00880c002088210440202001002040000001c000000280000007000000100000001f08a0901001041020010020800000014000000280006102a8a124014130080000a088180000009000000024110080800a888100104102c880440600510413224010061141202c68044000000001902401010000000900108202005444080000004000000060000001000028404000000380100103c21024040000001aa28690064406200000000080040440d8042900001441040000000e000000268282101204802000000000c003144000042882e2105201a21084020000001aa26490021484203000000120000001c008088180000005
  | 7, 36 => 0x1420791018800000000380000003002122059121080710a09018000a1010000000e004104180000004801511000000000d9100880c0000003e2041200002002060000001c00000038000a103002a220c000184100020081e20412000000000e00000026820710000000005c6908402000000180000004800000070010820400000022880510080000006c89084060000001c0062882801511040000000e0000002400000016448420100000004000000240000003e240620200282204004004100042882800000070000000f5110080000a0883000000040020a20784324800000000280006104002a220400000024000308180100107
  | 7, 37 => 0xa2014403881048000c0110080000007000000079120080000a0881000121022088040041100808000508164484203a88144000001841308a09015448020000000008000000081401100000000090000000a0040041c0082080000000090000000e0021040800a488200000006000142000020440c0005082000000070000000a000000200042881000000070018020a0020040b0809100001411020000c20400200404008088180141102c42824001a20080400000046114120300000013511008031a0110180151105000142080000001c0020081e3402200c42024018d210806826010000000007000000100050440c000000480000007
  | 7, 38 => 0x500c4000000001c00000038010010900200208000000240000003e44802020010a208000284080000004800841040020020f053008031020900621052030000000a0020040c00a208200002103000042060050440c0000004000000030000000f043008000080081e10812000000000e0000001c00090818000000900000004000000140005080800000050000000b91200802a284900504c02000000000e16048804342010062041200000142040000001c0000004801041020000001200000024000000300080104050044020054440800400818000a101002a22058d2108000000003a10802010020020f513008010a4210100006102
  | 7, 39 => 0x420600410408008208000012102000000020000000c000000300000006000000120002840c00050818000a102000000020000001c000000241084202002002060000001c00000038000a1040000000c000000240000000800000020028220c0020440c00a20824100e2000000000e0000000f1020900000000050500c4035143480000a0881d1100201c0212403410288000000003000000070000000e004004271020100000000080000000e00000026a24290000000007000000060054442000a088100000007002a2204004104080080083801441040010a20400544408000000280000004002a220a0000001e828210054402200
  | 7, 40 => 0x1420991210804000000480000009a8a12401413008000082081018022010000000e0000001b008490000000009002822060000002400a088180141105000142040000001c0000004800000000000000f840288040000003800000040000000f8850480c00a0882c10402000020a205885048000000003048022010000000e005444083440100000000070000000e00000024240510000144101a880c400852108000000004800000080018020a0000001c0000002800401040010a205442008040001081800000090020021344048807102010021040201a88044000000001c0001081505092000000000f8841480c000000380040103
  | 7, 41 => 0x2a2210000000040084881e34842010000000e00000023102090000000004c42824060042441000a88820000000800000002005144102403100e1081200c21024078d21080682421016108120000282205414108000000001001441040000000a0000001c000000480141106000000120000001c000508180000006a880c401512108000000003b00062000000c207912108071a0110054484200000000038d00880d0820101000000090000000a0000001c00010800000a103002822040000001c3440100001001070000001200000016a20510000000007c880c4000000001c000000390440200002a220184504800000000380000000
  | 7, 42 => 0x420800000018000000480000009c21024060000001c00000038000000200014202000000180000002800000050000000e004004100000004001001040018020a0041441c000000480141102ca9004020000001c00000040000000900200204000000040000001800000080000000f8420480000000008010410600000013884148010a42100800811040000000a00000022a2421000000000700000013951008000000003b008420000108206000000240000003001041020000000b8d2108000000003800000030000000400544408000508200000009c4282400000000240080082000000050018020a00000024008208100012103
  | 7, 43 => 0xc22824060000000c00a088284802201002a220c0051040c0080084d05042000000000e0040041c00a208200151100000142038d21080400a8882001441040000000a00048410000108200000007000000080000001c0082883801411050000000a00544414000000380000009c42a240584028800000000280151100ca80c402000284100084881800000050000000e00000024002008100002103002a2210000000240000004e11512026000c4000000002710a890161081200002a220504008803220310000081102000000060000002400820830000a1020000000e00400424000508061151202c8908402002044080000003e4406200
  | 7, 44 => 0xc20244000000002400000038380a200000802040041040800600806008520000000008004144080000004800000070000000e000000202c8010080080102c4282404000000210a42100800000070000000e0000002400a08800000a1030000000e0002840c00050810000610140900400000284080080084a04802038200c400002144080005082000000050000000e00000027086490000000006c69084020000001c0000004801041020000000f9502880000a888221040201c418a400000184100000003e11512000000000e0000002400000035040a2000010a20a0052040f0005100000000070000001200000018822010180104106
  | 7, 45 => 0x100000001c000000280141103002822040000002400030808000e100000000020041041800000038000a101000000080010040a8242900001511060000000e002104040000003800401020000c20384504800006288280000005002822000000002400a888300000002000000120000001a08421000480a201a8a124000000001c0040881a1484200002902060000001c00a0881848c02002088040600028408000000380084104000000100000001308a0901800000030000000e00510410000000365440202002082058841480400a2081e44842010000000c004144100000004a14842030018020000000014000000280151102
  | 7, 46 => 0x13802148000000003800000070d1084000000000b1a4210080109104000000120000001800a8881000000020000000384544808000000484802201002822075100880000a0882800000030000000e0000000c000000380000007000000138d210803224010000000007002122040000001c0000003000000010020020e004144080000004d44802000000000e000000140009081001001030900440000018400000108200100107000142060040041c0000002634842010000000f84424808000000380151100c69084020000840800a0882e21412000000000e0000001c000000380104102000000138043480000a088100000007
  | 7, 47 => 0x14200000000180082083001091010000000a002104000003081800000050000420400000024000000184806200000000138d21080800000008000a1040000000e0000001708a890000000003c890840351200800000308100081103000000020000001c0000002000000030000000e0020040c000308180000007000000120000001ea20710062105201002002060000000c000000400084100000000060040040c0009081d44c0200c221a4000054440aa203100000000090020a2098420480000000038000a103c89004008521080400000048000000700000013410288000000003e2141200000142080000001c000000280000007
  | 7, 48 => 0x2882098d00880aa260100611092010028220b912008000000001e11012000002c208000000140000003800841030020020e0000001c00000038000000400000012000000241401100000000090020a2060040040c0000002000000070000000588544803000710000000006000000120021040800000038000a1030000c20800000024000108100104100000000038454480308a090161081200c40804020000001c000308100002102429084040041040000a208080151102000000040021040800a8882800000070900c403510188000000002800000070028220c00000020000000480040103c69084059121080c000000480006101
  | 7, 49 => 0xc0a018803224210086840200c01924000010040c0000004800000070000000f952008000000004000000070000000e0010040f1a42101000000000020020e000000108220100000000070020020e0001840b1082900e114120000000006004244100000004e4484201821804000000000c0000004000000090000000f804248000000002800000070028220400510412a2849000000000700000010005444000042880620412020000000d84504800000508200109100c48044000054440800000028000000600202207950288000003080001511050021220800018408000000380000009c002440200000008000000480000007
  | 7, 50 => 0x1002060020040c0020881801441040000000a0000001c0000003800000050020220600000004000000280012103a098040000000024004208141080200000242020000840c822010000000007849804014140080c0000002e114120000100206000284040000003d450d2008201c400801008000084881e11412020000000e0020040c000000300000006429084000000001c00000000000000700000006000000180000000800000070000000e0000002400000038001210400000012852108010a42100000000030020820400544408000000300000008000000100000001c000000200000007429084038841480c004208100000003
  | 7, 51 => 0xa000000240000000800000070010220600000014000000480000009c42a240000000024000000380000002002002060000001ea284900000000070000000e0000001400000028000000900000012005044080000003800000090000000a005444171a42100000000040000000c00000014000000380000007000000120021040800000048014110200208204000000140000002800121000020020600048408000000480000005002002060040041c0000001000000050000000f002108040000004000000060018020a00404408000000185900201002a22040021040a080110030040200002002098d2108040080084a1080200
  | 7, 52 => 0x310a890000000009c4080402000184080000002e21052020028220c0000001c000000380000005002822058d2108060a601000000000700000012000284132a051000000e100000000078d0088000000003801411028218040000000024000000400000007c428240000000024000000480000007002a220588414804000000341002200002a2200000000140003081d04402000000000e0000000c000000100000002c2212400000284050a4210000151105c4282406000284100060082e2041200
  | 8, 0 => 0xe0000001c0000001800000070000000600000014000b080800000050000c200000000080000002800851010000000e0000001c000000200000003000000040000000800050800008410000000004000000140005081000000030000000800424400000000200000009000000040000000c00a0881000000020000000e000184000000003800000020000000a0000001c00420808000000600000006000000000009080000000020001420200000024000000280000005001082000000001c0000004800021000018020000000014000000380000003000000060000000c0003080000000000000000a0000001c000000200000006
  | 8, 1 => 0xa000000100000001000c01000000000a002004000000001000000010000000a0000000c00050800000e100000000060000001c00868800000a10200000004000000040020880001051010020a2000000001c00000038000a10100014204000000140000002000000050000000e00410400000000380000000000000120000001c0000002800000020000000a0000001400000010000000700024200000084000040080000000060000000e000184040000004800000060001c200002104000000003800000070000000e0000001c000000100000007000142020000001c0084881000000050000000c0000000c004288080000005
  | 8, 2 => 0x6000000080001081800000010000000e00008400000000380000008002122000020040400030800000a102000000060000001400090808000000700000004004244040000003800000020000000e0000001400000000010d1000000000a00000024000000380000001000000040000000c00400800008510200000006000000100007080000841030000000a0000000c0080080800000020010a204002044000000003800811030000000c0000001c0000001800000070000000a000000080000003800000040000000e0010440000000038000000500000012005044000000003000000070000000e0000001c000000180000002
  | 8, 3 => 0x40020040000000030000000500000004005444080000002800000020000000a00000024000000380000004000000080000001800a8881000801000000000e0041440000010800000e1000000000e004104000020080000000030020a2060000001400200818000000300282200002104000001081800000040000000e0002840c00000038000a1000010a204000000140000003800061010000000e000000140005080800000060000000e0010040c0042080000000060000000e0000001c00a2080800000070000000a000184000000001000000050010020000000004004208000000002000802000050440000820810000e100
  | 8, 4 => 0xa00000020000000300085100000000040000001c0000003800021000000c2000000840c00010808010010300000006001044000082880000000050010a2020001840400000030010d1000000000a00504400000000380000007000000080000000c000000200000009000000100042440c0003080800c910000000004000000140000003800000090000000a0000001c0000002800000030000001200000014000000180101102000042000002840000000018000a1000000000c0000002400828818000000500000006002004080080881001091000001420600028404002008000000002000000040041040000a208080000009
  | 8, 5 => 0x10820000018400000000380084103001002020000001400000038000e1000000000e0000000c0000002800000020000000e000000140000000800000080000000a0002840c00000028000a1000000000c0000001c0005080800000090000000e0000001c000708000000004000142020000002400000010000000300000004000000100001080000000050000000e000184000005081000061030000000c0005840400000028008410000004200000000140000003800000040000000a00324400000000400109100000000060000001c0000002800000050000000a000000080084881800000020000000200000024000000300000005
  | 8, 6 => 0xe0000001400000038000000400000012000000200020880000000070010a2060000001c008208100000007000000080000001c0000003800000070000c2020000001c0000003001091010000000a000000000000001001051010000000e000000000080880000000010001420000028404000b0808000a10000000002000000080000004001041000000000c0021440c0000004800841000000000a00000008000000380000007000000040002840c00000038000610200000004000000140003081000c5100002a22000000001c0000004800000010000000e00028400000000380000009002882020000000c000108000000007
  | 8, 7 => 0x8220000038400000000380000003000802020004840c000000480080101000000040000001c000908080000005000000060000000c0080880000000070000000400100404000000100000005000000040000001c0005080800c010000000006000000200001080001011030018220000000014002088000080100000142040000000c00000048000e10000000006005444000000003801051010000000a000284040000001000000020000000e000000200000003000000060000000a00424400000000280000007000242040000000c000000380084101001802000000000c00a2080800061020000001200048408000000300000007
  | 8, 8 => 0x82200000000100000003800000090010820200008404000000100000007002822000042440000a088180000007000802020000001800000040000000600000006000284000000001800021020000000e00018404000000380105103001802000000001c00000010000000200000002000000180005081800801000001420000404400000000400104100001022040003840000000028010010100000012004144040000003800000030000c2000050440000408810000a1010000000a00510404006088000000007000000040042440400600800000610100202206005444000042881000021000000001000200400004008180000005
  | 8, 9 => 0x600410400000108080084101002a2200004244000000003801441010000c2020000001400030818000000500000004000000140000002800000070000000e0000001400420810000000200208200000000180003080800401020000000600414404000000100000003000000040000001400050808010d100000802040042440c00000010000a10100000010000000240000003800000010000000600504400000000280000006002a22040000001c0040881000121000000000400048404008488080000002000042020030040000000018000a102000000060000000c0000002800851000010820200000020000000280016101
  | 8, 10 => 0x1082020000000000000048000000700000004000084000062880000000050000000a000284000000004800000050001420000000008000108100000007000000120000000c00808800000a101000000060000001c000000380040101000242000020440000820800000210200014206000000100086880000061010000000a000000080000003800000070000000a000284040020080000401020000c20600544400008488080002100002022000000001400000020000000500108202004144080000002000000090000000e0000001400000038000000200000004003044000000001001051020010a2020000000c000508080000004
  | 8, 11 => 0xc2040021440400628800000000900000010000000040040881800811000000000c000284000000003800000070000000600000014000000280000007000000060000001400000038008410200192200000000080020080000000020000000e002104080003081000000030000000a0043440000000010000000700004204000084040062880000401010000000e0002840400000018000000200014200000000100001080000000050000000e002144000009080000000000000c2040000001c0000002000841010000000e0002840800000018008510300024202000000080000003800061020000000e0000001c004288080000003
  | 8, 12 => 0x48400008488080040103002a220400000014006288000000005002a22000030040000000018000a1000000000a00028400008088000002100001922000000001c00000020000000100000006000284040000002800021000000000a000000240000002001041000000000c0020440000010808000000100000012000000040003080000000070000c2020020440c00a88800000000700108204000484080082080000000060010020200008400006288000000003000000040004840400000038008110000000000003244000005080000000060020a200004144040040080800061000001420200000010000000480000008
  | 8, 13 => 0x4206000084000000001000000050010a2000000000c0000003800401000000000e00028400000000100000007000000060020040800600800000000500000006000000080042080000000040000000e003244000040081000000030000000e0000001c00200800000000300000006000000140042080800000050000000a004344000000003800401030000000c0000002400600800000a1000010a200000184040080081800121000002c202000184000000004801001010000000e004044080000002800411000000000c00214404000000480000005000000000000000c0000002800061010019220000200404000000100012101
  | 8, 14 => 0x18a2000000001c00808800000a100000142000000001400428800000000700000010000000100001080000c51000000000e00100408000000380085101001822000000000c00408800000a1000000000e000000140003080000000050000c2060000840c00000028000000700282204002004080000002800000070000000e005444000000001800000020000c2060050440800428800000000600014200000000240000001800000070000000e00018404000000380000008000000020000000c00000008000a10000000010000000140000001001041000000000e000000180000003800000020000000800028404000000180000003
  | 8, 15 => 0x20a200000000000040080000021020000000e000000100000004800c11000019220000210400000000380080101000802000000000c0020080800121010000000600544400000308080084103000000120000000c0000003800000050019220000048400000000400000005000000020000000c004288000006100000000040021040000a0881000000010000000c00018404008288100000005000000040010040000030800000000500000004003044000042080800000050000000400000024000308180104100002122040000001400000018010d10000108206000000140000002800000060021220400000014000000000000007
  | 8, 16 => 0x142020000001c00000048000a100000000120021040800010800000000300004202002044000003080000c11000000000a0050440000000038000a1000000c2020000001000a8880000061010000000e0031440000000038000210000004206000284000000003800021000001420000018408000000400000007000000040000001c0000000001051000000000e000000080000004800000070002c2020000001c0000003800000040000000e00000008000000300000002001082000000000c0000003800000060021a200000000140000002800121020000000e0000001c0000004001011000000000e00510404000000300000003
  | 8, 17 => 0x1c200000000100042080000000060000000a002104040084880800801030000000e00000010002008180012103000802000000001c00000030001210000000004004004040000003800000070000000e00314400000000200085100000000040000002400000038000a100001082000000001400030800000610100000006000000140000001800c91000000c2000000001400000018008110200000008000000140042880001091000000000e0020040c004008000000007000000060004840c0007080000c5100000000060000001400000028008410100000012000000100005080000000070000c2000002840c000000280101100
  | 8, 18 => 0xa00018400002088100000006000142000000001c00000038000000700000012005104040009080000000070010820200504400000000100151100001802000050440c000000380000007000000060042440000000018000a10000000004004144000040080000000050000001000000018000508180100101000802040000000c0064880001051010000000a0001840400000020000a1010000c2000000001400000028000000900000006000000140000000000000040000000a000000180003080800000060000000a0050440c00a0880000c91000000000e0000001c0040080001091030000c20000100400000000300144101
  | 8, 19 => 0xa0051040400000038004110200024200002104040042880000000020000000c00000014004008000000007000000020001840000000028000e10000102200000084080005080000000050000000a0001840c0000001800000070000000e0000001c00000018000000700014204002004000000000800061010000000a00424400000000180000007000000120004840400000038000000300000006002144000000002001091010000000400048400000508000000002000142060000001400400810000000500004200000000140000003800000050000000e00028404000b080800811000008220400000018000000180002103
  | 8, 20 => 0x2822000000000c000000480000007001082020000001c00000010000000600000008000184000000004800000050000000e00414400000000480040100000000080000000c0000003800841020020820400000024000000400000006002822000000001c000000380000001000000100042440800000018010410200000004000000240003080800000040000000e005444000005080801051010001420200214400000308100081100000000080000001c00000000008410000100200002004040042080000401000000000a000000240009080800000030000000a00028400000000100084103002822040000000c000000380000000
  | 8, 21 => 0x4200000484000000002801051000000c2000000001c0000001000000020000000e0000000c0000004000000090000c2020000001400000038000000700080200000000080000003800000080020a202004244000000004000000080008020200028404000000100000005002a22000000000c000000300000003001082040000000c0000002800021000000000c000000080020080000000000000000e0000001c0005080800411000010220000400404008488080000003001822000000001c0000002800000080000c200000000000080881800000060000000e0000001c0000003800851010000c2000000001c000908080000003
  | 8, 22 => 0x108200000000080000001801051000010020400028408000108000000009002082000020040c0080081800c0100000000040001840000000028000210100000002005104040000004800411030000000a0000001c0000002800000030000000a00018400000108000000003000000060000000c0001081000000000000000a00000008004008000000008000142020000001c0084880800000070000420400210400000000180000005000000040000002400000028004010000000000002104000005080800801030000000e0000000c00000048001210300108202000000240000001000000070000000e0000000c000000280012101
  | 8, 23 => 0x142020040040c0000003800061000000000e000000140000002800021020000000c0001840400000038014110000000008000000040000002800411030021220200000008002008100000007000000060000001400000038014110300024202000000080003080000000050000000a00214404000508100000006
  | 9, 0 => 0x180000001000000000000000000000000000000000000000000000000000000800000000000000000000000000000080000001000000040000000000000018000000100000002000000000000000800000000000000200000008000000000000003000000060000000000000000000000100000004000000080000001000000010000000200000004000000080000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 31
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
  | 2 => 1
  | 3 => 21
  | 4 => 118
  | 5 => 472
  | 6 => 799
  | 7 => 721
  | 8 => 285
  | 9 => 25
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 2
  | 4 => 35
  | 5 => 325
  | 6 => 1399
  | 7 => 3378
  | 8 => 1504
  | 9 => 40
  | _ => 0
def facts : List SliceFact := [(Restriction13.dom, Restriction13.roots, Restriction13.goal, 9), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 9), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 8), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 8), (Restriction28.dom, Restriction28.roots, Restriction28.goal, 8), (Restriction31.dom, Restriction31.roots, Restriction31.goal, 7), (Restriction33.dom, Restriction33.roots, Restriction33.goal, 7), (Restriction34.dom, Restriction34.roots, Restriction34.goal, 6), (Restriction37.dom, Restriction37.roots, Restriction37.goal, 6), (Restriction38.dom, Restriction38.roots, Restriction38.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 484, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction28.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction31.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction33.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction34.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction37.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction38.lower⟩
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
private theorem tagChecked_372 : ∀ i, 372 ≤ i → i < 384 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_384 : ∀ i, 384 ≤ i → i < 396 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_396 : ∀ i, 396 ≤ i → i < 408 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_408 : ∀ i, 408 ≤ i → i < 420 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_420 : ∀ i, 420 ≤ i → i < 432 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_432 : ∀ i, 432 ≤ i → i < 444 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_444 : ∀ i, 444 ≤ i → i < 456 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_456 : ∀ i, 456 ≤ i → i < 468 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_468 : ∀ i, 468 ≤ i → i < 480 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_480 : ∀ i, 480 ≤ i → i < 484 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 4 480 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 484 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48))) (range_split (range_split tagChecked_60 tagChecked_72) (range_split tagChecked_84 (range_split tagChecked_96 tagChecked_108)))) (range_split (range_split (range_split tagChecked_120 tagChecked_132) (range_split tagChecked_144 (range_split tagChecked_156 tagChecked_168))) (range_split (range_split tagChecked_180 tagChecked_192) (range_split tagChecked_204 (range_split tagChecked_216 tagChecked_228))))) (range_split (range_split (range_split (range_split tagChecked_240 tagChecked_252) (range_split tagChecked_264 (range_split tagChecked_276 tagChecked_288))) (range_split (range_split tagChecked_300 tagChecked_312) (range_split tagChecked_324 (range_split tagChecked_336 tagChecked_348)))) (range_split (range_split (range_split tagChecked_360 tagChecked_372) (range_split tagChecked_384 (range_split tagChecked_396 tagChecked_408))) (range_split (range_split tagChecked_420 (range_split tagChecked_432 tagChecked_444)) (range_split tagChecked_456 (range_split tagChecked_468 tagChecked_480))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 21 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 9 12 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 21 → dat.check 3 i = true := (range_split z3_0 z3_12)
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
private theorem z4_108 : ∀ i, 108 ≤ i → i < 118 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 10 108 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 118 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 (range_split z4_36 z4_48))) (range_split (range_split z4_60 z4_72) (range_split z4_84 (range_split z4_96 z4_108))))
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
private theorem z5_384 : ∀ i, 384 ≤ i → i < 396 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_396 : ∀ i, 396 ≤ i → i < 408 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_408 : ∀ i, 408 ≤ i → i < 420 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_420 : ∀ i, 420 ≤ i → i < 432 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 444 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_444 : ∀ i, 444 ≤ i → i < 456 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_456 : ∀ i, 456 ≤ i → i < 468 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_468 : ∀ i, 468 ≤ i → i < 472 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 4 468 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 472 → dat.check 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 (range_split z5_36 z5_48))) (range_split (range_split z5_60 z5_72) (range_split z5_84 (range_split z5_96 z5_108)))) (range_split (range_split (range_split z5_120 z5_132) (range_split z5_144 (range_split z5_156 z5_168))) (range_split (range_split z5_180 z5_192) (range_split z5_204 (range_split z5_216 z5_228))))) (range_split (range_split (range_split (range_split z5_240 z5_252) (range_split z5_264 (range_split z5_276 z5_288))) (range_split (range_split z5_300 z5_312) (range_split z5_324 (range_split z5_336 z5_348)))) (range_split (range_split (range_split z5_360 z5_372) (range_split z5_384 (range_split z5_396 z5_408))) (range_split (range_split z5_420 z5_432) (range_split z5_444 (range_split z5_456 z5_468))))))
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
private theorem z6_636 : ∀ i, 636 ≤ i → i < 648 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 636 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_648 : ∀ i, 648 ≤ i → i < 660 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_660 : ∀ i, 660 ≤ i → i < 672 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 660 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 684 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_684 : ∀ i, 684 ≤ i → i < 696 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 684 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_696 : ∀ i, 696 ≤ i → i < 708 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_708 : ∀ i, 708 ≤ i → i < 720 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 708 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 732 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_732 : ∀ i, 732 ≤ i → i < 744 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 732 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_744 : ∀ i, 744 ≤ i → i < 756 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_756 : ∀ i, 756 ≤ i → i < 768 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 756 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 780 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_780 : ∀ i, 780 ≤ i → i < 792 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 780 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_792 : ∀ i, 792 ≤ i → i < 799 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 7 792 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 799 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 z6_36)) (range_split (range_split z6_48 z6_60) (range_split z6_72 z6_84))) (range_split (range_split (range_split z6_96 z6_108) (range_split z6_120 z6_132)) (range_split (range_split z6_144 z6_156) (range_split z6_168 z6_180)))) (range_split (range_split (range_split (range_split z6_192 z6_204) (range_split z6_216 z6_228)) (range_split (range_split z6_240 z6_252) (range_split z6_264 z6_276))) (range_split (range_split (range_split z6_288 z6_300) (range_split z6_312 z6_324)) (range_split (range_split z6_336 z6_348) (range_split z6_360 (range_split z6_372 z6_384)))))) (range_split (range_split (range_split (range_split (range_split z6_396 z6_408) (range_split z6_420 z6_432)) (range_split (range_split z6_444 z6_456) (range_split z6_468 z6_480))) (range_split (range_split (range_split z6_492 z6_504) (range_split z6_516 z6_528)) (range_split (range_split z6_540 z6_552) (range_split z6_564 (range_split z6_576 z6_588))))) (range_split (range_split (range_split (range_split z6_600 z6_612) (range_split z6_624 z6_636)) (range_split (range_split z6_648 z6_660) (range_split z6_672 z6_684))) (range_split (range_split (range_split z6_696 z6_708) (range_split z6_720 z6_732)) (range_split (range_split z6_744 z6_756) (range_split z6_768 (range_split z6_780 z6_792)))))))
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
private theorem z7_720 : ∀ i, 720 ≤ i → i < 721 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 1 720 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 721 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split (range_split z7_36 z7_48) (range_split z7_60 z7_72))) (range_split (range_split (range_split z7_84 z7_96) (range_split z7_108 z7_120)) (range_split (range_split z7_132 z7_144) (range_split z7_156 z7_168)))) (range_split (range_split (range_split z7_180 (range_split z7_192 z7_204)) (range_split (range_split z7_216 z7_228) (range_split z7_240 z7_252))) (range_split (range_split (range_split z7_264 z7_276) (range_split z7_288 z7_300)) (range_split (range_split z7_312 z7_324) (range_split z7_336 z7_348))))) (range_split (range_split (range_split (range_split z7_360 (range_split z7_372 z7_384)) (range_split (range_split z7_396 z7_408) (range_split z7_420 z7_432))) (range_split (range_split (range_split z7_444 z7_456) (range_split z7_468 z7_480)) (range_split (range_split z7_492 z7_504) (range_split z7_516 z7_528)))) (range_split (range_split (range_split (range_split z7_540 z7_552) (range_split z7_564 z7_576)) (range_split (range_split z7_588 z7_600) (range_split z7_612 z7_624))) (range_split (range_split (range_split z7_636 z7_648) (range_split z7_660 z7_672)) (range_split (range_split z7_684 z7_696) (range_split z7_708 z7_720))))))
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
private theorem z8_276 : ∀ i, 276 ≤ i → i < 285 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 9 276 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 285 → dat.check 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_12 z8_24)) (range_split z8_36 (range_split z8_48 z8_60))) (range_split (range_split z8_72 (range_split z8_84 z8_96)) (range_split z8_108 (range_split z8_120 z8_132)))) (range_split (range_split (range_split z8_144 (range_split z8_156 z8_168)) (range_split z8_180 (range_split z8_192 z8_204))) (range_split (range_split z8_216 (range_split z8_228 z8_240)) (range_split z8_252 (range_split z8_264 z8_276)))))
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
private theorem z9_24 : ∀ i, 24 ≤ i → i < 25 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 1 24 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 25 → dat.check 9 i = true := (range_split z9_0 (range_split z9_12 z9_24))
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
def target (x : Fin 7 → Bool) : Bool := (312248725887031223293860880665964751488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115339

theorem PEqualNP.Outside.L_meta_115339 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312248725887031223293860880665964751488 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312248725887031223293860880665964751488 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312248725887031223293860880665964751488 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312248725887031223293860880665964751488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115339.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [14, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
