import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115002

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
def dom : Nat := 0x2000200020002000200020002000200
def goal : Nat := 0x2000200020000000200000000000000
def roots : List Nat := [340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (25, 57), (25, 89), (41, 57), (41, 105), (73, 89), (73, 105), (9, 57), (9, 89), (9, 105), (25, 121), (41, 121), (73, 121),
  (9, 121)]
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
def dom : Nat := 0x22002200220022002200220022002200
def goal : Nat := 0x22002200220000002200000020000000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(42535944912128296218691764462974672896, 25, 29)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def goal : Nat := 0xaa00aa00aa008800aa008800a8008800
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(180777765876545258929439998967642359808, 9, 11)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0x33003300330033003300330033003300
def goal : Nat := 0x22002200220000002200000020000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(45194441469136314732359999741910589952, 28, 29)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction3
namespace Restriction4
def dom : Nat := 0xa000a000a000a000a000a000a000a00
def goal : Nat := 0xa000a000a0008000a00080008000800
def roots : List Nat := [272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(10633986228032074054672941115743668224, 9, 11)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction4
namespace Restriction5
def dom : Nat := 0xf000f000f000f000f000f000f000f00
def goal : Nat := 0xa000a000a0008000a00080008000800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(13292482785040092568341176394679585280, 10, 11)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0xff00000000000000ff000000
def goal : Nat := 0xea00000000000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcccccccc00000000cccccccc, 30), (0xf0f0f0f0f0f0f0f0, 60), (0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xff000000ff000000ff000000ff000000
def goal : Nat := 0xea000000ea000000ea000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953138925153547608845486851159490560, 25, 57)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xff00ff0000000000ff00ff00
def goal : Nat := 0xea00c80000000000e800c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78918677504442992529097359360, 13, 29)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xff00ff00ff00ff00
def goal : Nat := 0xea00c800e800c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction8.lower
end Restriction9
namespace Restriction10
def dom : Nat := 0x22222222000000002222222200000000
def goal : Nat := 0x22202200000000002220000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (37, 53), (41, 57), (41, 105), (45, 61), (45, 109), (49, 53), (49, 57), (97, 105), (101, 109), (101, 117), (113, 117), (113, 121),
  (33, 53), (33, 57), (33, 61), (33, 105), (33, 109), (33, 117), (33, 121), (37, 125), (41, 125), (45, 125), (49, 125), (97, 125),
  (101, 125), (113, 125), (33, 125)]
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
def dom : Nat := 0xff00000000000000ff0000000000
def goal : Nat := 0xea00000000000000c80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcccc0000cccc0000cccc0000cccc, 14)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction11
namespace Restriction12
def dom : Nat := 0xff000000ff000000ff000000ff00
def goal : Nat := 0xea000000c8000000c8000000c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5172014448931175958386924543016960, 73, 105)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xff00ff0000000000ff00ff0000000000
def goal : Nat := 0xea00ea0000000000ea00c80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953138925153547608845486851159490560, 41, 57)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xff00ff00ff00ff000000000000000000
def goal : Nat := 0xea00ea00ea00c8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction13.lower
end Restriction14
namespace Restriction15
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xea00ea00ea00c800ea00c800e800c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (25, 27), (25, 29), (25, 57), (25, 89), (26, 27), (26, 30),
  (28, 29), (28, 30), (41, 43), (41, 57), (41, 105), (42, 43), (42, 46), (44, 46), (45, 47), (45, 61), (45, 109), (56, 57),
  (58, 59), (58, 62), (60, 61), (60, 62), (73, 75), (73, 89), (73, 105), (74, 75), (74, 78), (76, 78), (77, 79), (77, 93),
  (77, 109), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (8, 11), (8, 14), (8, 15), (8, 27), (8, 29), (8, 30), (8, 43), (8, 46),
  (8, 47), (8, 57), (8, 59), (8, 61), (8, 62), (8, 75), (8, 78), (8, 79), (8, 89), (8, 91), (8, 93), (8, 94),
  (8, 105), (8, 107), (8, 109), (8, 110), (8, 121), (8, 123), (8, 125), (8, 126), (9, 127), (10, 127), (12, 127), (13, 127),
  (25, 127), (26, 127), (28, 127), (41, 127), (42, 127), (44, 127), (45, 127), (56, 127), (58, 127), (60, 127), (73, 127), (74, 127),
  (76, 127), (77, 127), (88, 127), (90, 127), (92, 127), (104, 127), (106, 127), (108, 127), (120, 127), (122, 127), (124, 127), (8, 127)]
def dictW : Nat → Nat
  | 0 => 0x330033003300330033003300330033000f000f000f000f000f000f000f000f00030003000300030003000300030003000000ff000000ff000000ff000000ff0000000000ff00ff0000000000ff00ff0000000000aa00aa0000000000aa00aa000000000000000000ff00ff00ff00ff0000000000000000003300330033003300
  | 1 => 0xaa00aa00a000a000aa00aa00a000a000aa00aa0088008800aa00aa0088008800aa00aa0000000000aa00aa0000000000aa008800aa008800aa008800aa008800aa000000aa000000aa000000aa000000a800a800a800a800a800a800a800a8005500ff005500ff005500ff005500ff0055005500550055005500550055005500
  | 2 => 0xea00ea00e800c800ea00ea00e800c800e000c000e000c000e000c000e000c000cc00ff00cc00ff00cc00ff00cc00ff00cc00cc00cc00cc00cc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa0000000000aa00aa00aa00aa008800880088008800aa00aa00aa00aa000000000000000000
  | 3 => 0xfa00fa00fa00fa00fa00fa00f000f000fa00fa00fa00fa00f800f800f800f800fa00fa00f800f800fa00fa00f800f800fa00f000fa00f000fa00f000fa00f000f000f000f000f000f000f000f000f000ee00ee00ee00ee00cc00cc00cc00cc00ee00ee00cc00cc00ee00ee00cc00cc00ee00cc00ee00cc00ee00cc00ee00cc00
  | 4 => 0xff00ff00ff00ff000000000000000000ff00ff00f000f000ff00ff00f000f000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff0000000000ff00ff0000000000ff00cc00ff00cc00ff00cc00ff00cc00ff000000ff000000ff000000ff000000ff000000ff000000cc000000cc000000fc00fc00fc00fc00fc00fc00fc00fc00
  | 5 => 0xff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff000000cc000000ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00aa000000aa000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x81fc07ffffffff003fff0003fff002401900000000001c700003f18003ffffffffff000000fffffff8002eddfffffff000000cf9f3f9
  | 1 => 0xdb76eddfffffffce73e7cf9f3f9b6cd9b3fffffff39ce1f387cfc79244891fffffff084207081c3c18e3c78ffffffff07c1ff07fc03f
  | 2 => 0x10000000000000000003c0002040800000000001c00700030fffffeffffffffffffffffffc3fffdbb66ffffffffffe38f8e3c0e
  | 3 => 0x2048800000000001c0071c03000004800000000000000071c00000004800000000000000071c0000000010000000000000000003c0
  | 4 => 0x2449900000000001c7071c3f1002448000000000001c7071c000002400000000000001c70000000002400000000000001c70000000
  | 5 => 0x4800000000000000071c000000000000000000000000000000aebd7affffffff37cdff37fcc3f24891220000000318c183060c06
  | 6 => 0x493264c0000000c631e0c78303824ad1220000000318ddf3060c0624895a20000000318c18377cc0624891320000000318c183060fc6
  | 7 => 0x49366cc0000000c631e7c79f038493664c0000000c631e7c78303849326cc0000000c631e0c79f038493265c0000000c631e0c7833f8
  | 8 => 0x75cb9720000000f9be18f863fc671c38700000000f83e00f803fc071c10200000000f83e003000c006dbb76e0000000f7bdf8f7e3c3e
  | 9 => 0x7ffc0000000000ffffff00000007f33fcc0000000fff1e0ffff0387e8bfa20000000ffcc18fffcc067e03f800000000ffc000fffc000
  | 10 => 0x7fff8200000000fffffff800c007ffe64c0000000ffffffc7830387ffd1220000000ffffff3060c067ffc0100000000ffffff00003c0
  | 11 => 0x7ffff800000000fffffffffc000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfe03f003efb0003eff0000000007a01d0016cb00016f300000000001fff000000fbefdff00000000000a100000004a091a0
  | 1 => 0x5550a104a53864e193a00000000333264918c60f183c74300000001110200084206081830000000000f0e1c707c17d05f401f
  | 2 => 0xfffffff7070e185816825a097e0fffffff666ad5d5295c957254f300000008f8f1e7a7e97da5f681f000000088850a2a52830a0c280c
  | 3 => 0xfffffff7748f545ad1c45f3d1b0fffffff772af4d5ac54d5f3c553fffffff7700f405ac1045f3c100fffffff727af5d5896cb5b2d7f3
  | 4 => 0xfffffff777af5d5ad7cf5f3d7f3fffffff777af405ad7cf5f3c300fffffff777a54d5ad7cf1534653fffffff777a0005ad7cf0410200
  | 5 => 0xfffffffffefffffffdfdffffdfffffffffc8cd9b6e538f0e3c38bcfffffffafaf5efb7ed7db5f6c5ffffffffaaaf5efb5ac79b1e6c5f
  | 6 => 0xfffffffcccd9b6e739f0e7c38bcfffffffffff5efffffffb5f6e5ffffffffffaffefffed7dfffed5fffffffffaffffffdbefbfbeffff
  | 7 => 0xfffffffffffff6ffffffffffbbcfffffffffffdfffffffff7f7efffffffffffefffffffdfdffffdffffffffffcfdfbeff3ff2ffcbffc
  | 8 => 0xffffffffaffffffdbefbfbeffffffffffff0f1e38f83e82fa0bfe0ffffffff0f1428f83e82b002e40fffffffeeefdfff7bdf9f7e7cff
  | 9 => 0xffffffffffe000ffffff0410200fffffffffcdff6fff9f4ffff9bcfffffffffaffefffed7dfffed5ffffffffff01fc0ffc104fffc100
  | 10 => 0xfffffffffffe28fffffffe1af40fffffffffff9b6ffffffe7d3abcfffffffffff5efffffffb5f6e5fffffffffffee18ffffff5e197e0
  | 11 => 0xffffffffffffc0fffffffffc300
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x276173
  | 3, 0 => 0x91859149dd60e4
  | 4, 0 => 0x9e56164d409db64c49e46d8456775438b591b6112d6795b60e59226d845409db60e4
  | 5, 0 => 0x9e481b61369e56d84cb60278db65359e589b61369e46d444b6ae589b513602989b65350276d434c596489b693602795b6135a6489e51369226d444b60276d438b59e591b61369e27544ce69e489f51369e461651369e489e5136a646d444b6
  | 6, 0 => 0x9e489b51329c09e489420669e591b5132de79226d44d27b279236d44dc09e451318460279224c719809e46d420460279226c81d809e48d44c660279236d421809e46d31c4602489b51301a79a48db5137a2791b5132de992285b51379e281b51335c09e26d44ce60246d44d011809226d340769a489b51341c09236d44d0602796251319809e589b50869e481b5132de791b6144cb7a669226d44de99226d44d1702795b51311809e251318360278944cd19809e26d42036
  | 6, 1 => 0x279226d85137b2791b5132de79626d44cb70279144cb19809e26d951360246d44c405809226d31c1602791b4cb1d809236d44c1602789b5130980a626d44cd69e489b5133de79226d44d179e471b5132de99e26d44cd702589b51305809e46d851369e489c6d44dc09e56d44cb60226d44c3058089b513341602791b51331809e46d44c9602791b5544d8091b5132c16aa791b5132de79226d44c57
  | 7, 0 => 0x2792281b5137b279226d44dc09e48944c660279226d421809e46d44c460279226d31d809e48db51369e489b5132dc09e589b513602789b51335809226d44c16aa79226d44dc09e46d44cb69e59226d44dc09e489b5136
  | 8, 0 => 0x9e489b5136
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x3fed1b3d
  | 3, 0 => 0x32a991490c47fe02
  | 4, 0 => 0xf05a871ba62dfe5c9b00063833e6385a2255b94219578b450eecd13f0e9f3f8e
  | 5, 0 => 0xe576ea1ae006af14dc3f17fbcc9dc711c29e4090bb91bcaeb3f97dd8b0079a0a78d5b71f70a367e95ed52bd2368b0b97363d79e63300f2c428479d041d5856cb1ace50501124b1be104ebaa4
  | 6, 0 => 0xf7119046f52c3837f43c0169e23c3b3fd9178dd5d7d0b41dd71cc17ececb9ff3ce2e1727caa2f2ecbdd31986ba6a4f0db6ffa53aac00b17da5e0ada7a092c3cc9b17311e9897c97a9841a2418d0b34e08bdca900842d40a7767e36b16d769c946ba0eaf3689b443b60ed0ffe5fadafdc5dd90e555a9f2d1c5a02cfca57b9646b4e6c04694db811ca4b1c65a84a68730944c967734179c8b23afb691d32a14ead314b2a6d306b09fe3007c8da2d50e27f2a9ede90256f71a824bb7f0924addd4f1bccd4b2172e141813de75570d1524720a7a78490905904a04b01f4e04716b6b03a6852c0277f94c0056e66b
  | 7, 0 => 0xf9ac3c6fe1c35034ced3533ccb83b47bbc16aa8fbb62b7f0b2740d99abe1408d84d8ba3e70229f72583802f055325c384fe6e165473645193c7df962
  | 8, 0 => 0x3c7df962
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xc76265dbb5810e3badf84b09a99dc7319c302f477a933153781e71bb5c3e509650588f8742216bbf2e167bef25c0fc2822eb6d4b18fc886d17b825af16698c3b
  | 5, 0 => 0xd9178dd5d1456905cf9e0097cc880183c56e4953c39572febdf6d47fbc351894b7d1e6b7b65df809b5df8f15b36da26ab2740d99a6f32cd49b17311e9aa740b29a1e90e1922837509157a60c8586f1f484d8ba3e842d40a781f80d69804adcb27ecbe4be7c82795f79b6d5af756d45b3726524e570229f726f7e6a3d60acc7325a322b354fe6e1654f7564734f717ac24f0da20c44e825503e07c6933c7df962383977233579dad933c92dbd31d790952f50d1262c2b456c2a9ede9027ea1ddd2735481b26c807e91c3aecac19f54d2b19855214174cd1f5162dfe6815e7f6c014909b8910db224c0c434c8a07de877e046ff837043c3d3a0296b729019a695a
  | 5, 1 => 0xec8075d8eb9227dae5f21c55e4987ac3e411347ce371f1fa
  | 6, 0 => 0x34b55e8233aeb62d337a304832802a4d325250b33158cc27311bb82330ab0b132f744f232e3142012ba512492b79f1ba2a1e111028f09831268d8525251074a123b38e9422fb150c22c080eb227c715f21d754c4214c767f2004ca1e1f1b15551ed26ba31e730d151e5dbd041dc4b56b1d0221fb1bd289581ba8c2041abe34571aaee2ce183f6c04181109b7179526ba16eef77d1567f644153a07a614c329fc148cad0d146196bc138188a81269cf1f0f74c5d70e6e6cc10e60f37f0bb22d520b9d58e809a7a238098e3166087f6cb307f291f407582c0106f2a738069b5a8b068c652803da68d303bd78cc03afd71200feec3a006a361800490bf3002487ad
  | 6, 1 => 0x716408a870229f726fa250a66e6621756d84ce396d6b357d6bac2f7b6b0c98e769a7375b685f5ce264138506637d395161e632e361d5e81161b7de446189bce9606bca935d5033645d0fa27e5c15823a5a233a2c58d4a28758b51ab1583802f05798d05256c92d9d561db40655325c3854f11c8f54e4e4dd548c95ee540cee2e53f819c44fe6e1654eaf664e4e2a63684e0e9cee4c6dc72a4bf9105f4bb5afc749e74b614944155f4736451947179e3046ba522946147fc345e9125043196be742c6fec4421312d14206fd4b419a2a04417bfcda40717a383d71458c3c7df9623c7019f23c58fc073ac17b653a3487ff38795ca4371c7697358de54f34dc7b94
  | 6, 2 => 0xc57df919bf97d118befd6b25be8b2351bdf79dccbddc8102bd473e18bd2c5950bcb06660bc16aa8fbb62b7f0b9fbec84b2740d99b0b78f9cb02c8afbabe1408daa40f3bfaa378938a9a4ca64a7e9170aa685cbaca4275638a23d10029ff3912e9dbbdfbf9d0b800b9bd8f16697f639bb97428ab6958ad8f394e6bf2d94802f07946acc3d92420c3d8f2c76ee8f1513058d0c55ad8a57aaf38a52f7bc89d6bdb689a29808855c96b984d8ba3e838b8775831c3c4181a84189815f3041803a0bdd8030a4617f8566a77e8134d57d8bf1717d8aaedb7c0977097adaeb297a5ef83976fee077768c02dd759c13a3754f1ae67520c647746dc32273ea3d21731703dd
  | 6, 3 => 0xff98ac3ffe19ecb9fbdabd72fa82764af9d3ba98f9ac3c6ff6b33970eab104b6e96be42be7198e47e6c9d64ee6b6e92be5e17ddce34a516de20d29a5e1c35034e02d208ddeec9c7ed9e9d496d97b668bd602fc28d43dd6cad34e0128d300b91bd2adb898d2893452d27895d9d1fd58e4ced3533ccb83b47bc97f2d61c8e9f003c75acd52
  | 7, 0 => 0xe7198e47e34a516dd602fc28d34e0128bf97d1188a52f7bc89a2980861e632e349e74b6146ba5229417bfcda3ac17b6533aeb62d32802a4d2e314201251074a123b38e94214c767f181109b70f74c5d70e6e6cc10bb22d52
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x8098240140314815824090040481200a018a408004344228a60101c04c1200a2980407494008120040100c008020180100402c0200806024090030481200
  | 5, 0 => 0x800200404004008100080101002002040020040400828828000000200102200000000200060880000c110000000002000000000040880000411000000001000000004000000080000000000000020000000c0060081800000060020020800314410006008200081100a018a4080000000000400810010110000180206000000000000003000811000018020200400404006088000000000a2980406003144140060080800851020000000c0000002000608800000000600200202003004040082880000c01040020020200400404002008080081100002022000000001800000028010510500102200003144080080880000c1100
  | 5, 1 => 0x60880000c51050010020200000004000000000080101
  | 6, 0 => 0x100202000000100000001800000000000000a0000000400000028000000100000002000000040062881000000030000000e00000000000000180000001000000060000000400000028000000300000006000000040000002000c010400000004000000080000000800c510200000010000000180060880000c0101000000100000001c0000001800000020018020400000010000000000000003000000000000000c008008200000001000000000000000400000018000000400000000000000000000001800000000018a2040000001c00000000000000700000008003144140000000800000070000001000000020004288100000001
  | 6, 1 => 0x20a206000000000000000800000000000000000000004000000080081100000000020000002000000000000000100000000003004040000002800000030018a2060000000c00000008000000200100204000000180060080800000050000000a0000000400000018000000200180202000000180000001800000040000000e0000000000000040000000000000000000000140000000800c010300000004002044000000000800c01040000000400000014000000000000000002022000030040c000000080080101000000060000000000000038000000000082200000000140000000000000050000000c0000000c004288100000000
  | 6, 2 => 0xa0000000000000038000000500180204000000040000000000000010010a2040000000c000000080000005000000020020440000000008000000000182200000000180062882000000060000000800000004000000400105105001002040000000000000000010510000000002000000000000000800000010000000a0031440c0000002800c5102002002060000000c000000100105105000000000000000400000008000000000182200003144100082882000000010020a208000000180000001000c010300000002000000100000002000c01020000000a000000040000002800000000000000c00000020008008280000002
  | 6, 3 => 0x10000000c0000001c0040080800000000000000200000018000000100000000000000020000000c000000000000006000000040000000c000000200000007000000000000000c00000000000000000000008000000000000000000c510200000002000000180000000800000020000000000000000000000200000004
  | 7, 0 => 0x80000002000000000000000000000010000000200000002000000000000001800000020000000a0000000000000020000000400000002000000040000001800000010000000600000000000000180000004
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
  | 2 => 1
  | 3 => 2
  | 4 => 8
  | 5 => 19
  | 6 => 59
  | 7 => 15
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 16
  | 5 => 70
  | 6 => 225
  | 7 => 22
  | _ => 0
def facts : List SliceFact := [(Restriction2.dom, Restriction2.roots, Restriction2.goal, 6), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 6), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 6), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 6), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 6), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 6), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 5), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 5), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 45, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffffffff00000000, 32)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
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
private theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 45 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 9 36 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 45 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true := z2_0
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
private theorem z5_12 : ∀ i, 12 ≤ i → i < 19 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 7 12 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → dat.check 5 i = true := (range_split z5_0 z5_12)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 59 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 11 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 59 → dat.check 6 i = true := (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_12 : ∀ i, 12 ≤ i → i < 15 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 3 12 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 15 → dat.check 7 i = true := (range_split z7_0 z7_12)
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
end Restriction15
namespace Restriction16
def dom : Nat := 0x2020202020202020202020202020202
def goal : Nat := 0x2000200020000000200000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(2658496557008018513668235278935917056, 49, 57)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0x22222222222222220000000000000000
def goal : Nat := 0x22202200222000000000000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction17
namespace Restriction18
def dom : Nat := 0x22222222222222222222222222222222
def goal : Nat := 0x22202200222000002220000020200000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (5, 21), (13, 29), (17, 21), (25, 29), (25, 57), (25, 89), (37, 53), (41, 57), (41, 105), (45, 61), (45, 109), (49, 53),
  (49, 57), (69, 85), (73, 89), (73, 105), (77, 93), (77, 109), (81, 85), (81, 89), (97, 105), (101, 109), (101, 117), (113, 117),
  (113, 121), (1, 21), (1, 29), (1, 53), (1, 57), (1, 61), (1, 85), (1, 89), (1, 93), (1, 105), (1, 109), (1, 117),
  (1, 121), (5, 125), (13, 125), (17, 125), (25, 125), (37, 125), (41, 125), (45, 125), (49, 125), (69, 125), (73, 125), (77, 125),
  (81, 125), (97, 125), (101, 125), (113, 125), (1, 125)]
def dictW : Nat → Nat
  | 0 => 0x8888888800000000000000000000000222200002222000022220000222200008888000000000000888800000000000220022002200220022002200220022008080888880808888808088888080888a0202020202020202020202020202020000088880000888800008888000088880000000222222220000000022222222
  | 1 => 0x888888888888888800000000000000022222222000000002222222200000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xb773fff39f3e192a980018c990eddcfffce7cf871e1fffe0fe03f
  | 1 => 0x7000000f80000244600063060f102000030030000cd400003c7ba
  | 2 => 0x1fc00003ffc000e1e0001f01fc0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffff7b77bd7a7ffffb5bb9cb93c0000c00650a0000001c60d602f
  | 1 => 0xfffff00f942807fffe7ff35ebffffff0738035a1ffff7b53bd7ba
  | 2 => 0x3fffff83ffca41ffffe39f29fd0
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x986435
  | 5, 0 => 0x98764260984215096420598642169865426
  | 6, 0 => 0x986425
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0x717d9468
  | 5, 0 => 0xdc2c52a9d82a1a9996c48b0b889dd40a5cf3db2d
  | 6, 0 => 0x5bb6345e
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x6c8eb0f15bb6345e56100be61db8c50a
  | 5, 0 => 0xfc3dd480fafa457ae4d45edae3ce7942d0ded8f8ad598325a34f36bb9f225bd399076f3a8ba81edd868b37dd7e504822627b71db5bb6345e2a2ccaf5293e96da21a54b790a797f410a080a7308725b4b
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x8b
  | 5, 0 => 0x4810d44d01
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
def facts : List SliceFact := [(Restriction16.dom, Restriction16.roots, Restriction16.goal, 5), (Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 4), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 10, 4, 126, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffffffff00000000, 32)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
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
def dom : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaa8aa88aaa88888aaa88888a8a88888
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(181483929024500513847133123963609712776, 1, 3)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction18.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0x33333333333333333333333333333333
def goal : Nat := 0x22202200222000002220000020200000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(45370982256125128461783280990902428194, 20, 21)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction18.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeae8c8c800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xff00ff0000000000ff00ff00, 24), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction8.lower
end Restriction21
namespace Restriction22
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
end Restriction22
namespace Restriction23
def dom : Nat := 0xff00ff000000000000000000000000
def goal : Nat := 0xe800c8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(1324035698926381045275276563951124480, 101, 117)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction22.lower)
end Restriction23
namespace Restriction24
def dom : Nat := 0xffffffff000000000000000000000000
def goal : Nat := 0xeae8eac8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(338958310939602478766428906920565800960, 97, 105)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction23.lower)
end Restriction24
namespace Restriction25
def dom : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def goal : Nat := 0xaaa8aa8800000000aaa8888800000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(181483928982245493849363740750740717568, 33, 35)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction25
namespace Restriction26
def dom : Nat := 0x33333333000000003333333300000000
def goal : Nat := 0x22202200000000002220000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(45370982245561373462340935187685179392, 52, 53)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction26
namespace Restriction27
def dom : Nat := 0xff000000
def goal : Nat := 0xe8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcccccccc00000000cccccccc, 30), (0xf0f0f0f0f0f0f0f0, 60), (0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction27
namespace Restriction28
def dom : Nat := 0xff00ff00
def goal : Nat := 0xe800c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(4278190080, 13, 29)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction27.lower)
end Restriction28
namespace Restriction29
def dom : Nat := 0xff00ff00000000
def goal : Nat := 0xe800c800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xff00ff0000000000ff00ff00, 24)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction28.lower
end Restriction29
namespace Restriction30
def dom : Nat := 0xffff000000000000ffff00000000
def goal : Nat := 0xeac8000000000000c8c800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xff00ff0000000000ff00ff00, 24)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction12.lower
end Restriction30
namespace Restriction31
def dom : Nat := 0xffff000000000000
def goal : Nat := 0xeae8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa, 15), (0xcccccccccccccccc, 62), (0xf000f000f000f000f000f000f000f0, 4), (0xff00ff0000000000ff00ff00, 24), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction31
namespace Restriction32
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeae8eac800000000eae8c8c800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (33, 35), (34, 35), (34, 38), (36, 38), (37, 39), (37, 53), (41, 43), (41, 57), (41, 105), (42, 43), (42, 46), (44, 46),
  (45, 47), (45, 61), (45, 109), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59),
  (58, 62), (60, 61), (60, 62), (97, 99), (97, 105), (98, 99), (98, 102), (100, 102), (101, 103), (101, 109), (101, 117), (104, 105),
  (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (32, 35), (32, 38), (32, 39), (32, 43), (32, 46), (32, 47), (32, 51), (32, 53),
  (32, 54), (32, 57), (32, 59), (32, 61), (32, 62), (32, 99), (32, 102), (32, 103), (32, 105), (32, 107), (32, 109), (32, 110),
  (32, 115), (32, 117), (32, 118), (32, 121), (32, 123), (32, 125), (32, 126), (33, 127), (34, 127), (36, 127), (37, 127), (41, 127),
  (42, 127), (44, 127), (45, 127), (49, 127), (50, 127), (52, 127), (56, 127), (58, 127), (60, 127), (97, 127), (98, 127), (100, 127),
  (101, 127), (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127), (32, 127)]
def dictW : Nat → Nat
  | 0 => 0xcccccccc00000000cccccccc00000000aaaaaaaa00000000aaaaaaaa00000000aaaa000000000000aaaa000000000000aa88aa8800000000aa88aa8800000000a0a0a0a000000000a0a0a0a00000000055555555000000005555555500000000333333330000000033333333000000000f0f0f0f000000000f0f0f0f00000000
  | 1 => 0xffffffff000000000000000000000000ffff000000000000ffff000000000000ffccffcc00000000ffccffcc00000000ff00ff0000000000ff00ff0000000000fcfcfcfc00000000fcfcfcfc00000000f0f0f0f000000000f0f0f0f000000000eeeecccc00000000eeeecccc00000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x2008800000000000e0000e061fbb7ccdffffffffe3e39ff0383b6ddb777ffffffe73e7cf39fcfcdb66d99fffffff39f3879cf87c7
  | 1 => 0x2489222000000063060c3180c0c0448332000000001c1c600fc7c40800400000000003800001c0000000048000000000000000071c0
  | 2 => 0x71c38f00000001f01f00f80ff80db76ddc0000003de3df9ef1f8f924c933000000063063c3183c1c1344991000000031f30618f8606
  | 3 => 0xfff80000000003fffffe0000001f80fc000000007ff8003ffc0003ae5d790000000f98f867cc7fc6
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffffff44911488448e0422e0600000001121444a9428314a030300000001528540253270929b0d00000000193264918d1838c683c3
  | 1 => 0xfffffffab5eaff6b363db593cbfffffffeedebbb56bd7ceb5fcfcfffffffdd807602d782016bd0507ffffffb97ae6d58d5b3ac6f3d3
  | 2 => 0xffffffff1e3c71f09f42f84ff81fffffffdfbf7ffdefdfbef7f9fffffffff366cdb73973e39cbe1e7ffffffffafffffffb5efffbeff
  | 3 => 0x1ffffffffff8003fffffe0010403ffffffff80fe07ff8203ffd0507fffffffdfff7ffddfbffeeffdf
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xe9844
  | 4, 0 => 0xec9865e97545
  | 5, 0 => 0xed97646eb98766ec97656
  | 6, 0 => 0xedc9766edb97607edba9767edb976370edb76060edb96160eb976560edb9726
  | 7, 0 => 0xedb9766
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x139e5b71
  | 4, 0 => 0xc4e574e289b57251
  | 5, 0 => 0xde40049294a9433d3afc8bc2
  | 6, 0 => 0xedaaa40ccd4891edbb114368620e363f5bdc141a22f47fdc07e1c8a905c3d06c
  | 7, 0 => 0xba8fe0f3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0xf7b5afaee33c05e7e0ddd3f0ba8fe0f39480f23e80884b58665126bb48749fb8422c6ffd3b866eb92e3d7b1b26f4056306633188
  | 6, 0 => 0xfb22b802f4da8847f21010f8ee348703d92d7c52d922681fd40c56a0d3486e6fd00fc450c822d3a3c81ff03ec49aec95c00b9db5bb08db1dba8fe0f3b09211deb0082ee7a7a04a63a6e5ab919abdb23597461c2691144770900c449e89c414e38920ad4484f87f4267743c3c666231c85d0c603f5bb345d659847931550308e737d73f0433a08544333663a232e3d0e3292ac9b8283aa92025d311502069aead16c4dd440f481795004b94bc
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0xc51010000200001400000000028008080000c0000400006000010000100000600003
  | 6, 0 => 0x200001000008000040000300000000000000000000080001800006000000000200001000004000040000180000c0000400000000000000000000a00005000018000000000400000000028000180000000001000000000080000800003000030000100000000002
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 32
  | 7 => 28
  | _ => 0
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 8
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 13
  | 6 => 43
  | _ => 0
def facts : List SliceFact := [(Restriction21.dom, Restriction21.roots, Restriction21.goal, 6), (Restriction24.dom, Restriction24.roots, Restriction24.goal, 6), (Restriction25.dom, Restriction25.roots, Restriction25.goal, 5), (Restriction26.dom, Restriction26.roots, Restriction26.goal, 5), (Restriction29.dom, Restriction29.roots, Restriction29.goal, 5), (Restriction30.dom, Restriction30.roots, Restriction30.goal, 5), (Restriction31.dom, Restriction31.roots, Restriction31.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 15, 4, 128, widthAt, 21, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction25.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction26.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction29.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction30.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction31.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 15 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 3 12 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 15 → dat.tagsOK i = true := (range_split tagChecked_0 tagChecked_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 2 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 3 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → dat.check 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 8 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 8 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → dat.check 6 i = true := z6_0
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
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 8 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 8 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 8 :=
  dat.lower 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction32
namespace Restriction33
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeae8eac8eae8c8c80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 8 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction32.lower
end Restriction33
namespace Restriction34
def dom : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def goal : Nat := 0xa080a080a0808080a08080808080808
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(10675525236735324343949007291977041928, 1, 3)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction34
namespace Restriction35
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal : Nat := 0xa080a080a0808080a08080808080808
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(13344406545919155429936259114971302410, 2, 3)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction34.lower)
end Restriction35
namespace Restriction36
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeae80000eae80000eae80000e8e80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953139004072225113288479380256849920, 49, 57)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction36
namespace Restriction37
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeae8c8c800000000e8e8c8c8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78919881707896124288626917120, 81, 89)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction37
namespace Restriction38
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeae8c8c8e8e8c8c8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction37.lower
end Restriction38
namespace Restriction39
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xeac80000c8c80000c8c80000c8c8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5172014450135379411518684072574720, 97, 105)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction12.lower)
end Restriction39
namespace Restriction40
def dom : Nat := 0xff0000
def goal : Nat := 0xe80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (17, 19), (17, 21), (18, 19), (18, 22), (20, 21), (20, 22), (16, 19), (16, 21), (16, 22), (17, 23), (18, 23), (20, 23),
  (16, 23)]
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
end Restriction40
namespace Restriction41
def dom : Nat := 0xff00ff
def goal : Nat := 0xe800c8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(16711680, 5, 21)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction40.lower)
end Restriction41
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeae8eac8eae8c8c8eae8c8c8e8e8c8c8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 3), (2, 3), (2, 6), (4, 6), (5, 7), (5, 21), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29),
  (17, 19), (17, 21), (18, 19), (18, 22), (20, 21), (20, 22), (25, 27), (25, 29), (25, 57), (25, 89), (26, 27), (26, 30),
  (28, 29), (28, 30), (33, 35), (34, 35), (34, 38), (36, 38), (37, 39), (37, 53), (41, 43), (41, 57), (41, 105), (42, 43),
  (42, 46), (44, 46), (45, 47), (45, 61), (45, 109), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (52, 53), (52, 54),
  (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (65, 67), (66, 67), (66, 70), (68, 70), (69, 71), (69, 85), (73, 75),
  (73, 89), (73, 105), (74, 75), (74, 78), (76, 78), (77, 79), (77, 93), (77, 109), (81, 83), (81, 85), (81, 89), (82, 83),
  (82, 86), (84, 85), (84, 86), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (97, 99), (97, 105), (98, 99), (98, 102),
  (100, 102), (101, 103), (101, 109), (101, 117), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 117), (113, 121),
  (114, 115), (114, 118), (116, 117), (116, 118), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126), (0, 3), (0, 6), (0, 7),
  (0, 11), (0, 14), (0, 15), (0, 19), (0, 21), (0, 22), (0, 27), (0, 29), (0, 30), (0, 35), (0, 38), (0, 39),
  (0, 43), (0, 46), (0, 47), (0, 51), (0, 53), (0, 54), (0, 57), (0, 59), (0, 61), (0, 62), (0, 67), (0, 70),
  (0, 71), (0, 75), (0, 78), (0, 79), (0, 83), (0, 85), (0, 86), (0, 89), (0, 91), (0, 93), (0, 94), (0, 99),
  (0, 102), (0, 103), (0, 105), (0, 107), (0, 109), (0, 110), (0, 115), (0, 117), (0, 118), (0, 121), (0, 123), (0, 125),
  (0, 126), (1, 127), (2, 127), (4, 127), (5, 127), (9, 127), (10, 127), (12, 127), (13, 127), (17, 127), (18, 127), (20, 127),
  (25, 127), (26, 127), (28, 127), (33, 127), (34, 127), (36, 127), (37, 127), (41, 127), (42, 127), (44, 127), (45, 127), (49, 127),
  (50, 127), (52, 127), (56, 127), (58, 127), (60, 127), (65, 127), (66, 127), (68, 127), (69, 127), (73, 127), (74, 127), (76, 127),
  (77, 127), (81, 127), (82, 127), (84, 127), (88, 127), (90, 127), (92, 127), (97, 127), (98, 127), (100, 127), (101, 127), (104, 127),
  (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xaaaa0000aaaa0000aaaa0000aaaa000033333333333300003333333333330000333300003333000033330000333300000f0f00000f0f0f0f0f0f0f0f0f0f00000000ffffffff00000000ffffffff00000000333333333333333333333333000000000f0f0f0f0f0f0f0f0f0f0f0f0000000000000000ffffffffffffffff
  | 1 => 0x5050f0f05050f0f05050f0f05050f0f050505050f0f0f0f050505050f0f0f0f0303333303033333030333330303333303030303030303033333333333333333030303030303030303030303030303030202020202020202020202020202020200ff00ff00ff00ff00ff00ff00ff00ff0000ffff0000ffff0000ffff0000ffff
  | 2 => 0x111111113333333311111111333333330f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f00000f0f00000f0f00000f0f00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a050f050f050f050f050f050f050f050f
  | 3 => 0x5555555555555555ffffffffffffffff55555555555555557777777777777777555555555555555555555555555555553333333333333333333333333333333333330000333300003333000033330000131313131313131313131313131313131133113311331133113311331133113311113333111133331111333311113333
  | 4 => 0x888888888888888888888888888888885757575757575757575757575757575755ff55ff55ff55ff55ff55ff55ff55ff5555ffff5555ffff5555ffff5555ffff5555777755557777555577775555777755555f5f55555f5f55555f5f55555f5f55555555ffffffff55555555ffffffff55555555777777775555555577777777
  | 5 => 0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a08080808080808080a0a0a0a080808080a0a0a0a080808080a0a08080a0a08080a0a08080a0a08080a0a00000a0a00000a0a00000a0a000008888aaaa8888aaaa8888aaaa8888aaaa8888888888888888aaaaaaaaaaaaaaaa
  | 6 => 0xaa00aa00aa00aa008800880088008800aa00aa00aa00aa000000000000000000aa00aa0088008800aa00aa0088008800aa00aa0000000000aa00aa0000000000aa000000aa000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a88888888888888888a8a88888a8a88888a8a88888a8a88888
  | 7 => 0xaaa88888aaa88888aaa88888aaa88888aaa0aa80aaa0aa80aaa0aa80aaa0aa80aaa00000aaa00000aaa00000aaa00000aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa888888888888888888aa88aa8888888888aa88aa8888888888aa00ffffaa00ffffaa00ffffaa00ffffaa00aa00aa00aa00aa00aa00aa00aa00
  | 8 => 0xaaaa8888aaaa88880000000000000000aaaa888888888888aaaa888888888888aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa00008888000088880000aaaa0000aaaa00000000000000000000aaaa000088880000aaaa000088880000aaaa000000000000aaaa000000000000aaa8aa88aaa8aa88aaa8aa88aaa8aa88
  | 9 => 0xaaaaaaaa88888888aaaaaaaa88888888aaaaaaaa888888888888888888888888aaaaaaaa888888880000000000000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa000000008888888800000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0aaaa8888aaaa8888aaaa8888aaaa8888
  | 10 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8a88888a8a88888aaaaaaaaaaaaaaaaa0a08080a0a08080aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa8888aaaaaaaaaaaa8888aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0aaaaaaaaa0a08080aaaaaaaaa0a08080
  | 11 => 0xcececececececececececececececececcccffffccccffffccccffffccccffffcccceeeecccceeeecccceeeecccceeeeccccccccffffffffccccccccffffffffcccccccccccccccccccccccccccccccccccc0000cccc0000cccc0000cccc0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0aaaaffffaaaaffff0000ffff0000ffff
  | 12 => 0xeae8eac8eae8eac8e8e8c8c8e8e8c8c8eae8eac8e8e8c8c8eae8eac8e8e8c8c8eac0eac0eac0eac0c0c0c0c0c0c0c0c0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0ddddffffddddffffddddffffddddffffcfcfcccccfcfcccccfcfcccccfcfcccc
  | 13 => 0xeecceecc00000000eecceecc00000000eecccccceecccccceecccccceecccccceeccaa00eeccaa00cccc0000cccc0000eeccaa00cccc0000eeccaa00cccc0000eecc0000eecc0000eecc0000eecc0000ee00cc00ee00cc00ee00cc00ee00cc00ececececececececececececececececececccccececccccececccccececcccc
  | 14 => 0xeeeecccc00000000eeeecccc00000000eeee0000eeee0000cccc0000cccc0000eeee0000cccc0000eeee0000cccc0000eeeccccceeeccccceeeccccceeeccccceecceecceecceecceecceecceecceecceecceecceecceecccccccccccccccccceecceecceecceecc0000000000000000eecceecccccccccceecceecccccccccc
  | 15 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f00000f0f00000f0f00000f0f00000f000f000f000f000f000f000f000f000eeeeeeeeeeeeeeeecccccccccccccccceeeeeeeecccccccceeeeeeeecccccccceeeeececeeeeececeeeeececeeeeececeeeecccceeeecccceeeecccceeeecccceeeecccccccccccceeeecccccccccccc
  | 16 => 0xf8f8fafaf8f8fafaf8f8fafaf8f8fafaf1f1f3f3f1f1f3f3f1f1f3f3f1f1f3f3f0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000f0f0f0f000000000f0f0f0f000000000f0f0e0e0f0f0c0c0f0f0e0e0f0f0c0c0f0f0e0c0f0f0e0c0f0f0e0c0f0f0e0c0
  | 17 => 0xfaf0eac0faf0eac0faf0eac0faf0eac0faf0eac0faf0eac0f0f0c0c0f0f0c0c0faf0eac0f0f0c0c0faf0eac0f0f0c0c0faf0c8c0faf0c8c0faf0c8c0faf0c8c0faf0aa00faf0aa00faf0aa00faf0aa00faf0aa00faf0aa00f0f00000f0f00000faf0aa00faf0aa000000000000000000faf00000faf00000faf00000faf00000
  | 18 => 0xfafaaaaaf8f88888fafaaaaaf8f88888fafaaaaaf0f00000fafaaaaaf0f00000fafa0000fafa0000f0f00000f0f00000fafa0000f0f00000fafa0000f0f00000faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0c8c0c8c0c8c0c8c0faf0faf0f8f0f8f0faf0faf0f8f0f8f0faf0faf0c8c0c8c0faf0faf0c8c0c8c0
  | 19 => 0xfafaf8f8fafaf8f8fafaf8f8fafaf8f8fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaf0f0f0f0f0f0fafaf0f0aaaa0000fafaf0f0aaaa0000fafaeaeafafaeaeaf0f0c0c0f0f0c0c0fafaeaeaf0f0c0c0fafaeaeaf0f0c0c0fafaaaaafafaaaaaf8f88888f8f88888fafaaaaafafaaaaaf0f00000f0f00000
  | 20 => 0xfcfcfcfcccccccccfcfcfcfcccccccccfcfcccccfcfcccccfcfcccccfcfcccccfcfc0000fcfc0000fcfc0000fcfc0000fafafafafafafafafafafafafafafafafafafafafafafafaf8f8f8f8f8f8f8f8fafafafafafafafaf0f0f0f0f0f0f0f0fafafafaf8f8f8f8fafafafaf8f8f8f8fafafafaf0f0f0f0fafafafaf0f0f0f0
  | 21 => 0xfefcfefcfefcfefcfefcfefcfefcfefcfefceeccfefceeccfefceeccfefceeccfefcccccfefcccccfefcccccfefcccccfefcaa00fefcaa00fefcaa00fefcaa00fefc0000fefc0000fefc0000fefc0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcccccccccccccccccfcfcfcfcfcfcfcfc0000000000000000
  | 22 => 0xff00aa00ff00aa00ff008800ff008800ff00aa00ff008800ff00aa00ff008800ff000000ff000000ff000000ff000000fefefefefefefefefcfcfcfcfcfcfcfcfefefefefcfcfcfcfefefefefcfcfcfcfefefcfcfefefcfcfefefcfcfefefcfcfefeeeeefefeeeeefcfcccccfcfcccccfefeaaaafefeaaaafcfc0000fcfc0000
  | 23 => 0xff00ff00ff00ff00f000c000f000c000ff00ff00ff00ff00aa00aa0088008800ff00ff00ff00ff00aa000000aa000000ff00ff00ff00ff000000000000000000ff00ff00f000c000ff00ff00f000c000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff0000000000ff00ff0000000000ff00cc00ff00cc00ff00cc00ff00cc00
  | 24 => 0xffaaff88ffaaff88ffaaff88ffaaff88ffaaff00ffaaff00ffaaff00ffaaff00ffaaff0000000000ffaaff0000000000ffa0ff80ffa0ff80ffa0ff80ffa0ff80ffa0ff00ffa0ff00ffa0ff00ffa0ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff000000ff000000
  | 25 => 0xfff0ff00fff0ff00fff0ff00fff0ff00ffecffccffecffccffecffccffecffccffe0ffc0ffe0ffc0ffe0ffc0ffe0ffc0ffccffccffccffccffccffccffccffccffccffccffccffccccccccccccccccccffccffccccccccccffccffccccccccccffaaffaaffaaffaaff88ff88ff88ff88ffaaffaaff88ff880000000000000000
  | 26 => 0xffff8888ffff8888ffff8888ffff8888ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000000000000000ffff000000000000ffff000000000000fffcffccfffcffccfffcffccfffcffccfff0fff0fff0fff0fff0fff0fff0fff0fff0fff000000000fff0fff000000000fff0ffc0fff0ffc0fff0ffc0fff0ffc0
  | 27 => 0xffffaaaaffff8888ffffaaaaffff8888ffffaaaaffff8888aaaaaaaa88888888ffffaaaaffff88880000000000000000ffffaaaaffff0000ffffaaaaffff0000ffffaaaaffff0000cccc8888cccc0000ffffaa00ffffaa00ffffaa00ffffaa00ffffaa00cccc8800ffffaa00cccc8800ffffa0a0a0a0a0a0ffffa0a0a0a0a0a0
  | 28 => 0xffffeeeeffffccccffffeeeeffffccccffffeeccffffeeccffffeeccffffeeccffffccccffffccccffffccccffffccccffffccccffffccccccccccccccccccccffffccccffffcccc0000000000000000ffffcccc00000000ffffcccc00000000ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffaaaaffffaaaaffff0000ffff0000
  | 29 => 0xffffff0000000000ffffff0000000000fffffcfcfffffcfcfffffcfcfffffcfcfffffcfcfffffcfcfcfcfcfcfcfcfcfcfffffcfcf0f0f0f0fffffcfcf0f0f0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffeeeeffffeeeeffffccccffffcccc
  | 30 => 0xffffffffaaaa8888ffffffffaaaa8888ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000aaaa0000aaaa0000ffffffffa0a0a0a0a0a0a0a0a0a0a0a0ffffffffa0a00000ffffffffa0a00000ffffffff00000000ffffffff00000000ffffffff000000000000000000000000ffffff00ffffff00ffffff00ffffff00
  | 31 => 0xfffffffff0f0c0c0fffffffff0f0c0c0fffffffff0f00000fffffffff0f00000fffffffff0f00000f0f00000f0f00000ffffffffececccccffffffffececccccffffffffe0e0c0c0ffffffffe0e0c0c0ffffffffccccccccffffffffccccccccffffffffccccccccccccccccccccccccffffffffaaaaaaaaffffffff88888888
  | 32 => 0xffffffffffffffff00ff00ff00ff00ffffffffffffffffff0000000000000000ffffffffffffccccffffffffccccccccffffffffff00ff00ffffffffff00ff00fffffffffcfcfcfcfcfcfcfcfcfcfcfcfffffffffcfcccccfffffffffcfcccccfffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 33 => 0xffffffffffffffffffffffff00000000ffffffffffffffffffff0000ffff0000fffffffffffffffffcfcccccfcfcccccfffffffffffffffff0f0c0c0f0f0c0c0fffffffffffffffff0f00000f0f00000ffffffffffffffffccccccccccccccccffffffffffffffffaaaa8888aaaa8888ffffffffffffffffa0a08080a0a08080
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8003fff0003ffffffffffffffff0000007ffffff0000001ffffffc0016eedbbb6eefffffffffffff800000339fcfce73f9f9cfcf9e60006ccdb336ccfffffffffffffc00000073e1f1ce7c3e39f9e38f0000001fffffffffffffffffffe0000000000001fffffffffffff
  | 1 => 0x240990264099000000000000000007180071f1000e3e2000638c0bb6ee81bb6eefffffffffffff80067cf39fcfc80079f9cfcf9e605d03740dd0377ffffffffffffc0033e6001e7e4003cfc8001cf30198066d99b667ffffffffffffe00070f0000f8e73e1f1cfcf1c7
  | 2 => 0x92449112444911fffffffffffff08708184381c108703821e1820810208882224888000000000000003800c01c0e080381c10f0c10638f1c3c70f1c3fffffffffffffc1fc1fe0fe00fc1fc01f807e07f03f81fe07f81ffffffffffffffe001fff000fffe001fffc000fff
  | 3 => 0xb4cda3368cd233fffffffffffff3983879cc07c73980f8e6060e3da64d99b444d99fffffffffffff9cc1c30e7c3e39cc06063f3c71e4dd27749dd2777ffffffffffffc21f3e610fe7e421fcfc8787cf324892236eedbbbffffffffffffe10e10308703839cfe7e73f3e79
  | 4 => 0x3689b226c89b22000000000000039f3061cf860639f0c0c7e78c31b00d803600d8000000000000001cf8000e7c0001cf80003f3c00008104441112444000000000000001c00600e070401c0e087860836d9b646d91a647ffffffffffffe73e70f39f0c0e73e181cc0f187
  | 5 => 0xd952dddb112dddfffffffffffffce0c88673f9f9ce010119f9f3cdbfedffb7fedfffffffffffffff9cffffce7ffff9cfffff3f3fffedb36ccdb336ccfffffffffffffce7ce1e73e1f1ce7c3e39f9e38e6d9b6660000000000000000000073e70f39f0f8e0000000000000
  | 6 => 0x5a02d00b402d000000000000000ce70006738000ce700019f98006dab6aadaab6aafffffffffffffe73e44f39c4e4e7389c9cfcc9276ddb536d4d9537fffffffffffff39f3e79ce20e739c41ce066473b2ed9bb66ec9bbfffffffffffff9c19f3ce0f3f39c1e7e7030e79
  | 7 => 0xfddbe66ffffffffffffffffffffff8f8e7fc0e0effffffffffffffeedf337fffffffffffffffffffffc7c73fe07077ffffffffffffff76f99be66d99bffffffffffffffe3e39ff0383bfe0707787871db6edbbb6eedbbbfffffffffffff9cf9f3ce7f3f39cfe7e73f3e79
  | 8 => 0xfdffefffbff6fffffffffffffffff8fffffc7fffff8ffffe1e7fffeeff3bfcefb3bfffffffffffffffc7c7ffe07e7ffc0fcff0f0f3ff76ffffe66ffffffffffffffffffe3e39ffffffffe07077fffffffbb7ffff337ffffffffffffffffff1f1cfffffffff0383bffffff
  | 9 => 0x7feffbbfeeffbbfffffffffffffffffc7fffc7e7fff8fcffffcf3fffffdbff6fddbffffffffffffffffffffffe38ffffc71ff87e77ffbffdfff7fedfffffffffffffffff1fffff8ffffff1ffffc3cfff
  | 10 => 0x90264099026400000000000000001c6001c7c40038f880018e200000000cc93320000000000000000000000000000fc7c43c3c71
  | 11 => 0x240990264099000000000000000007180071f1000e3e20006388010044011004400000000000000000380003818000703000030c00080220000000000000000000000001c0001c0c000000000000000040000044000000000000000000000e00000000001c0c0000000
  | 12 => 0x8000000000000000000000000000000000001e00000010044011004400000000000000000380003818000703000030c00080220000000000000000000000001c0001c0c0000000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x900000000000000000000000000000071c0000000000000000000480000000000000000000000000000038e00000000000000000000000900000000000000000000000000000000038e000000000000000048000000000000000000000000000000001c700000000
  | 14 => 0x900000000000000000000000000000071c00000000000000000000001200000000000000000000000000000000071c0000000207f03fc0ff23ffffffffffffffc003ffe001fffc003fff8781ffe000012004811200000000000000000000000e380001c7003c0c40
  | 15 => 0x8000000000000000000000000000000000001e000000000480120448000000000000000000000038e000071c00f0310000000000002000000000000000000000000000000000000780000000012004811200000000000000000000000e380001c7003c0c40
  | 16 => 0x200100000000000000000000000070000038000000000000000001000000200000000000000000000380000000000038000000000008000001000000000000000000001c000000000001c0000000000000012004811200000000000000000000000e380001c7003c0c40
  | 17 => 0x200100000000000000000000000070000038000000000000000001000000200000000000000000000380000000000038000000000008004001002400000000000000001c00000e000001c000078600004002000000000000000000000000e00000700000000000000000
  | 18 => 0x224000000000000000000000000070718000000000000000000001100c403104c40000000000000003838001f818003f0300f0f0c008802201880220000000000000001c1c0001c0c001f818000186004002000801200000000000000000e000007000000e00003c3000
  | 19 => 0x224000066400000000000000000070718000000007e3e2000000011200000000000000000000000003838c0000000000000000000008900000000000000000000000001c1c60000000000000000000004480000cc8000000000000000000e0e3000000000fc7c4000000
  | 20 => 0x22419900000000000000000000007071803f1f10000000000000011208003324800000000000000003838c01c000003f1f10f0c00008902200880220000000000000001c1c6001c0c0003818000186004480000cc8000000000000000000e0e3000000000fc7c4000000
  | 21 => 0x22419906649990000000000000007071803f1f1007e3e21e1e3881120cc80000000000000000000003838c01f8f88000000000000008906640000000000000000000001c1c600fc7c4000000000000004483320000000000000000000000e0e3007e3e20000000000000
  | 22 => 0x24892224889222000000000000031830618c06063180c0c6060c312009002400900000000000000018c0000c6000018c000030300000000000000000000000000000000000000000000000000000000107f83fe07f81ffffffffffffffe00ffff007fffe001fffc000fff
  | 23 => 0x268d3334ccdb33000000000000031f30798f87c731f0f8e7e78e3d2fe97fa5fe97ffffffffffffff98c7ffcc63fff98c7fff3033ffc92b4aed2bb4aec0000000000000c60dde631dfdcc63bfb9819bef4917ffe9117fffffffffffffffe63060cffffffe630181bffffff
  | 24 => 0x4001000400000000000000000000000380000070000003003f7ffbffeffdbffffffffffffffffe3fffff1fffffe3ffff879ffe6d13644d913644000000000000073e60c39f0c0c73e1818fcf186
  | 25 => 0x900000000000000000000000000000071c00000000000000000000001200000000000000000000000000000000071c00000000000024000000000000000000000000000001c70000000000000000040110000000000000000000000000e0000e0600000000000000
  | 26 => 0x24012004801a00000000000000031800018c000031800007e600010408102040c1000000000000001801800c0030018006003f0060092a4aa92aa4aa80000000000000c60dd8631d8d8c63b1b1819b6c49124449112444000000000000063060c3180c0c6301818c0c186
  | 27 => 0x24880004ac800000000000000003183060000000318ef8c00000012449112444d11000000000000018c1830c6030318c06063f306189004a4120048000000000000000c60000631c700c6000018180004802400948240000000000000006300003180000631c700c0c000
  | 28 => 0x24892b24ac9ab2000000000000031830618c77c6318ef8c7e66e312449592444911000000000000018c1830c63be318c060630306189224ac800000000000000000000c60c18631df18000000000000049124449592444000000000000063060c3180c0c631df18c0c186
  | 29 => 0x26880004c88000000000000000031f306000000031f0c0c00000013009802400900000000000000018f8000c7c00018c00003030000980480130048000000000000000c7c0006300000c7c000181800049124449113444000000000000063060c3180c0c6301818fcc186
  | 30 => 0x26ad2224eed222000000000000031f37798c060631fefee6060c313549d52754dd5000000000000018f9bb0c7fb1b18ff6363f3f6d89a24c893226c880000000000000c7cc1863e1818c7c3031f9e30c4d124449912444000000000000063e60c3180c0c63e1818c0c186
  | 31 => 0x480240090024000000000000000c600006300000c60000181800024012004801200000000000000063000031800006300000c0c000104083020c083000000000000003003001801e003003c006001c004d5a7769112444000000000000063e6ef31fefee6301818c0c186
  | 32 => 0x49324cc00000000000000000000c60c786307838000000000000024980004998000000000000000063063c0000000630783800000012089002488900000000000000031801c18c0000318381860600009004901240490000000000000018c0000c60e0018c1c003030c00
  | 33 => 0x49364dd93764dd0000000000000c60c79e3079f9c60f3f381873cecbb66ed9bb26efffffffffffffe7067cf383cfce7079f9c0c39e727f93fe4ff93fffffffffffffff183fff8c1ffff183fffe061ffe9264999266499800000000000018c18f0c60f0718c1e0e3030e38
  | 34 => 0x48024909242c900000000000000c6000063071c0c60e3819f862024012484801200000000000000063000031838e06300000c0c00012009240000000000000000000031800018c1c70000000000000009004801200580000000000000018c0000c6000018c000033f0000
  | 35 => 0x48024909242c900000000000000c6000063071c0c60e3819f862024012484801200000000000000063000031838e06300000c0c00012009002490900000000000000031800018c000031838e060600009004801200580000000000000018c0000c6000018c000033f0000
  | 36 => 0x49324dc9372cdc0000000000000c60c7863079f8c60f3f19f873c249926e0000000000000000000063063c3183cfc0000000000000124c93324dc933000000000000031831e18c1e0e3183cfc6061c70926000126e000000000000000018c18f000000018c1e7e0000000
  | 37 => 0x4a2640096664000000000000000c67071e300000c67e3e381800025132004b332000000000000000633838f180000633f1f1c0c000128094024009000000000000000319c0018ce000318000060600009404801280480000000000000018ce000c6000018ce0003030000
  | 38 => 0x4a2659990024000000000000000c67071e33f1f1c60000181800025132004b332000000000000000633838f180000633f1f1c0c000128996664009000000000000000319c1c78cfc7c71800006060000944cb33200480000000000000018ce0e3c67e3e38c00003030000
  | 39 => 0x4b325cc9732dcc0000000000000c67c78633f838c67f0719f9f1c25992e64b996e60000000000000633e3c319fc1c633f838cfcf8e12cc93325cc9330000000000000319f1e18c1e0e319fc1c6061c7096602012e6120000000000000018cf8f000700018cfe0e03c3000
  | 40 => 0x4b365dd93324cc0000000000000c67c79e33f9f9c60f07181871c259b2eec9992660000000000000633e3cf19fcfce307838c0c38e12cd93325dd9330000000000000319f1e78c1e0e319fcfce061c70966c9992eec99800000000000018cf8f3c60f0718cfe7e7030e38
  | 41 => 0x6db9222dbb92220000000000000f78f7e18c0606f78fc7c6060c33645b116c45b1100000000000007bc1833de03037bc0606f0f0619b00d803600d8000000000000003de0001ef00003de00007878000966cbbb2eedbba00000000000018cf8f3c67f3f38cfe7e73f3e79
  | 42 => 0x6c03600d803e000000000000000f780007bc0000f780001ffe00036ddb776dddb7700000000000007bc7bf3de3f1f7bc7e3ef0f3ef9b6edbb922248880000000000003de3df9ef1f8f8c60303181830cdb76ddc00000000000000000001ef1efcf78fc7c0000000000000
  | 43 => 0x6dbb6fedbfbefe0000000000000f78f7e7bc7ffef78fffdffe7ff3645b596d65f5900000000000007bc1833de3be37bc77c6fff3719b22d88b622f8880000000000003de0c19ef0181bde03037ff830cd806d21b487d200000000000001ef0000f78e381ef1c703ffcc40
  | 44 => 0x6fbf6eedfff6ee0000000000000f7ff7ffbc7e3ef7fffffe1e7df37ddbf76fddff700000000000007bffbf3dfff1f7bffe3effffef9babdeef622d8880000000000003dfcddfeffdfdfde0303787830cdc4ef33b006c000000000000001efe0e3f7fe3e3ef00003c3c000
  | 45 => 0x7003890e0038000000000000000f800007c071c0f800001fe00003801c007121c0000000000000007c00003e000007c071c0ff00001c00e003800e0000000000000003e00001f000003e000007f80000df7efffb776ddc0000000000001effefff7fffffef1f8fbc3cfbe
  | 46 => 0x71c2000e3c20000000000000000f80f806000000f80ff8180000038e081071e081000000000000007c07c00c003007c07fc03000601c7000038f000000000000000003e03e000000003e03fe00000000e107041c1070400000000000001f00600f800c01f001803fc0180
  | 47 => 0x71c38f080020000000000000000f80f807c07fc0c00000180000038e1c78012000000000000000007c07c03e03fe000071c00000001c70e3c000020000000000000003e03e01f01ff000000000780000e3871e000000000000000000001f01f00f80ff800000000000000
  | 48 => 0x71c38f0e3c38f00000000000000f80f807c07fc0f80ff81fe07e038e1c7871e1c7800000000000007c07c03e03fe07c07fc0ff03f01c70e3c38f000000000000000003e03e01f01ff03e03fe00000000e3871e1c0070000000000000001f01f00f80ff81f000003fc0000
  | 49 => 0x73c39f0e7c39f00000000000000f87f807c3ffc0f87ff81fe1fe039e1cf873e1cf800000000000007c3fc03e1ffe07c3ffc0ff0ff01cf000039f000000000000000003e1fe000000003e1ffe00000000e3871e1c7871e00000000000001f01f00f80ff81f01ff03fc0fc0
  | 50 => 0x75cbaf248892220000000000000f98f867cc7fc63180c0c6060c33ae491175e491100000000000007cc7c30c603037cc7fc63030619cf9e7e78f0e3c00000000000003e1ffc7f0fffc7e03fe07f81f80e7cf1e000000000000000000001f0ffe3f80ff800000000000000
  | 51 => 0x79c3cf0f3c3cf00000000000000fe0f807f07fc0fe0ff81ff87e03ae5d7975e5d7900000000000007cc7c33e63fe37cc7fc6ff33f19c70e3c38f0e3c00000000000003e03e01f01ff03e03fe07f81f80eb975e5d7975e40000000000001f31f0cf98ff8df31ff1bfccfc6
  | 52 => 0x7dcbef2fbcbef20000000000000ff8f867fc7fc6ff8ff8dffe7e33cf9e7e79f9e7e00000000000007f07fc3f83ffc7f07ff8ffc3fe1e7c0003cfc00000000000000003f83fe00000003f83ffc0000000f3879e1e7879e00000000000001fc1f00fe0ff81fc1ff03ff0fc0
  | 53 => 0x7e03f00fc03f000000000000000fff0007ff8000fff0001fff8003f01f807e01f8000000000000007ff8003ffc0007ff8000fffc001f80fc0000000000000000000003ffc001ffe00000000000000000fc00001f8000000000000000001ffe0000000001ffe0000000000
  | 54 => 0x7e27f0048012000000000000000fff071fff800031800006060003f01fc87f21fc800000000000007ff8003fff8e07fff1c0ffff101f804803f9048000000000000003ffc0006300003fff8e01818000fc40111fc401100000000000001ffe0e0000e061fffc0c0000c30
  | 55 => 0x7e27f00fe67f000000000000000fff071fff8000fffe3e3fff8003f13f80033200000000000000007ff838fffc000003f1f10000001f89fc0000000000000000000003ffc1c7ffe00000000000000000fc4fe01fccfe000000000000001ffe0e3fff0001fffc7c7fff000
  | 56 => 0x7e8bf2200000000000000000000fff3067ff860600000000000003f440007e4400000000000000007ff98300000007ff86060000001f80fc03f00fc000000000000003ffc001ffe0003ffc0007ffe000fc4ff33f807e000000000000001ffe0e3fffe3e3ffe0003fff000
  | 57 => 0x7eaff22feeff220000000000000fff377fff8606fffefeffff8c33f45fd97f65fd900000000000007ff9833fffbe37fff7c6ffff719fa2fc8bf22fc880000000000003ffcc19ffe181bffc3037ffe30cfd17e4491124440000000000001ffe60cfff0c0c6301818c0c186
  | 58 => 0x7f33fccff33fcc0000000000000fffc787fff838ffff071ffff1c3f99fe6499926600000000000007ffe3c3fffc1c6307838c0c38e1fcc9333fcc93300000000000003fff1e18c1e0e3fffc1c6061c70fd5ff77f917e440000000000001ffe6effffefefffe181bfff186
  | 59 => 0x7fc0000ffc00000000000000000ffff800000000fffff800000003fddff77fddff700000000000007fffbf3ffff1f7fffe3effffef9feeffbb6eedbb80000000000003fffdf9ffff8fbde3f1f7879f7cff74999ff749980000000000001fffefcc60f071ffff8fb030e38
  | 60 => 0x7ffc000fffc0000000000000000ffffff8000000ffffffe0000003ffe0007ffe00000000000000007fffffc0000007ffffff0000001fff000000000000000000000003fffffe00000000000000000000ff87fe1ff87fe00000000000001ffff00fffff81fffff03ffffc0
  | 61 => 0x7ffc100fffc9000000000000000ffffff8038000ffffffe1e18003ffe0807ffe48000000000000007fffffc01c0007ffffff0f0c001fff040010024000000000000003fffffe00e000001c0000786000fff811004401100000000000001ffffff000e060001c0c0000c30
  | 62 => 0x7ffc000fffc0000000000000000ffffff8000000ffffffe0000003ffe9117ffe91100000000000007fffffcc603037ffffff3030619fff488922248880000000000003fffffe6301818c60303181830cfff8333fff80000000000000001ffffff007e3e3ffffffc000000
  | 63 => 0x7ffe400fffe4000000000000000ffffffe300000fffffff8180003fff2007fff20000000000000007ffffff1800007ffffffc0c0001fff900240090000000000000003ffffff8c000031800006060000fffa445fffa4440000000000001ffffff3180c0dffffffcc0c186
  | 64 => 0x7fff6eedbbb6ee0000000000000fffffffbc7e3ef78fc7de1e7df3fffb117fffb1100000000000007ffffffde03037fffffff0f0619fff9333fff93300000000000003ffffff8c1e0e3ffffffe061c70fffc99926649980000000000001ffffffc60f0718c1e0e3030e38
  | 65 => 0xfffffff1c3c70fffffffffffffffffffffffffff07f007e01f81fbffffff800000000000000000007ffffffffffff80000000000001ffffc8bfff48880000000000003ffffffffe181bffffff981830cffff1e1ffff1e00000000000001fffffff80ff81ffffffffc0fc0
  | 66 => 0x7ffffff90024000000000000000fffffffffffffc6000018180003ffffffa44491100000000000007ffffffffffff98c06063030619ffffffc10024000000000000003ffffffffffffc01c0000786000ffffffe00000000000000000001ffffffffffffe0000000000000
  | 67 => 0x7fffffffffc0000000000000000fffffffffffffffffffe0000003fffffffe01f8000000000000007fffffffffffffff8000fffc001fffffff622d8880000000000003fffffffffffffde0303787830cfffffff20048000000000000001fffffffffffff8c00003030000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x3ffe000fff0000007ffbeff0000001f7ffff800000000000000000a80540240000000129905025320a04e4a08000000000000000000324992492400000031a0b0c6341618e8a186000000000000000000003fffffe0000000000001ffefbffdfffff
  | 1 => 0xf405a02d02d0005b38005353000a6a6000269800000000000000050a80000240000250929b0d000041004a4a080000000000000000280000000000001284001040000208000000000000000000000000c8024c92492000307000068631a0f0c5450c3
  | 2 => 0x10204002000000840810420180084030018000000000000000000081020010000004204082100c004201800c00000000000000000003870e3871c71c1ec17a0f600fc1ec01f807e07e0000000000000003f80fc07e07e001f7f000bebe0017d7c0007df
  | 3 => 0x640120090090001838000343000068600006180000000000000000064900012480000006341618000000191430c00000000000000428100080000021128410906002120c00600000000000000000002040801500900108102084030094c8681392820
  | 4 => 0x3244c9264924918d1028c682c318d05863a28618000000000000019006403201200c680006340400c680801d1400000000000000000c99324992492463460e31a0f0c6341e18e8a1860000000000000004081040820820120050090006012000c005003
  | 5 => 0x150000048000000025320a000000009494100000000000000019726493249248c6ad1c6361e18c6c3c31d1430c00000000000000c99324992492463460e31a0f0c6341e18e8a1860000000000000064c992400000031a30718d07860000400200000
  | 6 => 0x5401500a804804a604025320a04a641409c941000000000000000081020010000004204082100c004201800c000000000000000000010004002002000881000440080088010002404000000000000000014000000000000094200082000010400000000
  | 7 => 0x890a225ffffffa50a0c5280c0cfff7dffefffff800000000000004485112dc96c9528506294060677b2cace6eacb000000000000002242889444a44a9428314a03032940606505061800000000000000a942a0150090094c9c24a6c34094d8681392820
  | 8 => 0x89aa225112912a50ead5284d0ca509a194141860000000000000044b711b88dc8dd285c7e9407a7d280f4fa0a0f3c00000000000002242fffc44bffe942831ffefbfe9406067dffffe000000000000011216e4a225b254a1418ef659594a03033abab2c
  | 9 => 0xffffffffffffff22548da46d26d109112884925310924a6222a69800000000000004c9531298948956a546ab506c656a0d8caca0c30000000000000023c78ebc75e75e9ee97b4f630fe9ec61fd07e67e0000000000000113fc4fe27f27f4a1f7fa50bebf4a17d7e8287df
  | 10 => 0xffffffffffffff44111488a44a4422050211303042260608496187fffffffffffffa20088044024021102010890102112020424a083fffffffffffffc8bd23691b49b44256ce2134d4c4269a9888a9a7fffffffffffffe44a91b5ddadda21222510924a6b5ecbcd5d7cf3
  | 11 => 0xffffffffffffff44f515a8ad4ad4225f3a117373422e6e6849679ffffffffffffffa2488a4452252211238108b8182117030424b0c3fffffffffffffd12445200900910891c0845c0c00028080000821fffffffffffffe89200911480488448e0000a020845c0c0000410
  | 12 => 0xffffffffffffff7001c00e006005840002c220805844100be04007fffffffffffffb36aced676b76a95ab954af939a95f273535f3cffffffffffffffd9b567691b49b54ad5caa57c9cc426929888a9a7fffffffffffffeccab3b59daddaa562a552b64e6a56c9cd4d7cf3
  | 13 => 0xffffffffffffff70e1c504282285845a12c273c0100a6803202607fffffffffffffb870e280000002c22d096139e000041000800003fffffffffffffdc3821438a08a16116842014d016139e00a80981fffffffffffffee1c0001c50000b08b420008200b09cf00100000
  | 14 => 0xffffffffffffff72f5cda46d26d58d5b3ac6f3d3109a6a6322a69ffffffffffffffb97a46d736936ac6ad9c4269a9ac6f3d3151534ffffffffffffffdc7f71fb8fd8fd613efeb09ff7d613fefaf81fbffffffffffffffee1c38a1c50c50b08b42584e780b09cf017c0cc0
  | 15 => 0xffffffffffffff7655ddaeed6ed5af152ad7b2f35af65e6bebe79ffffffffffffffba78eac7563562d32f8969b9f82d373f05f4b3c3fffffffffffffdd007403a01a01698100b4c82816990502fa5041fffffffffffffee5eb9b5cdacdab1ab6758de7a6b1bcf4d7c5cd3
  | 16 => 0xffffffffffffff7601d800000005af0402d7a0a000000001000007fffffffffffffbb004407601202d782004240002d7a0a01514003fffffffffffffdd800003b000016bc10000000016bd0500200001fffffffffffffeedebbb5ddaddab5ebe75afe7e6b5fcfcd7d7cf3
  | 17 => 0xffffffffffffff7655dda0000005af152ad7b2f300000001000007fffffffffffffbb2a46d776936ad78a94424929ad7b2f3151534ffffffffffffffdd807603b01b016bc100b5e82816bd0502faf041fffffffffffffeec03b00880480b5e0805af41402120000645000
  | 18 => 0xffffffffffffff76f400046d0005af5f38004100109a6a60000007fffffffffffffbb48ee47723722d7a3816bf8582d7f0b05f5f0c3fffffffffffffdda44523b912916bd1c0845c0c16bf8582325861fffffffffffffeecabbb5ddaddab5e2a55af65e6b5ecbcd7d7cf3
  | 19 => 0xffffffffffffff76f48daeed26d5af5f3884d3535afe7e62a2a69ffffffffffffffbb7a46d236936ad7af9c4269a9884d353111534ffffffffffffffddbd23680000016bd7ce2134d4c0020800000001fffffffffffffeede8001dda000b5ebe70008200b5fcfcc100000
  | 20 => 0xffffffffffffff76f5dda0000005af5f3ad7f3f300082001000007fffffffffffffbb7aeed776b76ad7af9d6bf9f9ad7f3f35f5f3cffffffffffffffddbd45222912916bd7ce845c4c108b8982125861fffffffffffffeedea291dda948b5ebe7422e260b5fcfcd192c30
  | 21 => 0xffffffffffffff76f5ddaeed6ed5af5f3ad7f3f35afe7e6bebe79ffffffffffffffbb7aeed676b76ad7af9d6bf9f9a95f3735b5f3cffffffffffffffddbd776a2912916bd7ceb5fcfcd08b8982525861fffffffffffffeedebbb48da4dab5ebe75afe7e62134d4c6454d3
  | 22 => 0xffffffffffffffab5eaff57fb7fb59b1edac9e5fb593cbf636befffffffffffffffd501540aa05a05ac8002d640005ac8000b1b4003fffffffffffffe24689b44da4da9428714a07072940e0e5050e39fffffffffffffeeffbbfc07e07eb5ffff5affffe0017d7c2007df
  | 23 => 0xffffffffffffffbb7eeff77fb7fbddb9fdee9fdfbdd3fbf7b6befffffffffffffffd5ff57fabfdbfdacfdfed66fafdacdf5fb1b5f7ffffffffffffffeaffabfd5fedfed67eff6b37d7ed66fafd8dafbfffffffffffffff56bfffeafffff6b363dfff7dff6b2797fefffff
  | 24 => 0xffffffffffffffcd1b36d9b6db6e72a5c7393c3ce727879c5d79e7fffffffffffffe4cd936c9b69b72871e3943e0e7287c1ce2a3c73fffffffffffffeaffabfd5fedfed67eff6b37d7ed66fafd8dafbfffffffffffffff76bddfeeff6ff7bb63dbdd3dbf7ba7b7ef6d7df
  | 25 => 0xfffffffffffffffffffffdfffffffffffffffffff7bfefff7ffffffffffffffffffffffdfffffffffffffffdeffbfffffffff7fffffffffffffffffffe7ef9f44da4dbf53ef5fa9ff72942e8e5450e39ffffffffffffff9b366da26d26dce5cf8e72f8794a1707282871c
  | 26 => 0xfffffffffffffffa03e81f40f40fdd0007eea080fdd4101ff6c007ffffffffffffff8a1e38f1c71c7c25803e11f607c23ec0ff03f03ffffffffffffffbf7efff7fffffdefdfbef7f9ffdeff3ff9fffffffffffffffffffdebf7ffbfffffef76bdf7b7cffef6f9ffcfffff
  | 27 => 0xfffffffffffffffbfc001f7f000fddfbf8004100fddffbe0800007ffffffffffffffdaff7ffbffbffeed8f7f75f6ffeebedfffb7f7fffffffffffffffeb8fb45502d03f75685fbbcf02d660805cda001fffffffffffffff5c5503ed1681fbab42b598201fbbcf02d6d000
  | 28 => 0xfffffffffffffffbffefff7ff7ffddfbffeeffdffddffbfff6feffffffffffffffffdfff7fabfdbffeefdfff77fefdacdf5fb9b5f7fffffffffffffffefffbf8000003f77efffbbff7c0020800400001fffffffffffffff7fd5ffeff6fffbbf7fb59bebffbbff7ed6d7df
  | 29 => 0xffffffffffffffff5c001fff000fffb5e8000000fff7dfe0800007fffffffffffffff01fc0aa05a07ff8203ffd0505ac8000b9b4003fffffffffffffff80aa07f02d03ffc1016b20003ffd0505ada001fffffffffffffffebfffffffffffff6bdfff7dffffefbffffffff
  | 30 => 0xfffffffffffffffffeafffffb7fffffffdacdf5ffffffff6b6befffffffffffffffffeffffffffffffffbf7ffff7fffffeffffffffffffffffffffffffd7ffffffffffffed7bffefbffffdf7fffffffffffffffffffffffebd5fffff6fffff6bdb593cbfffefbfed6d7df
  | 31 => 0xffffffffffffffcd1b36d9b6db6e72a5c7393c3ce727879c5d79e7fffffffffffffe601980cc06c073902039c90107392020e2ea083ffffffffffffff060c1860c30c3803881c01f003803e007101e01ffffffffffffffffffffeaff6fffffffffffffff6b37d7ee6d7df
  | 32 => 0xffffffffffffffcd9b36c000000e72e7c7397c3c00080000000007fffffffffffffe6cc000cdb00073973e00020007397c3c0000003ffffffffffffff366cdb66db6db9cb9f1ce5f0f39cbe1e7175e79ffffffffffffff9b366db36db6dce5cf8e72f879ce5f0f38baf3c
  | 33 => 0xffffffffffffffefffbffdffffff7bffffbdff7ff7bfeffe7ffffffffffffffffffe6dd9b6cdb6db73977eb9cbe9e7397d3ce2ebcf3ffffffffffffff37fcdfe6ff6ff9cbfffce5fdff9cbfbff175fffffffffffffffff9b366db36db6dce5cf8e72f879ce5f0f38baf3c
  | 34 => 0xfffffffffffffffce3f51fa8fa8ff65e17fb73e0ff6e7c1ffd6707ffffffffffffffe71fa8cc06c07fb2f0bfdb9f07396120eaea083fffffffffffffff38fd40000003fd9785fedcf800020800400001fffffffffffffff807e03f01f01fec080ff64141fec8283ffa820
  | 35 => 0xfffffffffffffffdfbf7dfbefbeff6ffd7fb7ffcff6fff9ffd7fe7ffffffffffffffefdfbecdb6db7fb7febfdbffe7397d3ceaebcf3fffffffffffffff7ecdb7efb6dbfdbff5ce5f4f3fdbffe7375e79fffffffffffffffab7efbf7df7dfed6b8ff67df9fecfbf3ffaffc
  | 36 => 0xfffffffffffffffdfbf7dfbefbeff6ffd7fb7ffcff6fff9ffd7fe7ffffffffffffffefdfbea9f59f7fb7febfdbffe5a85f5cb9a1f73fffffffffffffff7eedf7efbefbfdbff5ee5fdf3fdbffe7bf5ff9fffffffffffffffbf54fbf7d67dfedffab50beb9fedfff2d687dc
  | 37 => 0xfffffffffffffffef7bdbfedfedfff5f3fbdf373fffe7e7effe79ffffffffffffffff7b980ff6ec07ffaf9f9cb0907fff3f3e6ea083fffffffffffffff80fe06603603ffc101ffe82839c90107575041fffffffffffffffc06603f81b01ffe080e724041ffe82839ba820
  | 38 => 0xfffffffffffffffffffff9b6db6fffffffffffffe72fa79d5d79e7fffffffffffffffff9b6fffedb7ffffff9cbe9e7ffffffe6ebcf3fffffffffffffffbdff6f7b7fb7ffd7cffffcfcfdef9b9fdff9e7fffffffffffffffdeffb7301b01ffebe7fffe7e7ce58483aba820
  | 39 => 0xffffffffffffffffdffffffffffffff7effffeffffffdffffffffffffffffffffffffcdff6ffb7fb7fff3e3fffe5e7fffcbcffffcf3fffffffffffffffe6cdb7fdb6dbfff9f1ce5f0f3fffe5e7375e79ffffffffffffffff33b03fecd81fffcf85afc141ffff2f17d7820
  | 40 => 0xfffffffffffffffffffffdfffffffffffffffffff7bfefff7fffffffffffffffffffffffffcdb6db7fffffffffffff397d3ceaebcf3fffffffffffffffffefffffffffffffffef7fdfffffffffbffffffffffffffffffffffe6dbfffb6dffffffe72fa79fffffff9baf3c
  | 41 => 0xffffffffffffffefdeaffdffb7ff7bf7edacde5ff7bfcff636beffffffffffffffff7afdffeffffffbddaf7dedf3ffbdbe7ff3fffffffffffffffffffb80ee07703f03dec101ef68083ded01079ff041fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 42 => 0xfffffffffffffffe03f81fc0fc0fff0407ffa0a0fff4141fffc107ffffffffffffff7efdffeffffffbdfbf7deff3ffbdfe7ff3fffffffffffffffffffbf7effd5fedffdefdfbef7f9fed66f2fd8dafbfffffffffffffffdfbf7fc000001ef7efdf7bfcfe0010000000000
  | 43 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd7ffffffffffffed7bffefbffffdf7fffffffffffffffffffffffdc7fa3fd1fd1ffebc2fffe7c1fffcf83fffce0
  | 44 => 0xffffffffffffffffffbfffffffffffffffbdff7ffffffffefffffffffffffffffffffeffffffffffffffbf7ffff7fffffeffffffffffffffffffffffffffffff7ffffffffffffffffffdeffbffdffffffffffffffffffffdeffb7b81f81ffebe7fffe7e7ef78483eff820
  | 45 => 0xfffffffffffffff0e3c51e28e28f845a17c273c0f84e781fe06607ffffffffffffff871e28f147147c22d0be139e07c273c0ff03303ffffffffffffffc00f007803803e10001f088203e110407f81001fffffffffffffffffffffbffffffffffffffffffef7fdffefffff
  | 46 => 0xfffffffffffffff1e3061e38c30f84fa17007d00f84ff81cc07807ffffffffffffff8f1438f1c51c7c27d0ac02fa07c27fc0b501f03ffffffffffffffc7800078e0003e13e840010403e13fe00200001ffffffffffffffe2878e3c71c71f09600f847d81f08fb03fc0fc0
  | 47 => 0xfffffffffffffff1e3c71830c30f84fa17c27fc0e00fa01d407807ffffffffffffff8f1e387141147c27d0be13fe02c273c01d01303ffffffffffffffc78f1c3801803e13e85f09ff016130c02f81001ffffffffffffffe3c78e0000001f09f42f84ff800010400200000
  | 48 => 0xfffffffffffffff5e3d71eb8eb8fa6fe17d37fe0fa6ffc1fe97f07ffffffffffffff8f1e38f1c71c7c27d0be13fe07c27fc0ff03f03ffffffffffffffc78f1c78e0003e13e85f09ff03e13fe00600001ffffffffffffffe3c78e3c01c01f09f42f84ff81f098603fc0800
  | 49 => 0xfffffffffffffff7f7dfbefdefdfafff3fd7fff3fafffe7febff9fffffffffffffffbf1ef8f7c77c7d7ff0bebfff07d7ffe0ff5ff83ffffffffffffffdf80007be0003ebff840010403ebfff00200001ffffffffffffffebe7af3d79d79f4dfe2fa6ffe1f4dffc3fd2ff0
  | 50 => 0xfffffffffffffffbffeff57fb7ffddfbffeeffdfb59bebf736beffffffffffffffffdff57ffbfdbffeefdfed66faffeeffdfb5b5f7fffffffffffffffdfdf7ef9f79f7ebffcff5fffcfe37fe9ff8bfa7ffffffffffffffefef9f4000001f5ffe7f8dffa60010400200000
  | 51 => 0xfffffffffffffffde3f71fb8fb8ff6fe17fb7fe0ff6ffc1ffd7f07ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7efdf7efbefbfdbff5fedfff3fdbffe7ff5ff9fffffffffffffff7ffdffeffefffbbf7ffddffbffbbff7ffedfdf
  | 52 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdfbefdf7df7fb7febfdbffe7fb7ffcffebff3fffffffffffffff7e0007ef8003fdbff40010403fdbffe0200001fffffffffffffffbf7efbf7df7dfedffaff6fff9fedfff3ffaffc
  | 53 => 0xfffffffffffffffe57fdbfedfedfff152fffb2f3fff65e7fffe79ffffffffffffffff01fc0fe07e07ff8203ffd0507ffa0a0fffe083fffffffffffffff80fe00000003ffc101ffe82800000000400001fffffffffffffffc00003f80001ffe0800000001ffe8280100000
  | 54 => 0xfffffffffffffffef7f8156db40fff5f3fffe1a0b59a6a77368007fffffffffffffff71fe8ff47f47ffaf0bfff9f07fff3e0ffff383fffffffffffffffb8ab47fa2da3ffd7856b34d03fff9f05ada981fffffffffffffffd22293fc8949ffe8e0422e061fffc2c1192c30
  | 55 => 0xfffffffffffffffef7fdbfedfedfff5f3ffff3f3fffe7e7fffe79ffffffffffffffff7bfed776936fffaf9ffff9f9ad7f3f31d1534ffffffffffffffffbdff68000003ffd7cffffcfcc0020800400001fffffffffffffffdeff03fdbf81ffebe7fffc341fffcfcffff820
  | 56 => 0xffffffffffffffff5fffe000000fffb5efffbeff00000001000007fffffffffffffffae000fff8007ffdaf40000007ffbeff0400003fffffffffffffffc6ffb7fdbfdbffe971ffef2f3ffde5e7fffe79fffffffffffffffdeffb7f81f81ffebe7fffe7e7fff8683fff820
  | 57 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd7ffffffffffffed7bffefbffffdf7fffffffffffffffffffffffebfffeaff6fffff6bdfff7dff6b2797ee6d7df
  | 58 => 0xffffffffffffffff9bfedff6ff6fffe7c7fffcbcffff979ffff9e7fffffffffffffffcdff6cdb6db7fff3e3fffe5e7397c3ceaebcf3fffffffffffffffe6cdb7fdb6dbfff9f1ce5f0f3fffe5e7375e79fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 59 => 0xffffffffffffffffe0001ff8000ffffe10004100fffffc00800007fffffffffffffffeffffffffffffffbf7ffff7fffffefffffffffffffffffffffffff7ffff7ffffffffdfbffffbffdeff3ffdfffffffffffffffffffffbe6dbfffb6dfffefde72f879ffffbff9baf3c
  | 60 => 0xfffffffffffffffffd101fff480ffffffa116120ffffffe8c94107ffffffffffffffffe000fff8007fffffc0020807ffffff0400003fffffffffffffffff0000000003fffffe00104000020800000001ffffffffffffffffc7fe3ff1ff1ffffc2fffffc1fffff83ffffe0
  | 61 => 0xfffffffffffffffffdddbfff6edffffffad7f3f3ffffffebebe79fffffffffffffffffeec0fffb607fffffd6bf0d07ffffff5f5e083fffffffffffffffff7603b01b03fffffeb5f86816bf0d02faf041fffffffffffffffffa291148949ffffff422e260845c4c1092c30
  | 62 => 0xffffffffffffffffff36dfffdb6fffffff397d3cfffffffcdd79e7fffffffffffffffff57ffffdbfffffffed66faffffffffb5b5f7ffffffffffffffffffabfd5fedffffffff6b37d7ed66fafd8dafbffffffffffffffffffbbb7ffe4dbffffff5afe7e7ffffffc7454d3
  | 63 => 0xffffffffffffffffff36dfffdb6fffffff397d3cfffffffcdd79e7fffffffffffffffff980fffec07ffffff9cb0907ffffffe6ea083fffffffffffffffffcc06603603ffffffce584839cb0907175041ffffffffffffffffff7fffffffffffffff7bfefffffffffdfffff
  | 64 => 0xffffffffffffffffffbffdffffffffffffbdff7ff7bfeffe7ffffffffffffffffffffffdfffffffffffffffdeffbfffffffff7ffffffffffffffffffffffcdb7fff6dbffffffce5f4f3fffffff375e79fffffffffffffffffe6db36db6dffffffe72fa79ce5f4f38baf3c
  | 65 => 0xffffffffffffffffffffe1c71c7fffffffffffff07b827e11f81ffffffffffffffffffffff0000007ffffffffffff80041000800003fffffffffffffffffffffffedfffffffffffffffffffffdedafbfffffffffffffffffff8e3fffc71fffffff84ff81ffffffffc0fc0
  | 66 => 0xfffffffffffffffffffff980d80fffffffffffffe72c241d5d4107ffffffffffffffffffffabfdbffffffffffffffdacdf5fb9b5f7fffffffffffffffffffffbbb5bb7ffffffffffffd6bf9f9afaf9e7ffffffffffffffffffffd148949ffffffffffffe845c4c1292c30
  | 67 => 0xffffffffffffffffffffffff000fffffffffffffffffffe1800007fffffffffffffffffffffe07e07fffffffffffffffe1a0fffe083fffffffffffffffffffff7ffffffffffffffffffdeffbffdffffffffffffffffffffffffff36db6dfffffffffffffce5f4f3abaf3c
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0xbc3c998d1a72241bc8d4673
  | 3, 0 => 0x5e210f23a44716c9034472a38e057479308f2674421c08a3b45e1e4c63a4831a8c63a45c9fce44843f9c0903645e234b64845e210e84f4421c8e048465a10e048479210e43f4421e476344
  | 4, 0 => 0x833c93c681e2c19085b1f8d1598bc421e49eaf2611e4c63b5793490872242b59788d2d95d5ac843912068ad648210e457583330fe7b242c29e47f399214fe5b240d868af261238b6485833fd1e5b242bc91c5b240e15ae843915c68af263210dc545793310872242b95727f3915d50870228d84eaca61210f2545002e508722423c9847f391215e47f3912070a843916c90345729fce0571b2b95788d2d95d40084381206c8e5421b4ae34572a10e4481a2a10f2702b8d9578842d91474b067927cd0385
  | 4, 1 => 0x833c93c68202a10e4702b915578912d93c8aae55e2e54869565b09087b242b2d72793195d508702b9206cafa61210e44857d210e4481c2b597884381215ac8e2d95c68ad6421c0ae3b57930908742a2b3178843d921572842d9507aabc421c0b648585210e6481a2b957884381215e484399c890af249a10e448565210b6481b2b58b2361a0c95ca8e2d95c68af246210e4575793093c682b2c19a09a2d9215e4c24f1a0a8a842d91476345833093e68262ae5086e2a1155e4ad421c8aeafa44210e4575
  | 4, 2 => 0x39508723815d508722791470ac14216c9c4557932cd4632baaf1729e3415d60cf6421e078abc3f96c90345
  | 5, 0 => 0x831fcb6481c0d1800d6421c8e0575833c90878228f19e4c25196c8a2d6833093c682b9319fcc24216ca845683309225b27915984b9421e4b654679359268a2d95d9ac8a4216cae3468339584b9521a59e4c24ca10b6456833c91e7f2d921a0ccf4216c9848679341085b299219e4c24216ca83d67d309085b240d99fcc24216ca648683395847f3815d9f4842d92070366792f0d4632d95d978b93f96cae4860041984843812160ce53f9c0ae386833fcfe5b240e19ac843616cae36683319085b278cd80106421c090385792dd085b2a1159e4c24c210b648672af1767f2d95d9e4e549a10e4576
  | 5, 1 => 0x832f5085b279159e4cb611e4c6576832f9085b27915a14d649a10e05765e2e4c65b2b9159ac842d95c7634679b09085b2a115a0cc24f96c982b679210e457240e1a0cc25ca78d0576421c0b657228d99e4c23f96caa48685221085b2b8d19ac843296cae346833090868279159e4d23e96ca8456833c8fe732d921a0ccc3f96c98486833c9989e3415d9e488421c8b657662b09085b2a115a18c24216c9848684309085b26121a0cfe4216c903866b249085b2b8d1a0cc44216c9848683331085b240d19e4bc3f96c9038685210e057228e1a0cc23f96c9034672af172843495d9cabc4216c90346
  | 5, 2 => 0x86bc9ac842d901a0cf23f96c903e672af0fe5b2b8d1800bc4216c903457c309085b25915978b9421a0ae456793093c5b2a0a9a0cd62c8e0683265e2d5085b27915a0cad4216cae34685b59265b2b8d1a18b95c1fcb657679309367f2d9219d6bc5d1f8b657672a10b4571b0d19ecc24216ca84164216cae481b0d1a0cf2421a08a4066b2f1085b240d1a0cd24216c903465e2e53c7e2d95da0cf24f16c782a665309085b2a115a0cc2421a098486853c8fe5b240e19f4c23f96ca64865e2e554843c95da0cab4216cae34665309085b299219ac843915c6827683309086e279159d6bc3f16cae346
  | 5, 3 => 0x833c9849f3415d9e4e56826cb657686308fe5b26121a0cd64996c68326832e4c65b2b8cd9acbc3f96cae346692f1085b279159e4c2421c8b648680b09045b2a1159e4c34216ca845679210e45b240e19ca843816cae36687b09085b271159e4e561210e44864216cae361a06da0ce561234b6576793950872240e1998bc4216c98486833951a5b2b8e1a08b94216ca8456612f0fe5b26121a0c843996c903468324d085b240d1a0cde61210b645679340fe5b29921978842d93c8a33683231085b2b8d1990c24216c9e456833c99c9e3415da0cf245a10b6486662f1085b27915a0cc24d210b6486
  | 5, 4 => 0x5e2e4f2632d95d9dec24216ca845683301085b27915a0cfc61278d0576833c93c682b8e19ca7f2d95c6c346833c90868228f1800842d9206c345833fdca8f2d95da0ec24216c9e456833c9ac84398c1a0cf247a10b6486833d998843c15d800e5421c0ae3656b210b6481b0d19e4cf4216ca8456833fd085b240e1978842d93c8a356792ad08712d95d9d67e2d95c6c34668b09085b2a1159e4d661210e448683359848d2d95d9e4d6421c89038672b5908702b8d9a0cd64696cae3866eb09085b279159a4bc4216c9848683308fe7b2d9219e4c94216c8a37672a10b6481b0d1a14f261278d0576
  | 5, 5 => 0x20cf2421a0903866b210b6361a0c99ac7f2d95c6c346833c93e5b1c0ad978b93f96cae4567930908682b1159c2842d95c6c3466b210e4702d95da10f24216c903866b2a8b2571b0d1978b94f16cae2a66b210e457278e1984bc421ecb6486
  | 6, 0 => 0x309085b2992006d067d3093c7e2d95dde4d64216c90381b3bc9acc25a190b6577853c984843415c8aef261279085b2a115dcac25e1fcb6572638020cf24216c702368339526842d95c68f0479309085b2a115c00c25e210b64c24341984842d93c8a357793ad847e2d95c6cef272b40fe5b2b94dde4eb3f16cae381b3c19e4cc421e0ae457833ad847e3d96caef0679340fe5b2b921de4eb611f8b6572a3c19cac23f96cae507833c984a6421e4aef067939516842d95de0ce561269085b2bbc29d6c23f16cae4c78337d84842d95c84f067d35916842d95dc00c25e210b64f22b41984842d93c8a007793595e842d95c6cf066b2a9265b2b8d1e0cd96b210b6571c3c19e4842d92070157
  | 6, 1 => 0x833c9989e2d95c54f0661210b64f22825c00f261210b6481b33c9ca7f2d95c7036772b0972842d94c90e0083308b64c24055a0cc24fa10b64c243801e4842d92070366833595e843796caef0679309549e3c95dde4d666261085b2bbc19d6c24216c9e45784c1984842d93090f0c72b08fe5b2b931e0cf26127cfe5b2bb8020c842d93c8a096853ad84b93f16caef0661210b64c240ade0cf2611fcb64c243c1926884216cae3477935984a6421f0aef0679308c65b2b8cde0cc24216c9e451238020cc22d93c8a15686c09acc24216caef0663309085b27915e0cf245a21085b2bb80184842d9508a03683309087d2d93c8aef261210b65422879de4d661210b6481b3c19aac24216c9e457
  | 6, 2 => 0x72b59085b2b8d868e007d35908722b8e19e4c24216ca845043801ac5b2b8d8681567c3c984842d9508af06612e4fe5b2b915dd6c25c9f8b65729bbc984843f16ca64878639584b93f96caef067935984872d95de0cc25e210b64f22bc1984842d930901578337184843a96caeef275b30fc5b2b94de0cd661204f65b2bbc19ac93421c0b6577833c984a9421e4aeef272b5908722b8e1e0cc25ca78b657153c1984842d93c8a1577935916842d95c6ced6612f0fe5b2b931e0cc24216c9e45153c19ac843596cae3476b210b65a2b8d868e0083210b64c24025a0cf261218b65722bbc9cac23f96cae3678330972793196caee0083210b6481c00d8010661210b64510335984b94c210b6577
  | 6, 3 => 0x83359085b2b8e468f0661210b64f228b1c00e54216cae361a33c984b54216ca8457833c9087e2d92070ed64216cae361a055de4c761210b653243bc992c24216ca845700419e4842d9204ac0079308fe5b29921a0ce561268fe5b2bbc19ac933f16cae347793a184843b16caeef26b210b6381b0c9e0cd66125d085b2bbb5984b94216ca84570041984842d93046d066b221085b2b8d1dd6d64216cae361a3bc9acc23f96cae3678337d84842d93c8aef272b097e7f2d95de0cfc61210d05722bc35e4d669a10b657779358fe5b2b8e06ced6612e5085b29921e0cf272a3d085b2bb801e4e5421c8ae38683379acc24216caeef261210fc5b2a115e0cf255a10e65b2bb801e4c24216ca8246
  | 6, 4 => 0x8741984842d93c8af0680bc9085b240e1e14f261278b657153bc9c0c24aa10b65777934984842d94c90f067922108732d95de0cf2611fcb6481c3c19fec23f96cae4877b3c984842d9508af0672b0972843495de0ce561210b6481a3c19ca842d92070347833c9aca6421ccaee00833c8fe5b240e19f4d649a10b6571b3bc984842d9508a33779309087f2d94c90ef26b229085b2b8e1e0cf261210d057243c05e4c24216ca84578330940842d93090edd6b309085b2b93dde4d661210b654253c19e4cd3c98cb657780bc984842d94c90e0083221085b2b8d19e4d6612c5085b2bbc1984844196c9e457833c9846a3196caef06612e4fe5b2b921e0cf26127cb65715bb5954842d95c6c347
  | 6, 5 => 0x833c9d67e3996caef067fb94fe5b2b8e1e0cc24216c9e4d22bc19e4c253278b657779309085b2a11482ef272b0930842d95de0cc25ca78fc5b2bbc19e4da421acb6577003c984842d9203ed06792ad085b2b8e1e0cc25caa908792bbc19e4d657988b65777930946842d9508af0661210b65226121de4d6421c4d65b2bbc19e4cc4f1f8b6577833c9acc24316caeef26b22d12842d95de0cc25c98cb65722bc19e4c23c9a0c6577853c910842d95c70e006b210e05b2b8d99b6d661210b657263bc9e0c24216ca8457833c9087f2d92070f067bbc9085b240e1de4c24216ca64811bb59085b2b8d8681c78535984964216caeef269309085b2a115de4d649210b6571c3c19e4c24f1a0b6577
  | 6, 6 => 0x833c9cc843596caee004216cae361a021a0cf26b200e65b2bb8020cf22d92070156833c93e842d92070f067930954793195de0cd661284b657163c19e4c24216c9c457833c984b23196caef0679210b6481c0ade0cd65b210b65727bc19e4934216c90387833ed84793196caef067935958842d95de0cf246210b6571c3b59087e2d95c6c3476b210b6592b8d868ed64216cae361a021e0cf261218f25b2bb801ac842b8d8681c6833c9ac842d8e060e00833c9849e3415da0cf26d221085b2bbc1984b9421a0ae4577935984b04216caef06792b5085b2b8e1e14f2759f8b6571c3c19fec25c1fcb6577833c998843415c8af0675b09747e2d95de0cf272a3cfe5b2bbc19e4842d92070237
  | 6, 7 => 0x419e4c24f9f8b6577833c9acae4216caef067933908682b915e0cf261210f2682bbc19e4d64996c70327
  | 7, 0 => 0x833c9d4e561210b6578833e9ac843f16cae388003c9cac23f96cae537853c984842d95c8a248833e9ac842d95c700880035984842d95ca8037833c9acc24216cae0e800429e4c22d95c8a1578335984843a96cae4c800001e4c24216ca648600419e4c23f96cae48700419f4d64216cae257833c9cad661210d2578833e9d4d661210b657800429e4842d95c70087003e984842d95ca60877935984842d95ca81e8003c984842d95c90007833c9ac842d95c701080041984842e16cae08783359aac24216cae4f800419acc22b8702a0378335984a0421ecb6578003c9acc23e16cae15700419e4eb3f16cae3878335984854216cae4c88335984843d96cae1788535984a04216cae4c87935984842f16cae538833c9acc2511f8b657800419acc22d8742a037833c984843c96cae158
  | 7, 1 => 0x833e9aac24216cae458833c9acc23196cae458833c9b0d661210b6578833c9acc259210b6578833c9ac842f16cae3880042984842d95c10037833d5e4c24216cae4587935984843e16cae158833c9acc24217cb65787935984a54216cae538833adacc24216cae4f800419cac24216c3a037003c984842f16cae53700419d6c23f16cae037853c9d6c24216cae458833c9acc24c210b6578833c9c4c24216cae488833c9cac24216ca6488833c9ca843f16cae388833c9acc242180b657800001e4c24216ca845600419acc22d95c9e15700419e4c24215c481c78335984842d95c980b800419e45b2b8e02a0877935984843e190b6578833c9ac842d95c701288335984aa5016cae4c800419e4e54216cae25700419e4d64216c90387793adacc2421f0b6578003c9ac5b2b8e02a007
  | 7, 2 => 0x419e4e56116cae167833c9d6c23f16cae538833c9acc24216cae0c8003c984842d95c4800700419e4d64216cae19700419e4e53f96cae387833c9849d4216cae458833c9dad661210b657886bc9acc253210b6578833e5e4c24216cae458003c9ca842d95c700078335984b34216cae4c88335984842d95c9e158000020cf24216c90386003c984842b91438007833c9acc255210f25788339dacc2421ecb65787939584843f96cae5380035984842b94c38037833c984843416cae458003e9ac842d95c7000700419845b2b85410037853c984842d95c8a15800419e4e561210d257700419acc24216cae2077935984842d960ae53800359845b2b85406007833c984843f96cae488853c984842d95c8a2a88339584a04216cae4c8833c984844116cae488833c9d6c252a10b6578
  | 7, 3 => 0x8335984843d96cae0887935984842d95ca808800419cac23f96cae03700419acc22b930381578535984843f16cae4c8003c9ac842b8e06c1c7833c984842d95c902380039584842d95c06007833c984a64216cae4588535984842d95c9808800419ac843996cae347833c9acc24216cae1a8833c9ac8b4216cae38800419ac934216cae347833c9acc24216ca648800419e4c23196cae457833c98484419e4b6578833c9aca54216cae3880041984843c96cae037833c9acaa4216c7032883415c8d661210b657800419e4842f16cae387833c9acc24216cae498003c9acc22d95c3e15779381acc251210b657800419cac24216c984870041984842d95c0e037833c9ac842d95c70198003c9acc23f96cae53700419e4d645a10b657700419e4d66107438157833c9849e421e4b6578
  | 7, 4 => 0x833c984793196cae458833c984b2421e4b657800419ac5b2b8e068157833c9849c4216cae458003c9cac24216cae1f700419e4d63f96cae38700419d6c23f16cae4c7833c984843c9dcb657800419e4c22d8742a08700419acc24216c9e45700419e4c22d95c2a0570041984842f16cae03700429ac842d95c703478337dacc24216cae4f800419e4eb611f8ae1c700429e4c24216c3a087833c984842d95c8a0f80041984842e16cae457003c9ac843916cae3878335984842d95c9817800429acc24216cae217833c9e2c24216cae48800419e4c24f1f8b657779359087e2d95c7036800309085b2b94c10037833c9ca843f96cae38800419ac842b8e0380378335984843f1ecb657879359085b2b8e06c0887935984843f16cae54800419e4eb611f8b61d700419e4c255210f2577
  | 7, 5 => 0x8335984844196cae4f8833c9cac24216cae23800419085b2b8e010037833c984aa4f16cae458003c9acc24216cae287833c9acc24216cae51800419e4c2421a0ae4578339584843f16cae4c80042984842d95c8a03700419845b2b9302a0878335984842d95c98128833adac842d95c70348003c9085b2b8e06c08700419acc24216c9848700359845b2b9302a0078335984842d95c9e2c80041984843d96cae087003c984842d95ca808700419e4d64216c70327833c9acc24216cae308833c984842d95c8a1887d381acc24216cae538833c9cac23f96cae5388335984842d95c980e8833c9ac84399acb6578833c9acc24216cae2980035984843e16cae03700419e4c22b8702a087833c9ac93421ccb6578853c9849e4216cae45800419e4c24216ca648783395ac842d95c70348
  | 7, 6 => 0x429e4d62d95c70157833c9849f4216cae488003c984842b94c38087003e9acc22d95ca615700419acc22e16cae157833c984a94216cae458833c9acaa4996cae3888335954842d95c7034800419e4c24216cae297833c984843f1e4b6578833c9d6d6421ccb6578833c984843c96cae08800419ca842d95c70347003c984842d95ca6057833c9aac24216cae488833c984842d95c902b883359085b2b8e068158833c9acc24216cae228833c9d2c24216cae45800419e4e5611fcb61d7833c9ac8439988b657800419e4c24216c48077833f5e4d661210b65787935984843e1d8b657800419e4c24215c3807700419acc23f96cae037833c984842d95c8a0b800419e4d63996cae157853c9ac934216cae38800419845b2b9142a03783401e4c24216cae458003e9acc24216c3a007
  | 7, 7 => 0x7d35984842d95ca6158833c9acc24216cae2f800419e4842d95c7005700429acc22d95c2a037833d5e4d661210b6578833c9acc24216cae2387935984a64216cae53800419e4e56116cae137833c9ca934216cae388833d1e4d661210b6578833c9acc24216cae0a88335984964216cae4c800419acc24207438037853c9d6d64216cae3887d3adacc24216cae538853c9acc242a10b657800419e4c242184b6577833c9ac843996cae158833c9acc23f96cae538833c984843c16cae458833e984844196cae458833c9acc24216cae468853c9acc24216cae248833c9a8c2421e4b6578833c9acc24216cae318003c9cac22d95ca6157833c9acc24216cae0488335984a03f16cae4c80039584842d95c9800700419e4c242178b61d700419e4d64215c4a1c700419e4c22d95c90157
  | 7, 8 => 0x833c9acc255288b6578833c9e2eb611f8b657800419e4c24216cae237833c9acc2421e8b65780041984842d874100378335984842d95c9e4d80041984842d95c0a037833c9cac24216cae1380035984842d87406007853c9acc24216cae11800419e4c242174b6577833c926884216cae388833c9cac24216cae24800419e4c22d95c48157833c9cac24fa10b65787935984a34216cae548833c9dcc252a10b657800001ac842d95c6c346833c9b4d6421ccb657800419e4e52d95c7015700419e4c22b91438157833c9b4d649a10b657800419e4842d95c4a0878335984944216cae4c8853c984843f16cae45800429e4c24216cae247853c984842d95c8a08800419e4842b8e0380877939584842d95ca615800419e4d6611fcb61d7833c984842d95c90158853c9ac842d95c70158
  | 7, 9 => 0x309085b2b82006007833c9ac854216cae388853c9acc24f210b6578833c9acc23c98cb6578833c9acc24fa10b6578833c984b24216cae458833c9acc24e210b6578833c9cac24216cae118853c9acc24216cae4a8003c9acc24215c3e1c700419fee5611fcb6577833c9cac251210b657800419ac843996cae037833c9acc24216cae068833c9acc24216cae0f800429e4d66116c3a157833c9acaf421ccb6578833e9acc251210b6578833c9acc25a210b6578833c9ca842d95c70158833c9ac843596cae38800419e4d66116cae137003c9ac84399c4b657700419cac22d95c2a03783401e4e561210b6578833c9d8e561210b657800419acc24216cae1777935984842d95ca84480041984842b87010037833c9aca64216cae388853c9b4d64216cae3880035984842b87006007
  | 7, 10 => 0x429e4c24216cae077833c9ac843996cae198833c9ac842d95c72388833c984842d95c90478833c9cac24f210b657800419e4c24f16cae2a700419e4c24216cae1878340de4d661210b6578833c9ccd6421ccb6578833c9ac933f16cae38800419e4c23c98cb6577833c9acc24216cae4e8833c9c8c24216cae45800429e4c22d95c2a087003c9acc24c210b6577003c984842d95c3e087853c9acc24216cae12800419e4e56116c3a157833c9ac884216cae38800419e4c24207438087833c9ac842d95c700b8833c9acc255278b657883371acc2421ecb657800429e4eb611f8b6577833c9e2e5611fcb657800419e4c24216c3a057833c9acc24216cae018833c984aa421e4ae458833c984843c96cae438833c9acc24216cae188833c9acc24216cae138833c9e2c2421e4b6578
  | 7, 11 => 0x833c9acc24216cae0d8833c9acaf4216cae388833c984843c96cae2a8833c9acc24216cae17800419e4c22f16cae15700419e4843996cae087833c9acc24216cae26800309085b2b91406007833c9acc24216cae02800419e4d62d95c4a15700419e4d62b8e038157833c9d6c2421e4b6578833c984843f16cae488833c9cac24216cae128833c984843c96cae18800419e4e54216c90387833c984843c96cae24800419e4c23f96cae45700419e4c23c96cae157833c984843c98cb65788335984b3421ecb6578833c9e2d6611fcb657800419e4c22d95c2a07700419acc242170b61d7853c984842d95c8a418833c9ac843f1ccb657800419e4884216cae387833c9ac843996cae088
  | 8, 0 => 0x833c9acc255210b657044800010672b09085b2b931c01066b309085b2b9302b000833c9cac2421f8b6578833c9cad661210b65717480000f26b309085729871e0cf27735984aa4216caf20000419e4c22d95c2a08700419e4d661210b657094001e4e56b309085b2b8020000079359845b2b85400f067935984842d95c2a08900419f4d661210fc5b2bc0020cfa6b309085b2b822001067935984843496caf000833c9acc2421e4b657800419e4d6612a9085b0ec00214f26b309085b2b8ba001067935984842b8702b00000429e4c24216cae087833c9acd561210b6571748020cf26ab09085b2b82220cf278b5984842d95c8b20000419e4e561210b61d700419d6d661210b6572640000106793ad847e2d95dc01067935984842d8742b00000419f4d661210b61d700419e4d66a308b6570ac0020cdc6b309085b2b9320000083359085b2b8e006e00833c9d6d661210ae1c8
  | 8, 1 => 0x419e4d6421f8b6571c40020cf26b210b6571c02200000833c9ac842d95c4ae00833c9d4d661210b657800001e4c24216cae530438020cf2612a9085b2b8220010a7935984842d95c8b00000419e4d64215c701c7003c9acc255210b657004000010679395847f2d95dc01067939584842d95c5d000003c9cac24216cae00700419e4c24216cae15044419e4e56b30908822d95e400f26b309085b2b8540100000419e4c2421e4b657700001f4d661210b6570038020cf261210b6572290e00000833c984842d95c0ee00833c9e2c24216cae45800429e4d661211045b2bc419e4d66a30954842d95e401067935984842f16caf000833c9cad461210b657800419acc255210b657264419e4d66a309085b2b856400f275b5984842d95c011067935984aa52a10b657900419e4e571b09085b2bc001e4d661210fc5b2b94e00106793090a842d95c110007935984842d95ca6088
  | 8, 2 => 0x419e4d661210f65b2bc419e4f175b5984842d95e60cf26b30954842d95c8b200853c9acc24216cae4c8000020cf26b308fe5b2bb8020cf261210b65722892001067939584842d95c8b00000419e4c22d95c8a157833c9acc24216cae450ac80001066b309085b2b93dc0000833c9085b2b8e010f06793c5cad661210b657900419e4f16b308b6570ac0020cd661210fc5b2b80e00000853c984842d95c8af067935984844196cae08900419acc24216cae0801c0020cf26ab09085b2b916001066b30940842d95c99000833c9acc24220cae1c800419e4e561210fe5b2bc00001066b30908570e00dc01067939584844116caf000003c9acc2421f0b657700419e4d661211065b0ec00001066b309085b0e80dc01067935984a74216caf000833c9acc252a10b6578833c9acc2552a1085b2bc800010679309085e2d95dc010679391acc24216caf000833c9acc22d95c8a158
  | 8, 3 => 0x419e4e56b308b6570ac0020cf26b309087e2b87220cf26b30954842d95c99200833c984842d95ca608800419e4d661210ae1c044000010a79359845b2b855c00007935984842d95c3ee00833c9cac24216cae4c800419e4d661210fc5b0ec0020cf272b09085b2b922001067935984842d874111067935984842d95c9815900419e4c255210b65722c00001067935984840e871e0cf278b5984aa4216caf200833c9acc22d95c2a148003c9acc2421f0b65729c0020cf261210b6572285600106793c5cac24216caf000833c984842d95c8a2a8833c9e2d661210b6570acc19e4eb6b309085b2b932401066b309085b2b8b807000833c984844196cae088000020cc24216cae0801b80000d661210b65701801e0cf26b309087e2d95ca73067935984842d95ca608900419e4d661210ae530e4419e4e56b309085b2b93240106793ad84842d95c8b000833c9acc22d95c98158
  | 8, 4 => 0x833c9d6d6612a9085b2bc80001067935908732d95dc01067930908832d95c8b0000041984842d95c8a03700419e4d66116cae1508c001e4e56b309085b2b94e0000079359845b2b94c2ae00833c9acc25516cae15800001acc24216cae4c0038020cf26b309085b2b92200106793093c842d95c8b000833c984843f16cae088833c9acc24216cae2e044800010679395845b2b855e0cf272b5984842d95c2b200833c9acc24215c5c1c800419f2f26b309085b2bc00001067930908570e021e0cf26b30908792d95c8b20000419ac842d95c7034700429e4d661210b6570ac000010679309085b0e821c0000833c984842d95c0ae00833e9acd561210b6578833c9acc24220cb65722c8020cd661210b6572280e00106793adacc22d95c2b000833c9acd461210ae1c800429e4eb6b309085b2bc0020cf261210bc5b2b82220cf26b3093c842d95c8b200833c9acd461210b61d8
  | 8, 5 => 0x419e4d661289085b2bc0020cf26b2a9085b2b8e20010679309087e2d95c8b00000419e4c24216cae24700419e4c24216cae45044419e4f16b309087e2d95e40000833c9ca842d95c70f06793c5acc24216cae089000020cf261210ae450e38020cf26b210b6571c056001067935984842d95c17000833c9e2d661210ae1c80041a00f26b309085b2bc0020cf278b5984842d87600106793adac842d95c711067935984aa4216cae32900419e4d661215085b2bc0020cf26b309085b2b8920010679395ac842d95c7100000419e4d62d95c7015700419e4d661210ae450e4000010679309085b2b921c0000853c9ac842d95c70e00833c984842d95c5c08800001f4d661210b65729b80001066b309085c2d95dc01067939584842d95c2b1067935984aa4216cae0b900419e4c2421e4b65722c0020cf26b210e65b2b8e2001067935926842d95c71000833c9acc253210b6578
  | 8, 6 => 0x833c9acc24f210b657800419e4d66116cae150440020cf275b5984842d87600000833c9acc22b8702ae00833c9acc24216cae4a800419e4e56b309085b0ec000010679359845b0e855e0cf278b5984842d95c5d200833c9e2c24216cae08800419e4da6b210b6571c40020cf26b309085b2b8ca001067935984842d95c23000833c9acc22d95c2a128
  | 9, 0 => 0x419e4d64216cae387833c9acc255210b657800419e4e561210b6577833c9acc24216cae158833c9d6d661210b6578833c9cad661210b657800419e4d66116cae15700429e4d661210b657700419e4c24216cae457833c9e2d661210b6578833c9acc24216cae458833c9acc24216cae2e800419e4c24216cae087833c9acd461210b657800419acc24216cae4c7833c9acc2421f8b6578833c9acc24216cae08800419e4d661210ae1c700419e4d661210b61d7833c9acc24216cae538833c9acc24220cb657800419acc24216cae037
  | 10, 0 => 0x419e4d661210b6577
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x771184bc4c874c2829e5708f
  | 3, 0 => 0xd3558d21b29110639c324e3793029e1c8e2d43387d1dff487d010ec16d93124a65ce3bb564ca6c3955a852854fb071782d486b67260d50681c600621
  | 4, 0 => 0xb548d1afb312edefa9cf5c31a69d09a2990a0f84950176de8d3b13788c21fc5788fa6064875685fa7d753c927975c9c56c44bca36c02eedf6a7b64d667f39189638c94096318fb6e5decb0345c2f237c5b1f088a5ac34f135937b206575e364156b40ef0503154514fd530db4b32a7074b1b6af9442326cc4299dce93c732b2237ea11b637a225aa3685ae7535d7001d2ff0ae3c2fae98682c18c9b82b27d074266b425724a3325022d39f84223f98381f18f9a01f17fc451c3b32c61b4a4ecf14b216551439b3ed1438d8d411f3239e1139133810e6402f0dbea43c0cb5d5470c74dd580b710ddc09743ca308f3e2eb07db3f2c05dc343302282e0700d6252f
  | 4, 1 => 0xf657131be9c7be1fded8c70dcf377736cbd6e4fabc3d9801b97ad86b
  | 5, 0 => 0x38d30e823854a4c337bbee1d3785ebb036a721e7367b2d9435f7f2af35a454d9352b7bff34d7220034aed51933e81c2d32556fbc322ad44531ccd53330a5d008309823bd2e7b33b52d5e3c7d2cb58be72c404f672a671d3029dc343729c33a8229af011f26d37b502646eb972601c44d2539bda6227b157121fd8a92201e5f3d1f53797e1a949da719c7456d145ae5c71456111c12ea1c8212cf9937118131751108e76610d2ba6a0f9d46a80f9404430f6f3ced0eae04fa0e1f5c8c0dce92bb0dbde3810d1294130c1c53450a96478e09e29d58099d0930091bb29008f4b752072f11b0069ff7af06780fd205f4169d056575dd047042290352056202d5c51f
  | 5, 1 => 0x87c497f787509ee386c11c42866de6a6845f5cc0845f049a8096e7427c645d1c7bff89ad7a469e94793cc12977f2fa4577d5828c7789c70175f730a774714ae274622b0e7412e03d7149aeef70cb324270470a176f8185766dc3f8be6a8042e76a795b9e69a3d8ae68f30b8368189f9966692e9b66234d0465584f5b6432a82f641c75756065059160217a0e5d20d9595cd0da175b6ab66a592549465743290d563af0ab542eb22b531b105c51e9d3a4510550304e8c661d4e5a61a64dc676294a40774744dca31f445be9c94185837e4162d09e413a2a2140c5c484408766153ff343453ef52d7e3e2593023bb8991b3aee3c153aeadc0639da279939d64b51
  | 5, 2 => 0xf642204bf63ecb92edb7cbb3eb5f0f0fe938aed2e647e060e3473d99e26cb9a6df96ee6dd5fbd44ad526fd65d51044acd3b535a6cfac9d00cf9aa12ece8aa88bcb9bd353ca10cb52c97a4127c77de326c679a072c5bf9b43c4d6e84cb491020fb3153ddbb1b1c2c8b01ade46adb4b0e2ad8fa130aad5129eaabf018ca71975a7a32f126aa273f61f9bc7518d98aed56e989fb59a9755eeb69587397b8f5c73018f5178248e1d891e8d1cf06289772656891b91d7
  | 6, 0 => 0x36ae54e83666c4d03628284736012d0935a1b3d1342270d133c85c9d33008c54306869472faca4952f7a43902f506fac2d8442042d67bde52cadcd972b74dc302b150cd92b104ff529142e9d2907102928494b9127b28aa526a623bc2567dfef253c658b21c011ff2166646f2152ae711ec073091d64cb7a1d6338b71cea35f81b7b26021a5a0e231a3b9cc41968fdb218af6347181dc82116edabba15412bde146a9a61141e602713ed0b0513bf3e9212dd9a3f111ffd410fb5fe4c0f3b70340e78fc040e1874d50df6c7f70dd4afab0cd4deee0cc9eea70ad949d20a93fbf50a26f182089d346d05327a2303459c6f02ac2f5701a66bdd017b714100f8683f
  | 6, 1 => 0x711631cb6d40f6c26d2042156cd75ac96bce0bef6aa01b3f6a8340536a0cb61c685b7bc3675f7244673348e465a4da03642cfe2562c5b77461b6bb0e5fb6c6cc5f8671a85dad559a5d6d6dc45d6653885d36ddfe5b5940e25b2fa4c35ab8cd615a3eb79559df3e5d59bbdf7e580b46cd55c8c97454f4edef54c790075488f01c545b528553de8c9353a8e6835384de0752eccf6e5238ebd84f599fe54f1d65804de8cec94dcd924f4b4e62aa4b3dae09498c88a547e0ba62444fe34a437add1d3fc4928b3f46573d3e273a6b3c831d273c51ebe63b2b36463b1ced9e3a83b9e43a7008313a2f6d1239342bf13928c8fc38acda06382bcc7137e31fbd36f32913
  | 6, 2 => 0xb0f396a3add5b353ad97cfbbac13ae64ab502395ab16e3ccaa630da4a976095da87fc905a83f84fda725d008a71d5731a6de7042a684a043a5e49670a2ea2821a0b5dba9a03280219fa75eed9f9a25f59edc5b9e9c3084d19bb618799b9965269b2b55eb9a7f9fbf98ae408597e6798697a437e2973351609635ed019510834493f4cb8b93463732926baa4291d2e050915bc8f18f813c168f0201538e1d84788dcb7f0d8afdc798891e9c4385f7005084b182a4841018b38044f20f804042cc7e7aaf7c7d59a64c7d3093137c6d19327b2fb8987aa4f98e7900b76177cad8f9769590c37672452a74be657073f05c7772e2da5e729d4636724d81d7717750c9
  | 6, 3 => 0xfd50839bf62fdffcf5fd000bf5d1b3cef2f4d288ed2407ffeceea713ebae2d46e9dd2b07e98316d3e94f8774e778c106e5601182e18eaaa7e0cb0a2be079c386da4ae4a0d6f8d9b1d693224fd579f765d575beefd4d5a959d429b783d239a70ad00e5d87cfe11304cd386745cc9fa513c46af370c1484577c0b59e0dc04eb62bbff03cc1bcf20dedb78ca323b615de90b55ee6f4
  | 7, 0 => 0x1f7f54b41f43b4a21f147ee31f0148f01e16580a1dab99971c4cc7cd1bfc68651b722ad31b3d8c8e1a98f6391a60235b1a2aa12b1808da5c1632fdc0157056df147e5a23141ee19d1274ad92113841b610dcfba110b0667c109cb76c10832459105231a8104340dc0fe93a7d0f122bb70f021d660ef12a110ec9baea0eaa3c950e5cd73e0e47f3580e0613e70d88b1d00cfbebec0c9b34fe0c80444f0c4a6e030b86c3bd0b0573320afe8b7b0ad5632c0a9a1d4d0a301d040a0e4ad40910350d08ad5207088d71c8088b4e000835d9f40832bc85070f36df05dc0f6804e12b2d046b8b99046213a9039c3b3501f70f590165b19b0110830400c4bf4d0087fbc2
  | 7, 1 => 0x3f73a11d3ef16d103e5409193db72de63cdaa87a3c9549693c4d59bc3be2ef663ba77fd43b8ea10e3a65b1a53a3163f338d1c5e038a824ed385c6c293808a43237f53b1237ee32fd37bb5ff43794c8e936fde28d36db479a36bc3f98358b069a35360ed434f8e54f34b625d032eff6d532439e73310779332eff9d632e8679a42def9b8a2dd6cdb12c5280ed2bd50be52b25aa282ab6ba562a82e32429806f7f297358d4288d32d12845a0a3280cbb7e27cba3b427b619a126d9a85026c225bd2533f6972521511f250fe31724a454b42418e66923ef806b2365ab3b235f0cdd232ba64a22f1550922478b582219c8b321ff7bb221d65a3b20110a3c1fea5fa3
  | 7, 2 => 0x5f38e3045f2d248a5ea0d3125e7f457b5e5d17fc5d8cde895ccc38b55cb9f35c5a990f6d5a9777725a2e804759ed47be597592f559366fdb58ef825f58897d4f583890ad57b65ca0577b44c156cf85cc55cb80e554bd84085421fc6e539dee265392b0d0536c3dfe532fcc97522a5e8151b71bd95164291d51215bb950db2c7f50c78003508514515004b8014f4745c24f266aa84ef444e24eb0d1634e804fac4bdfe6ef4a7bdef94a79ea894a78965d49c0d12d487f648b4643b872459c001b4523977c45234fca4420ed5843d4109443ab7304438e190542c452e941fcaad141f02ca341d1f78e41c0898640bfa88940b0a365403d747c3ff940e03f87154d
  | 7, 3 => 0x86c1a939859a8e8f852b3d308441d08b83ce7785836aaf168350ed2a8199183d80f186437e93f68d7dda26a77d9d87477d4e3ecd7a8d1185798efbbe79279464790ab4ca78649f78785f86fa76edb6fb76857b3375ab2cb3750a61887466ed6273e9625e73d3263b73b8b7de731099dd728ae66d7268fce171f038d870cb9dcf70a481c87071899b702b0ab96fa66c016ecc10e86e9733716e2d57bf6df72ac36c312d8e6b5d9f726b31f1fd6a11980669a01c0f687a96c1684df3d867b97cf3671ff53966eb7acd66e0384366446f9d65f9289f63def15e6398dee8635e966562f103e6629193a561e3caca6149624061123b6160dcf6416021f6695fa69bb0
  | 7, 4 => 0xbbb15464ba1ccddfb8e5d8d5b8492fbbb78edef5b77f9938b6c8f57ab67006d9b247185db214861ab0fd4f46afd64362af9803aaae1b4f76aca54734ac32370fabb4145baba98928a916fc5ca79f09e2a70aa5c6a5d6a2c9a5c68e31a4211b6da3661b95a28ed7fea1f7969da1efae8da078ffeba00193999fee31169ed10ad89d1214de9c7cb4289c2f9ea69a84535f9a2e885998e0564898c88bf398b45575988693469690bbf7968b2fff958dfc0b94e9ac6a941337ec935154699226f6cf920b3ed9915dcca19093118e9083ccaa8f17d4578ed584d68ed082648e494e948e3b4eeb8dcf51188cef477f8cdbb1288aee63738a81fa2987e6db0787bfbf00
  | 7, 5 => 0xffc6ad6dff2c0951ff21cc39fcb666bdfc29f4f3fab32b4cfa2b28f3f89eca3af82798eff566b958f371e81cf3554e47f2bc7eb7eed34be4eed0fbfeeab39f85eaab0257ea9a311de96cbe8ae8295c83e7d4e61fe7056d71e6678466e50b18d6e4968491e33a4328e2f9310ce1ee3bbce0239d92df7801dfdd9d1dadda617c3cd8c523b7d6887fb0d612202dd4623ca5d4411030d22bc5e5d10e1f4bd0a8980fd03d4d72cf5cf82dcf546e58cef4cfa6cef40102cc1181f1ca34417cc869666fc63dde8fc600f533c3c5058ac376521ec2c7e2e5c0b8f277bfb9aae3bf407605bf271af0bd4d309dbcf1e001bc2f39c0
  | 8, 0 => 0x36b2381e356630b2333fa7f2329a61ca317a79d3316c405d315e6d0d314ad6b62fc44b4a2dde56492dba56732b6d3c962a950ad32a2be57a28ed15c02745ad242740825c26219fd7244073002329bea723118a2822fca629213df3fd1ea597751cf90fc21c25709f1bba68451b2f53181a754fef1a0191af18d5444418b58a4318a750cd18a2010e1621da38159c498514f566e3149a3047140be6441379cd9b1310d67012a84d0611d1d88811d01b43116f8f4b102387df0f74b3680e80bd940e417f3f0ddb0b910db4c1470d35e6c70ba1486e0afc23a40a64cf1709ea708b08ef2cbd0793278c076a49b505bdb651050a336703fcdae9030ff8a0008213cc
  | 8, 1 => 0x7ae6790d788a64f777b7dfe27796625a773e5d8b73cc1dbb7363f5347360d12e723fed6571a2124d70f3e5f970e0aa586e59b6336cd88bfd6ac4f2876a8d915568fdbfec678280a9666de3d3661c512063edbcfd63adfcdd626d93cf62024a2361c86f05602079f2601d7a365ed172ca5ab618ce5a9be19e5a4fd32e59c56d205766865b56bb0f825594c6a35381864c521be0d551a5873e513db7ef506743714ebd91194e8955164e2b20424da8f4434cd27fc54a4f86e14a235c9d493d5a9349037f7547e9997a4613e4c74522009744f9938144e8257942f0d50a42ba19c73ed789053e9dade73e9009083b15cef03a50f01e3a02e38d37befd2a37a253e1
  | 8, 2 => 0xd413cdeed2b3c9f8d2582459d1ec2686d10c1cedcec360adce5cbb44cd775941ccf0c2f1cbdc946ec9657a82c95bff45c7a3a621c31187b3bea9e6f3be833bb1bd4469d2b92736f6b597cbb4b4c15736b42bd361aea48c69ae7d7062ad88bb71ad7f5a9baca4ff82aac6a5d5a97efeaaa6ff0ddca6ec9d87a52f10cfa3292f8ca1eb070e9f2250da9eefbff99eb5e4db9cd4a2cb98e725459810b0c79802775196c870f995df9cd99580fe8b956aae8394c3cbe193ab689d9201b64590a871e5900ee28990034d1b8e3a1e4c8ddda69b8ae75af389b8d5898852d9238701046c862ad06985f0f54b83f8944c8193b2e77db4ad787ccece6f7cbc0efb7b493b55
  | 8, 3 => 0xfd02ae43fab4de0bfa379c3af699840ff663edcbf12580fbf04f0c7de6e16d9be63c48d1e40b0684de69b789daad9165d537e7d6
  | 9, 0 => 0xf29a45d0d5db65ebd1845737cf043061c1d182e6b8bf67a7b7e8f329b1a50c558e40320b8aab6e5f757b427b51f7e0ff5152bc3542e322013cdf8b9a39d9d411388dcca5347272a92e27fb171c0587e806716fb106379493
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xb115ba068b6aa19a7f9ba8915993d4144453d6513b3152fb328f8d411139133809743ca304ce0747
  | 4, 0 => 0xe61bd43bca3e2495c615c7bcaad1536d964414828d4719bb80f5df907b8acbdc78724fbd6bf7e358643cec4a62bc74dd629f6e7257bc5ba94f90252a4d43feea4a2b82cb3f13af763892c547306eed3c306188da26424a341c2afbd818fd9fa815e5238914f168df113e8950101d5820060112e80594b7a5027c3b8601378fbb
  | 5, 0 => 0x65cc1c8164f5818d631d430a622ea7f05f5a45bd5ed8d42c5e5972375a00fa98593124ed572ca7b8514c05304b5273204a59eb4d487a120046432b0b43d202343e7f32713d29cdd73ceab6253a0847f839a2b8ac3958e28b36f0e9ab35129f41346596852d9700e92ca3940f2b7a30be2ace47992a9274ea295e354028c2487027b619a1218b20da1b8341501aeeb09518d6522918282b1917bbd9b617298ce714c1bf78143591021433b2be1350aaa61257f0bf10dcfba11096ce920f94a7b00ee300e50d7fd3e30c9588f90b5bebba0b0573320ad40ef60aba34ef05f29c57053e061d049351d7040b067f03afbf4602cb006400df05a80066979d003de650
  | 5, 1 => 0xfc92afeff965a720f598cdf8eb59f577e8f97784e85a10a4ddd24c2dd09a7f2ecef21fe8ceef7a86ce43ed1fcd386745cb470688ca3e2495bb778711b918a087b84496c4b7e52af3a922f143a6b0d09ba429118ca33cc1e09ea4af259c9c6db09a2cd33d9283d7a091b839bd915dcca190db876f90d11ab78f8b40138d1fa11e8cc275de891d414f841349ec829b6b897baab9a07b1306517672452a7628013e75d3313173078e3a72246a706b3748ed6a958fbb69b656b56812c1f9
  | 6, 0 => 0x11172d5910b70b6d105cf8581020e5fd0fbd19bb0f9e5f6c0f96cae60ea6e3170ea5ce910e8a76d20e655ad10e46d7b80e0613e70df8d9640de404a60dbd9e1d0db626ae0dabab250d04864b0c6e875f0c530a190bacd1c60b8fc0900b62dadf0ade77f40ad76f740a3a0d9f0a0012a709d959ad091768c108e8a98608c8b770085b89c907d6ef8807cf9dc907a4b0570793278c076002a706e4ec070699cda60694aadc0678ac7a065f098b05fa03af057f75cf04d884d40486171a0468ec6304034fcb03fa69280386ca7b0376f17602a85256028892d4027238fb024c7590023b2f1201b6b90a007f420f005a193f0053b43d00495949003308d600173af1
  | 6, 1 => 0x257e16492493c4b123c44f03239c275622ec10872178efa02148c91020dfe67f20c4d7ce20726fd7204c1b24203770ea2032fce31ffef10f1fe362cc1faed2eb1f23f91b1f0a82a61dfce1721dfb045f1db84a8c1da629871d410fac1cf901621c7ff5d61be97c5f1bbbea681bb6a8921bb501201b8c4df01b6a77601b4d2e0f1b0d9afb1af8090d1a8d6f431a4a11a019c71a7519724a681964098f193d58d91926da5518fe9a7c18efbc2718cfe28b18a2010e183061d0182bc9221765a8861672182f1643e88f1628271915a505d815500b1015199a6d148a5b5313bb8d1513b02335135e6f53129b63da12002d5111b012f1118e2017112f36d11123247e
  | 6, 2 => 0x3323babd32a8e7a93258d19632439e733210cea33200b17f31c38a0c31c3856631b7daf43133f483312eaf133107793330df2ab2308b07dd30168fde2fee91682fd6c15a2f2118792f1c02802ef7bf7b2ef225322ed88f012e3ec6862e3d9d332e35dee22e28ce4e2dde89fd2dde56492d7b03eb2d30678a2ce004c32c953f992c821d062bc562c22ba4c6da2ab6ba562a94ab152a7ae31d2a712f342a5cf8282a16dae32a094fd929f6ea9129dc1ce929d59be029bd005b29b52cba299bd7722952ce052910a99529005cb028b716f32853dfad28211c5a27bd7cb22770f96127500a6a2745ad242727200d2700092126d2a01e26881c44263e546d258346a1
  | 6, 3 => 0x44d173ca448c15684478c5874465cf4444004dc843ebd2ca435a52b14338c2b3433186fb42eb13d542d8befc42cf1a7342ba19c74282c02c4174167e41402875413ff74d412d871d4109eefc4074f5723ff8e63c3ff222a33f9cb6f63e559ce33e44de793e381baf3e0b008e3e039f4d3df35e983d9d32d43d6bb7f23d59fe8c3d4ec1603d136e3b3cf3f6533ca95bd63c5f795a3c5215363c05f2303ad3737c3a5ae69839d2f3e339baef6f3918aeba388201903865a78f3808a43237f4d3503754f07b36c26305362e69c135e1f9a3355d87cd3544e3ef34f8e54f34e1083f34cb0dd234c42ac134a13d9e345ef9db3458ea4633faa44733d632ca333dba35
  | 6, 4 => 0x53f66bea53a4586c537309745369f5f0534955a752df1030526658da525382f7521c3552521be0d55214e393520e40f051ea643651a54871517bb44150a68bee504a0c5b4f8d8c874ef444e24ecb5ce44ea4aaca4e8955164e7d4fea4e5eba644dd15e144d8abcca4d205eaf4cf1c7fd4c761f284c60a4324c307d7e4bed5d304bda0bbf4bb8c0e94b8935704b5731f84ada3ba04ac006554a9806f24a7578f24a5daf0f4a32002a4a3029b54a235c9d49cbeaa949b604184935f38b485ee9d5481960a4481566eb4806b66747ed6b3247accb6e4777c316470d9e9746c05141467f8bbf464929af4612fcb345d66bbe456e9870453869d5452155b244fea216
  | 6, 5 => 0x6cecf4616ce079d86b2df6596b2b486a6b2460b36b0c40b76a82048369690d0b687b98f46823b77167d2bea06748103a66ffd25a66f3402d6689ed5f668561356666aa87663df3cb65e699fa65b5226365afbd2a655bb00465328e9a64e99ed0637ca84e634eab91631e091961c54cbe618a9a4f608f9fc26028f7ad6004d9a65fd485615f66f66c5f21f1575f1089695ec0963a5e35c1965d9649745cd4d8f75ccc38b55cadb34f5c6bce6c5b0643525ab445bc5a08f38c59ab364559a49cc25901b54d586cfe90586a16a3583de14957e0e15957ce807f57c55540577f0887571d136c56ac2bd6554b76b4553d53ef5523bdbe55191e8e54cb882b5454d859
  | 6, 6 => 0x870cd72586230bed85d3e94684d17b0284cec65c846d8ab9845ee49d842d0f6b83d7e44183ab85b2839fac36837a42ce82bd9e4982027ec7818903a58148ab5a803efa0a802e4f8780177dbd7fb90bef7f7dc3d47f19f9e17e3c91d77e2e97197dd3fd437dc2e6f17d5c496b7d1bf1207c71f1057bf4b9797bb8d40a7b4cc95e7b35d537797ade7b7961484a7914223e78e46f1878d81c6978d6d06e778056e9774120d17710b1f9761d310a753cc3f174ea8ec274dab84774d9f0df74d759df74469a907314669772e3f7bf72219ce57102d0d970df40ec70a712597096cba47025c8706f3e53ab6ed5917e6eabdb256e2be91f6df8c4056db92a1a6d2fa186
  | 6, 7 => 0xa2af5c6da29ce92ba1f3e2b1a1822171a12f71bba0ddb5daa02c0355a0105de19fcdf8db9fc3f4859fbeb97d9f2250da9ec492489e1993bd9c194c6a9b597ec29b0c0d589a9ab2659a5208029a14ff10995a5bca9906a84c98d827bd982e796a97ca0f61973baa8f972b28d0971960cc95e5212295c1dcb795a30de39421fd3d92ea9c91926973ab911d872a90fc57da90af5017907760769020f4788f399c5d8e6d70528df7dc558ddda69b8ddd50d48d9d900d8d7f176e8d7e087d8cffc6018cf149dd8ca39e198c825a2c8c6b550b8be6d0f98ae9a35f8abed3ea8a0c43bb89dfe89989390e5c8928d83588bcd8e5884560ed882fc512880a2d328727f334
  | 6, 8 => 0xbf8d6ae0bf6bcf42bf1c9fa9bf19c925befa8ac4bd50cf03bc9fa63dbc86c330bbffc842bb79351bbb54094dbb02a3dbb92fafeeb850bb1bb7cbbc13b6a72800b60bbc75b4287f91b41738a0b38cff90b33c2a9cb2483edcb1be75c3b16e0c6fb125873db105053fb0e3f1b8b0df5fbeb0b1ad4ab08a9143aee2a309aec238d7aea48c69ae9d5cb3ae7d7062ad7f5a9bacf04828acece3ffac2edbf0ac2a8266ab2f5747ab0a4118aacff157aa0f25a7a9e276baa9793d64a7fe8beda771c7e8a76f7a59a696ca17a67d5bafa65150d4a61839e9a5e9b4cba598b450a514865aa4c17e52a48d9c46a4090179a3fad17ea3f6967ba3f11c2ca3ebf025a3125043
  | 6, 9 => 0xe799f233e772952ae733e5b3e5ee1affe525d414e453a47de43b7358e3994433e2f9310ce20dde9de1bbc816e125b421e11cb9afe082af51df76f878decd3ad4dec55de0dc47bee9dc162775dc087158da53691cda441790d9a5c89bd8660a1dd73ec560d733a9d6d73058a1d71c7b9dd6887fb0d6038a0fd4ba7d78d4635ff5d43e24abd360e3bdd31b057ad21bdf01d1ca8773d1845737d15cd70dd13ba308d10e1f4bd0c85531d0c33c9ad069dc25d05a7a8ecfbdc91acf546e58ce5cbb44ce0266d2cde68358cc2cd265cb5fc00ecad454a3c9f1749cc9c3e5f5c985c97bc9646b11c94f74dbc6e1b60dc68e55cbc5468932c44de86dc3f852b3bf900ffa
  | 6, 10 => 0xff5681cffb7c4fecf9c249dcf9357504f8fdb382f7f6dcc1f68fc25af60e4ff2f5c1e1c3f5854a72f3dd4ea9f3c5bac4edb41a77ed93cbddecdd4eedeca74b1aeab66863eab39f85ea9a311de895fa81
  | 7, 0 => 0x46d65680468309e040a071803fdc4d703efcedb03e64d0003ccc40c03ba1a9f039c6171037b7a9a0357771c0351f10e03517c45034f04c4034bbf07033baea40330632003127fde0312700f0302f7d002e0bc4102b23ec102ae2f13029bbd9e02961a5e02883e7f02732b6a023b2f120236f13402248983021f15bc02101464020c5a7801f15c9601d50ac201c4b46b01b56e5501ace4f501a68f34017c1034016688de014c37cc013e6137011d734301044c9000e9e44b00e948ea00dcbe1300d7504600d53ef600ce29cc00cb500b00c349f700b1469e00af952f00aacc3a008d02d9008aaa9c0085e0000064d8f5004915390044e0cd002e9c8c0018edc9
  | 7, 1 => 0x85f8f6d0853e77d0843f17f08353394080dfcba080c39db07f75c0f07e0cd3407c798df07ae85d007adb30d078a8005078a5a2f077283f4076d6ac2075f314c0750d65c074829e90724e3140720a4e7071de44c070c7ba306ea6d2f06d1bb8e06c2d49806bfc0d306a731c8068e7ab4068de4e1067815bf06716fb1066f8a8f06541da20652c57706504cc606495d750646420006379493062f3a7705f4f6bf05ea433905dabb2b05d7580305d0a90605c790ca05b79fab05a3011d0596ff6805741183056737dd0556dc450552f6ca055011ad054579e30540230a053ac1bd052bd121051b29bc0517a4a20513529d0506f1cb04f05d1c04b4461b047202e8
  | 7, 2 => 0xc80e7780c7d5e400c4d17750c1e1e630be2457c0bc548440bbc1f660b881d560b7b83700b6d9fdd0b6176cc0b5921a10b30d15f0b04e58c0af7a98c0af5805d0aee276e0aec7b0d0ada8ba50ad80f810ad48c120ac7ea470ac657090ab6453f0ab36f9e0ab26e6b0a9eeb910a879e9a0a71b9000a6c7fa80a56d3ca0a523fda0a4fe86c0a3d78170a31937f0a1a724a0a08f99609f96c0a09dbe30509c91add09c3c1ce09bf90ec09bc05a109b559d709a0486d0997fb3f09923aa50979b9c309742c4309635ea0093fb6e30910556d0904873c0901417808f4284708e091f008db179d08b7a0c708a2a013088ca4770881a754087fccb5087a92bd086f4f42
  | 7, 3 => 0x10a4ef94108ecead107dfd4f105dffd11050b23c104b61cd102387df100de6390ffadfce0fdcac990fc190ed0f9a5a170f97e3630f74b3680f5d74390f54b8640f5341450f51c3370f223a970f21fb120f19ece30efe715d0efe4c790ef82bef0ef476040ef3e02b0ee828d50ed34b550ecffef90eca61a10eca37970ec1fb020ec14ff80ea8c7150e9dc8970e9acaab0e8598050e80bd940e70fd560e5a6b530e48d0fe0e22598a0e1ceee20e1bd4710e19f9390e0ed3200e03822b0dff0b670df7da710de214110da7ddc20da673fd0da52fd30d9db9950d9707530d5744290d34922e0d20e2810d1c33200d0ee44e0d0d4c2a0ccad4ba0ca75c270c8d3b9d
  | 7, 4 => 0x1625c4421621da381616300a15ebea6a15e43abc15e0100e15d238ea15c9fc4a15a6191615a3e8a3158dee50158c2ec51586a714157a651b15527cc81547f0f5154374e0151966b914fc798b14fc33ef14f9ce6014bbaaaf14796bb014620c1a146160c4141a1fba140e6cc81393bde7138782c11381729e136c60a6136765901349b0ed1326724b1310d670130e143e12fa3e4512e846a912dc0eba12c21f6812ab8a2a129fafd91294907812721d721265609012576a44122dbdf2121bd8ed1208b9ed11f1cac611e9d46811d497fc11d1ea0d11989ec71186dafa11846857118207461178a9d611729454116ac542115876a6112dab4d1128a62610f77e51
  | 7, 5 => 0x1a8690441a527e7c1a4fee7c1a4fd5011a34a9fa1a30f85f1a2f4eba1a0d8df319e312b119d90f5919d5e53019d173cf19bc4a4119b1f35219ae387a19971dfa1975ce3019634af1195c30b8194d0c2e194acf90192e8ff2191afb381909d05d1907c10018f91cbb18f1983d18eb304b18c79bb218b58a4318b16e48189b511818971873187b414c187acf6618729bef186cc6f31844494918367d721829c6c4181d117c180f1adf17ebafda17e87e4417e82fdf17e6bac817db094d17be069217ae9e2f17a96a661785e28f17549fb01753fd66174db3fc16d9f5bc16d8446416cc6a1316caa8ba16bd62bd1699b28f16665e6116434724164161761628f8c1
  | 7, 6 => 0x1eb4e75d1eb298461e8ba4f41e7c8f3b1e6c414a1e59f2fd1e4e221f1e342a0d1e297a851e12a8c91e029f6a1de0b78d1dca20c51daa23771da1de441d8bf1211d81c81a1d7c1e091d6a3f0a1d664ba01d5cddfc1d4952e41d3c32661d368d001d3276451d2730ab1cfc844b1ce097c51cd98f451cd038731cc3d2ad1cc26c1c1ca8dea01c9f5db51c6bea831c635de21c33f5bf1c29aea61c2949581c0eb2901c0587e81bec98181be365941bda46471bcb1e011ba7154b1ba28b671b965c441b86c8d11b8159ea1b8092821b7dfb821b7728de1b65d54c1b5bf25f1b4d2e0f1b3177c51b2c9b571b22cc601b0c8e1a1ac7673e1aa114271a9a95531a87a70a
  | 7, 7 => 0x231e9d65231892a82307bf3222fa03e422eb5c6022eab27122e9298222e1720322d39def22b4af2022afef8f228dfa8f2288dd1522845393227f1c20226928532267e794225711a52252221422510e652240945d223c2890222c28df22199e2321f4e6bc21cb3b3c21b917d721af4b5d21aa96fc219d2216217ed196217d32af2173167a216e128721545296213df3fd213011e9211d57742118d70d2108538020ead85220c5f1b120aa9aed208f30be207e9bd8206c4dbb205668e0204de4ac2032fce3200222b41fe9ee351fdd27391fc3167e1fa3e3181f5955911f4fd4821f2aadf31f1a479b1f0570181edbb1921eda98191ec8f0451ec56b851ebdf837
  | 7, 8 => 0x299fe568298b4fba2981897f297bf9bf2944c03d290daf122901f70028ff1c3a28f2b00628e08c5a28d4754628bbb68f28b3289628847b312870943928548799282ff2532825e3d728166d1d27d0acca27c97b5927b90526275e13ee274e78bd2745ad242719dca52700092126db745026b5974f265bf6e3263c8dd9263ba26526219fd725897d642587616025764a4a2574be12255f65a72541d71c251ff5b1251e9084250381c424e3248d24bbb10a24a0f654248f370024895989247a9ee6246ed381246d51462457eb5824407300243ace82242af49b24286e77241e113123ebacbb23e1f5b323be9dbb23b8a04d2376a4132360b948235150cc23486633
  | 7, 9 => 0x2ea2d93e2e87bd332e80c4612e7a0d882e5ded212e52dde02e5048382e44fff12e36d11a2e27fb172e216ec12e196d912e0267352dfbd9812de9fe032de274812de02b022dde56492dce5a092dce262a2dae84d82d853cdf2d5bb33d2d5aa1e22d38bb532d1f6a402cf8d4fa2ce46fc22cc9ad902ca418a72c81b1482c39202e2c2992f32c158d9d2bf758af2bb00e802baa81232ba985782ba0f2732b87f1a32b781ca52b5e2f732b5640c62b28b05b2b1741862af2d79a2ac7ade82ac2e5b12ab21eb62a92ba802a8efd1a2a8711aa2a4bca8a2a4484bd2a3ce0c52a3ac47a2a27a5142a243e9829ff635929fc7cac29c07dd729b9f40c29a4c26929a18de9
  | 7, 10 => 0x33f8341f33f2621c33e1339633d5b05a33c774aa33439e29332c539b3328fbcf331d4eb832e7cd9d32bc1e1b32b5906232abb9ea32a80241328547af327ec72d327df991322893bb32283a813213ff6d3211fbbe320fcea832008e2331f4f8b531cd44dc31cb7b3f31c0483031a2e44231974818318b1ef5318a9cad317059fd3165758d3131f2253128cf80311fbacf3104353d3102245830f83fa330cac62930bce7bd30b2e55e30b24d7830abc570308f010f3080456e305ad38a303943dd3038293030351bf82ff9a9f22ff7dfec2fdd69622f8d1baa2f72c5d72f46c1412f43fbc02f4260dc2f2416f22f0ff9d12efc41952ed099662eb112b42eaa2df0
  | 7, 11 => 0x38af95bc38aad7a8388dcca5383bc420382b445c3823942b381cf54c380c98ce38051e3d38026a9437fa6f0237d1487337c5bd3a37ae2bb037ab91b937a0a122378e43f937785cf9377347123772aa25376cb654373a935837384d7936efe22b36d953b33696e937367f938a364ad1d7363eb8613620ac583600a2b635ebe1d335e5a09335e4c03a35be875735a8a2f6359d143735685b01356630b23548946635284d72352477ff350dcf8f350c99a4350c8a1634fae22834bee40b34a857ca34a7900134a0c9e4349a82e434976137348f7dac348b9b82347272a93467032e346217d034510149343e60a2343d7c9a3439a3263424aa20340bdd7633fb0c18
  | 7, 12 => 0x3d59d7fc3d0e296b3cf5d2973cdf8b9a3cd143c43cb8da273c7616033c733d5f3c6e5f053c687e5a3c5a9c083c49af863c3a92e43c38f9a83c2c75fc3c25a8d83c2189743c002b623beaabc83beaa9713bea28433bd152e83bc36d1b3bb288a93b9802db3b8b3e883b8747813b7d958c3b7611f43b73f5293b6e70ff3b686d153b58e9ba3b5847213b248d543b1c01353b15cef03b09f49f3b03a6be3ae3513d3ae14be13ad613143ad3669d3ac8aaa13ab3211d3a7790cc3a6211a63a5f29943a37ab113a2a08a53a250ea33a02e38d39f6df1439ecd8d539d9d411399557dd39913e34398ae1413980632c397ab4db3960f5ee38f3df8338c8104938bf58ff
  | 7, 13 => 0x4259ba5d424c4c2042416ab5422ffe52421fdf3f421d704741f8e90541dd776b41cf36f3418cbafd4181b1d2416c5779415c953b41557511411e2251411007d040fecad140ec63bb40ea4bd740e79e6240e4d03740e16b9340bba0b340a9f3d440a7907540937b2640916fff4075dbcc4072719a4056508b40413ed3401f92f33fdf5d043fcc95bc3fc939173fbe9baf3fbce55c3f9d5ee63f927dd43f6aedcf3f5a6bae3f2f1f643f188e033eff3d643ef564db3eef05493ee5a7333eb2da7b3e8f8cc13e8de4373e8a1aa53e7193903e54bda83e39ada23e3555fb3e2dd91e3e2d00233e225cb73df565d73def788d3dc0026f3db79de43dad61173d8197a2
  | 7, 14 => 0x468527694680c17c465e312f4654675246440ebe4614c9d94613e4c74608724445fdaae345fb7e4d45e5097645e3f66a45c3a7e545bc039c45a3b0994598ab3b4590ee2d457b425c4567dc2245672f944560c867455b36a5455960ce45423f1e4540c01b45310aec452446c4450ad8c24502625a44c1fd8744c0356044bc660144893a3e447cae2c444ddd554442aa54443603b54420581a4403c0c043d8772543d83f5843caf79d43c42a2743b55ac2437c24d54368387f43624dd3434ee6754342faa44322bac1430ba75e43002d0442fdb7f242ee3b0a42ec48d442e42efe42e3220142d0c65a42c9976b42ba19c742a54f394291307a42670511425b485c
  | 7, 15 => 0x4cd53e774cbedb8c4cb9dbd44ca1eff24c45d5dd4c3dc2194c1834494c0f58644bf22abf4bf20d1b4be677ad4bb5c01c4bb4ccba4ba401024b6e75184b64c9ca4b61d8f54b61b9234b505f074b0957294af86fd24af68c684ad59c3c4ac50d6b4a94fb884a7578f24a6968de4a48dd994a4487994a30fae14a0a96c449d29fe049c8f679498d82a149735fa34960ff5b495edbab495cf8784955fe104955af4248fd859148e1b96548d3c8ef48bd04fe489b0171488b9735487660ff486f648e485f4ee8484eeca248348c6a4828c31448173e9648137cdb47f19e5947de057347aa3e4747a8036447870e0a4710e93846fbc0aa46ca59b546c740414695a171
  | 7, 16 => 0x52435459522d2616522612fe521be0d55215536351f7e0ff51ef198a51eda94a51ece33051dbb1db51c9cfeb51c2c76b51bab62051b8a3e251b0e2bb51aa14cb51a9e06451a5873e51a3bda151898864517692fa5171f0035167417f5152bc35513db7ef51081a625107381c50e16ba550ac09825086e6ca508106605078b75a5074e1b5506a7c535059ea5950232b2b4fbf97464fb5a7314f983c944f8e932f4f6636d14f4137c84f253e954f23e16a4f124ac04eb630a84e8955164e8173d14e7deb4b4e57b1e44e538ab14e5293eb4e16f9004e161bfc4df53e9b4dd3543e4d93b08f4d8953494d8428814d5fe9664d3fa77e4d01ee114d00499b4ce86d20
  | 7, 17 => 0x57edd29457edc73857cb8bb357b6c7f957b36be857b13c3e57ab2853578fabf257559d30575291f45728373b570fd00356d2816756d0854456cfd016569fe1b956925d3f5691962b5689c3035672ead6566539355641e0685610943455e2d3db55c6379355c2ba1a55b6429e559e676b558baf5a5586f8bd55553ca9554a68b2553faee45535ca2f551ce66354fa724954b9011154a35034549e2eed549af0bf5496cc6f5465838f545adfd4543eea68541af3ee5402c87254014b6b53ec80fc53c1185a53a96e5f539fb70c5399ebfc539218465369a7b5535fdd165340cfa9533f04fa532c53f45326bada52dd405d52992d47526ea3b3525e120f524e32d6
  | 7, 18 => 0x5d14e3b15cf8ddff5ccd8b735cb59b165ca68c545c9d2ee85c611eb75c4f03cf5c4b57665c3710905c3001845c19ddc65c0fb1f25bdf76445bd1704f5bb7da1e5b9ed5895b901ea65b6debf05b4f41035b4339b45b30135e5b057b6c5ad2ea8b5abe50655ab59b905a95d6d55a8319c05a4fd32e5a4748fa5a376bf65a1ab7bf5a16f5f35a09784259fcda1959f2f9d859ee72f759e62d8259df902159a497f0597722ec5959ffbd59499a8459477b8b592361a15922172c591bef8059074cd858ea3e4258ddb57758d5b13c58d053f158cbb84958a8d05a58a48dba58a2156358716460586234ac585b816a58375ac2582291dd581fe156581b00e557f9aa26
  | 7, 19 => 0x62f4b52d62e8c7d862e2386e62de167b62cfc81962cb6ec362c379e0627d162d6271ed77626d2d6162652f996253df9362517c7f6234fc5d621fd6be61fe82756190b62a616d99dc6151ff54613fb0d6613cf1af6138d1b7612e7ffa612d549b611f3b866115d5a860c6afea60a473b360a38f916045c53a6044be6e6030a56a602980866027b2cf601d656c600886426002e6b65ff890cb5fecca4b5fd3341a5fd285165fb888355fabc6785f9716e05f65205d5f568c3b5f2c72385f0c5a1e5efe60065efc7ea05eec21cb5eeb489b5ede6d435ebb67595e383eca5e02a8865ddbe1af5dcec8c05db3f3685d7772555d7465fb5d5bb95e5d28837b5d2488f3
  | 7, 20 => 0x6a2430e96a1045c369e0932769d3426069c152d669b0f00a69ac4ac469a7e95d69a4efba699a36cf6994d5826965c5036942f40469371e0d68feff1b68fdbfec68c6c4ca68a03c1a688b67e168882a146837d3cc67f0061067e26ec067dc392b67d5005e67bf741367b8fcc467b59fbf6795c269678280a967726e70675a051e673d400666e9f28266a9d0676694f5ab6622f926661c5120660f821a65f63e0a65f4634665f414bb65e486f265d623f965cc0e9b65c3414c6582fb7b657db3016551d3e465200afd64a168fe6468f092645f188d645ae4b66422b0216410b2bd63f9043f63c43ce963bc95b663744912634647e0630ed79e6309369962fee7c5
  | 7, 21 => 0x71021744708e38fc707ce07f707aee0c70539395703c59417039353b7036a02770244fcb6fedb84e6fa68c616f9a88a06f76404c6f64d1496f5136566f31e2476f2528f26f0ac9e86ef40c3f6ea8e4e26ea692cc6e82a7056e7a765a6e6e034d6e6db4416e36fcc66e15d1b36e00e0c96df643e26dd904fe6dd1fc7e6d5bbbff6d47ffae6d3d54786d2bb9556cc7b8026cc7299b6cb0633a6cacef1a6c921e366c8ee72f6c88a1836c66dffa6c664da06c42a2136c3dfdf76c333d3f6c1b8fff6c0ed6a26bdb45206bdb3b496bd157fd6ba5c1466b80ecab6b321a406ad17c926abd89dc6aaa608b6a87b6fb6a7c4d5b6a595ce56a5051936a47912c6a2f33ff
  | 7, 22 => 0x76d89a1076cf4f0176c4ad1a76c00c1876a72e0676a3cf857676c441764f6fb7761f784f76075a7775efdf1675d607e475d2bd9b75cadc1775c21ebd75b3684275a8bc297593fc38757b427b7579c64c754c532c752dfda4752953a5751f6b81750ea52174ef5ea374e5882e74d90d2974d4a18274ccfb3b74a90ca474a48ded7495c66a73f936e973ef699573dfdad873b2c885739fa2d3736e16c97336aba8732be1ad73111db072c7aa7c72c602c072c58df872aae564729c44f072887589726bf8e6725b8c0c7238cdbd72146346720e905a720661b171f6489771d1982471cafe7d71a2124d71892b46717af6467156330171468c61713d5693711ec6b6
  | 7, 23 => 0x7d2bd44e7d21af777d09723a7cd06a537cb5f76c7cae29817c8956cc7c7380497c692ea47c6116f37c473d2b7c1e92e87c0daaa47c0c0b0b7c0843e67c0732aa7bdee2e67b6f69887b577d377b33112c7b1888567aff96877ae4c64e7ae29e917ad1fdfd7ac2d9267aba777a7ab42d8c7aaf912b7a9b25277a8fc3f67a61b19d7a5527407a2766e77a2473d17a2144d67a1d78df7a0dcb8e79ff77d579e0227c79bd6cc379b80ba179a028b079967e7d7956dea579348c4b7928e5667902ac8378db5f7b78cecc2078c280a478b3747378b1b9db789823aa789069c57850af42780a8ec37780e8b5778056e9776ef6d4773f3144772abaa377136e2376e807d1
  | 7, 24 => 0x83a89b6b839c88348395b5ac839416c78386d0b383821d32837bac60834f93df83400c4c82fe0bfa82cdfaaa82bc480482b4e41d82af12fb8299cd7f828975f1827bd7ed8243a85e82332a75821a7a7582140aaa81d5f1e281ca82b081b4fce181a55740817716c98163c9358106d96b80f5208a80cf09a480b8df3580a550e28094ffc88046abdd80313fd77ffc3b297ff8d6857fd58c0d7fcaf5987fbf0f347fb3d6997f950c197f91cb4d7f57232f7f4e674f7f4a0e787f3d52187f3bd5027efdabf87eeba5007ecb6cad7eabedd07e7bcec87e3d88967e0b1e247dd7c4dd7dbbb5f87db6447d7d8e2d907d5cec3a7d57d4227d531de37d44d7647d3b0440
  | 7, 25 => 0x8a9687b48a89ab6d8a5952bc8a4ecccc8a3fe5d68a2ce6a88a1455858a103c2d8a0e7ee189d7c39e89812b6a897981b1895d95898941f06f8941d00f88dcaeb888d3ed8388cd5cc58895a00f886774f688392d6d87fdc03f87e9e9a887c3573f878c361d878129aa87759836876b825c87641fc0874550ec87408168872878808726cb7a871719b787145b25870a035486e1ebb38698729f86913996868ca13f867b5adb8647750f86132b9c860244088601705585adb2df859fc1e3856c0a868556ce6d85544cfb8548a51484d20b1c84a2c506849e8b31848ec28b8466483884634f1d8443c1c98428f563842590bf83ebc96e83ebb5a183d9a80483d96879
  | 7, 26 => 0x91844245911598f590cf43fa90cc71bb9092b3a0905214ba904d52ec903f32ba901fce5590039aad8ff6f8808fdb5a058f8647d88f762dd58f68bf158f39a2b98f0743518ee467df8ee23e138edf9b238ecc4a078ec194808ec0e0678ebe10918eb28fb68e96f48a8e5d24088e40320b8e36f0068e336ab88e0d3d198e042b818df2d3c08de02bab8dc05a928db147608d9b39558d98dec38d807e908d381caa8d07c3f18ce746968cccbd208cb88f408c85317c8c3e19f78c2f30e48c19936a8c0a9bdb8c00c5668bdf2dbb8bd99b108bbc7e3a8bba862b8b40623d8b37482e8b33bf998b2ea6cb8b1474218b0d07208ae75af38ac879628aab6e5f8a9947c1
  | 7, 27 => 0x987c8ad2980de6ee97e4d26297be15ce9745afe7971ade2f9717a2cf9705cdaf96d1eb4596a8f44f9689ea479643ec3d9633d323960739a495f0c3de95df9cd995bf89529593bd8d958ceebc958416ed9580fe8b957d11049559112e9542532f95276360952606839524d098952481c595061a7794e914d494e7cbb794c8def094a3d276943d6c42942075019414327893dfc85693bbeecd93a0d506936b05f49366f50d933e35839317e26e92e8d1e792e6346692e1d16592d5cab592b800e6927b8286927a8aa1927a30149278f0a0926fa432925d6afc925c7afa9259629892519f67921eaa13921a9133920919b691ff80f791c598fd91a04f0b919142d7
  | 7, 28 => 0xa0f8489aa0e02ffaa0cd5124a0b88b27a0ace05aa087ad58a044bd36a0410b789fc1327a9faa407a9f8a53ea9f5db7e59f40316c9f1ee77c9efcdfac9edfb8459ed41d539ec3831f9e9961d59e5677459de1c3029d93986b9d750f4f9d6ead649d4df3489d371f049ce8bd1c9cda40219cac84219c68191e9c4fdd819bf6d54a9bc824069bbe73419bae32c39ba9840a9b8e48e89b85b2de9b7eab5d9b4e3c859b3ba4289b068ec79ab655b39aafc21d9a6c5c679a4ce21b9a399bbb9a28b8c59a20342d9a14373599ea557d99b9a8f69997dc6a9994e5f3996e73da996b88309928194e9912d939990e1f169906df4698fd27c898f6142198e3479c988cbac0
  | 7, 29 => 0xab8f8571ab8f26b8ab7cf076ab5b1b72ab2f6fb0aac6a5d5aab1628eaa57bea8aa4931d5aa2e17aea9e519e7a995c7d9a97d638fa96def42a9664a9fa960764ca9415ae6a918da9ea91150bea8dc15bda85d5aada8355e8ba7f303b0a7d80043a7aa5e19a754e318a700bae2a6ff0ddca6ab93a5a6959f91a678a8e1a6595bd9a61dbbc5a5f7a335a5ee8683a5cafe57a5b9f1cba5aafdbfa58635e6a561f1dca537bdbea527eff6a51f68b9a46e0d6da445cd1ba40551cda3f9d3b8a3d771e9a349190ea32fcedca3292f8ca32377b0a2ea3a22a2d32ea4a2bda857a2b489aba2791861a258ea28a1a19e48a179b44ca164d7d4a15515cda12163f3a0f92244
  | 7, 30 => 0xb58d5068b5651b66b53b1a75b52d394eb52d08aeb51dadfdb512508bb5061d47b4fa7555b4ed795bb434ac08b4080780b3df7c99b3b22d36b3b222f0b391455bb35b2919b335e41db32294a3b31cb9ccb2d886ceb299e895b27caea1b27a1f8ab272918bb259d583b24eef14b241b60db23f3350b21f6bcab21e067fb20216a9b1cb5c76b1a50c55b1638d27b11c5fdfb0f91faeb0a39f82b08d18a9b07d1dc9b05578a7aff810b7afd51da8af96dad5af622054af596ebcaf37b5bbaed6d24daea48c69ae763f6cae5f7f97ae51e011ae3c6eeaae38b0eaae163ffdadc1c528adae9e63adacbb47ad9c02e3ad97b701ad90dadeacd074c4ac984e3cabca0e88
  | 7, 31 => 0xc0bb7bb2c097430fc0464f2ac02c8df6c023fd59bfcd7bf8bf6f76afbf0e5e54beda6ed9becd91b6bea3e3f7be741068be08fcddbdfeabb5bdf27753bdc39020bd5063c5bd4469d2bd339eadbd2d3e2abd02e41fbcf1e6aebc481b2fbc1e8d1ebc0d7fadbbdf0990bbafb0f5bb70ef82bac4a592bab760ebbaaa8a31ba78f80dba75a866ba56c4d8ba2c2cfdba194a24b9c9a05fb9c50411b9bc4445b9ba9b90b986a3c8b9711d95b94441f9b92610a7b8dc72aab8d4a664b8bf67a7b89ab1cfb8831a24b841facab8275abbb805fe2cb7e8f329b78c5b93b7724515b720c917b6f6edb1b6a59122b6a32bddb66ed916b637e060b5ff9b03b5b37a2eb59f2fb1
  | 7, 32 => 0xca99e7c2ca7664e5ca63e826ca5fc633ca4b4769ca355e27ca23a169c9f0b267c9c926fec979bb52c97512bbc9459581c9239524c8c6cc26c87ee224c83978e0c8383da1c8188c7ec7c0c060c7ae841cc7a8e80cc7a855e1c763683ac75eae02c72d905cc7036a09c6db2f8dc6b6a2edc693b90bc67a29c9c65e7b4ac64e38cec6422658c5d8f22ac5cd9b1dc5c06210c5aabfb7c5a26260c4ea6ae6c4c7dad6c4a1a602c492056ac47c0a2ec4463503c44572a5c405f469c3e349bbc3c017b5c35873cbc34b08d8c27db3a1c23ece1fc227f392c204c978c2020accc1ee8de9c1d182e6c1a1054dc1a0e0e3c1965639c12647a8c0f0931cc0ee8b07c0c5e1ec
  | 7, 33 => 0xd525a71dd51671b9d4e56829d4dfc622d4d501d1d49e4091d46ea419d3f1f2f3d3941f38d389ca6cd2f78d71d2de39b4d28c2cbad2797423d2727a8bd25bf983d24b687dd226633fd21e7e32d1fd5161d1eeaff5d1d5418dd1c7e785d1845737d17f7417d1251838d0ec31fbd0e45f54d0d06f2cd0cdcabbd0971625d079b25cd0605fd0d057e8b4d042a7b4d0336cabcfc73533cfaa9010cf85f413cf85cf0ccf497608cf308866cf043061cec48a93ce7f8b6bce261f86cdff037fcdfc115fcde480facdc741a8cd56652acd52b9ddcd2ebde7cc70b264cc5634ebcc2f1423cc06b271cbde156bcbdc946ecbbdf83acb57ddfacb3a6654cadaa0a6cacdc716
  | 7, 34 => 0xe3729d4de328d7b6e2f868ade2c551a4e2bd4759e29a2d92e232251ee1f4b61ae1d94408e16ac8b6e0e6ac56e08f5981e01e654de004cf1cdfd46d7cdf902931df6f46a1df608cb9df47f0cfdf4401d5df2e5a9edf0ce939de69b789ddda82b0ddd2e1c0dd5ae40edd211e8fdcd84a5adc153065dbc0affedbaddb42db88cdafdb45a412db421b96db32e815db28d332db1a1fdddabe7a3edab91dd3daad9165da9bc08fda918f56da5b45c9da2f7f0ed9d3c559d9cd82f8d9a666f1d9636244d92864bbd9032069d9022fdad8882cfad7886a2ed785f572d779b528d73ba557d733f600d7312ac3d6a8b910d600965fd5db65ebd5d05dd2d5c39bd4d569f46e
  | 7, 35 => 0xf178de23f170774bf16c4873f166306df074bd09f034b7c1efbadd25ef79bacbeee8e7bfeec59075eec4e717ee6a4ff2ee29f0eaee0561c4edfc0225edde4e61edced00aedaa0a49eda3bce8ed6ec032ed551d4fed4c9bfded27708aecd50cc2ec7480a7ec46ef80ec04afb6ec00802cebf6cf5eeba69c09eb559068eb3728dceb2e6691eb24901cea5b841aea5a0223ea49d2d3ea433308ea0b4672e9f976ece9f1c244e9deaac1e9a10952e9763f82e95dfac9e930808ce916ea5be8df308ee8a2505be878ae5be7acabb4e791ffa9e70aa5bde6f346d3e6d9d113e6d00d6ee62b225ae5c4f09ae570c6cbe4ffbc24e4cba201e4acd835e43a6309e3985216
  | 7, 36 => 0xffcec9a8ff832e9eff106978feb4c3d9fdab1baafd3a6391fd20cd60fd02ae43fd006971fcad4dc6fc0481b6fb585016fb2e1c65fa6ba36bfa0f1ad6f9db1250f985b1d3f98005c9f96331a9f94bcc4cf9357504f922f2b5f8e354ddf8c9beacf8c41582f7a9d4fef739b7a1f71a71d8f663edcbf6632e07f64997d6f61cabfaf61263f0f6057211f5d9ba41f5c1e1c3f5a6d3c3f5a58825f48973a9f46c2485f3d13dd5f38894d9f33c51d8f29a45d0f28eb6d8f21c6921f20b0b29f1d1e2bf
  | 8, 0 => 0x939c912092b8f9c09200b30091d9dc2090ad98d087a92bd087082ca083e2abb0836a7ac082ff145079868f007332d7c069d9c63068f62ed0644431b0617e63905e9753405e0a7e505bdf18305b520ed05495f9e0540acdc053e39f60513994104fe9eb404d480e804cbdecd049d6dc80490464504237fd404131c0903eb217b03d8e29103bc12b00349d3be033be0eb032e794b032b33c202f66af402d2deaa02b6199202545a1202432c68023854390238056b020de1b801b0605f01a337ca0189e042018666100158bbbb014df15e011295f0010ebc1c010c547601045c7a00c1da4c00b899dd00b084d10046e71f0037ac000018dd2c001054b40002033f
  | 8, 1 => 0x145f7d2214556bda145042191420dcfa141ef2651412badf13e3525113b04710131c22af13104e3e12d11c27127c0d19125bef45121bd8ed120851fd11cae18d11b5f32611448ad51101c41e10cf79b510adc878104df31a10409b261034e81d100581e10fb4d7900f911e6a0f2134290ef2c3240eacb4e20e99d7590e4fb8b50e4076d70e3bbc5e0e24d1280e01e1400d9f6b7d0d7fac5e0d77857f0d6516340d5cb0470d2ca1b70cffca580cfa1c960ce3a1940cd260b50cc041780cb92f6e0c3e92340c082de30bd7b74b0bb3c2ec0b7b83700b65a85a0b2eb5770b2a6ba20b172fa80b0869270ad60ace0ab9043a0a6ce5cb09b2d43709542e9109500125
  | 8, 2 => 0x1eb12ddc1eae64c41e8d7e0b1e35f3271e342a0d1e32c8bd1e0782221e049b011df4b1791dcbe20e1dc33c5f1d90ce5d1d7e0a4a1d625d581d3529e61d20df691d0749381cd98f451cd92ebb1cbcca2d1c8006ca1bbb5a841bb8e8641b8328391b3864871b33d2a81afb66c31ac888a61a9fcc221a83070a1a78dd3b1a68275a1a5a36861a2beea619f3583919c6c4dc19ac1cc91986c9dc19617c19195342a31943c710190bd6af18fc9b9018e53cdf18ddebf518ddccbc180ec86117ded4c917d98272176cee151757bc72170a03ed16e7228116db1e7416358f3816091848158010611567d7e415490910151966b914fc33ef14b9c6cf149687ca148bf6d1
  | 8, 3 => 0x2af0b6222ab77d3a2ab03c4529d4001429b4e67429a4c269298bea7129703da1295570fc28aa56f7284791a42813a7c127c86ce0275e4f8b2759b55927500a6a274ffa9b271e46cd2625bb4825f302ce25ea6f8125b927b025998c78251dd746250381c424f86f2524eed12a24ed1fbb24e1973524b037eb2478b27c24739666244f853824188f4423f3ea9723d7257f23cfd495237910ba235b4fbf234e42d22342f58f231d7619230adf9f2300b10122eca22922d0bd6922cc87d822ae0416228e34cd225ac53f223bf66b2239d34321f7581e21e7683221cbe984216ebe18211dff0c20d7c705209b60c6205e2262201dca421f995d341f87ade41f46ec6e
  | 8, 4 => 0x36a2eb1c364e2af036122288360f749936013b2335c19ef134b0a7fc34a00cf7340a3bd033fa85f133f2621c33d7e4a333bda9ef338d7836335fc52333449007333e00b932a2a9f7328b6f77321f9e9d321183ae3211652731e3fe8931d5c51331b3a4e731aa2c6f31a832a4319a664031790a4131695f9d31608b2231068c8b30fae6fb3031dda530270e30301cac022f626d3d2f4270182f2a05992f24a9ea2e61ab732e44fff12e06a5692d7eb65f2d61a0772d4211c82d21dd342d0605d62ce940be2ce5cc8a2c9d19f92c87e8562c7b3ab82c34a3f12c2ea6ad2bc7e4bb2bb00e802b9cfffe2b8df1b82b4356032b3a2f9d2b00ede02b005f242afe8f89
  | 8, 5 => 0x40c863e540b0974a4070ae34406280f64058195240233f1b4020f0203fbee4763fbe1d0e3fbb860e3f16798a3f15bd663ec41ad03eb2da7b3e7b4a083e3f48e83daf50223d885a1c3d7a20a63d5885c43d454b8c3d43d3a53d1474c83cb8da273cb865853c9c150f3c6175da3c3cbf563c369c323c1289173c0c633c3be6f4f23bd8e72a3b9177683b871b053b6c5e193b3434c13b09f49f3acd28b63a944df23a8cdfbe3a5fe96c3a5455dd3a38b3513a27b2b73a1bee393a08e3e339f6b43839e9825539e2ee9c39c1996239b7efa7399007543953f463392311f238e097ae38c5fb0b388dcca53878c85f37fb621437d8cd5637a329a037526d9b372c3fc8
  | 8, 6 => 0x4d08f93a4cbf75814c8dec6b4c58ec8d4c58b0ad4b9c8d104b505f074af321db4aad6eae4a8961ff4a7a18654a6d22344a36c10049e94c6949bfd68b49b3d4d649af714b496bcee648b8297248a9effc48a138c248685c0e4827d8a5475c30d847561d34474cb6fe4747e3be472e7e7747283cfd46d85e88468e98f1462e98eb462b12df4624868744f6d2e644e2351a44a9d8474493f36c4454d5ce4452e1484400a10a43df43f54396e01d437bd12c4368387f431eface42a55cae4279d604424029f641d2ba7241b954a341a420be41934a81418ae39e4179bcf2416b837c41557511411e2251410fe8db410dc2ff41015d3940f323c340d8975140d1e0f1
  | 8, 7 => 0x5c31bbaa5ab747e55aa291025a7e44335a5e36e45a583a115a376bf659ffe03c59dfa24f59c22dac59c099e6595b672e591d08e258dd22bd5894d29f58808de4587d84c258557965580f5fc257e926fa57db691a57daacf656e9808756743fb256661e4755fee27c55a30019555a862054f06fea54d67273546ba13c54314da953f6f41853f405c653cb4be353921846537264d15351cf4e531e003a52ec2ba852df7c06528dd2c45289589652335a2e517b26a4516d1ac9515cf4cc5147c3295111f17050faf031509dbce64f82b7604f7017184f66692a4f655e0c4f55b1994f3bf3b74ed0450c4eac42e24e5a13424e476e524df4d97a4d5761904d1e16e6
  | 8, 8 => 0x6ac452016abd5e5c6a8dd1136a81586f6a6fc41c6a27a2076a0cf10a6941c9a769371e0d6847a6f067c29c5a670c5de2669744e96669df0d665d69cb6636739165c7801a65266fab652528ee6502caa064b99d7b6462243864617ca06454f08e644bc561643d719b6409dedf63b6c334638bafba6373ede5636ca9f0633cc7f06332ef67632331bf6303779762a76eed626bced96264b51e6231f3bb6203ae7861fd8cfb61d1a337617824c86166285260fb2eb960f664b360a608e66097cf7060873a12605a55106027d20a5fd269615fb9fdae5f7d64a05edbf8195ebbab095e2a63615dd164a65dcec8c05c8d32bd5c611eb75c547b085c40c0bc5c3ff520
  | 8, 9 => 0x78dbb979787eed3e7859d3ef783b872478166bf177ffe71077dded84777c8f86777a55947777b771769b9c9b76334bb2762ca41675ee6d4775b41d867537ad5b74ec57d074ea299274b641e674b36cc274a806df74a292397469e82c743f0c277415e3527402973073dc2e14736fb840736897a97253a688721f221d72018d42719fd7cf71892d897179741c714f526b70d44f526f8de9936f3416f46ed286146e67efa96e0c18906dd1fc7e6dcb0d2d6db0ea2f6d93889c6d743f776d6be3226d29fdc26d24b0d56d1abf656cc1d2c26cbc71756cacef1a6c9eb5a46c9cd9746bddf6566baab2a46b98395b6b57cced6af849be6aeaedb26ae3be766ad32bfd
  | 8, 10 => 0x89c08607895d9589893ac78f893a5f5588c5758988abe5ba889f072c888972e98783d26c86fb144f865afeb985af0ce385480ab084fd79cf84cf08ca84cb029c84abef3184a2e5e684639289842f0dc184270551836e47d08339980b81a8ce8d819c95a7817e227c80f3754e80dde07080494b6a801d00d07fabefdb7f90ca977f8214027f2ece9d7efc41e87efbdaf17eeda17b7e54807f7dfe730f7d978a497d51b0c97d5127667d458f287d2713c87d20d78e7d10b4f17d0dde7d7ca5bef37c7bb2c47c2b5d207c05a95d7c03ef607bc867277b1cf2827aa6ecf27a9692c77a467e0479f3cd2a79d919fc797bf145793ff9c279061ea478fa598e78e924f9
  | 8, 11 => 0x9995af25995c7e07993fb8ef98d8ebcf98b3a1dd9838f0c69822655197fa38e197e25c9897383e0897188d8f96a5c512960fd34d960a7eb895d4333995c6b5d295a31e79958416ed956fbdb794fcd59894f7792d94ca98ed94c8def094882bcd93e1e2129309a8f89275bb0c927487529233ce6e92168f8a9208561491be907d916943e19161bb3c915b0a6b91341b44912dd936910f0a6290f3fe1890d52f44906cd1d1903f45248e4dd04f8e0f950e8db147608da34f8f8d7205bb8d6781c98d03fbb78cc7c5708caa81788ca11da48c8dea528be55dee8b31208a8b1896188b0ee9708aafdb068a83d4e18a5dfa538a319f478a225a3f8a05908d8a00cbd8
  | 8, 12 => 0xa720db70a6b9760fa69993e6a6763d97a670b501a63c6279a5bb5d5aa569f1a2a50e5701a4f191e9a4aa4d7ea4289655a41dea36a3c24f95a3a58a7da374ca96a36c5929a2fe22daa22a26a8a227ae5ca2197813a1a112a1a1788ecca0f68528a0d2b4e7a0a4390aa0926301a0758f3ba02c8760a002903a9fb5a3069fa6f5999f161c089e5b036b9e3d02619e0f73929dc2695f9d93f85a9d666ff29d5b89a39d40370f9d34bf6a9d000b309cfae44c9ccc07609c8e39ce9c76cc119c112d649be3c7889bac81609b7cbbd09b5afc4d9b4242899b21212f9b13d1849adfc0409ac54de19a7ced2e9a2d69a29a035dad99ffa94999f9873899b864de99b818a8
  | 8, 13 => 0xbd2c63efbd0f9ed7bce2d9c6bc873f25bc6a7a0dbbc3126abac8c868babe7ac0b9e80642b9969bbab99334c9b97fddbbb96f5902b969289ab942eb94b8f31f33b8f176f0b8e4649cb8472d5db82db93ab5d464eeb47e50d6b476c6dbb44f9fd4b4412539b3efe003b2f024d0b2c84d3db2be76c8b249daa6b21db637b1eed1ecb19ddb5fb178916db0a205ccb08dea2eb06e6befaffc86dbaff810b7afaa3173af49d023af43c322af1db489af19a873aec735f9ae9922c9ae4c096dadf24027ade15bcfadc1c528ad7f7afbad4d1b5daca85e22ac103e19ab5c56b6aa3fce94aa2d017ca9015c32a8cb6c2ca8631b4ba83a5d7fa82953faa829402da78fea8d
  | 8, 14 => 0xd1b141b7d1ab700dd175a1a3d154f218d1269f72d09d23cacf56b016cf511c5ecf3ad4e5cf043061ce234b17cd9e00d8cc9ae539cb926da4cb3e456ec99bcf93c8ab97f9c85a2fcbc85258bcc7cc73b7c7b25522c74d3fa8c710b930c6c56eabc6b6a2edc6a64b5fc6800fbec4f802ddc4f615b3c4c66b10c4abe8d1c4963d96c42bfcb4c4214646c404dde1c3e7cb06c3d095ffc34a362ac2738eeec25cb579c22b9e64c1905bbcc174a990c12647a8c089b454c054da1dc03029d0c02a8012c01a211ebfe5cb00bfb33fd6bf48148cbf351ba0bf2edc2ebeed4ca9bee42264bed74ce8bec66fd8be71a00ebdfb9810bdf73382bde201dfbdd4b347bd87fe90
  | 8, 15 => 0xee660743edb29d47ed83200decfa7975ec53250eec0f9158eb391cdaead14397ea88a74fea763147ea3a9133e9a79f97e8bb30b8e849cc8ce8160beee7b2ef8fe79cd046e74121dae6a5cd87e4de89a6e3e85e36e36225aae311e9b8e2ec0fa1e1a00835e17e6240e16ac8b6e1531603e0a62c1ce0930053e084ee8ce01f4634df63a501de944f64de41bbd0dda5b298dcce02e4dcb44a84dc6412d0dc2abc5cdc0f25badb34783ddb21a509d94ea3e4d8f342b7d84e36bed840fac4d80fe8b4d80d041cd7fc9dc4d7a911f4d76a8646d73a36a7d6ce7d0ed697600fd68c79a0d61f7effd5aeef57d5a117b3d58cdd46d5624fd3d511b8b5d279f976d1b80ec3
  | 8, 16 => 0xfec75f9ffda37936fd79f870fcd759f5fcad4dc6fca68050fc8c8970fc4a8ea8fc37445ffc00e577fbd1983afb8b5289fb60cfe1fb0a1c8ffa64f7c5fa2d26f0f957efe3f949de1cf922f2b5f76ff88df6efe800f65c08bef606c43af5c32c37f5c1e1c3f55cf908f5597891f521ac97f4babccef40d7125f191ebe5f105ea54f09f62d2eff21729efc77d4aeece37fceea04ff0ee85c37e
  | 9, 0 => 0xfd8c2e70fc4a8ea8f5c1e1c3e49264a9e0009cf6c8e7d80ac1fff3ebbdf5ef6ab81f6c9eb1eed1ecb1418643a1649e549ed41d538c85317c807e4b487c18378277cfa2d268906bd46151ff5460f664b360d99f9b5d609c7e55e7b6fb51bc40eb3939be7b29120b7428166d1d2675dec520ead852154374e0
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x20062905400c520a8018a4150031482a0062905400c520a8018a4150031482a0062905400c520a
  | 4, 0 => 0x8018a4140000002a0062905400c520a8018a4150831482a0062905400c520a8418a4150031482a0062905000c010a8018a4140031442a0062905400c520a8418a4150031482a0062905400c520a8018a4140031442a0062905400c520a8418a4150031482a0062905420c520a8018a4150031482a1062905400c520a
  | 5, 0 => 0x8018a4150031482a0062905000c810a8418a415003148280064085400c520a0020020d0831482a9084100800c0106001902140031442800628850000000a8018a4150831482800628850000000a8018a4150031482a1062905400c520a4008040a0032042800a0083400c520a8018a415003148280064085400c520a00182203901048120060100420c520ac8082400000000280080082400c520a0018a214003204280062885400c520a00000014005044040000005000c810a8418a4140000002a0062905400c520a001822038041480c006288560105208000000159420080b0062900420c520a8018a4158041481f28401010000000a
  | 5, 1 => 0x2b18209000000000a00000014003204280060081000000008018a415003148280080082400c520a000000128010080800000050000000a8018a4158041482000628850010c10900200209803148020062905610c02028018a4140030040800608808000000a00000014000000280064085620412008018a414003144280000005000c810a00000012005044040080080000c810a8018a414003044060062905001001068418a4150831482b0082903c00c520a
  | 6, 0 => 0xa4210402004144140082883801001080018a201843008098a621008000000200000003083148280000002400c520a0028020d0831482a806010152081201c028a40800000012806010160105207801804040000002b00a2902420c520ac2182402c420080b0a0710080000006a01884059420480400000020014010200000005843048058040101001051030000000a002004170082903e10c12010018020a002004160060101400c520a0018a2140040041800400828000000a400804040050440582209008000000a00282203053008030860900b108020200000005003148298220900e01052070018020a00000028000000380000002
  | 6, 1 => 0x180204004004180060880b14c4202629884020040040b0860900e01052070018a214000000280000005304412010000000c0030440728401013044120180180404000000280000005610c12018018a414c53108072020900420c520a0000001200500416006290065080202c020a410004004000060880800000018018040400404404000000500100102c020a406003044070a80101800c11010018020d0030080800000010000000a00182203843048070860900d00c0202ca9884039540080f2040101400c520a0028020d003008080080082500c0202c020a4108010080b0a80101c00c520a0000000f4030080b1262100e44c4202
  | 6, 2 => 0x2822038041480c0000005001401050018a20a0030041a006010160105203c21824038430080b0284100800801058018840400000004008008180080102000000140000002b08609008000000a84a10406c5310805804010100000004c2a804094030080a0060101000000068018a4158540080e0060101000c810a00000014c11048060062905000c01066010040400000028000000500140106001902140020040a00629055210820100000014000000298040101500c0202c2a00406000000280000005500c0202a0180405484208040000005000c0100000000080030440400800818000000a000802040050041a006010164080202
  | 6, 3 => 0x1200300412006290500140105000000130031482a0060101000c0106a0180405482048040040082800c0105000000119420080800a0880800c510a00000015482148040000005000c110180180404000000258a62100e0105204ca102402004004000080083001401030018020a000000100000005500c0202001822020000002b0262100e3002201608824020000000800a0880d00c0202caa0a4098950080000a288180100106000000070031482800600828000000a00182203804148200060880e10c12010028020b8530080c0060880e10c1201a020a407003108080000002610c1201c020a40e000000000000000a0040202
  | 6, 4 => 0xc020a4100000002a006290500000006c020a400003044068060101000c810ac21824020000001600601010000000a00000014004004160a60101800000030018020b40300808004008280100105c2a004060000000e8060101500c52000028020d48420804004008280000009000000138540080e8a801018000000a000000140000000d8a62100e00c5200c8100404c4300808000000300000002c020a40740414802808290200141101c2a804074030080800a008361500203c028a406c1104804000000530441201000000158041481c0060083420c120100100204000000280000005000c0102001802159020080a006290500100102
  | 6, 5 => 0x180201913108098040101500c020262180404004144100060083000c510500182202000000272a62100e01452038018a414005044040000005601052046010040585400810006008300140100001822038540081302621008000000ac018a4000041442300a29018000000a002802040000000400a2882e01052030020020a00000018000000500081101c020a40e0000002b2001100800c010600000012003004170082904400c520a001802070031482b12a0100604c420180188405843048040060083500c0202000000140041441000000030000000a00000015484048040000000e2105203c2182402000000040060880d00c0202
  | 6, 6 => 0xa2a00406005004180080081801401060000000400500414000000280140105400804054030080b086090080000009000000159420080b2840101000c510a0020020b4842080700a2902000c5105002002000050040c00640850000000aa01804050821480728401010000000a8018a415403008080000000000c5105000822098841480f08609008000000a00180208000000280000001800000010018a214003044068060101601052030018a214c020080a0060101400c520a00280206000000280000005000c0105a01804050031482a00629050000000a8018a4154540080c0000003400c520aa018840548404804006008280000006
  | 6, 7 => 0x20020c0031442b0262100800c0106c2980406002004140060082800c5105002022020000000800000050000000a00180205403008090020101610c1201629884040000001c0000004800c1101c2a004000030040b00a2900610c020200200206c02008080000005400c520a001902140050041b0082902000411008018a4154031080a8060101610c1201c29804000030041b1260101b044120100000008005144140000005001451050000000e0040040c008008300000002c21804040040040e00601010010510300280208000000240060880800c110100000014005004180060082800c01030000000c00000014006008061500204
  | 6, 8 => 0x3943008130082903800c5105000000120020041600629055210820140080404c02008080020082d1500203001902140000002800000028010010400000015953108080062882d14c02000018a2158430080b006290000000009c21824020000002800a2881d2108201c020a4074530080c0000005655002030000000c0000002800000050000000a000000140000002800208808000000a0000001580414812006290500100102a0180404000000298220900e054820100182202c02008098860101000c0102001822020030041a806010100000009000000120030440400000050000000a0000000a005044068a80102610c1201
  | 6, 9 => 0x1843048040060880e10c02020018a214003004140000004b00802020019021400300414000000300140105001822020010440000000048000000a0018020a0040041c00a2883300802020010020b08314828000000380145105621004040020040800a0880c20c520a000000138041480c00000040000000a60100404c5310805002010100000006000000140000000800000050000000ac2182402c02008080082881c14c0203c020a4098041480c00a0082800c5100c2980401843048072a62100e00c520060100404000000269084100e24c42010020a2060000002588601016010520400000014000000170a60100000c0105
  | 6, 10 => 0xc6004402c420080800640850000000100100204003004158a621016550820300000000003004080060081000c01060018020b48420807006290000080102000000000030440400000030000000a
  | 7, 0 => 0xca100404000384040082881800c0102002822020000002400800820480e2000000001000300418008288200000004002a0202003104080000004001001040020020400414410008288400016102001822020020040800a0081000c01000020220200000004004088080000002c281c400000084068064900000c510500000001052008000080880800000010018020a003144280000004001411010000000d050388000000002000c5105c418a400004004180000003000c410200014208000000280000003800121020000001400200408006288500000003000000140031440680629000000000a0020020600038404000000300000003
  | 7, 1 => 0x20a21000038404008008280000006c4180400000000180040081000c010482980400002144100000002800000080020a20e003044040060880800c01020018020a0000001c0060081000c51050000c2040040041000000050480220000182202000184080000004800c010a0000001400000020000000200000005000000080000002800a08808014c101000000040000000c008008200000001002002094540081000000048000e1010018a2020050040a8a601000000000a001882040041441c00010808000000a00080204003004140080082001001040020020600000018000000500000001000000120000000c00000030000000a
  | 7, 2 => 0xa2980400000000280020880800000000002c2020000001b1082901800c51020000000c005144102c07100000c11010000000a00314400008288380101101c2a804000001840800608808000a1036499040185320800002008100101101002822038530080f006290000000005629884040040040800000050000e101001822020020440400000050000000ac020a400005104040000003000c110100000010000484040000000801011010000000b4032480212841020000000a600144000000002800000048000e101000000040051441800600810008010200218202003004028a60100000000070000000200300408000000280140103
  | 7, 3 => 0x120000002800800818010010300000002c0214800000708100000004000000120042440c0000002801051040020020a0000001592641000014c102c2980401400288000060880801411010018020a0004841000400820000000a000802040043040800600810001610400000014003004080c01100001051000000000e005004130a601000000000a000000140030440400a28818000000ac2182403803148000060081b14c420200200206000000100003081000c410200188204003044040040081000c510a002802040000000c00840808000000a00000012003004082403100000000060010020400048408000b081000c0106
  | 7, 4 => 0x208204000184040060880e20c5200001002040000002800000020000000a0029a2020000001c000708080100107000000000030440400628850000210100000002000000180000003000000020000001400310407106290000000004c4a80400005004180001080e00c5200000000020053040800a00828000000a00200204000000180000002800000090000c2020000001400800820000000800188204000000280000003001001046281440145300800000000280000001001822020030041800000048008010200280204000384080080081000c11010000001400404404000108080100105000000140000002800600830000000a
  | 7, 5 => 0x2082040041040b106290000140102c020a406000000280000005514c0203c018a4018041480e026210080041101001802040000002800000030014010400188202000384040080880868c0200a018a4000051440400800810000e1010020a206000000240000005001051060000000c0003840400000053000a200002802040000002800000000000000a001822020050440400000040000e101c418a400000000180000004e14c82000000000e00000020002088080000007000000140031441400628850000000a00280200003144280062080800c41020018a21540028803008290000105104000000138031480000a088080140102
  | 7, 6 => 0xc0000001000000050014010200282203883148000000003000000060020a20e0050040d88609008000000aa28044000040041680429000000000a8000c401855008131207100001481010002c2034530080280829018000000a00212208000000240000003800c510a000000140041440c00a008100000009000000140000000c0000001800000060020020c00000028008088080140105000000020040041000828818000000a0000000e0050440400000048000000a0010020a002004080080081000c510a000000140000001000a008180000001000000140000002800000008000000ac020a40000400408000000280140102
  | 7, 7 => 0x140031442800200810014c101000000140041442200641000000000800280204000000280060081000c51010028a2080051440c008608080000004001882020041441000800800015010200024204000000280000004800c41020000000e000184040060081601052000018a20100038800000000400140106001802058041480c00a088080000006000000140000001800070808000000a000000021a300800000908100016101000000140030440400628828000000a0000000c005404040000005000000070018a2140030440400628850000000a002002040040040b086090080081101000000100000001400090808000000a
  | 7, 8 => 0x10000184080009081514c8200001802040052040400000050000000a00000014000000180000002000021020000000e1202880000000030000000aa281c40000000020000000100101101c4aa04000030041800a80800014110100182202000000280000005000c01020020a2080042040400828838000000a00000012004144200020880800c510082980400001044071062900000c010300280204000000071207100000000080021020200320428008008100140102000000140000001000600810000000600180214004104080060082000c1101002822020041440c00000050010c1010000001400000024000000480100102
  | 7, 9 => 0x2002058943080000000050014010200182202000384040082881800161010028220200000004008088080000006000242020051441000030810000000a0000000a00000018006008100000008000000120030040b0aa010200000003002022020041442000a08808000a1040028020c0030040800000050000000a000000140043040800000030000000107004400000484080000005001401040028020c0000001400000038000000a002002040030040000000040010010500200206003044040000001614c0200002002041a31480000600810000000a000000140030040800000048480e2000020020600000028000000380080105
  | 7, 10 => 0x140000001800a0880d0105200000000100040041000000010010010200082202000000298a62101001401030000000d8031480000000050000000a64180400004144100007080c14c02000d180400000000280000004038062000001c20200000020000000180140102000000140000002400a0880c140a20000182202c003880000a0880e20c52000d10a400003144031062900000c010600188204003044040060081000000070000c2020005840400600830000000a000000020000840c00000028000000a0018820400000028000000500016101002002040000001c0000001000c11010020220200400400008088080000004
  | 7, 11 => 0x2c0038800000000350105200001802000030440400a2882000c010300210209403148000001080e00c52000002c2080000001c00a08808008110100000014000000280080081624c02000000c202005144100040081640802020020020f80414800000308180148101002882040030440400000038010010600082200003004000082080e20c5200628144000000001c0007080000000070000000c000000180080880818022000000001380314800000000500000009000000140000000400000038000000a6000c400005044040000001000c4102002822020040040000800820000000ac4a804000041440c000000500100103
  | 7, 12 => 0x20220200018410000708080000001c418a40000048408000108080000009000000120050041b106290000105104002002040000001400a2881800c0102000000154502880000a288200000001c418a4000000001400000050000000a000000140000002a186010000000001000242020051441400000030000000a829924000040040800000048010510400000012000000280000001c2508203002082040050040b0005100000000020000000200314406000710000000008000802040030440400000010000e102641804010530080c0000002800000070018a2141a3008000000005001411010000000c00504404008088080080105
  | 7, 13 => 0x2882058002880000000020000000a00024204003144040062081000c4101001002040041441c00000030000000aca1004040000001800000050000000a00000014000000180000005000c510a0020021000400420006088080000009091804000050040800070808000000a00000014000000240000004801001020000001200000010006288500006101a000c4000050040800a088080081101000000140041441c00620808010510300000004000000240060880800000060008020400314414000000500000000000000110530080300a2901800c010600288204000000240042881800061010018a214000000280042880800c5101
  | 7, 14 => 0xa00244000000002800a00828000000a00188202000000080000003e0085200002022020000002800800800000000a0000000c0030041800000050000000a0020020600058404006088080000005000000140000001000400810014110100282202000000168064100000c5105000000140053040400a0081001001080028020c000000100082881801011010001c20400314404000000500100102a001c4000030440600031000000000ac60824020000840400000008000000ac2182402001044040000004001001070020a20a0010040800000050014c102000000060040040c0000004801411010000000e00000028000000380000007
  | 7, 15 => 0x2802060030440400a28808000000600000002000000280000005000000080020a2060054040800070810000000700000014000000280060085000000080000c2040040440400000030000000a00000012004004080009081000811010018a20a0000000800000050000000a00000010000084080084080800c510a0000000e004144200082882000000060028020a000000180080083001001020000000d8530080c00600850000000600004205050288000060082800c11010000000c163008000040081000c010600000002003144140000000800c51050000c2020054040800000050014c1020028220200410404006088080105108
  | 7, 16 => 0x120000001400a0082000000050020a20e0000000400628850014110107004400000000280060880800c0102c298040600000014008288200000004a28044000000002400000030000000a0018a2140000840800a2881800000060000000c0030440400a00830000000a001802041a31480000608808010510705004400002004080000005000801040000000600500418000000380006102001802060000840c0000002000c010500000004000000240000001800411010001c202005144000040081000000020028a206003044040000005000c010400000008003044040000005610c12010000c202003004080001080d1500200
  | 7, 17 => 0x2802040a00880000a0081000c01020020020800000028000508180080102000000020040040800628808000000a0020020c00000028004088180145103000822020050040b0064900000411010000000a0000002400a2882800c410200000012000000240082882000c11010000c2060000840f00a2900000c510200000000000000140000005000c4102000000140041440c0062882801001020001c2040000001800050818000000a00188205003148000000000e20c5200002802040000002800000040000210200000004000000200009081800c010500000005000288000000003000000080001c202003044040062882e00c5200
  | 7, 18 => 0x80192400000000280080081001051040001c203400388000000000800000060028020400400418000000500100102a281c400c502880000030818000210100000014000000280080083000811010000000000000028004008100100104002802040000002b0a80101800c01000000000c00304404000000400148101000802040010040800000020000000100024209883148000060082800000090018a2040030440400a28800000000700000014004044040000003000c41020028020c00404404000000180105107000000140000001800620810000000a000000140000000c00a0880838062000000000f80514800000000561500204
  | 7, 19 => 0x1882020000001c006008100100107001002040000001400a6081000061020000001380214800000000500000002002002040000000000400810000000000000004000000180000001801051040000000c0042040f1082901800c0104001882034530080c00000044000e20000280204000000268005100000c010a0020020400000014000000100000008002002040040440400090818000e101841804000050041400608808000000900000012003044060005100000c41020020020600000028008608100000009c2a00406000000041403100600c920000000006000000280000005000c51050020020f4532080312601000000000a
  | 7, 20 => 0xc018a400000084080007080800000060000000c0000840400808808000000100282202003004100060082001051080020a210000000140000005000000080028020000000020000000180012102000822060000002a0a051000000000700180204004004099264100601452030018020800018404006208160145203002802041230080000030810000000700282202000000240040082800c0102000000140000000800000038000000a0020020a0041441c00628800000000a000000140030440712601000000000a0000000a000184071a8010000000001000000018051480000a8080800000080018a21400200414002088080000006
  | 7, 21 => 0xc018a4000040040c00a00810000000600000014000000280060880800000080028a20000000014000308080040102000000140051440c0000005324c8200002802060000002400a00810014010600180204003104040060880800c010200280208003144000000002000401020020a2060030440400a08808000e10200000014003044040062885400c52000000000a0000001800000008014510100188204000000000003080800c01060010a206000084100000005000000050000000c0000002800030810015010200004200005404040020880800c110100180204005044040060081514c8200002802041202880200051000000000a
  | 7, 22 => 0xc018a40000000018000708100041101c028a400000484100000001000c5101c29804000030440400000030000000100202202004044040062081501052000018a202000000280000000d14802000028220200314428000000180080105002802040002841000030810000000aa281c4000040440400600810000000a0020a20c00000014006008180000008001802000e02880000208826300a2000000c2020020040e12841018000210200082202c932080000a00800000610400024206000000280000003604c420100000006003144280000003000c110182992400000000198a0110000080102001882040041440c000000540085200
  | 7, 23 => 0x1c2040030040c00a28828010010300000014004204040064880801051070010020a0040440400000028000000a00000014000000100000000000c1101002822020031440000000010001610407014400000000180040081600c5200000000000000000c00a088080000006c6014400005304080000004b24c82000028020b403208000020880801401020020a20e004004200060880d00c52000000001400000028000000400000007001002060050040c0062880000c5105a001c4000040041000000030000e10200024206000384040062881000c510500000010000000180000000800801020020a2060000000f0a4010000041101
  | 7, 24 => 0x40031442800000000000000100292208000184040060880d40c0200c298040185400800000000500080104000000140020040800a288300141101c028a4000000000000000010000000a0018a215853208030062900000000050000000e0000002800070810000000a0018020c0000000400000030000000ac018a4000030041000600800000000a000000140000002000000010000000a0018820400314414000000500141101000000140020440700a290200080102828144000031040800860810000000a0020a20e0050040c0000002000000030028020c0040440400a00800000210200282202003004280062081320c5200
  | 7, 25 => 0x182202003044040020880d141220000100204000000240062882800000010020a20e0050440400a2882800c0106000000020030440400a00816140e200001802040001840400000048001210200000012000000170a8010200000006000000100043040800a2880000c0102c2a00401855008100000005001051080018220200000018000000500080102c028a40000500408000708080000008c2a00401943008000040081000c1101000000020000001c00000036210520300000014000000080003081000c510a000000100030440400a2882e000e20000000012000000040082884001051080018a2141231480000000050000000a
  | 7, 26 => 0x180204000000280000003000c4102090144000040041c0080081800c11010028020a0031440000408820000000a0000000e000000180009082001411010029820385300800006288080000005001822020040041c0064085000c0102000000140020040800000010000000100000014005404040009080800c410200102202001004080060085000c1101001802040050040800000040000000a00180204000000280000005000000030000000200048404000000480101101000142080001840b000710000000002000000140001840800000028000000900000014004144040000002801001070000c2040040041c0000001800c5105
  | 7, 27 => 0x18020a0000000800a608100101101000000120000001c00a28800008010500100205853008028a801020000000a0000000a0000002800070810000000600182202000000140000005000000030018a203883148018a4010000105108000000120040440580031000000000a00000006000184040000003000021010028220200000004000000400041101000000040040041c000000500101101000000140000002400000050014110100280204002144130a80101800c110100202202005044070a80101800c01050028a20a003004080009080800c51010000000a0031440400000030000000a0000000a0050040a800710000000007
  | 7, 28 => 0x800144000051440c000000500105107001882040003840800000008000000a000000140000000800000028000000a000242060020041400828838001610200000004120088030a80100314c42010000000e0000000c0000003001001030028220200304404006288280100103000000140050440400808808000000300288202000000180000003000c010a000242020000001800000050000000100188204000000040060081001001020018020c0010040800000038000e1020d1804000030040800a208100105108000000140030440710829018000000a000000158841480c000000180000006a298040000310408006088080041100
  | 7, 29 => 0xc0988402000000240060880801451030000000a0001840800a2883001011010018020412314800000000500141101000000140005840800a0880800c51050000000b843048040000003000c11010018a214000000280020880800000090000000c003144000082883800c11010000000000000000000000500141101a29804000042440c000000500000008002002040020040800000050000000100280204000184080062081000c51050000000a000000140000003000c1101001002040000002400000028000210400024200003044040000005630852000000000c0000001b0a07100001401030018a20a0000002800400810000000a
  | 7, 30 => 0x8000000240060081000c0102002822020040040c0000002800801020000000a0031442b106290000140102002802080051440c00600810010010400200206c531080400000020000000500000002000000280003081000000090000000a003044040062882800c4102a2804400000000140000001614c02000d18040000000008006008100000009001802000030040980051000000000a00000014000000140000004800801020020a2060040040c00000028000000500182202002004080000002800000050000000400000024000000300000001002882040000001b0a60100000000060000001400200417106290000016101
  | 7, 31 => 0xc003144282c0910000000006002102080030041800000050000000a001902140a0188000040880800000080018220200200414000000180000009c420a406000000180062081000c110100000014003004080001080800000070000001400000024000000080006101000000020040440400a28800000210164980400004144200020081000c0102002882040000001c0000004e20c5200a2980400002004143460100000000056298040000404404000000100000003050044000000001400000053000a2000000000a0040040800a28820000000a0018a200000000140000003800c11010000000a000384068a8010180100103
  | 7, 32 => 0x42060031040400600810000000700102202000000140000005324c820000004202000000180060880800c11010028020400504404000000500000005000000020031441400600800000000000000000c0028800006088080145106000000140003840b106290000000005002a020545400810006008280012104c41804000040040c0001081000c0102c281c40200000014006208100000008001882040000001000000050000000900000014000000280000005314c4201001802060000001400000048010010300000008000000000000004b24c02000000000a003044040001081000000020000000a00400410000000300100103
  | 7, 33 => 0xc000000240040081514c02000010020400314400000000000006102000000121a5008000000002800c01020000c202000000100000005000061020018a214000000198a01100000000020018020c000000180060081000000020018820400018400000000500006103000000040042040c0080081514c0200000000140030040800000050000e1026499040000000018000000480000005002a02040031040400000028000e101001802040030440400a0880800000060001c202000000200000002800c41020028020c000000180080082000801020001c2040000000400050800000a101000802040041440c00010800000000a
  | 7, 34 => 0x182202003004080000004e14c02000000000c00200408006008060105203c29804000000000400a0880848022000020a206003044040082080800c51000000000a0000000000050818000000a0000c202004004100020880800c5102001002040001840800070810000000600180214003144141c0510000000006001882040010440400030810000000400082202003104059264100000000050018a2020051441400000010000000a0000000c0030440400a0880800411010001c2020020040800050818000000600102202000184040000005001011010010a2000040042000a00818000000000000004000000000080081d140e200
  | 7, 35 => 0xc2080000001800a00818004110100000014005404080000004e14c02000000000c000000200000005000000010000000c000384000000003000c110100202202000184040060082800000010018020400504404000308080000006c001c4000000002800000000000000a0000000c0030041800090810004010200004208000084080000000800c010a0010a202003044070860900800c0102000000020e0088030a07101000000020018a20a0042440c0062880800c4102000000140003840800000028000000a001822020031441424031000004110100000003853008000020081000000000001c20400000018000000000000009
  | 7, 36 => 0xc000000140040081000c0105001802040021440c0020880800c51010000000c000000080000002800811010000000d853008000000003800c5101001822020000000400000028000000700000002000184000082881800c110100000012003004000000000800000000000000c0002840c0003080800c1101c418a40000300408000000500000000c4980401803148000000001000000020000c205853008000062880800000000000000e0030040800a6081324c8200
  | 8, 0 => 0x80021440c00000050000000a000000060000001c0000002001401030002c2080000000800030800000000a00000008002144100000000800c81000000000a000000180005080000000050000000a0000000c000000280100100000000020041440c0007080000000060010020600000020000000200000006000000040000001c0000005000000060000000600000028000000300000003000000140002840c000b0818000000600000004003204000000003000000060000000a0000001c000508180002100000000020030040000a0080000000020001c2000000000c0003080000000020000000c00400410000000300000006
  | 8, 1 => 0xa002004000000003000000060000000a0000001400050800000e1000000000a000000080000005000000050000000e000000040000005000000020000000a0000000c0000005000000020000000a00300408008208100000002000000140000001800a60800000000a0000000c00000014000000400000001000000060000002800000008000000a0028a20000038404000000280000006000000120000000400640800014410200000002000384000009081000000040000000200000008000b0808000e1000000000c0000002400800818000000a0000001400000010000000080000003000000140000002800000020000000a
  | 8, 2 => 0xc200000000140000004800801000000001000000004000000280000004000000140000001800000008000e100000000060000001800a288180000003000000020051440c0000002800000020000c200000000180000000000000070000000200000008000000500000006000000140000002800000018000e1010000000200200400000000280000003000000140003840000a0081000000020028a200000000080060080000000020000000200400410000508000016100000000060030040000000008000000a000000140000000c00010800000000a00200208000000280000002000000060000000400000018006008000000002
  | 8, 3 => 0x14000284000000002000000050001c2020000001c0000001800c91000000000a000000180000001800000060000000a0000001800000038000000400000010000000040000001000000050000001400048404000108080080100000000020000001c00600818000000a0000000a000000200007080000000020020a20600320400008288180000002000000020002840c0082080800c0104000042020002840c00000050000a1000000000a00000028000708000000005002802040000002800000050000000a001922000032040000000028015010100000002000000280007080000c51000000000a0000001c00050800000000a
  | 8, 4 => 0x142000000001000400810014010000000004000000280001081000c91000000000600300400000000300000004002a0204000000180000000800000070000000a000000100000003000000010000000e000000140000005000851000000000c0000000800000008014410200000008000084000009081000021020018020000300400000108200000001000000140000000000050800000000900000002004004100000000800c5100002122060000000800000050010910300192200000000180000004000000030000001400000018000000180000007000000020000001c0000001000000080000000a0031040400000008000a100
  | 8, 5 => 0x2004004080000002800c41020001c2000000001800000018000000a0000000e000000280007081000c51000000000600000020000b0808000a1000018020000500400004288000000007000000060000000c008288180105103001882040000000800a2880000061000000000200000014000000100000005002102080003840000000008000e1020000000600000028000000100000005000242080000000800000050000a1030000000c000284000000002000061020002c20000000004000000200000001000000140000002000628800000000900000014000000180000003001451000018020000000028006008100000000
  | 8, 6 => 0x6003004000000003000000060000c2040000001800000030000000400000014000000140000003800000010000000600000014006008000000000000242040043040800000050000000200180200000000080064880000000050000001400000020000000280000001000000100054040400000020014c101000000140000000c00000010000000a00000002000000140000002000000020000001400314408000000500000006002002040000000400050800000e10100188202000284000060080000c81000000000c0000001800a0081800851030000000c000000280042881800000030028020000000008008008180016101
  | 8, 7 => 0x10a200000000080000002800c010000000002000384000000004000000020000000e000000040005080000000050001c20000000018006288080040102000000120000000c0007080800000020001c204003144000000002000c01000000000800410404000000080000005000000020010040800000008000e1020010020800008404000000080000002000000080004841000000050000000a000000140000000c000000500000009000000040000002800000040000000a0000c204000000100060080000000020000000800000004000000100000004000000140000000400030808000000a0000000c00000014000000480000006
  | 8, 8 => 0x140000001000000030000a103000000060000000c0000001800000060000000a0000000800030818000000600290200000000180009080000000050000c202000184100000005000c41020000000400304404000000300000004000000020051440c00000030000e1020000c202000000140000003800000030000000400000004000000080000005000000140043040400000050000000600000014000000080001081800c01000000c2040000000c00a008000085100000000080000001000000038000000a000000020050040800010820000000700180206000000280000005000000070000000200000014000000300140100
  | 8, 9 => 0xa000000040060081000000010000c2040000002800000028000000200200208000000140000002800000030000001400000010000000500000003001822020000002800000038000000500000014000000080000003000c51000000c202005144000000003000000050000000a0000000400000028000000500004204000000280000000800121000001c20200000018000000180000005000000020043040800a088080000008000000080050041000628808000000800210206005144000000003800000040000000800000004000000100000006000242060000001400a6080800000060018020400000028000000300000008
  | 8, 10 => 0x4000000100000005000000020000001400000000000000100000014000000240086081000000060010020600314400000000300145100000000020004840c0000003800c91000001420000000010000000100000005000142060010440400628800000000300000006000284000000005000000050000000a0000001800000018014010200000004000000140062880800000010000000a000000140000000800c110100000002000000040000003800000060001c204005004000007081000c01020000000200314400000308080000002000142000000001000a2880001501010000001400000028008088080000007
  | 8, 11 => 0x20a2000000840c0001080000000020001c2000021440000000018000000100000014000284000000000800000050000000a00000004000000480002100000000060000000c00000028000000100192200000384080060081000000060018a200002144000000005000000000000000600000004002088080000002000000140002840000000028015010200000014000000100009080000161040000c200004004100001080000c910000182202000000200000005000000020018a20000000014000000200000006000242000031440000030808000000100014200000000180000002800000010000000400008400006488000000007
  | 8, 12 => 0xc0001840400428818000000400000004000000280082880000000050021020600320400006288000000005000242060004840c0007080000c5100000000020031440000050800000a1000010a2000000001c0064080000021000000000e000000040000005001411010001c2000001840c000000100006103000000040000001c0000000800851000018a200000000180000000000000050000000a0051040400000030001210100000014000000140000000800061000028a20000200408000000180000004000142000000000c000000280000003000000080000000c0000002800000040019020000000008006288000002103
  | 8, 13 => 0x100206002004000009081800121030001c2000031440000030800000000200014208002004000000004800000080028a200000000040005080000c01020001c20000008400000000300000002002a0204000084000000002800000030000000000000014000000500000004000000040000002800400800000000100000004000384000000003000000070000000600000014000000280000005000242040000001c0000002800000080000000200320400000000380080100000000020000000400000008000e1000019020000324400000708000000001002a0202002144000080081800000080000000c00000028000908000000006
  | 8, 14 => 0x200104404000000480000006002822020031040400000010000e1010000000c0000001400a80810000000500000014000000000000003800c91000000000a0031440800000050008510000000014000000180000000800000050000000c000000040000001800000010000000e002004000020880800000060000000e0003840000000010000000200212208000000180000003000000060000000e0040040c0000000800000050018a200000000180000002800000060010a20000048410000508000000002000000080001840000000050000e100000000020000000c0003081000000030000001000000004000308080000005
  | 8, 15 => 0x180200000000040000000800c51020000000a0041440c0005081801501000000000a000000040060080000021000000000200300400000708080000000000000040000001400000050000000900000004000000140003081000000090000000c000000140000000800c51010000000a003004000000000800000040000000e0000002000208808008510000000004002004000000001000000020000000c000000000000003000c51000000000c0000001400608808000000300000004000000080007080000061010000420400028400000000080000005002002080000001000600800000610200000010000000140000001000c0102
  | 8, 16 => 0xc01000000001400000018000000100006100000000120000000800000010000000500180200000000180000002800401020001c20400018408006008000000001001002040000000800000030000210000188202000000280000000000411010000000a0042440c00070808000e10000000002003044040001080800061000000000e00000018000000180000005
  | 9, 0 => 0x20000000000000004000000000000000000000000000000000000000000000100000000000000040000001000000010000000000000000000000100000000000000060000000c00000000000000000000000000000000000001000000030000000600000010000000100000001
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
  | 2 => 3
  | 3 => 15
  | 4 => 71
  | 5 => 173
  | 6 => 229
  | 7 => 380
  | 8 => 205
  | 9 => 22
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 10
  | 4 => 32
  | 5 => 111
  | 6 => 660
  | 7 => 2352
  | 8 => 1062
  | 9 => 30
  | _ => 0
def facts : List SliceFact := [(Restriction15.dom, Restriction15.roots, Restriction15.goal, 9), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 8), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 8), (Restriction32.dom, Restriction32.roots, Restriction32.goal, 8), (Restriction33.dom, Restriction33.roots, Restriction33.goal, 8), (Restriction35.dom, Restriction35.roots, Restriction35.goal, 7), (Restriction36.dom, Restriction36.roots, Restriction36.goal, 7), (Restriction37.dom, Restriction37.roots, Restriction37.goal, 7), (Restriction38.dom, Restriction38.roots, Restriction38.goal, 7), (Restriction39.dom, Restriction39.roots, Restriction39.goal, 6), (Restriction41.dom, Restriction41.roots, Restriction41.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 272, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffffffff00000000, 32)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction32.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction33.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction35.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction36.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction37.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction38.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction39.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction41.lower⟩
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
private theorem tagChecked_264 : ∀ i, 264 ≤ i → i < 272 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 8 264 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 272 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48))) (range_split (range_split tagChecked_60 (range_split tagChecked_72 tagChecked_84)) (range_split tagChecked_96 (range_split tagChecked_108 tagChecked_120)))) (range_split (range_split (range_split tagChecked_132 (range_split tagChecked_144 tagChecked_156)) (range_split tagChecked_168 (range_split tagChecked_180 tagChecked_192))) (range_split (range_split tagChecked_204 (range_split tagChecked_216 tagChecked_228)) (range_split tagChecked_240 (range_split tagChecked_252 tagChecked_264)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 3 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 15 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 3 12 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 15 → dat.check 3 i = true := (range_split z3_0 z3_12)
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
private theorem z4_60 : ∀ i, 60 ≤ i → i < 71 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 11 60 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 71 → dat.check 4 i = true := (range_split (range_split z4_0 (range_split z4_12 z4_24)) (range_split z4_36 (range_split z4_48 z4_60)))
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
private theorem z5_168 : ∀ i, 168 ≤ i → i < 173 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 5 168 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 173 → dat.check 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split (range_split z5_36 z5_48) (range_split z5_60 z5_72))) (range_split (range_split (range_split z5_84 z5_96) (range_split z5_108 z5_120)) (range_split (range_split z5_132 z5_144) (range_split z5_156 z5_168))))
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
private theorem z6_228 : ∀ i, 228 ≤ i → i < 229 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 228 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 229 → dat.check 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48))) (range_split (range_split z6_60 z6_72) (range_split z6_84 (range_split z6_96 z6_108)))) (range_split (range_split (range_split z6_120 z6_132) (range_split z6_144 (range_split z6_156 z6_168))) (range_split (range_split z6_180 z6_192) (range_split z6_204 (range_split z6_216 z6_228)))))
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
private theorem z7_372 : ∀ i, 372 ≤ i → i < 380 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 8 372 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 380 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 z7_36)) (range_split (range_split z7_48 z7_60) (range_split z7_72 z7_84))) (range_split (range_split (range_split z7_96 z7_108) (range_split z7_120 z7_132)) (range_split (range_split z7_144 z7_156) (range_split z7_168 z7_180)))) (range_split (range_split (range_split (range_split z7_192 z7_204) (range_split z7_216 z7_228)) (range_split (range_split z7_240 z7_252) (range_split z7_264 z7_276))) (range_split (range_split (range_split z7_288 z7_300) (range_split z7_312 z7_324)) (range_split (range_split z7_336 z7_348) (range_split z7_360 z7_372)))))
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
private theorem z8_204 : ∀ i, 204 ≤ i → i < 205 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 1 204 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 205 → dat.check 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_12) (range_split z8_24 z8_36)) (range_split (range_split z8_48 z8_60) (range_split z8_72 (range_split z8_84 z8_96)))) (range_split (range_split (range_split z8_108 z8_120) (range_split z8_132 z8_144)) (range_split (range_split z8_156 z8_168) (range_split z8_180 (range_split z8_192 z8_204)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_12 : ∀ i, 12 ≤ i → i < 22 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 10 12 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 22 → dat.check 9 i = true := (range_split z9_0 z9_12)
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
def target (x : Fin 7 → Bool) : Bool := (312248725887031062880974378305352943816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [3, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [14, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115002

theorem PEqualNP.Outside.L_meta_115002 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312248725887031062880974378305352943816 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312248725887031062880974378305352943816 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312248725887031062880974378305352943816 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312248725887031062880974378305352943816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115002.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [14, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [16, 15]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
