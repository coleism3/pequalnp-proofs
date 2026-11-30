import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114888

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
def dom : Nat := 0xffff00000000000000000000
def goal : Nat := 0xeaa800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def pairs : List (Nat × Nat) := [
  (81, 83), (81, 85), (81, 89), (82, 83), (84, 85), (86, 87), (86, 94), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94),
  (80, 83), (80, 85), (80, 87), (80, 89), (80, 91), (80, 93), (80, 94), (81, 95), (82, 95), (84, 95), (86, 95), (88, 95),
  (90, 95), (92, 95), (80, 95)]
def dictW : Nat → Nat
  | 0 => 0xaaaa00000000000000000000aa0000000000000000000000a0a0000000000000000000008888000000000000000000005555000000000000000000003333000000000000000000000f0f0000000000000000000000ff00000000000000000000
  | 1 => 0xee0000000000000000000000ecec00000000000000000000e0e000000000000000000000cccc00000000000000000000cc8800000000000000000000cc0000000000000000000000c8c800000000000000000000c0c000000000000000000000
  | 2 => 0xfaf000000000000000000000fa0000000000000000000000f8f800000000000000000000f0f000000000000000000000f0a000000000000000000000f00000000000000000000000eeee00000000000000000000eecc00000000000000000000
  | 3 => 0xfff000000000000000000000ffcc00000000000000000000ffaa00000000000000000000ffa000000000000000000000ff8800000000000000000000ff0000000000000000000000fcfc00000000000000000000fafa00000000000000000000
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
  | 3, 0 => 0xd55874f51474d51674d4d874d52074e51874a3d874d5d874d35874ed1864d51c74d65074d51274d51874fc9874d52244d61854b51874dd1874
  | 4, 0 => 0x1ed51875d518702ea8c41d754628ea0d5183406a8712775461d75461ccbaa30e45d51872aeb3461d75461c4bac51875d524c3aea8c38d41aa30e9aa30e15d522c3a834c3853faa30ea0a30e04
  | 5, 0 => 0xd51874
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xf7edd583ef36da4decbbba1ad0a9f59acf432a4bcc59e3ccb83598aaa998c11c91242c4584575804811c4e6a5790c0c7415c99d13e150c4b308ae9722d9a907e10c274020525717a0458d745
  | 4, 0 => 0xface0db5e88cb5dce33d7e59cd46237ac82f3c15ba33fcdea53625dc8d4e9fe6842ccabf8261659a8064f9917314c8cd6fc2dc675e447c5856601ee03e150c4b2f1d90b32e9480c41a01b1ca075ed6f606a53734
  | 5, 0 => 0x3e150c4b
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
  ⟨dom, goal, roots, pairs, 32, 5, 96, widthAt, 1, 32, 0,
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
end Restriction1
namespace Restriction2
def dom : Nat := 0x222222220000000000000000
def goal : Nat := 0x222020000000000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction2
namespace Restriction3
def dom : Nat := 0xaaaaaaaa0000000000000000
def goal : Nat := 0xaaa8a8880000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(42255019997769383210578345984, 65, 67)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction3
namespace Restriction4
def dom : Nat := 0x333333330000000000000000
def goal : Nat := 0x222020000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(10563754999442345802644586496, 76, 77)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction4
namespace Restriction5
def dom : Nat := 0xf0f00000f0f00000000000000000
def goal : Nat := 0xe0c00000e0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(4886793063879824342769790856724480, 70, 102)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0xf0f0f0f00000000000000000
def goal : Nat := 0xe0a0e0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xff00ff000000000000000000
def goal : Nat := 0xea00e8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction7
namespace Restriction8
def dom : Nat := 0xffff0000000000000000
def goal : Nat := 0xe8880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def essential : List (Nat × Nat × Nat) := [(1137795174466405143674880, 73, 77)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xffffffff0000000000000000
def goal : Nat := 0xeaa8e8880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (65, 67), (66, 67), (69, 71), (69, 77), (69, 85), (70, 71), (70, 78), (73, 75), (73, 77), (73, 89), (74, 75), (74, 78),
  (76, 77), (76, 78), (81, 83), (81, 85), (81, 89), (82, 83), (84, 85), (86, 87), (86, 94), (88, 89), (90, 91), (90, 94),
  (92, 93), (92, 94), (64, 67), (64, 71), (64, 75), (64, 77), (64, 78), (64, 83), (64, 85), (64, 87), (64, 89), (64, 91),
  (64, 93), (64, 94), (65, 95), (66, 95), (69, 95), (70, 95), (73, 95), (74, 95), (76, 95), (81, 95), (82, 95), (84, 95),
  (86, 95), (88, 95), (90, 95), (92, 95), (64, 95)]
def dictW : Nat → Nat
  | 0 => 0xa0a0a0a00000000000000000a000a000000000000000000055ff55ff00000000000000005555555500000000000000003333333300000000000000000fff0fff00000000000000000f0f0f0f000000000000000000ff00ff0000000000000000
  | 1 => 0xf000f0000000000000000000eeeecccc0000000000000000eecceecc0000000000000000eccceccc0000000000000000cccccccc0000000000000000aaaaaaaa0000000000000000aaaa00000000000000000000aa00aa000000000000000000
  | 2 => 0xffff00000000000000000000ff00ff000000000000000000fcccfccc0000000000000000faaaf0000000000000000000f0f0f0f00000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xd5abfff92f9cedfbffff3ff3ffecd9fff9c79f071e3fffc1fc07f
  | 1 => 0x800000000e00000000000003ff7fffffff8fffdabffffe3c62
  | 2 => 0x2a540006d063100950000070e7404000000380000040000000380
  | 3 => 0x408000180180015aa00036f3188a9d0001b41fc454a8000da0c62
  | 4 => 0x70e0001f01fc0356a000f68f189060000603e00099300031c307c
  | 5 => 0xfe00003ffc000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xa9092c98c00003e71bf1adc0001928c68d06000038c0ec037
  | 1 => 0xfffe99486489e7fff4084004420000479d3dd0ee0002042902840
  | 2 => 0xffff56f6d3673ffff7ef5bf5efffffbf02df8421fffdc31611788
  | 3 => 0xffff831c81ca47fffff7fffbbdfffffdfff6ffdfffffaffda7def
  | 4 => 0xffffe39f89fe47fffebff69f7bffffffc7fff6b1ffff36b9cb97c
  | 5 => 0x1fffff83ffc210
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x2938314b38c16a5
  | 5, 0 => 0xa4e505a98145a82059c1eb5258138292350527020d4138396a5a41eb5218135a92150526b20569382d426a4e0b515a938356a60520a18169382d466
  | 6, 0 => 0xa4e0f5a98149c1435a4e0b51d8149ad41504e0b5254149c1645
  | 7, 0 => 0x149c16a5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0x5375556526cdd99a
  | 5, 0 => 0xe8c20537cf534ea7bcd05ef8b5d6bd9ab2316e3b97f205d46431d47b63e209bb603cba5c51872ff63c75a1a03b534ae4214802860188952e
  | 6, 0 => 0xba785626b37eb4c8838f5f3b618a00e92527c49a2182753b
  | 7, 0 => 0x22cfbbc8
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0x3cf95d17
  | 4, 0 => 0xd2fbe275bdb360e3b70a55ffb37eac6eab42cbb39a132b21848227236531864d5f7578634181680128f3ab3e2527c49a22cfbbc80ba622bb06227382
  | 5, 0 => 0xf697b409d0a3d9a3c807d348c5b6492cc18f8786af276a1baccf6149a16963019bd7e54a9298314091ddf8148d7ffb268d12dcb38b9428048b28b50785e7680d708c65236c6cb6f16c3f21366b3f830e6af6035e6abeda106a806c1669741de9689dfa8c671c15175ca597514db2e5074b5adc3549e3316b487b0dc445f791aa42ff2bd53775321d33cb57c131c936fa28120b952622e89f23da7e0d22cfbbc81bb0ddf117eddaa613a096b9112e82ce09dba5bd08738216032612ff0267746e
  | 6, 0 => 0xdbb087b7c5afca76b1009e93accf61499701c6439599a29c9040286e8f85ef42814d988f6e345c5169e71864689dfa8c4b5adc3541444c442f712e2822cfbbc80b28ec4a09c0c8a304b73a70
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x424c0203
  | 4, 0 => 0x30040c00000000004010200000000003044040000000800000010000000a000000020a60101c14c02000000000000000000000000080000004
  | 5, 0 => 0xc00600818000000500000006003004080000001000c81000000c200000000040060081800000050000000400000004000000080000001000000020000000c006008100000005000000020000000000400800000000500000002000000140000001000c010400000008000284000005080000000000000000a0000000400640800000000100000002000000140000000800000000000000a0000000400400810000000200004200000084000000001800c8100
  | 6, 0 => 0x1800000000000000400000000000000000000001000000060000000000000008000000200000002000000100000000000000020000000000000000000000000000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 4 => 29
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def NN : Nat → Nat
  | 4 => 2
  | 5 => 14
  | 6 => 6
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 1
  | 4 => 15
  | 5 => 48
  | 6 => 19
  | _ => 0
def facts : List SliceFact := [(Restriction0.dom, Restriction0.roots, Restriction0.goal, 6), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 5), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 5), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 21, 5, 96, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xf000f000f000f000f000f000f000f0, 4)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction0.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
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
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 21 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 9 12 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 21 → dat.tagsOK i = true := (range_split tagChecked_0 tagChecked_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 2 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_12 : ∀ i, 12 ≤ i → i < 14 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 2 12 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → dat.check 5 i = true := (range_split z5_0 z5_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 6 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → dat.check 6 i = true := z6_0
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
  · intro i hi; change i < 0 at hi; omega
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
end Restriction10
namespace Restriction11
def dom : Nat := 0x22222222000000000000000000000000
def goal : Nat := 0x22202000000000000000000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction11
namespace Restriction12
def dom : Nat := 0xaaaaaaaa000000000000000000000000
def goal : Nat := 0xaaa8a888000000000000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(181483928982245493839525477247052939264, 97, 99)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0x33333333000000000000000000000000
def goal : Nat := 0x22202000000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(45370982245561373459881369311763234816, 108, 109)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xffff000000000000000000000000
def goal : Nat := 0xe8c8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def essential : List (Nat × Nat × Nat) := [(5172014448931175958106549077934080, 101, 109)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xff00ff000000000000000000000000
def goal : Nat := 0xe800c8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction14.lower
end Restriction15
namespace Restriction16
def dom : Nat := 0xff0000000000000000000000000000
def goal : Nat := 0xe80000000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction16
namespace Restriction17
def dom : Nat := 0xffff0000000000000000000000000000
def goal : Nat := 0xeae80000000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def essential : List (Nat × Nat × Nat) := [(338953138925153547590470800371487866880, 113, 121)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xff00ff00000000000000000000000000
def goal : Nat := 0xea00e800000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction17.lower
end Restriction18
namespace Restriction19
def dom : Nat := 0xffffffff000000000000000000000000
def goal : Nat := 0xeae8e8c8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (97, 99), (98, 99), (98, 102), (100, 102), (101, 103), (101, 109), (101, 117), (105, 107), (105, 109), (105, 121), (106, 107), (106, 110),
  (108, 109), (108, 110), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121), (122, 123), (122, 126),
  (124, 125), (124, 126), (96, 99), (96, 102), (96, 103), (96, 107), (96, 109), (96, 110), (96, 115), (96, 117), (96, 118), (96, 121),
  (96, 123), (96, 125), (96, 126), (97, 127), (98, 127), (100, 127), (101, 127), (105, 127), (106, 127), (108, 127), (113, 127), (114, 127),
  (116, 127), (120, 127), (122, 127), (124, 127), (96, 127)]
def dictW : Nat → Nat
  | 0 => 0x5f5f5f5f00000000000000000000000055555555000000000000000000000000333333330000000000000000000000000f0f0f0f0000000000000000000000000a0a0a0a0000000000000000000000000303030300000000000000000000000000ff00ff0000000000000000000000000000ffff000000000000000000000000
  | 1 => 0xcccccccc000000000000000000000000aaaaaaaa000000000000000000000000aaaa8888000000000000000000000000aaaa0000000000000000000000000000aa88aa88000000000000000000000000aa00aa00000000000000000000000000a8a8a8a8000000000000000000000000a0a0a0a0000000000000000000000000
  | 2 => 0xffccffcc000000000000000000000000ff00ff00000000000000000000000000fcfcfcfc000000000000000000000000f0f0f0f0000000000000000000000000eeeecccc000000000000000000000000eecceecc000000000000000000000000ecececec000000000000000000000000cfcfcfcf000000000000000000000000
  | 3 => 0xffffcccc000000000000000000000000ffff0000000000000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x24400000e1c0c923fff0870e0638ffff83f80ff03ffffc003fff
  | 1 => 0xffdffffffffc7fecdfffff8f03b6ddfffe73e7f36d9fffce7cf87
  | 2 => 0x400000001c000200000000e0000800000000e00040000000070
  | 3 => 0x248800063060301320000070fc40800000038000040000001c000
  | 4 => 0x268800063e60312640003183e1892a00018c18ed6d9fffce7cf87
  | 5 => 0x75c8001f31fc338e0000f80fe01b6e0007bc78fc9260003183078
  | 6 => 0x1fa20007ff980cfc00003ffc000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xc9231a341800020008408000000e383d80be00000fc003dbf
  | 1 => 0x2ed77bb7478001122a50a03000054825326c00001924634683
  | 2 => 0xfffdcbab1abd9fffee185845e83fff66ea95abe7fffa251089170
  | 3 => 0xfffeadf6b364ffffeedd5af5fcffff766ad78da7fffbb016bc240
  | 4 => 0xfffffdffff76ffffff7ffddfefffffefffbdfbfffffddbef76e9f
  | 5 => 0xffffefffbbfdfffffe38f84fe83fffefffbdfbfffffe6db9cb97c
  | 6 => 0x3fffff7fffddbffffff03ffc240
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xc522b40524d3c52494
  | 4, 0 => 0x147b1696a3d895c5e9172dab49b97147ad0a0bd26e4
  | 5, 0 => 0x62d4315716a41ee6c5a8f70d8147b82050628e285716a3dc460628f3054167b9845c5a8f71d817a3dc0505a937b9418bd1e65c5e8f711b16a3dc26062ce291418b3cc45c5e8f721816a39855062cf711419b3dc450668f729418a3dcb5061ee2056d47b9846b568f731b16a3dc96c5a917b98147b9815
  | 6, 0 => 0x62d4715418b51e65c5a8f711b16ad1ee6062d47b9418a3dc15c5a8f721818bd1ee5062cf711416a3dcc5
  | 7, 0 => 0x18b51ee5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x8773e8297311a3f145e32625
  | 4, 0 => 0xc1e424c3b56235819a1b0c2c4fa2445c270cb57b075f145a
  | 5, 0 => 0xd94dfeadc805351fc5825870bcadb4f7b7caa22dae46dba6ac788e31a481230189448bee8776a7ef839889d877418129698d962d5efb586852896f6047375b6439b3d97e3697c64a353637552d23240129ea892f28159cc225b3fee41d91c7521cce78c81b93ad80165481aa09c255ce
  | 6, 0 => 0xc74cda9ebbfac6a2ae46dba6ad838d1ca9f9a2939a776a227e6d1ef765405d1a3536375519448e3f
  | 7, 0 => 0xa9f9a293
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xb8bb12a57f32dece7d44b25b488e079c2c38205c26544ed5
  | 4, 0 => 0xe944f476e4b0f5a2e3762a5ade36fe84d693484ad5ac2b04cb6236a8a9f9a2939760886e8946ea02839889d86b26be0465e7922e65405d1a47eee4df3edf445f2d40cf6528159cc219448e3f169c5b650b9c83c8059e0b3f0408e5d3
  | 5, 0 => 0x8f21de218ef43de98b22182586e12a95829395257ea2bfd17e6d1ef77dcfcbd677a2b386756609f6707cbc1f6f130b1f6e17f64f6b42386668ca47a36810a19b65405d1a61988abe5ef61cc45d791bb65d2d49c6583d0aeb53f9c152514f6c9c4d26ca224cbde4d44819bb134710d3cc4668d2ac4606cf083e385e7e3c51e631387ddcc83806906736254b2a3474910a343ed2dd2c617db62b45b24e2b37258e29437f6827e483fe2715c0a324b4abc9226cf3c320e8240a20619bf41e1a42da1e0cac051bca13d51ab31b691a59e06f19448e3f18bfd63d1679de8313261215067118e705d2ab6105aee4d7040f46a40360759a0131d07300c215f90081a6d4
  | 5, 1 => 0xfecd0aa3fb242f5dee76ae47edf972ebe57d15a6dffb6650d293014bce002f7bc74cda9ec41e3334bbfac6a2ba13c52ab764a6bfb4dd14c5b3481eb3b28c4322ad838d1cace639fbab9cd1dda9f9a293a8ec1dfaa37c9326a148882fa006dbe19e7dd8739a776a2295674e9a91b7df6f91772a4d
  | 6, 0 => 0xfecd0aa3fb242f5d91772a4d8ef43de98b22182577a2b3865d791bb64819bb133e385e7e3c51e6313474910a2b37258e226cf3c320e8240a0131d073
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x20062902414c020360080402c12048018040100b0441200
  | 4, 0 => 0x6008080040101000802030530080c0000000800c5104000000000020440000408800000000400082200001044000000000800c010500180202003044000000001800000008018a408003044000060880000c0101
  | 5, 0 => 0x8000000080000000000c5103000000020030041400000000004010100000000000000040000000000000020018020200000008000000080000004000000020031440800000028000000400000002000000000060082800811000000000a002044000000000000000000000000200000014000000080000000000000040000000c00000008000000100000002000000040000000000000020018a2080000001000000000000000300000002000000100000000800801010000000000000014000000180000001000000000031441000000010000000000000000000000100000002000000020010220000000000000000000000005
  | 5, 1 => 0x100000004000000040000000000c010400000006001044000000000000000010000000800000000000000080000000000000060000001400000008000000100000002000000000000000000c010400000000000000000000000800000020000000400000014006008080000000
  | 6, 0 => 0x4000000180000000000000060000000400000000000000400000000000000040000000000000030000000400000004000000200000002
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
def facts : List SliceFact := [(Restriction12.dom, Restriction12.roots, Restriction12.goal, 5), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 5), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 5), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 5), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 5), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 26, 5, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xff000000ff000000ff000000ff00, 8)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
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
end Restriction19
namespace Restriction20
def dom : Nat := 0xff000000000000000000
def goal : Nat := 0xe8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction20
namespace Restriction21
def dom : Nat := 0xffff0000ffff0000000000000000
def goal : Nat := 0xe8c80000e8880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (65, 67), (66, 67), (69, 71), (69, 77), (70, 71), (70, 78), (70, 102), (73, 75), (73, 77), (74, 75), (74, 78), (76, 77),
  (76, 78), (97, 99), (98, 99), (98, 102), (100, 102), (101, 103), (101, 109), (105, 107), (105, 109), (106, 107), (106, 110), (108, 109),
  (108, 110), (64, 67), (64, 71), (64, 75), (64, 77), (64, 78), (64, 99), (64, 102), (64, 103), (64, 107), (64, 109), (64, 110),
  (65, 111), (66, 111), (69, 111), (70, 111), (73, 111), (74, 111), (76, 111), (97, 111), (98, 111), (100, 111), (101, 111), (105, 111),
  (106, 111), (108, 111), (64, 111)]
def dictW : Nat → Nat
  | 0 => 0xeeee0000eeee0000000000000000ee000000ee000000000000000000e0e00000e0e00000000000000000cccc0000cccc0000000000000000aaaa0000aaaa0000000000000000888800008888000000000000000055550000555500000000000000003333000033330000000000000000
  | 1 => 0xffff000000000000000000000000ff000000ff000000000000000000f0f00000f0f00000000000000000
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
  | 4, 0 => 0xa86435a98725a95435
  | 5, 0 => 0xa98305a9843160a98415a987436a984326a984306
  | 6, 0 => 0xa98435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x31db399d
  | 4, 0 => 0xe9acf6116efc8262016da735
  | 5, 0 => 0xd68e5a1dc3f6da1c6814fe3e3e8eeffa2bf4f13726e08d91
  | 6, 0 => 0x4f534f7d
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xebbc269f75f4859b585661004f534f7d3c81b37b2a0e5ea6057adc87
  | 5, 0 => 0xf321c7e5ed34170fe66c9b7ae2a2598dd4d3e4ead428003bd1c62b1fca2e18fdc557116cc38559f8c2a5050db5569c39ad9b480ea390e62c8b4405e4884f47327ac4978c65d4abd464695bea6440b0604f534f7d4c96d8814b1681b2411c9a744018b2943403d03d2c451db01d3a7ecc1160c5bb0813eaa0
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x112e
  | 5, 0 => 0xc01250cd0d15738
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
def facts : List SliceFact := [(Restriction5.dom, Restriction5.roots, Restriction5.goal, 5), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 5), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 5), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 112, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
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
end Restriction21
namespace Restriction22
def dom : Nat := 0xffff0000ffff00000000000000000000
def goal : Nat := 0xeae80000eaa800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(340277174624079928635746076935438991360, 86, 118)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction22
namespace Restriction23
def dom : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def goal : Nat := 0xe0e0e0c0e0a0e0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(320260870308994712681591341082172456960, 69, 85)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction23
namespace Restriction24
def dom : Nat := 0xff000000ff00000000000000000000
def goal : Nat := 0xe8000000a800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction14.lower
end Restriction24
namespace Restriction25
def dom : Nat := 0xff00ff00ff00ff0000000000000000
def goal : Nat := 0xe800c800a800880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(1324035699234657129277007003501199360, 69, 85)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction24.lower)
end Restriction25
namespace Restriction26
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeae8e8c8eaa8e8880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (65, 67), (66, 67), (69, 71), (69, 77), (69, 85), (70, 71), (70, 78), (70, 102), (73, 75), (73, 77), (73, 89), (74, 75),
  (74, 78), (76, 77), (76, 78), (81, 83), (81, 85), (81, 89), (82, 83), (84, 85), (86, 87), (86, 94), (86, 118), (88, 89),
  (90, 91), (90, 94), (92, 93), (92, 94), (97, 99), (98, 99), (98, 102), (100, 102), (101, 103), (101, 109), (101, 117), (105, 107),
  (105, 109), (105, 121), (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (116, 117),
  (116, 118), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126), (64, 67), (64, 71), (64, 75), (64, 77), (64, 78), (64, 83),
  (64, 85), (64, 87), (64, 89), (64, 91), (64, 93), (64, 94), (64, 99), (64, 102), (64, 103), (64, 107), (64, 109), (64, 110),
  (64, 115), (64, 117), (64, 118), (64, 121), (64, 123), (64, 125), (64, 126), (65, 127), (66, 127), (69, 127), (70, 127), (73, 127),
  (74, 127), (76, 127), (81, 127), (82, 127), (84, 127), (86, 127), (88, 127), (90, 127), (92, 127), (97, 127), (98, 127), (100, 127),
  (101, 127), (105, 127), (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127), (64, 127)]
def dictW : Nat → Nat
  | 0 => 0x11331133113311330000000000000000111133331111333300000000000000000f5f0f5f0f5f0f5f00000000000000000f3f0f3f0f3f0f3f00000000000000000f0f0f0f0f0f0f0f00000000000000000333033303330333000000000000000000ff00ff00ff00ff00000000000000000000ffff0000ffff0000000000000000
  | 1 => 0x3300330033003300000000000000000032323232323232320000000000000000303030303030303000000000000000002222222222222222000000000000000022220000222200000000000000000000202020202020202000000000000000001f1f1f1f1f1f1f1f000000000000000013131313131313130000000000000000
  | 2 => 0x55775577557755770000000000000000555f555f555f555f0000000000000000555577775555777700000000000000005555555555555555000000000000000033333333333333330000000000000000333300003333000000000000000000003330333033303330000000000000000033223322332233220000000000000000
  | 3 => 0xa000a000a000a00000000000000000008f8f8f8f8f8f8f8f00000000000000008a8a8a8a8a8a8a8a000000000000000088888888888888880000000000000000808080808080808000000000000000005f5f5f5f5f5f5f5f00000000000000005a5a5a5a5a5a5a5a000000000000000057575757575757570000000000000000
  | 4 => 0xaa88aa88aa88aa880000000000000000aa00aa00aa00aa000000000000000000aa008800aa0088000000000000000000a8a8a8a8a8a8a8a80000000000000000a888a888a888a8880000000000000000a0a0a0a0a0a0a0a00000000000000000a0a08080a0a080800000000000000000a080a080a080a0800000000000000000
  | 5 => 0xaf0faf0faf0faf0f0000000000000000aaaaaaaaaaaaaaaa0000000000000000aaaaa888aaaaa8880000000000000000aaaa8888aaaa88880000000000000000aaaa0000aaaa00000000000000000000aaa0aaa0aaa0aaa00000000000000000aaa08880aaa088800000000000000000aaa00000aaa000000000000000000000
  | 6 => 0xcccccccccccccccc0000000000000000cccccccccc00cc000000000000000000cccccccc808080800000000000000000cccccccc000000000000000000000000cc00cc00cc00cc000000000000000000c8c8c8c8c8c8c8c80000000000000000c0c0c0c0c0c0c0c00000000000000000afafafafafafafaf0000000000000000
  | 7 => 0xe000e000e000e0000000000000000000dfdfdfdfdfdfdfdf0000000000000000dddddddddddddddd0000000000000000dd55dd55dd55dd550000000000000000d5d5d5d5d5d5d5d50000000000000000d0d0d0d0d0d0d0d00000000000000000cfcfcfcfcfcfcfcf0000000000000000cf0fcf0fcf0fcf0f0000000000000000
  | 8 => 0xecececec000000000000000000000000eccceccceccceccc0000000000000000eca0eca0eca0eca00000000000000000eaeac0c0eaeac0c00000000000000000eac0eac0eac0eac00000000000000000e0e0e0e0e0e0e0e00000000000000000e0e0c0c0e0e0c0c00000000000000000e0c0e0c0e0c0e0c00000000000000000
  | 9 => 0xeecceecc000000000000000000000000eeaacc00eeaacc000000000000000000ee00ee00ee00ee000000000000000000ee00cc00ee00cc000000000000000000ecececececececec0000000000000000ecececececa0eca00000000000000000ececececec00ec000000000000000000ececececa0a0a0a00000000000000000
  | 10 => 0xeeee0000eeee00000000000000000000eeeceeeceeeceeec0000000000000000eeeccccceeeccccc0000000000000000eee0eee0eee0eee00000000000000000eee0ccc0eee0ccc00000000000000000eecceecceecceecc0000000000000000eecceeccee00ee000000000000000000eecceeccaa00aa000000000000000000
  | 11 => 0xf000f000f000f0000000000000000000eeeeeeeeeeeeeeee0000000000000000eeeeeeeeee00ee000000000000000000eeeecccceeeecccc0000000000000000eeeecccceeaacc000000000000000000eeeeccccee00cc000000000000000000eeeeccccaaaa00000000000000000000eeeecccc000000000000000000000000
  | 12 => 0xf0f0f0f0f0a0f0800000000000000000f0f0f0f0f0a0f0000000000000000000f0f0f0f0f000f0000000000000000000f0f0f0f0a0a0a0a00000000000000000f0f0f0f0000000000000000000000000f0e0f0c0f0e0f0c00000000000000000f0c0f0c0f0c0f0c00000000000000000f0a0f0a0f0a0f0a00000000000000000
  | 13 => 0xfaaaf000faaaf0000000000000000000fa00fa00fa00fa000000000000000000fa00f800fa00f8000000000000000000f8f8f8f8f8f8f8f80000000000000000f888f888f888f8880000000000000000f5f5f5f5f5f5f5f50000000000000000f555f555f555f5550000000000000000f0f0f0f0f0f0f0f00000000000000000
  | 14 => 0xfafafafaaaaaaaaa0000000000000000fafaf8f8fafaf8f80000000000000000fafac8c8fafac8c80000000000000000fafac8c8aaaa88880000000000000000faf0f8f0faf0f8f00000000000000000faeaf0c0faeaf0c00000000000000000fac8fac8fac8fac80000000000000000faaaf888faaaf8880000000000000000
  | 15 => 0xfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcfc00fc000000000000000000fcfcfcfca8a8a8a80000000000000000fcecfcecfcecfcec0000000000000000fcccfcccfcccfccc0000000000000000fcccfccc000000000000000000000000fca8fca8fca8fca80000000000000000fafafafafafafafa0000000000000000
  | 16 => 0xff80ff80ff80ff800000000000000000ff55ff55ff55ff550000000000000000ff0fff0fff0fff0f0000000000000000ff00ff00ff00ff000000000000000000fefefcfcfefefcfc0000000000000000feeefcccfeeefccc0000000000000000feeefcccfaaaf0000000000000000000fe00fc00fe00fc000000000000000000
  | 17 => 0xffccffccff00ff000000000000000000ffccffccaa88aa880000000000000000ffaaffaaffaaffaa0000000000000000ffaaff88ffaaff880000000000000000ffaacc88ffaacc880000000000000000ffa0ffa0ffa0ffa00000000000000000ffa0ff80ffa0ff800000000000000000ff88ff88ff88ff880000000000000000
  | 18 => 0xfff0fff0faa0f0000000000000000000fff0fff0aaa0aaa00000000000000000fff0ccc0fff0ccc00000000000000000fff0ccc0aaa088800000000000000000ffeeffccffeeffcc0000000000000000ffe0ffe0ffe0ffe00000000000000000ffccffccffccffcc0000000000000000ffccffccff80ff800000000000000000
  | 19 => 0xffffccccffffcccc0000000000000000ffffccccff00cc000000000000000000ffffccccaaaa88880000000000000000ffff8888ffff88880000000000000000ffff5555ffff55550000000000000000ffff0000ffff00000000000000000000fff0fff0fff0fff00000000000000000fff0fff0ff00ff000000000000000000
  | 20 => 0xffffffffaa88aa880000000000000000ffffffffa8a8a8a80000000000000000ffffffffa0a0a0a00000000000000000ffffffff222222220000000000000000ffffffff000000000000000000000000fffffcccfffffccc0000000000000000fffff0c0fffff0c00000000000000000ffffddddffffdddd0000000000000000
  | 21 => 0xfffffffffaaaf0000000000000000000fffffffff000f0000000000000000000ffffffffeeaacc000000000000000000ffffffffee00cc000000000000000000ffffffffaaaaaaaa0000000000000000ffffffffaaaa88880000000000000000ffffffffaaaa00000000000000000000ffffffffaaa0aaa00000000000000000
  | 22 => 0xffffffffffaaff880000000000000000ffffffffffaacc880000000000000000ffffffffff00ff000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xb6cd9b3ffffff9cf9f0e70f3e0734e952bffffff0e70fe422e1c7638f1e3ffffffe0fe03f83fc07fc0fe03fffffffc003fff0007fff
  | 1 => 0xdb36ac5ffffffe73e0f3917c03bb2ed4abffffffce0cfe72219c76fb77eeffffffe7fe7c79ffcff1df7eddbffffffcffcfff38f9f1f
  | 2 => 0x20008000000000380000070000004000800000000001c00000073ff7efcfffffffffffc7fc7ff81edab568fffffff39f389c8be701
  | 3 => 0x51428500000006406701900ce0096ec5aa000000c67cfe702f9c7524c89100000018c183c604300e013204a800000001c3f1003871d
  | 4 => 0xdb76ad5ffffffe73e7f3917ce3ab405500000000ce7000322e000165ca9500000019c19fc644338e29b346a800000321f3f1c83e71d
  | 5 => 0xffbffefffffffffff8ffffff1ffff3ffd7ffffffffff03ffffe38ff7ffdffffffffff1fffffe3ffffecdfb57fffffffe3c0effc78e2
  | 6 => 0x1ffbfff7ffffffffffe3ffffff8d2d59b640000018cf9c4e3df3f0ffefffdfffffffffff8ffffffe3
  | 7 => 0x16d9b367ffffff39f3e1ce1e7c0c091024400000000e1c0801c380800000000000000000000000000
  | 8 => 0x4000800000000001c0000007000000000000000000000000000000000000000000000000000000
  | 9 => 0x4001000000000007000000e0000800200000000000e000001c000000000000000000000000000000100020000000000070000001c
  | 10 => 0x2000800000000038000007000000c00280000000000fc00001c7000000000000000000000000000000000000000000000000000000
  | 11 => 0xb6cd9b3ffffff9cf9f0e70f3e0604c812a0000000070fc400e1c74080020000000000e000001c0000100040000000001c0000038000
  | 12 => 0x208102000000018018006003000000081000000000000001c00380000102000000000000003800705b76cdbffffffce7cff73879f1f
  | 13 => 0x248952a00000018c180c6e831c449120400000003183018c0060009220000000000630603000000012440000000000c60c060000000
  | 14 => 0xfd9bf6affffffffc781dff8f1c49224c90000000c60c0231e18382db376effffffe73e7c39fbcff1db66cd9ffffffce7cf873879f03
  | 15 => 0x1ffbfff7ffffffffffe3ffffff8ff66fdabffffffff1e077fe3c717ecdfb57fffffffe3c0effc78e2
  | 16 => 0x4041800000000007000e00fc0004081800000000001c01c003f0000102000000000000003800700000204000000000000007000e0
  | 17 => 0x24a800000000018c18ec00000004912a540000003183018dd0638882840900000006006381800c0e0100244000000001c00007380e0
  | 18 => 0x24a952e00000018c18ec6e831fc495204800000031831d8c00607092a408000000063063b1800c0012540020000000c60c76000001c
  | 19 => 0x24c800000000018c1f0c000000045021400000003073000c0e600083040c00000006007c01800f8010408100000000c00c003001800
  | 20 => 0x208142800000018018006e031c04992a740000003183e18dd07f8893240c00000006307c31800f8012640080000000c60f860000700
  | 21 => 0x260158000000018f80006ef000049d2a7c0000003183fd8dd07ff892254a80000006306031ba0c711070a1e0000000c00ff03701ffc
  | 22 => 0x26890a000000018f980c60730004d1204000000031f3018c0060009a2020000000063e603001c00013440000000000c7cc060000000
  | 23 => 0x41020400000006006001800c0004ddab7e00000031f3fdcdde7ffc9bb40c000000063e7fb9800f801344ad50000000c7cc0637798e2
  | 24 => 0x493000000000063060f000000008204890000000c00c0031c183810409120000001801800638307020910220000003003070c00601c
  | 25 => 0x493204000000063060f1800c0009264080000000c60c1e3001800124c81000000018c183c600300024980020000003183078000001c
  | 26 => 0x41020400000006006001800c001fb77eddffffffff8f1fbff1e3fbf66fdabffffffff1e077fe3c7124993260000003183078c7860fc
  | 27 => 0x43020c0000000603e001807c00082840a0000000c00ce030019c010408100000001801800600300024993260000003183078c7860fc
  | 28 => 0x493264c00000063060f18f0c1f88604990000000c07c0031cf838105091600000018019c063833f02181060000000301f000c03e000
  | 29 => 0x4b74095000000633e7f20070e3a9664d98000000c67c1e31ef83f12809a200000018ce00063dc0702500040000000319c0000038000
  | 30 => 0x658b56a00000078c780dee8f1c4cb10000000000f18f0180000001868c190000001e01e387803c0e25bb36e800000319f3f9c7be7fd
  | 31 => 0x6dbb76e0000007bc78fdef8f1fcdb760c0000000f78f1fbc01e001b6e0010000001ef1e3f000000e32d5ab70000003c63c76f7478fe
  | 32 => 0x6fbb7ee0000007bff8fdefff1fccf16bd4000000f1ff01bddfe3899e28300000001e3fe03601f00030c18300000003c03c00f007800
  | 33 => 0x71c38700000007c07f01f00fe01fbb7ef5ffffffff8fe3bff1ff8bdf3e7cffffffff3ffc3fc3ff81b8e1c380000003e03f80f807f00
  | 34 => 0x72838a00000007c39801f073000e3c70e8000000f80ffc3e01fc71c70e1c0000001f01fc07c03f8038e1c380000003e03f80f807f00
  | 35 => 0x75cb8700000007cc7f0df00fe00eb90020000000f98fe180001c01cf9e3d4000001f0fff8fc1ff8eb9e1c780000003e1ff80f83ff00
  | 36 => 0x77cbdfa0000007cfff0dfefffc4e3c78f8000000f80ffc3fc1fff1d72f5e8000001f31fc37fa3ff13ae5c380000003e63f86f807f00
  | 37 => 0x79f20400000007f07ff1800c000f3e0028000000fe0ffe00001c71e20f8a0000001fc06007fc0c703c400000000003f80c000000000
  | 38 => 0xff9bfeaffffffffff81dffff1c4fc07f00000000fff0003ffe0001e7cf9f0000001fc1ffc7fc3ffe3cf9c380000003f83ff8f807f00
  | 39 => 0x7e8bfaa0000007ff980dfff31c4fd17040000000fff301be006001fa20200000001ffe603001c0003f01fc00000003ffc000fff8000
  | 40 => 0x7ffc0000000007fffffe0000000ff17fd4000000ffff01bfffe389fc0ff20000001fff8007fff0707fcdff57fffffffffc0effff8e2
  | 41 => 0x7ffc0100000007fffffe0000e00fff8008000000ffffffc0000071fff0010000001ffffff800000e3ffe04a8000003ffffff003871d
  | 42 => 0x7ffc0950000007fffffe0070e3afff8100000000ffffffc00e0001fff0200000001ffffff801c0003ffe00a0000003ffffff000071c
  | 43 => 0x7ffe0c00000007ffffff807c000fffc080000000fffffff0018001fff4280000001ffffff981cc003ffe8100000003ffffff3001800
  | 44 => 0xffff1e0000000fffffffe0ffc01fffe280000001fffffffc1cc003fffc380000003fffffff807f00
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x3249928c68d0630d1a0600000002801400a6090022c1040000000038e1c60f602f82ec05b800000000fc07c003dbf0007bef
  | 1 => 0x40020011008001200200000000010008000448000088200000000e9664a3ba3478e346c180000001b24d946bc6c318f8d13
  | 2 => 0x5402a0253048091608200000000890448422458102488600000000c9264a31a3418c34681800000008004002102000820400
  | 3 => 0x50828424226409044c100000000a905484a64d8122c986000000011208908448b0204910c00000002a4152129936048b2618
  | 4 => 0x5482a425326c09164c300000000a805404a6090122c10400000001520a9094c9b0245930c00000002a4152129936048b2618
  | 5 => 0x8d142853950994d2a1a00000001163831a59a03e993430c00000022650314a1c9653039640000000448a04294280ca6050c0
  | 6 => 0xfffffff00204100000200200048000000176bb35bddba3ef9b770c0000002ed766b7bb747df36ee180000004c8a442b52a0cae254c0
  | 7 => 0xfffffff40820420022408004411ffffffe64d3a718d1a4c65a349fffffffcc9a74e31a3498cb4693fffffff9134a9c4244931148927
  | 8 => 0xfffffff62eb57a84ab66a29565fffffffe8944ca42245c106488f3ffffffd10898484402820c801a7ffffffa051229001130410222c
  | 9 => 0xfffffff72ebd7ac6af66b2d5e5fffffffee1870c5845e81608bc23ffffffdc10e08b083402c106807ffffffb375bbd4ad5f351dab3f
  | 10 => 0xfffffff7603f02d78480b3f0821ffffffee9c7ce5a65fc166cbcf3ffffffdd18f8cb4c3682cd869a7ffffffba01f0169824059b0410
  | 11 => 0xfffffff72cb96ac6af46b0d5e17ffffffeedd7ef5af5fcd67ebcffffffffddbafdeb5ebf9acfd79ffffffffbb35f9d6bc6d359f8d37
  | 12 => 0xfffffffa1450a5805901640b281fffffff56fab7b59b27edd3679fffffffe24d1254a140e53828727ffffffbb75fbd6bd7f359faf3f
  | 13 => 0xfffffffab7d5bdacd93f6e9b3cffffffff56fa14b59b27ed816703ffffffeade1056b364f82800527ffffffd5bc002d66c9f0400080
  | 14 => 0xfffffff89344952850394e0a1c9fffffff126892a50a0729c14393ffffffeedf76f7bb74fdfb6ef3fffffffd9a6cd6e36e83ba6dd43
  | 15 => 0xfffffffc1860c7007241c40e491fffffff76fbb7bddba7efdb779fffffffeadf56f6b364fdba6cf3fffffffd4aa852d42c8cb6059c0
  | 16 => 0xffffffff9f7cf7ea7f79fe4ffd9fffffff9b6cdae72e5f39e5cbf3fffffff34d9a5ce542e73ca87a7ffffffe4db26b94393ce7072ec
  | 17 => 0xfffffffeff8007bdfbfe0800101fffffffd7febff59f6ffdd3efbffffffff979dbde45ef879cbdbe7ffffffff9bfcbffea5cfffd4f4
  | 18 => 0xfffffffefff7ffbdfbffefbf7fffffffffdffedef7bf7ffde5eff3fffffffbffc39ef7efffb03de47fffffff7fd32bdefdff45922bc
  | 19 => 0xffffffffbf8007eeff7e0800101fffffffee8ff4fafbb03eff7543fffffffc71e39f09fd07d13fa47fffffff8a3c53e12e80fa25d40
  | 20 => 0xffffffffd77eb7fb5db9ff6bbe9ffffffff7ffbffddfefffdbffbffffffffeffe39fbbfdfff13fe47fffffffdfdc33f77fbf5c22f88
  | 21 => 0xffffffffe07f07ff8481fff0821fffffffffffffffffffffffffffffffffffdffeffff76ffffeefbffffffffefbf7bfdbffcffb7ffc
  | 22 => 0xfffffffff7ffa7ffddbffffbba1ffffffffeff14fffbb7ff897703ffffffffdefc1fff76faefc2487ffffffffbc003ffeedf0400080
  | 23 => 0xfffffffc1860c7007241c40e491fffffffffffffffffffffffffffffffffffffe39ffffffff13fe47ffffffffbffdfffeedffffddf7
  | 24 => 0xfffffffcdb00073972f80800101fffffff9b6cdae72e5f39e5cbf3fffffff26d935ca1c9e73839767ffffffe2d336b88b970e39727c
  | 25 => 0xfffffffcdb66d73972f9cf2e5f9fffffff9b6cd8e72e5f39e5cb63fffffff36d831ce5cbe73039647ffffffe6d932b9cb97c45922bc
  | 26 => 0xfffffffe3ef5ff84fb67e69f6dffffffff9b6cdae72e5f39e5cbf3fffffff265831ca1c9673039647ffffffe6db36b9cb97ce7972fc
  | 27 => 0xffffffff787fc7d7f6c1f7fecb1fffffffe38f1cf84fe83e89fd23fffffffc71e39f09fd07d13fa47fffffff7ffbffdefdfff7dfbff
  | 28 => 0xffffffffdf7ef7fb7ff9ff6fff9fffffffff6ffafffedf3fffdbf3fffffffefff7ffbbfdfffb7ff7ffffffffbf7fffebfff3fbfff7f
  | 29 => 0xffffffffffbf7ffffffebbf5f7ffffffffffffffffffffffffffffffffffffdffeffff76ffffeefbfffffffffbdf9fffeedf5df8db7
  | 30 => 0xfffffffebff5ffacfb7fee9f7dffffffffd7f000f59f6fc1000203fffffff9fbdffe57ef9f9efdbffffffffffffffffffffffffffff
  | 31 => 0xfffffffefff7ffbdfbffefbf7fffffffffdffe1cf7bf7ffd81ef23fffffffbfeddfef7effaaed5dfffffffff7ffbffdefdfff7dfbff
  | 32 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ffffffffffb6c7fffffff8e3c73e13fa0fa27f48
  | 33 => 0xffffffff1e7cf7c27f61f64fed9ffffffff3af1cfd4feb3f89ff23fffffffcf3e7bf1bfd1fd37fa5ffffffff8e3c73e13fa0fa27f48
  | 34 => 0xffffffff76ffbfd7dda7f7fbaeffffffffebcfdefa6ffc3eedfdf3fffffffd79fbdf4dff87ddbfbe7fffffff9f7effe37fb3fb6ff6f
  | 35 => 0xffffffffbff8e7eeff7ffc4ff91ffffffff7f7affddfefd75abebffffffffdfbffff5fff9fdfffbfffffffffbf7fffebfff3fbfff7f
  | 36 => 0xfffffffffffffffffffffffffffffffffffbefdeff6fff3fedfff3fffffffefff7ffbbfdfffb7ff7ffffffffdffe7bf77fbfff27fec
  | 37 => 0xffffffffdf7ec7fb7ff9ff6edb1ffffffffbe7ceff6fff176cbef3ffffffff5dfadfed76e7fdaefa7fffffffeb9f1bfdaedc5db0db4
  | 38 => 0xfffffffff17f87ffd499fffa9a1ffffffffc0fe0fff0903ffe1043ffffffff7dfbdfedffe7fdbffe7fffffffefbc73fdbffcfe27fc8
  | 39 => 0xfffffffff7ffbfffddbffffbbefffffffffeff14fffbb7ff897703ffffffffdefcffff76faefc6dbfffffffff37f9fffc6d3fff8d37
  | 40 => 0xffffffffff8007fffffe0800101fffffffffffffffffffffffffffffffffffedff5fffdbe7fffb7e7ffffffffbffdfffeedffffddf7
  | 41 => 0xffffffffffbd7ffffffebad5f5fffffffffff6efffffffd576aefffffffffffe995ffffffa2c915e7fffffffffd523ffffff4cb2698
  | 42 => 0xffffffffffbf7ffffffebbf5f7fffffffffff7e7ffffffd77e36dffffffffffefc1ffffffaefc2487fffffffffdf3bffffff5db2fbc
  | 43 => 0xffffffffffffc7fffffffffedb1ffffffffffc18fffffff981cb23fffffffffffe9fffffffffeee87ffffffffffc53fffffffe25dc0
  | 44 => 0x1ffffffffffffffffffffffffffffffffffffffeffffffffffeefbfffffffffffc73fffffffe27fc8
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x9a714a367522c3
  | 3, 0 => 0xa39a794349a90784b49868522c49a684a274b268522c48e684e2e4685c5a274945f372e4ac685c274a39a6b5446852512c49a654b27484655c244b08444244966f372e4685a2b274685b2b274b091422c48f684b2c48474684b491685d2c48f68522c4685b522e4ae685c274976f372e4a39a71454a6844424468655c274847d442e49a91784a49e68522c46865522c4
  | 3, 1 => 0xa98444244685b2e2748f685c244a584754b4b09a4324484654b2c49a65522449a7136224b09f4227400685b273ab844424467372c264
  | 4, 0 => 0xb09f68522c5ab84684b2c5a39a71332259868372c2659f84654b2e5a584684b2c5b268372c265a5847537225a59f84784b58f7f685c2e5ab8468522c5a38976372e5b09a7f432e58465372c225847d685c2e5b09c68522e500b0685c274ae91685c2e59a7168362e5aa684d372c59a7f65522e56852362e2b5a3624c372e5a39a8443245a38468562c5b068522e2c5b068372c275a39a8a78465a39a7931265a38c68522c5a39a996b5e5a39f8442275
  | 4, 1 => 0x8f6f68372e5a39a84442459f9e68522e5848168372e58f68372b245847d312e2b5a3847f422c591685c5a2e5a3685f5c2759a7e68522e5ab84685c275ac91685c2e59f6865522e5a3844b422c5a39a5f541c59f8477684b59a91654b2e584685c34245a3845c41245b08442372c5a384442b245b0846c5c2e5965f372e2b584685c58245b0685c2e275ab955f372e584685d372c5b09a31262459a917836225a684685c245a984312b245b09f685e275
  | 4, 2 => 0x9f91685d2e59f8f68522e5b0847f442e58e68332e2b58f68372c2256865372b275b0685c522e5b0685c372759a84784b355b0685c261c5ad91684e2e5a384685c2356865372c265a39a91784550068362b274a3685c4c275a39184422c5b0a368522c5aa84684b2c5b18b6837265948468372e5b06857372758468524f2c5aa8468522c5a38c73372e5a684312b245b068522b1c5b09a684b27584685937245b084685c2459a653726245b06852372c5
  | 4, 3 => 0x9d8468522e5b09a4237275b0847537225b09a6852245b09a7137225a384442e245a88468552e5a39a8d7f435a3844b442e59f6852512e5a35f53372e5ab84685c245ab91684e2e5846848372c5847a68372d5b091685e2c59a6836272259a65372722568362e2b27584684b342c5ae68372b275a784685c275b0685c2b275986f68372e5a39a87784b5b09f91422e5b084312b2459f8f684b2e5847f655c2e5846852342c500a38444244b09a6c522e5
  | 4, 4 => 0xab84312b2459168655c2e5ab996f372e5a38041372e5af996f372e58e84685c2e5846f64372e5a39970372e5ab847f442e5846850372c58468634b2c5846444372e59f965f372e5a36f6837275846863522c59f9868522e59d995f372e500b068522c4846f66372e584684b472c5aa8442372c58f68372c2659d84684b2e58465372b245a384754b225a384764b2c5b084684b2c59a9168492e5
  | 5, 0 => 0xab958468372e6ab8468372b246a384685c37246a39a996b372e6ab846844372e6b09a917837226b0685c372e266a39a84685e236a391685f5c2e6b09f84684b2e6ab9184685c2e6a384684b2c226a59a84784b37600a3955f372e5a39a847f402e6a38468552e2a6a78468372b276a39f84784b226a380685c372e600a384684b2c5a38476372c226a38468372c2a6b08468372c226a39a8d7f3126600a3847537225a384312e2b246b09f84783722600a38468522c5b0a368372c266b0847568372e6a3848341372e6b09a7f68522e6
  | 5, 1 => 0xa38b6837265ab9a84312e246a3848268372e6a38476372e216a59a8768372e6ab9a844b312e6a59a844b312e6a3995f372e2c6a39a847f432e6b18b8468372e6a39a8468541c69f8468634b2e6b09a91684b2e6a384684b2e2c6a39a846b685e6aa84685e372c600a384685c275846837342c266b09a6c372e266a39a84614b2e69f846863522e6a38468522e2c6a39a796837266ab847f312e2b600b09f68522e5ab846f68372e69f84684b472e6a38468372c276af846f68372e6846863372c226a3847068372e6b09a685e37276
  | 5, 2 => 0xa3846c5c2e5a384625c372e6ab9f84684b2e6847f685c342e6a3847f5c412e6846863372c266a59f84684b2e600a388685c2e500b068372c265a384685c221c6ad84684e372e6ab9f8468522e6847f685c582e6a39a847845376ab8468372c226b09a7f312e266a58468372c226b091685c372e6a39a7168332e6a2847a68372e6b09a683726246a59f847837226a384685c2e276a393684c372e6a39a8a68462e6a39a843126246a39f8468562e6b084685c2e1c6a39f84685e276b09f68372e276a391685c4c2e6b09a6843372e6
  | 5, 3 => 0xa38473372e2c6a39f847f422e6a39a84312b246a38468372c246a384684b2b1c6a38468372e296b0847f685c2e6a39a847c312e6a68468372b246ab84684e372e6a39a84784b1b6b068372e2c266a384684b372c6a39a843722196a39a684d37246b084685e372c6a38468522b1c6a39f844b422e6a3847268372e6a39a84684b276a38c68372c266a38c68372e256a3846852372c6a3846842372c6b09f8442372e6a38968372e2c6a39a847846226a48468372e0b6a39a917833226ab9f995f372e600b068372b27500a38442372c5
  | 5, 4 => 0xa39a8479312e6a36d68372e2c6a384685c4b2e6b0a39f68522e6a39f84685e246ab9168332e2b6a3847b685c2e69f8468524f2e6a69a84312e246a39a8468561c6b09a68522e1c6a3685f372b276a384685c522e6ab8468372b276a384685c37276a3916f68372e6a3847b68372d6a384685c261c6a3846853372e6aa8468372c226846f6837342e6b09f6852372e6ab8468372c266a3847f685e2c6846837342b24600a3684d372c5b0846c372e2b6b09a68372722600a384685c24500a391684e2e5b068372e2b276b09a9142372e6
  | 5, 5 => 0xa38468372b236b09a84312e246a39a846852246846f6863372e6a39a847137226ab847f685c2e69f846852342e6b09a844b312e6846837342c226a59a8468462e600a384312b245a39a877837226a39a923f372e600a3996f372e500b091685c2e5a39a8a78371f6a88468372e286a39a9168452e6b0847f312e2b600a3847f442e5a39184685e2c6a39a5f54372e6b09168372e2c6b08468372b246b0846844372e6a39a995f5e1c6a39a88684b2e6a39f9184422e6a384685c2e246ab995f372e2b6a3995f5c372e6a39a846c522e6
  | 5, 6 => 0xa3844b312e2b6a39a8446422e6b09a7168372e6b06852372e2b6a39a847b422e6a38444372e226b09f91685e2e6aa8468372c266b068372b261c6a39a8d6843376a39a87684b2e69f84684b342e6a39a844237276
  | 6, 0 => 0xa3842e1312036a39a847168372e7a3846852372e2b700a38d683726006a39f9184685e2e7a384685c372e2c7a384685c372e06700a3995f372e006a38468372b261c7a38483685c372e7a38468372e2c03700a39a68141301600a384685c2e13600a3682e131201600a39f84681413600a39168332e00600a3847f312e2b600a3846f68372e6a39a684d372e03700a38468372e15600a38468322e00600a38b8468372e6a39a928442372e700a3958468372e600a38468372b24600a3846844372e600a384372e2c036a39a84784b3722700a3372e2b03016a38468372e2b1a700a3842e1303006a39a685f372e277
  | 6, 1 => 0xa38468372e2c157a38468372e0c0b700a39f682e13016a39a845f42372e7a38437312e2b227a39a846037312e7a39a8d7f6837267a39f91685f372e7a39a8468372e097a39a84684b312e7a39a8468392e1c7a39a847b68312e700a39a916833146a38468372e2b247a3998468372e2c7a39a8768372e227a39a844b312e227a384685c4c372e700a39a84312e246a39a84783722017a39a8a68372e1f7a39a8468372e057a39a8a847837227a39f846839372e7a384684b372e2b700a39a841413036a38468372e2a287a3847b68372e2b700a39a84372e09600a39a844b312e6a39a8468372e177a39a847f68522e7
  | 6, 2 => 0xa39a84422e136a39a846c372e267a39a847b685e2e700a38437140300600a39f8468522e6a3846861372e2b7a38c8468372e2c700a39a2e130301600a3846c372e006a39a8468372e187a39a84683a372e700a39f842e13036a39a846856372e700a38468372c226a39a84685e37277a39a846840372e700a38868372e00600a39a783722016a39a91847837227a384685c372e267a39a8468372e107a3847668372e2c700a39f84783722600a384685e1c00600a368371401006a39a8d683731267a39a8468372e237a39a8468372f2e7a39a8468322e01700a3847568372e6a39a84423f372e700a39a995f37146
  | 6, 3 => 0xa38468372e2c227a39a8468372e11700a39a846c37146a384685c372e017a39f846860372e700a39a91332e036a39a8461372e22700a39a886837146a39a8468372e0e700a38468372e06600a39b683714016a39f84683d372e700a384682b14136a39a995f372e14700a39f8d6837266a39f84684b2e22700a39f995f372e600a384685c37146a3a2847b68372e7a39a8478373322700a39a6e682e136a39a995f5e372e7a39a8468372e087a39a9184684b2e7a39a9168332e147a39a847837221f700a39f84684b2e6a39a84783722137a39f8468372e2a700a39a68322e016a39a846b68372e7a3847f685c372e7
  | 6, 4 => 0xa39a685e1c016a38468372e2b0d7a39a844b42372e7a391685f372e2b7a39a8d683726037a39a847f312e26700a3685c372e01600a36e68372e006a39a8478372e0d700a39f683714016a39184685c372e700a39a684d2e136a38468372e2b0c700a3847f312e006a39a8468372624700a384684e372e600a38442372e006a39a846c372e017a39a8468372e167a39a8d683726137a39a9168332e037a3846839372e2b7a39a995f372e13700a3372e030100600a39a8d372603600a39b843714036a39f8468372e277a39a8442372e097a39a8468372e1d7a384685f372e2c7a39a846843372e7a39a84685e1c017
  | 6, 5 => 0xa38468372e2c267a39f8468372e1a7a39a84685e37247a39a846845372e7a39a917868332e7a39a847f312e01700a3995f372e2b6a39a8868372e037a39a8442372e01700a3684d372e006a39a84685e1c037a38468372e2c217a38468372e2b2a7a384685c41372e700a39168332e2b6a384685c372e03700a39a847f3114600a39a88372e03600a38468372b276a39a8468372e02700a3842e2b1303600a39a845e1c03600a39a371403016a39a847f42372e700a39a6c372e01600a3845c372e03600a39f84371403600a38468372c266a39a8468372e07700a384685c2e1c600a384682e2c13600a3682e2b13016
  | 6, 6 => 0xa39f846852372e7a39f846842372e7a39a8468462e227a39a847837221b7a39a8d847f312e7a39a846968372e7a39a9168332e227a39a84683c372e7a39a84683b372e700a384685e372c6a3847f68372e2c7a39a846854372e700a39f6e68372e6a39a847f312e14700a39a7f312e016a39a84683727227a39a847f61372e700a39a42372e016a39a7f684d372e7a39a847c68372e7a38468372e2b277a39a918442372e700a39a84372e1e6a39a84683d312e700a39f8442372e6a39a8468372a1c7a39a9984685e1c7a3a084683d372e7a38468372e2c257a39384685c372e7a39984685c372e700a39f372e03016
  | 6, 7 => 0xa39a995f2e136a39f847f685e2e700a384681413126a39a847968372e700a39f684d372e6a39a995f372e1c7a39a8468372e047a3a1846861372e7a39a84684b2e1b7a39a84684b2e1c7a39a847837221a700a39a84682e0e6a39a8442372e037a38468372e2c017a39f8468372e24700a384372b14036a39a846838372e700a3846c372e2b6a39a6e68372e13700a39a8478371a6a39a8468522e1c7a39a8468372e207a39f84684b372e700a38868372e2b6a39f847b68372e700a39a84782213600a3847f685c2e600a38468372c14600a368372b14016a38468372b221c7a39a8468372e1e700a384681413006
  | 6, 8 => 0xa39a8868372e227a39a8468372e0a700a39a4d372e03600a39184685c2e6a39f846861372e7a39a84685f5e1c700a384783722006a384685f5c372e7a39a998442372e7a384685c372e22700a368372e2c016a3918468372e2c700a3682e130100600a39a8d6826136a39a84683e372e700a39b846814136
  | 7, 0 => 0xa39a68372e1301700a3847868372e00700a39a9984683714700a39a84372e140370000a39a372e0301600a39a8468372e1a700a39a9184372e0370000a39f84372e03600a38468372e2b26700a39a84685f2e137a39a8468372e0301800a39a845e372e03700a39a84682e2213700a39f8d8468372e7a39a84685f372e1c800a39a68372e14017a39a8468372e221b8a39a8468372e221c8a39a918468372e14800a39f8468372e1470000a39f68372e016a39a8468372e1301800a39f918468372e700a39a8468371403700a39a685e372e01700a39a84372e03017a39a9184685e372e800a39f84685e372e700a39a8468373314700a3998468372e007a39a84685f372e22800a39a84683714137
  | 7, 1 => 0xa39f998468372e7a39a8468372e1303800a39a84684b372e700a384685f372e007a39a9984685e372e800a38468372e2200700a39a847b68372e700a39a8437302e037a39a8d8468372e03800a39a84683d3714700a39a846852372e700a39a8437332e03700a39a846842372e700a3846837312e2b70000a38468372b14600a39a84372e1303700a39a8439372e037a39a8468372e1403800a39a68372e03017a39a918468372e0380000a39a6e68372e600a3847f68372e2b700a39f8468372e037a39a8d8468372e1380000a39a847f312e6a39a846837332e148a39a84685e372e03800a39a8d84372e037a39a8468372e221a80000a39a8442372e6a39a8468372e1413800a39a846a6837147
  | 7, 2 => 0xa3846837332e2b700a39a847f682e13700a38468372e2b137a39a8468372e22018a39a8a8468372e2280000a384372e2b03600a39a7868372e017a39a91847868372e800a39a846861372e700a39f847868372e7a39a84685f37312e800a39a84685f37147a39a846837312e22800a39a8468372214700a39a84682e261370000a38468372e2c60000a368372e2b016a39a998468372e1380000a384682e1300600a3918468372e2b7a39a8468372e261c80000a39a684d372e600a38468372e1c007a39a847868372e01800a39a8437312e22700a39a84682e130f7a39a84684b372e22800a39a8468372e247a39a846837332e038a39a998468372e148a39a8468372e2622800a38468372e2b017
  | 7, 3 => 0xa39a847f68372e26800a39a9184682e13700a39a8468372e0d7a39a846837332e22800a39a91685f372e70000a39f84682e13600a3847f68372e00700a39a68372e1c017a39a84685f372e138a39a8468372e221f800a39a84685e2e137a39a8468372e2213800a39a8468372e0c700a39a845f372e03700a39a84372e2203700a3998468372e2b700a39a846839372e700a39a84682e1301700a38468372e26007a39a84685f372e14800a39a68372e22017a39a918468372e22800a39f84685f372e7a39a8468372e1c01800a39f8468372e227a39a84786837332e8a39a84685f5e372e8a39a847868372e13800a38468372e2b0370000a39a8468141360000a384682e1312600a39a8468371c147
  | 7, 4 => 0xa39a846860372e700a39f8468372e26700a39a84683d372e7a39a847f68372e01800a38468372e140070000a368372e010060000a39a8d68372660000a39b84683714600a3918468372e0070000a39a995f372e600a39a8468373114700a39a84682e130d700a384685e372e00700a39a84682e1303700a39a8584372e03700a39a8468372e2a700a39a84682e130c70000a39a9168332e600a39a847f6837147a39a8468372e1c0380000a39a8468322e600a38468372e010070000a39a842e1303600a39a84372e1c03700a39a8d84682e137a39a846837312e26800a39a846837261470000a39a84783722600a3846837312e0070000a38468371400600a39a84682e141370000a39a682e13016
  | 7, 5 => 0xa39a8868372e6a39a8468372e260380000a384682e2b136a39a846837312e14800a39a6837312e0170000a39a84685e1c60000a39a683714016a39a8d847f68372e800a38468372e0300700a39a918468371470000a384685c372e60000a39f84683714600a39a8684683714700a38468372e2b1c7a39a847f68372e14800a39a7f68372e017a39a8468372e2613800a3846837332e007a39a91847f68372e800a39f847f68372e700a39a84372e2603700a38468372e13007a39a847f685e372e800a39a8468372e2770000a384372e0300600a39a9984682e137a39a846837312e01800a384685f372e2b700a39a8468371401700a38d8468372e007a39a998468372e1c800a38468372e2b227
  | 7, 6 => 0xa39a8478682e13700a39a8437312e0370000a39a843714036a39a8468372e140180000a39a846c372e600a39f8468372e017a39a8d846837312e8a39a84685e372e018
  | 8, 0 => 0xa39a84685f372e7a39a8468372e227a39a847868372e700a38468372e2b6a39a998468372e7a39a8468372e037a39a846837332e7a39a8468372e13700a39a84372e036a39a8d8468372e7a39a8468372e14700a39a68372e016a39a918468372e700a39f8468372e6a39a84685e372e7a39a8468372e017a39a846837312e700a39a846837146a39a847f68372e7a39a8468372e26700a38468372e00600a39a84682e136a39a8468372e1c7
  | 9, 0 => 0xa39a8468372e6
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xd232ce4a3f76fe00
  | 3, 0 => 0xfb970c30f8a70fa1f82431f2f31db80af1a43d87e9dbaaf3e40b12f4e3f278bce32e3afdd263697cc746c9bac62af46bc32e5277a99d602ca6a7e3eea55e4847a0df2c609d2e74b88dcdd8e88d981bf0877c1aec840b0b42810eb8327ead78207c2b4dbe72696f517121ca636f3312be6a44d74867f5161665d48f275d0115385cbd982c5c473e6456744bcd4b16c36d453c57433c92bc0d39e3cba135e25bf423a943922251e1a01d12f26008f053fd
  | 4, 0 => 0x625a1efa6237b9e1608aa16a5f4b8ead5b972cd75b42629659af49db560c630b554490f952e623f851ce439b4fbaa50f4c6803074b8736494a01e2ec49dbf9e746ec024344975b53446f6e3941229d96406fc03e400b12953d0101e33b6e49353b26fb3635f2505435eb1fac35234f1134118c123356311933302b34326541b430e245d22e698c672e5036962d5bda592d5359fd2d342813279322cb2788b27b2560e65324ff8d0124dc3ba423a9cea91e7f98961e46a5641d1ba90a171a8aec14e3551113554d90123afccc12222bd210e66e0310bc2b641056a39f0fd6b4c90e4c3ef70e34f33f0c31d1fd0924e2d406ad6401058763fd053473c20160b23f
  | 4, 1 => 0xd724c505d5f46ac3d3e0bc66d3bb99ffcf9d7f9fced1f897cb2ce3bbc9c5fcacc74199efc486673cc3561c11c0b92f32bd5c279fbc532b00b82caa5fb72c1ccdb71df2b9b3187291b2eeef38b247b888ae89be52adcd0d5dacc4c2ddacbac484ab74f676ab6cc520aa028e55a94c3e31a906a8cda8ba67c5a88e5272a7ead7cba03547369fbeed6e9f44ca609dd255719a3f8998995556d998f4376296f116209527098394a5331490884bc08fabd5328fa44a688cb1cf638cab49138720b4ba86278d587cdad9b67c74ee697c5a44fc7c18e5387b5cdd2e77ba780572e79da671ba9735717ceaa57164378e6e5dff2b6dfa69af6bdbd4c96abf095f69ff0e29
  | 4, 2 => 0xfedfe8befe20e617fc326469fc21079afa587f16f9df1ad7f745873af67f0180f42224c9f3dd517df3d82cd4eec05493ee108ccfecd8545eea4adc11ea1f92f8e7f2012ce7f14d1ae7c0ad06e722679ae40b5a01e2fb34cfe0b215c8df9e48a3de455519daaf263ad98c31fed8fbbd6a
  | 5, 0 => 0x4cbc865346eb888643a5a2fb40b6198f400344a23f5b29de3e25c58a3d34a6a83cb20fd8394524083882ac34374fdbde369c894e35f4bb4433f12b93334260b83315cc532f6e5e302e9ece362e8e36fe2dc28b1b2c676a812bf9a55a2bbb43cd2b68fc242aef1c3a2a9a16a42a64493f291536e728432745253bb951252b717a2473199c242c2a17240e78f92278b3152269e9931fbc92f51fa82dcd1de6308c1d831b1c1d03e1081a0ccdbe185bc522182716191739d90c141898e4136fa33d1140084210888362102e85410fb1151f0f1a20ab0ef429440df72c6f0d450e360a059f87066b179b0623eaaf0623c45c038ed021022940760161c37f0096f50e
  | 5, 1 => 0x9e13e7679d26f8e599d0d8e5994f34d69923ff939902145198b72fd8979efdcc96c92bfe9689af1f95f314b694e8e9aa91bed62e916646b791289f6d9059a44d8f96aed08efee5538e1dfced8c90766d8c3b5a688bff72af8831856b87f70ea5849a4ca08468ad61801dc3327f6550bc7e6f49ec792126d578564ff6774780b7762ff5b672c7ef2e71e13b717172b662714ac94870fed27c70abd71d707941f56ea543856a1bff1f69b5d3406853eaae6849a44465df56e362d486d861feaa20619f22845f2fa0435c98baa65c84cc105a6f906a59cbe0c45959727854ac62e2546fd39e5355c65351c3ee01519012205097b8f64fa981074f5f3edd4cc75d60
  | 5, 2 => 0xf31ed017f20e2e1df1ee1141f05dbca7edcff6e1ed948a41ec3216cfea7dcf75e6b2b2f9e04116ede0277176dfdff0e7defdebf0dd79ed21dd21df34dc9f62d8d8cba9b9d7fcc02dd6dde964d569ad81d55e940fd504dda5d4705c20cf4ecfaecd8c8f2acb2b4b6cc9f3ec0fc99f3c62c8445e0fc8119be9c7f3eacbc61d4f0dc398430dc30059fdc0b3ff67c05288c0bf82a48dbe000858bd59899fbb32270fb9888a6db987230eb96fd756b8b78bdeb726aea4b5413e80b5238d62b516de81b41579f5b2d7aa56b1d6e559b0dfe8daaecd485bad76bd33ab90320fa8e65092a80a5638a55e5288a37e0d7aa2c8f99ca200b7ea9ea3b0579e99f61b9e32f4e6
  | 5, 3 => 0xfedab8f3fe942523fde603affc673247fc5cde42fbac9460faa3cbd7f99b9411f8182df9f80dc176f6bfe740f5bf6792f426e205
  | 6, 0 => 0x37762e3e35c3f3cd35b974b835b3f73f3345b36432c6ceb132914f8f3205a0ed31645122315240843063c6d32df7cabc2dedb7a12bb758f42bb56ff02b2ae1b1294d6299288cc65d2833113e281db99b27ea53a2270ae71326c0a04d246aacb02426fa4c223637a8210e693b20cc848420b4c33420a2b2961fb34b3d1ec96c501ec25dec1c187af11a99a9891a2402cd18d64319183139a8175e898317295bb5164aa53b156f41261459a3de1350105d1035c7030fdc36a10f88b8b30d17c8240d02cc850c36a4f20c330e750bb93e6b0b618a1f09a7655f06da2e1a05baa2540573b2cf03b1724b03aa15f0034eb32802dd7cdc01fc56840160482b00c32ba6
  | 6, 1 => 0x6a5fb5b569481e256849172c6790c6e9654ce04463049af162f9316f6292636b61ffc77560e2558d5faa11e15eeecb3b5e792dc75e42f1575d6356a55bd3742c5a68af8d595276c3586d9ba6579cd16c56dd1adc562e462555b56edc54cf009054315dc6539843365328c42952d07ac4526bd84e526835a151356ae650e9d4084f391ba64cd145784b93e4f94a7cf7eb499b7366493615b7492639744866f3ad477327af476d10b246082ea8449f9c03448a1dc7441c0f90435de8bc42605dae41bc73ee4010257a3def0a373ddaa50f3d813faf3d62a4bb3c48cdd03bb3e7e73b96d0a03b8cd3003b2a6fdf3a9d6e1a3a75c9c2384e2397382e9f8737ff4b32
  | 6, 2 => 0xb31b60ecb30be170b248d453b12a47adacb7cdfca9e7433ca95924a1a858d4a9a6941b8ca596adbaa25048a2a174f847a15c4d629f928e129f4791109f18e8019ba8f31697a946bb9688c7389627763e9390111791a0bab49183a36d8fed28ab8e79d3318e695a138dbc4bc38cd7bac78cd3bbd087b4f541857682e084a9e9cc82ba93698231d76381c5151980f6160180c06388803121627f8332c87f23db1f7ef286617ed624787d6217857d4fed777bbf98df7ad3039978a207ac77d137d7777fdbe976876752766dc28373eb039973b428df735b21c470f05c8170adb3f07010d59a6e90392c6ddbf8496d3a724c6c95b4df6bf15e796af9d4a26ac8278a
  | 6, 3 => 0xeee29b72ec5dff9ce9ab7a9ce8e48466e8d60192e86f8abfe791f5bee1bbcd2ee13e0580e12f9f5be1240f60dff20666de1c3ca4dcd182c6dcc6e3e0dcacc0d7da1ad529d9a2f09bd8eadbebd8795f5dd7a24e98d664c40bd5368538d3ec3cdad1dc0f70d0c2b9b5cedc12f9ce9332a0cdc6998ccd8efa04ccc2a69acc4964dbcba93475cb6ebdafcb68b3fcca5e0f27ca2fed42ca2c38b7c9ba3ab6c941668cc756a4f8c67e876ec62a8fe5c385a6edc2632ef7c1ec993bc1d9af1bc0fb70debec40b9fbe86876bbe03fa7cbceb3f25bccc6d5dbc656c28bc1318acbb0a8687babf2fc1ba2f0d5bb9ac14b4b9a468b3b858c2e1b71dae71b674b413b3ed07c8
  | 6, 4 => 0xfe5ee680fce34b13fb838087fb545676fa45a0a3f9e8033df90979f8f6b0a29cf57808b6f51ef9d8f4c3eea5f2a2d362f27a20e0f1dd428af191d1e3f05ca61c
  | 7, 0 => 0x48e978d5481559b745eef3ef45e6138644af0f6d44546ac242947e27412f39fe3dab42943c8566e03c61a32c3c3222713c272c663b4a914f3ab7b0993765cbc937182ba53567ee8d3555046d3333e92a331b9dae324f0dde318dacc330d5e2a52ecac6282d5ee5462d53435b2cfbb4a62c6f002a2b779e7828928e9e289126b3287fa47e2751fe082680147a24b8609f24a5767f23c4502722845b3c20de1ed51f3fdee51d9f53431d62988e1ca3b56d1c0daa7f1a4e35b1172c429015d2395415a8fff1159a99cc13b11e11120ae1aa11f7f78a108d389f0fd6dc470f2448680dbd8e220cb30aa00b9c72df09f63678071b3f2105aa24fd02888618024ee879
  | 7, 1 => 0xa57d62bba450c82ca3f9d106a2e7c236a2be0fa4a2aa8bc5a01f44f29ffed2bc9fad14529ee334009e70225d9e1b6b8e9d8792829bd2e6539a413d8f97d9ede995231b678e7f77908d1015f98cffa9288b5b16448939fb018925675e880c66dd8793be9a85e5557c84eafdf68118fed4807e21d78041276a7ccd4dae79ce16b77875189077d884af73a8c1e87368aa65720b91176fce93e96e58a98a6c378e476afe0f5a6a9151e0674ee3b966bc030365bd3af5652a5a3f64c955b661b505b260e86c9e5f7125c95f6b37ed5ec7515b5e564503598e704958f8273a56663dab550dad075277a5cc4e99a3f24d7f52974ce1b05f4cc3ba9f49b2888b48f600bf
  | 7, 2 => 0xf5b4367df3ac76b4f19b00d9f0345e05f02173e5efabaa76ef8e932fef7c2e9bee4e58ebed6d77ecec7449d5ebc73b85eb615924eb27f026e738da94e725f074e6d716c5e6454fa4e504d531e35e98cae2fce8c6e178f8fcdf242f62de946700dd9ecafddd6364bad82f0806d815dc72d79c2750d70ee1d9d6f05407d68433aed6054efbd04f69d1cfa739f2cf338495cecb8dd2ceb8a3b2ce1bc55ccc9b28eecc97886fcb211e44c9f0b7e0c7bb4e34c6b6e2a0c60798a8c4e75b56c3244705c1490fb0c10f8ab3c0f5346fbf9487f5bf594caeb6c637d3b5580abaaee4fa07aec82196ae78e62cade60576ad013c87a91ac863a887e7ada684cd8fa671e36f
  | 7, 3 => 0xff0b3dc5ff079b30fe74ba7afddfcd75fb6aea3efa058babf877b20cf5cb2243
  | 8, 0 => 0xf9ddd615f84c2d51db49c097cdd983abb9a1e78ca2461b7a9a3d12339570bb8b91968d8c8b06a46882c3506182b06641808f4afe7ee90e977aaea52f6abdfa625d128af25c7faa3c541707814107d8883ba9babf1362fa7c0cefe9c9
  | 9, 0 => 0xefa17d4e
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 2, 0 => 0xd263697cbb28c57b
  | 3, 0 => 0xf5544e2eee5b2db6ed42a345ea4963e0e7f14d1acc70164bc78acd23c16925bfc0d66526bdc17cc8b745f324b65c5363ab460f3da88e5272956724fe8fb1d64b8cab49137e5407466de9462268c8c4d36070caaf5b8fcee554509ddc48ae2856432e1f7b405e3b60364aeb7e2d78fd142086cb1a194c3af614e35511
  | 4, 0 => 0x707941f57010b7576f396f676ea543856d39966f6c7294d56bdc5e146850da456752f3e463fe7a246122791c5b9e14d55b6e986c58c749135896ff9455a325e954a059aa53d9d08253313be151ce289b5177d07e50cbb33b48c47781481d1c2a47f4f5f1440a0b6e4297c3dd3fecd9863dd283f53a545ed439806a973957a8543928858234a721ba3315cc5331dbd25b30e39e082e02b4342d8afbdb2b68fc242852890226964aa725b3a3df253857f721685c9c1ac557f119de2420176eeb2217486447173ce40815ff601612882c230fb1151f0f9d87010eb90a220d03dca50c6d271609e6d3400623c45c05cd1c900507fdb104e0d4c90324b68f03245102
  | 4, 1 => 0xfec237a0fcf0e932f9d4026df5a3cd17ef5329bcebd3ed4feb6ff28eeaa9ca7ae8c5553de6ca83e1e66d5f4ce0277176dd21df34d9bd6ee7d5ac6fbccffee13bcc835d9ec9b90893c8b1c520c562f4b9c3b1360ac1cbb650c1a104d6c1775a57b9e2eea8b9d07c75b97b5755b7d87fbab699b7d9b43e5f29b363501cb287ee03adca24daac9c42f0a9cce1ada6a11a60a5d122c1a55e5288a200b7ea9b9bf70a9ab9ea4f94e86cfe943512328f31b93d89856a3d8627cf9f860995dc82cac80c82be14df819b18808010908a7eacaa1c7ea8fb457cf96d457cb003cb7941660f78564ff6774780b7762ff5b67437cc367402f37d7384996070a999a7
  | 5, 0 => 0x1f14c4eb1edec7481e3beb741db519621c753b4c1b7128301b49c9b61ab52d751a7419591a67db401964f0a2189196a3188829a4183ae06a173e1537173cb8b816f22346166b8fb91615560b151eed5713f397db13e0c98813a385d113769045133749711224463f113d1fbf103e87c60f93f7210e69d7b90e1163820dd3b8060d3fdc920c29742a0c009d300bbcd5d20ae45adb0a2918cc09f75cc909afa4d5098dd9c7087a4007085aafc1080b14870805f2f707e44790078e78da0676421d063f45570639ec64057a9acd0573b2cf04c9ca4b042c772a038bf28602e8f0f30254a898017eb81b01570a18014c6a880142a16b00cc6cae00b64c290073ad96
  | 5, 1 => 0x3b3c9cf63ab7cdda3aa2d27d39e225b639c96eda399c39a639565073391f6aa13900d63038c46a0b37c676a63786188e36851e2335c2f0fe354d022e34ca1a74348b717633231317331b9dae316cd512312b0965306b7a69304945ac2ecac6282e2179842cabaa592c6310772bef21c32b9d92af2b8629b32b779e782b088aed2a73b01329242cfd290b407a28fd9d3528e82c8f285fdca72833113e2815bb7427e966fa27d7d36126f4f69826354d222633592125add213252c680924e3b4ee24cbf53b228031ae226995612236390f21927c792122868c211bb263211266312109005320b1716620ab8fe520a2b296205a3ebf2053df7f1f7fc90c1f767e8a
  | 5, 2 => 0x5d55d32a5cebb2c85c78e5655bf84f8c5b7a83dd5b19e93e5b14a7c25ac88c405a773ac85a49a78d5993350b598e70495938231f59198de05916c7fc58b6513c58a20dd75886d616587c6c8d578a1f9657776e905746678d57069adf56fb899b56b2d7a6565a611256400d5b55ffdb2d53f0339b53ea4c815328c42952f6983f52870ff14f65bb8b4f14bd144d8b9f844cf9867c4befc80a4b97b6ac4b53307b4b15dd664a02908049e05a31499b7366493f453c4890c4b5461a3e55457f59b4449cfba9443e156c441c0f9042dabb2541ac54b6418a6e5a402f4dc03fbcb9303f7037543f6a41f43eda52f13d7c70e63cbc23493c85588f3c00cc2e3bbd365b
  | 5, 3 => 0x888caeba87ddde9987b4f541876bc54086df83a486b1447885b98aed84fbc7c684728f0283de2871836ea8c582b21883815ec1468076106f80636f8b7fc2ee307f3818a67e7c58397e3852d67d9670757d7a58127d25036d7c6a96a07c3994047ba32a727b88ad327aafdeed7a1ec5a979a3429c76c848757682e04375b257c0758f6c0b755b5aed753b403e73002c78727ac673720b6bd06d4b1b4d6cec63196bdc0cf66bca380c69b0a39069152ad767f6d49d675bbd19671cfb60659864f164f9d26064f020ff64b63b6c64a274a464766897630212786235328561c390ed61bf32da61b505b26063e417602ad1c4600b86435f4830795f2efcda5f1c1e1c
  | 5, 4 => 0xa9d4090ea967afdca95abffba8fb2f97a8df85a1a8aa0dd0a85145bda842b8aba7158c4aa6fd128ea68a46aca66d6c89a64815b4a54ad626a52f2612a2f35a0fa2929e62a25b782fa0de4e8ca0dd8f46a09198449ef21db79ee647769ee644da9e6ec4019e607fed9e3877089deaf9df9d8b26dc9ce0d16c9c9b80679c85f0e09b815b399a82513a9a590c529a17fc65998f5470995c1d6398b7b9239838ab4697bc8930974c263e9734a4ea9688c73895e4ae9195ad7f0b9549e45494d8f2eb94c1e7c1944d1dea937e6231937ddfab917bf3168dc7ae708d6be6a98cfc92fa8cd7bac78c7d74958c141fdc8c03f3548b8bb0d18b6ca4fb8ab27b878aa2ab1e
  | 5, 5 => 0xcaf73a1fcaee91e3ca461697c9f65d0fc94a6b56c88fd546c82ece36c6b849e4c67e876ec5878142c560f5cec52f7355c4657c15c4039a03c3f63a23c3ed3e70c2fdb90ec2be03f9c159dc4ec10f8ab3c038796fbfba1882bf594caebe8d4483bde2573abdae55d2bd26f7bebc7ee2bdbc09fa79bad55b33babf2fc1ba76a638b9f6ec12b88dc583b813548fb77bff20b77aa287b71f49d2b653625ab635e8b2b616dacdb4808110b3ec311fb3cb1673b3886661b313f5b6b3032aaeb29d5047b2879eeeb23b1c3fb1c6146cb1b0810bb1a589f0afea43dfaf067f6daeabe96fad013c87acf57d32ac5fb1d9ac3e08c8ac329038aaa59f23aa79be47a9d4c854
  | 5, 6 => 0xec005111eb1e7656eb0a0bffea21bb91e9e1ba09e99aca84e99180f6e97c90c1e8d60192e84c5f67e821ad6de7fe843ae7d88a00e7b645e8e6193b6fe47e01d7e208663ce205abb0e13a434ae129fef0e11ba63fe0fa3bc3e091be64e06c682ae02e70a4df7b6e2bdef15f6ddedf7139dedea1dbded90d61de929da7de319959dc8343a8dbdcd45ddb45726edae4c700d9e5324cd9a2f09bd99eac0fd977a709d7c9ab6ad611c1d1d5f33fdad54b4d29d3ec3cdad3be1a3dd3a95e7fd382823ed32d2d4fd21dbbacd0a9b55ad055639fcf98e0b7cf95bf33cf8d4e3fcedc12f9ce1bc55ccde22d24cd9bc68ccd64ab42ccfd1947cc257083cba1f8adcb211e44
  | 5, 7 => 0xfff9fa0eff476d2dff0ef1effec9ad10fcff52f6fcf3065ffce5abddfc7abda1fc61de5ffc391166fb6aea3efb545676fb2296fdfaefe51df9a04fa1f96a335bf85b67e3f83db6c5f8140511f7b60e33f7aea398f7629946f6daff26f6955e1af65d45d7f5b4367df5ade2d0f4046482f3ab78c9f2dea15bf2a4b422f2870304f2504acef0e5b851f0d6ff64f08c9119f07fc240efba35b1efabaa76efa17d4eef3269c3ef15acacee4f4b40ee297b0fee1141b0edce7d14ec82d510ec7e76fdec7449d5
  | 6, 0 => 0x8a83d9f0898015908587e9d07f97d3707eb67dc078443ef0764ed7a0743d0f8073506f30695f9410658477c0653b790063cc00b06122f7a0602494505a74305059bf561058c3a3d057a9acd05683e220525ae2e0505368a04efa4730499a0cb0492cd780451e3fa044ba91b044729d3042a052e04159a4103fbc07e03b0073f037f10070366f69a03657ea20344dad503446db802eca7fe02c83e0002a14e49024f6bbe023461cd02221e86021cb8f4021710120201db5601f9f6e901da774301b9732901b7875001b20c3e015df4c4012a5175011c8f1e010d67a30100fcce00f4022300bd035300bb50bc00b2c00f00a50f870068edb600658076003ede22
  | 6, 1 => 0x1141523510f149fb10ee6c1010d1b17e10bfa7e810537821104e43080fe19c5c0fcb141f0fca10ce0fca03b50fb6f3940fb2a5a30fb06cdf0f9eb62d0f6f80260f52e3140f48b5ec0f18eea40ec8c9fe0e8bbc980e470a770e2b5e570dcabd7f0dad0fda0d94b2c30d8b24590d8553f30d78a3690d6d19730d47c3390d30742d0d27f5490d087d160cfe75040cfe4fee0cefe9c90cee2efb0cd22b980cbfdcba0c8fad9d0c6f9b060c509a970c35e2aa0c24a5540c1a782c0bc5e6020bb400980bb06eac0b448a640b2cc11d0aea6c9f0a7fb2cd0a5890e509e0676e09c2b65009be317109afa4d50963fd0e093876ce0911dc9c08f9469c08f45c5708cc8e34
  | 6, 2 => 0x1b0bbbf91adbeb3a1acb67bc1ac37dde1ab8937c1a724a2b1a5f32c31a5702121a2361861989d5b21975b3ab196e94541913aa2519068ffe18e51f8d18be02f318b956b918af6f321874797b181df2c0178c09c21760e909175a6f761742b563171fe1c1170cbe1416d1704b16caa963167625931672fdb9163f65511625f2bd15e0831915c7c15515b4c4781557099615422d3315237bf0150171e814f8882514c78680146cadc5143182cf141216fc1411835013e1266e137185b71362fa7c134a8ba91313e6e61302a2f812e3efbb12d11d9e12c495b41296ba6b1265375212619a2c12548abc12411aa3121ee454120ae1aa118391361167d7891153a40b
  | 6, 3 => 0x23495a222314c54023149c34230c3abe22f24b1822df86fa22d7cad322d3fbfe22acebbb228fa4c7226cccbc224ce892223c041b2208dd1a2202410821da884b2155521f20e7a94a20b8077c2088bae1207a319f204e441b2008a2911ffa8ae81fef08291fd954e61fbf4c651f96630d1f92bb431f71a9041f49f6091f337f531f2f240c1f2c676c1ee8c9e61edec84e1ed455e31ec3e0f71eb6bffc1eb469dd1eabf5b01e67cb1d1e4521571e2f2bea1e267ec71e1df6291e141f1d1e0075931dea92651db25a731d8712331d60466a1d4950221d3f3b8b1d2d31c21d0927171cedd7051cb066de1c9986601c7388171b5c773a1b322cfe1b2731ec1b1b9b93
  | 6, 4 => 0x2ccf23cb2cca5a522c9ee6952c5579ab2c37799c2c23764b2bbc0ac72b9529062b9022912b81cba02b8011492b79616e2b779e782b4fcd662b1e96302ac3897d2a8195762a8162e22a72fcbd2a2a62032a160ba429f6b7b929bd663e298ced6c294654cc28d4fb4328aeadc028a26e3a2894f121287807f2284a38222825de5b281bb1332805a56d28049b9b2801e607279c3c34277694e82744e0242722518d26bb95dc26270dfc25f727a825b13a69258514e625801546257800e22553f33c2542ed862533b65c2511b18b24ff982724e8dab024cdfa8e24cd017724b84cd424919d1c244eebaa244e31f623f666e023f479da23c45027238eda87237f80f3
  | 6, 5 => 0x35559b16352fd18434e9d91534e9831034d92c3934cbdeff34b005da349b079d34882287347c6b08346c6ebf3445ef7a34452e8a34247e9634224e7b33cf01fb33c8c9a03341624f33280f7b33254bcf330c95d932eb96d632eb1a433254b0b1320bd2d03201f8bf31a66a4c318dacc33155ae273146d121313b1c9a31322628313211a43129435830e939a230e60d7030c358f230bb868a30b06ed230adf4883075a1f0306799ae3064998a30413ffd301224d92feeed762fd1b8d42f112bb82f0ad3f42eda5fc92ebbea4a2eb6289e2e8f538f2e81bb092e71b8c52dad1cd62d7fdc0d2d79ceb42d62b9642d6033652d3466822d2fb5f02d1d18742d10908a
  | 6, 6 => 0x3ed514c13ebed30e3ea52f353e9b0a163e7dbc1f3e66655e3e5b36a33e30a9e43e2b695f3df8562d3db587fe3d83dec73d57f6753d1630c03d0e5d0c3d0507993cf1ab6d3cc0666d3c81d4413c79e1983c6f52303c6c1cbf3c61a32c3c31598e3c272c663bc64db13bb845fa3ba9babf3b6ff4593b51cf553a7bc5893a7091523a4921403a3f5b5a3a202f043a02da0d39a9b0c83934c4bc391871c139071eef3906acf939060eda38f8483d38e29f2c38cd428e38c3b10f38a24a973897719b38922be83869f0ff3864b01d38614c893845c7fa37c676a637b9bed037b858ac37abc9cb3789aa7a3775762b3758cce637358af13731695d3599d5943565428d
  | 6, 7 => 0x46abae9146a86a8d469eb5114696de74469487e94690746f467cd8fd46686c50464cd4db45eef3ef45dc1d6745da86c745cc57a245a020d8459910fe4570eac64554b30d4536b392450f845344e046a344d4888744bf566544b413c944a3ba97448648264463e118445be2f643d4d9bd43924fa2435dedc742ee691042ad8a1042947e27427cc76f427643ae4250356f423c1beb42228e4d4213af9941a63192419c046a41874608416ea38b416d66fc415d8276414c57984147631b4134e47a411205b041112cfa4107d88840e0fe104094da194023cdc140201880401e35eb40096ed03fad0a693f96961d3f5e16143f4f554c3f4a36233f3e34f93f374c03
  | 6, 8 => 0x4fad74db4f97dff04f6de5624f47a8424f25270f4f1df1234eea08104eb869954eab9b0c4ea0ddf74e97d1ab4e7053f14e6b93854e64513a4e525dcb4e47bef64e375ff44e3206964e0517054e00b3c74dd44e8b4d8b9f844d833d704d7f52974d7790d04d5d48fb4d307aad4cf85bbe4cdbcc074cdb7d034cd4b7ef4c921f8a4c71d1334c438ddb4c2798c84c1cb2944c04ec794bfc8df74bd3ce864bc618c94b8a792a4b38f3504b2155074b1e8b164b0e224c4b02dd544afa8b0e4a6c6d1f4a593eb64a3015c04a1c444949a8695c490886d848f600bf48da8b1848c60af348690c0c484bc3f947a249984798e771478d8a2a472c69ad471a91b747067f2b
  | 6, 9 => 0x58547222582ae50f581c944b57eeae2357cfd99d57bb2946573aba7a5722cf4f5718db3e56c3f7f55680522b56155ef9554e469e554b7c5a5535c50d54fa364654f0091e54ea93ca547a4e995458b336542134a95417078153f5ab9e53e9e6c253c8897f53b5e7f5539bb7ea535c8afb5329c08653115bcc5307bb3f5300843d52cd213a52cc7ba452985e17527b1fc152110c1751fef6b751f7a14d51d414f65194e50a5185be83516edb79515b1dc75139b1ff512cadae5116e3355108b5985107852650ea6bfd50e4ed4450cea94f5086e5d9506a0a295064574950571bfc50471a5e5046240b50327ee350322ea7502320e04ff171e24fd6731f4fbdc12e
  | 6, 10 => 0x61b6808361b50ac861b505b2614e5cec614cf56f613b883b613830f760fb56be60f4656360dae5f9601d96756019361b6003a2c45fe074715fd95be35fbcfc005f9995fe5f732f0d5f732a855f6ddc175f5af7b25f4015295f3e88a55f01f0475efe38465ee7126d5e9067d25e8aeb7c5e83040b5e53fb0c5dfc11545da97fe25d8093fb5d21162d5d128af25d0e656d5d00f8835cdeb4cb5cc78c085c9c30455c8e35775c7faa3c5c1a99c25bfc5c655b8de5f85b1a1a745adfa3ae5abe73c85a6622775a2f93b95a29c0b05a03089759e5577959d040bc59c715e159a443f159989d71598e7049594ba80a5948bf87592ccdb3590bd08058f0f87f58718308
  | 6, 11 => 0x6b0783bf6afe0f5a6abdfa626aa4ca876a9bcdb36a58be5869f954c769f4e19369e93d02699395c26960e11469282e8a68c2ca2368bc4ec768aefed1688626ab687da0e4682cb16467ae780767a1f01d67936ddd6762af6166f47de766bd80c5667229a266669651665f3b22664d14f566457158663a2ad565f6f59a65baea6e6584ee2665288aeb64ef770264e89c2464a76b3764a5398c649edcc864683f1f644fcb3e6417093163eef9d663e3a9ed63cac91063740936637206e363626b98634829476325442163028c1062f7ce7d62f7781662d19b8262cdc10a62a8c9cd6290cac8628c73f562774a23623eb3b06239204c62183f9661e0f83561cdde93
  | 6, 12 => 0x72fb509272f7f97e72e60d3a72d521217290bffb7263048c724898a3723ddd5b71fdeada71def07c71c7a93271b824f371b10c9d71756e7e716ebae0716e3899714f471b71227fef70d0b39170b268c57052fe07704d004e7040070a70179b996fff59976f66d0cd6f5bea4b6f31cc576f1e3d786f1e313d6f0b471d6edd9eb76ec4dace6ea5839e6e9068fc6e5a6fe16e25ace66dd4ede56dd4b55b6db7c1ad6da4def16d9436b36d773b246d52bd3a6d4c7f136d332c586d2d17996d2cc3876cf0eaa76cc07f226c9c08466c85a8a46c7137b36c68f8f96c37c9df6c0226816bf0ad236be31da36bbad64f6ba853d46b96090c6b790b236b2251fd6b183d7b
  | 6, 13 => 0x7c0c96667c07bd5f7c01059e7bf473d87b92f83d7ae187837acf4fc07abd306a7aaea52f7aac7fdb7a959de67a90d9537a7b182f7a6912ad7a6380e17a49b0217a3e5b5e7a2da0a07a02bd307998431279791f3e794a331c791ad71778cc222a78c3833e78c034ed789bf264787fbab3787430037854b23c7846e79177f0e73477c57057778e6885778ae48b778171b6776ee4407761854476dcdcc476dc5966766bfd6e7660fe7f76101e3c7601675375ee7d3375786447754ce4f67520522074d6f62674b2cc0b74b18e97747a707274708a5a746897307411fa5573f4864673e3297373c7ddc473c6244f73be6fa273a8c1e873a1f03573454d627307da75
  | 6, 14 => 0x82d1db9c82c3506182b06641828f14338272f9208203ee14820358698200b89381edaf5781aeaa3781ad7b8f81764d9f8174b8eb816b5436816940fd813f1c4f812b0a6980f6f67d80c15e5e80997826808f4afe807e21d7806d7cfa8046233b80356e66802fd51a801f1d437ff46b2d7fef76dc7fa0e3e67f961ce87f3327997f31b5117f03722d7ef799d27ef33bbf7ee90e977ee5888a7edf76647ec322287e9db7aa7e832c367e761aee7e6d22247e44bb5a7e25e6c67e23af357dfe02007df16e687dc54e187d7fc8a37d72301d7d2598017ce1e2e17cddf9b27cd0df9a7ccd4dae7cb90be77c9085e37c57c5997c50a8797c3570777c3012557c127c0d
  | 6, 15 => 0x8bbac9798bb0db818b8fa5ba8b7868d58b660b6d8b3942e48b271b948b06a4688ab27b878a98fb248a93a57a8a60696d8a3c47f389c5d6e289b686a28989e4118959b6ec8949c9288934698d8933f2998911105088d60990888d118a8888e429887f94f888410d568820e8bb881f9a7b880b008387f3be5787f2363387ddde9987daf9d587d970ef87d3d45087b607968771cd0487552531874aeb798748191f8727ef6786e5275986e3f40886d1a37a86c44d1386a2042d868df1a18678121f8626bac3861e50ea85f53c3385e1db208557c79c853d9b1284fbc7c684d4a47e8481f8e88479bb1e845e8b9283a6fcca8384af0f8382fcca837e792e833647aa
  | 6, 16 => 0x94d5b05994cafbdb949258d894615fda9431a442941a01ed93a43324937b8ec4937069ac934c580a9348137e9335c44292dd6a9592ccc44b92bad39c9275889a9267f92e9261393092438812922536989212967491ebf9f991a518c791968d8c9166b8c291195d97910ea04e90e3dfd690466eea90160b8b8fb38e348f6cd8948f67abec8f562b4b8f2f79bc8f108d948f0aed3e8f056ca18f05448e8ea0fc568e8d809e8e8cbd518e870b318e5fcd868e5ddeee8e534b0d8e4f82488e3db5dd8dc06a578dbe938f8d95a4498d8f6fa38d8b7f2a8d4babb78d4013d18d2880c58d0d08488cff63e48caeff628ca89b718c58b7ee8c4b12318c12a3108be6f225
  | 6, 17 => 0x9d91530b9d8792829d6b24159d2246349c9c2f149c6c218b9c6805e49c45e1379bfeba7d9be8d0d29bc4d64f9ba1a9c69ba0cef89b92e0179b85c4f69b8374ba9b1a2f7c9b04015e9b01cea09af5618d9ae07b219a8db77b9a3d12339a2a86b09a279f1c9a25b0bf99e53ad399afa07d999eaf6a998d69fa998256d1997f226f993535b798fa878f98f9ff5c98e8ac1c9893c091989042189882e847986bfc7d9855cb66984f717f984ad9e697e1eda197d77d55979127e19763944d972d8fd8970fdeba970bab2296d1d21796d0115896c5d0a2968bee5e967645cd966640ca963883fd95f82cc395f6f43f957f46c69570bb8b95443d5c95231b67950f04a5
  | 6, 18 => 0xa5fcc868a5c60fdfa5771412a536e1e4a536a268a516d18ea50c8c79a48842c9a469decea41812bea4027b40a3f9d106a3e0b635a382d237a3806463a3739e17a2fb4044a2d42c08a2cc9adfa2b8fe93a2b3f710a2b073a5a29c1613a27f6901a24d000fa2461b7aa243a6d7a2183d3ea1f0f951a1b2eb96a18e32c8a13a287ba12267c4a10d8e89a10b5de3a0ef6bcba0b1f0dca0a98027a09d81efa0943ce6a08cab52a07f7d69a05f508da0337935a02e1700a0164db9a0004c799ff9ca9c9fe06bda9fceb2fd9fb4d27c9f3a29c09f36991f9ef99eb29ea7476f9ea3e7fb9e9047359e7369939e732cdc9e5e62269e18a21c9e125df29e018da79dbf248a
  | 6, 19 => 0xb0027465afea2676afb0291eafa83675afa68610af7a6431af19a080af0cee22af01f93daedbf317ae65112dae46a6ebae381ac2ae0f886aae0b7240adf856d5addf404fadd78781ad8bbf44ad73791fad39b5a9ad324c3bacc29e3baca54bd5ac90b8f6ac8cd9e1ac53cbb9ac2c41ffac0750c5ab9f5bc7ab1f221aab018ff7aaf4cb83aad909f3aaab8cb8aa932143aa722bbaaa70c318aa54a85daa520b55aa4a18acaa40d24da9b17d7aa97cd8c2a9563a61a949cb6fa9418f64a9209315a86f83dfa86081f2a8209a1fa7fd7382a7dddea6a779e7dca74b5ebaa73e1758a721e59ba6cdb784a6ab029fa65c6c29a64e9627a64c35e2a63c63e0a6067f23
  | 6, 20 => 0xb7546ec3b73d954eb72590b7b7109e8eb6b5f000b6a0ec8eb692f57eb6926531b684c659b64f66b4b637c86bb5ab9e75b5a25864b59b6eebb5550e24b5177875b5030d05b4d64b71b4a18513b48e9af3b47f9709b4768186b43d5558b42727b6b3f1265cb3db92afb3ce51a7b3bb96f1b35c6195b3404052b33fd2b3b318b886b2f3ce7fb2f334c5b2ea022fb2dfbb67b2d41f01b2cce52bb2c7123cb2b2e167b27a6178b26d7fb0b267ec2ab242dd11b239dc61b2371fa9b21cf28fb1ff3fffb1e7ed2ab1e099cdb1d00b19b1c8ab67b1c24afbb1c1225db1a23f43b17ce909b16f90d5b163483fb0fe0456b0e355bbb0c240a3b09eb758b05e685cb01bb99a
  | 6, 21 => 0xc079b771c079af2dc061efbec05eadadc0392a6ebfb893d8bfb4a0bbbf89a9a0bf24023cbf1d1a3ebedfde66beb22b4ebea9012cbe99718bbe951407be574e25be5745e1be43083abe28c58fbe125771bda12b35bd87eb2fbd84ec9fbd7e7dbdbd796f91bd51f580bd3534ffbd29dfcabceb72a3bce4d91abcb41f6ebc8ea691bc76e769bc5efc6fbc502563bc4009cabc3cf427bc3bd2e8bc00f899bbf9d0fbbbf6159bbbd019babbb2f9c5bba87dc5bb918d30bb7acaadbb761db8bb596e0dbafba03cbacdbc5dbaab4b63ba346487ba2c66b0ba2ad100ba08b28fb9d7ee09b9a1e78cb986c755b969b00eb8a108a6b80c295bb7c02527b79b76b9b763427c
  | 6, 22 => 0xc8a49f83c84fd759c803fcb1c7beeecdc7a4a173c79272f9c785b07fc7405ef5c73c19e8c7239df9c712cfc9c6ff7dedc6e15c48c6dcc592c6d25defc6c12f93c6b849e4c6b17ba6c6ac33f4c6807010c66c9d37c665b04dc65af390c63d70c1c63306dcc5e9fd6ec5b404f0c5a51326c56b547cc546071dc52a5ab7c51d6ec7c50af18ec4ee3366c4d93435c4ca7184c4bab755c4b5904fc480f836c4744e08c4575026c4328633c4096b5ec3e0a88ac374c23ec3720590c36ae586c3590c44c34acb79c32e6f40c3244705c2d74da7c2bb7eb5c2b2484ec2926549c1f0ad80c1d6824ec1c5e2b2c1b1cd2ac17686ecc16d8084c163030dc0a181b1c0885caf
  | 6, 23 => 0xd0d42008d0d2c324d0ae9f06d09b618ad05bc94ad05980f5cfee533acfed1849cfe9e03ecfbd7fcccfbb0c92cfa739f2cf9f8124cf4f07dbcf3b00aacf261356cefa1d51ceec66a9cee93e12cec1e55fcebf057cce78defcce6c1bc1ce4a56e8ce0e41e1cdef9b76cde80ee6cde3b0d3cdd983abcda363e3cd7b3b52cd59d6a9cd2ee1e2cd2e09a4cd0e8a5dcc9b28eecbd284a7cb9e3be9cb7dd24ecb309a28cb2fa97fcb27fad2cb22b99ecb200829cb1c891dcb040cf0cb002f57cafd0b7acad053afcabfb3e9ca9f1e2eca99609eca844f7bca716b16ca4fa902c9e893c2c9c6785cc9b56b9bc9b38e3cc995a575c976cf8bc96f31aac91e15b4c9198349
  | 6, 24 => 0xd7700a0cd767d7d2d7404ed0d6c6755fd6a51618d68c59add68b3cbbd6392aa2d6213c77d613335dd6054efbd6000fdfd5f4e02fd5dc1932d5c8b37fd5c2188ed5b24117d58ccbc6d57e66b5d579ff72d55fcbbbd544615fd512671dd510adecd50839f5d4e5b147d4aaed5dd4284d94d424502cd4108202d3d2c22bd3d15357d3cd6a3cd3cbce47d3b5aae4d3acc00ed3969e36d386db95d36c8fd8d323461cd311777bd2f9d9a0d2d52288d2d45f1bd2b9a82dd29f149ad29771ded264dd0bd226bcbed21083e8d209cc63d1feebd3d1c0c716d1bca3fed17d09b5d16b60ddd1636e34d15ac3a7d146dcb5d13a5252d0ea3e0bd0e74de9d0e395b3d0db2272
  | 6, 25 => 0xe1dcbe4de1dbdc72e1cddfa9e15c79c6e150164de12c5c41e0fe7862e0b6c351e0b11bfae0a47800e041f861e022f78edfc801fbdf7dc053df6773e4df19a25cdefcb043def84695ded4cbc6debdcfcfde946700de8f66f9de2ca360de11c3f6ddf5e1b5dde134b8ddcbf7c6ddc1ca9eddbe0f3eddb73293dd679aa9dd650497dd4e5402dd2167b0dcbb25c8dca7b929dc9000a8dbe5fe89dbd5f1e5dbd31469dbd2478cdbb24489db953b2ddb49c097db491e0cdb1c69aadad97914dac5aa03dac121bbda6a61bbda68dde9d9db4e32d9b1f926d99eac0fd9664af8d95e584fd94cc558d9234399d8a6a0c4d899b587d888f108d82467add81c8d1ed778ca4d
  | 6, 26 => 0xecb0435cecaeba06ec7449d5ec2da393ec1ab973ebf6d9e2eb904162eb8ca428eb8a4443eb801c3eeb6a31d7eb5c969feb4c06d0eb36564beae2a7a7eab93bb4ea7c3df9ea527e89ea51983eea0252cdea019387e9d9958ce9b5abb5e982ea57e981d2fde94f031ce94def83e9494375e91afbc4e8a955ebe8859758e804b6a9e7eafca3e7cb94f8e7b60840e73a8477e728ef71e7132d87e6bda192e6b50914e6af2b1de638b6f1e5c03bdae5b71a73e581ca45e56d0d50e5530babe52b2190e5256ed9e4a7202fe4a70e2de49b982ae4816c8ce4553e50e434b270e42a88aae4295290e3d394ace29bd22fe2731c26e26cca0ce26c4124e24f4c88e20dbb97
  | 6, 27 => 0xf4da1698f4d6d8c5f4bdc643f4a9adeef4a18e11f470f79af42756f8f40b5fc0f40746a2f3fdf3fcf3b6d6cbf3abf757f355aa3ef33d87a8f32e6e7df32b0cbdf313688df2decf13f2cbe4f3f27f4c14f27e2e77f1bc20f8f1b5b124f1a46505f1730fd0f16fde15f163ae4ef158b6d7f150c42ef13aa955f13311e9f1326b96f128897ef0e7c719f0aac9b0f07b5ce7f04e5873f03065a5f015f600efe49fadefb93625efa17d4eef2fa8ebef07e119eeb8b102eea09e68ee80935eee5fb13aee5863feee1d4e2dee149285eddd8f2cedc2fdfaed9f6d06ed949f69ed896c84ed80bc49ed711afaed69fb9ded5e6292ed1bed07ed1a6178ecd10d51ecc22d93
  | 6, 28 => 0xfc90ad07fc7cfa79fc711d27fc587e5dfc574245fc2a2abdfc29f1eefc2513b2fbfe59dffb971138fb772957fb751766fb6aea3efb68c9a2fb65db5dfb3a28dcfb1be2cbfb0472aafb00e0befaabd268fa7e1f50fa73752cfa673c13fa0d15defa058babfa0246a5f9ddd615f9a70255f9a25215f996737ef989be98f9811295f93803aff8b4d212f8a8725df8a5e307f8a1f28ef888e8e0f85ab88cf8565a79f84c2d51f830a081f7fce055f7d13440f7a45070f769fd05f74c8d17f6f15d16f6d47afcf6ce53baf68e0da6f631f95ff621bd93f61f0f3ff5f609c9f5f2353ff5be63a5f5b4367df57ea6cff55d4f56f554955df552bb57f53caaf6f4eaf66c
  | 6, 29 => 0xfff08f44ffae8439ff5dae86ff424af4feefa3f0fee53c02fedea0a9fedb0ebdfec6ccf6feb81eabfe754d66fe6797c1fe4fe69efe46eb0cfe333f9afdfefa18fdd14700fda98652fda2012afd8ebe4afd4cde48fd1a2ccc
  | 7, 0 => 0x11261e6a10eadfb010b48ed61081c6fb103c0c781021ae20100e59600fb7291e0f48b5ec0e815fdc0e5a1e2e0e178cba0dd078420d8553f30d7094760d549dcb0d2490420d06e8cd0cfe4fee0cc1522b0cb076480c86c5d00c6c3bb60c1a782c0bae98a50b0a39750b0842c60ae2f5670addeeaf0ab03b970aa731dd09fa095309bf96fb09b2f64608b226850873f93507b90b6507ae1fd706d1751806bba5ad063628ee0623217c05fcac130584d79e056f38e70559b3b0055239930532d7d905132071047dfe24046b1404041748b903bc08e10395d94c0324d97902f47b3702e1c92f029f682e0292e0440249f8c1012f6d87010ac4f5005907f8004e9699
  | 7, 1 => 0x1f7b8d121f2f8be31eed1d761ec3e0f71e9cab2d1e5ffe461e28777b1e1771bf1e158d5b1df224601d91f5001d5b74b21d4548981d3f22fa1d0875811cc43aef1bf7bff61bf472181b56bfcb1b2931cf1aa4be2d1a9aee7c1a91d40d1a69ec3119992de31966636f19149f5c18b956b918964d5d188120f01870b8ca186691071860fdf4184a1797172b694e1704a49916ce456c16b5290316843c33163408721613cc4915ef509b15e7537015cf40451596a03315598f4714db623014c5217a14b2375a1480e6e8146dfcc8139e33f113513b4f134db6841302a2f812c9f09c12b8c9db12b537ef12a18ea912911c17129012fb124ce18511eded4111a4ff49
  | 7, 2 => 0x2e50a9132d9d47d12d5229572d4bfb262d0f51062cdafb532cb01bd12c9e2d262c9722672c79dc412c46bee22c3ee34c2c190bca2bfaa8ba2bb3de2c2ba861112b862b142b767dfe2b2adfe32a6ff5e12a4cbc692a1bd24029936b2c2984a37c2977fb582968e4a72919ffd528cdfcaf281bb13327ddff6e27728ca4272e52122712f53026eda7d1265e893b265ac71b2559f3ca254a3a14254709aa252ef03d24b84cd4244404ce243ab94f2400c93d23a270e623985ea5237f80f323542413234b3b712325ee67231d885922f649eb22f24b1822e8123422d56146227ab9b222501e5f217fb20020e23d6920be759b207de36c206ae644205aa6441fd0d274
  | 7, 3 => 0x403a5e0d400c50703fbf4aca3fb28c083f7a54163f7774333f39ce0b3ea8a84c3d5aab113d108ec83cd3b59c3ccba6203cb2cfde3bd542c63b827a383b5c954f3b51cf553a8d8f753a2789463a0fb1253a0e6a1239f22e5239c47b3a397dc428387241dd383e1f36382f77c738075ef437d9d8443759a1663758cce63715366e36eb759336a4a5493676b51d3665544536526a2535a2394d35838daa3562321334be64a034b005da349917413447ec9334314ee2342d30f53403b20133e6ddf732b28bdd328eee9d328b127b321e7fff321b71c431ff312a31fc0de731c9911f315e061a30b166f73001f7392fcc5d562f0fbcdc2eb6289e2e7bce1e2e5999ec
  | 7, 4 => 0x4ecc63e14e960cb74e4911e44e1d734e4e1d42874def8f6f4ddf16174d23a5594d0463f34cd0d6ee4cc214174cbcdbe84cb0d07f4c9e6d404c8b83204c3208264bbeb15c4ba3b8a54b5f7e134b44314f4ae32a814a8fb53c4a6a67dd4a274a2249e2d91f49c90f4349b526074912bf6f48c42b7648bace3b48afe7be4827ed8547c7b993471e3efa46ea27fc46d9ab2e46b97d68469487e946143c894605dc004538917044e0515244dcbee344cd67324489c20e4474e55e447019ce4403015543fd31f64387f8fa4356d0bf431d4bc242cececd42ac4bef426261c04235786c419c046a4192714941670dbd413d26094139a2a74111efac40a6c1f1409c4f86
  | 7, 5 => 0x5eb01dbe5e5aa8e95e5360485e49cde45e41db3b5dcde3895dad8de25da97fe25d253cfa5d046e5a5cc1b7845c5a13245c53f3345c3c3ac55c388af55bed38c45bc1fb725b96f7ca5b71aa6b5b1b86ef5a6232075a3ad8585a0d254059c8ac61596f167a59150af9590f626c590bd08058e6ab8c58afb55b58a27f90583fb40c582cc9ec57a0f20a578dbc7c5710d6cc5693d8a256764cab560baea955e81f5e55e0e28155070ea654f0091e54e1c14754657242545a64e853b38e7d531e20505307bb3f51f7845151e49a3151dec7ec51c9d13951b6e71951835558509a5ad55050a1e4502b08da4fcc44234fc37eee4f95cbd64f47d5b04ee512174ed4ccd8
  | 7, 6 => 0x6f802e8a6f2dbc1d6e6b93aa6e5a6fe16d4b91b06d43eb706d07571e6c57e2ae6c4685b86c2138596bb493446aed1f366abdfa626a9a9d5f6a40d81b697a20d2697146236960e1146943930b693eaac568c14faf6836628c681b311e6814ce7e6712f13766ea681666d77df666becfc06656e8786641bd6a66171fe964b662b364b47ff664a4ef7b649392ed64773c6364631c6b643d7c7164182f1263369d2e6310264c62c90d0562c42fd2625cd3bc62350c2562314f1c62108e6a61a8206b617dadb460fb56be60cac17c60b9022060af1126609d0e646083081360294072601561d65fdb54c45fc04fd05fbcfc005f76dc005f4bd86a5ed5bce45ecd013c
  | 7, 7 => 0x818ef19d817b878f8119292780e6ba2880d4082080604a0f7faca8a77e832c367e6429e87e3f38e17de064007d655db77d3ed0d57c9cf3557c894fcb7bcb023a7bbee87d7b9883d87b983a5f7b3821847a6f5d927a60f76d7a3b16097a1c6bc57a06db147997d3407969d91779264ee27888088d781d5c3177c27f25776947df775307f0774d54a076aee7b17620acd975bda5417508cc2074fa5329732b2e637329eac47307da7572ee7a6672cf7ec972b265a0723fed30723e75997227a3f771b96b85717a4f6a71756e7e716a7615716573fc715cd1a2714c9c5270f429d070e5eac670dff73d70702714706f9f426fff59976fbbfdda6fb975de6f8234b0
  | 7, 8 => 0x90b84948902d9b1d9004a7e08fd9ea318fcd41c38f6cd8948f3fc07f8f1e4b378eebc47b8ed5edec8eb8e44a8eaa978c8e4f82488dee5ec38dc7fe668dc195ce8d93e2e28d68d5958d24b1438cecbf088c739ecd8bfbee338bdfa72e8b9b6c9c8b9737868b6e00648acba3c58a8978528a4dfe6a8a09c3d889f8d140897671aa8917adf688e695af88d61b7c88a868648874f54188620b2187f50b2687e909da87c153d987ae69b98720e18086d94c1c866d332f8644905d8640efde86008e1a858d4e768584d33c84f1f286849995258455b7a18435509a841bb78e83e0393983b7cccb837d046b8359553282c35061828f14338221d25381f9c0ec81cb9c67
  | 7, 9 => 0xa011bcdc9feeb7139fcc82039fc759889fbdec909f99c8339f47c2469f3b15ab9f3a29c09ef1bae29ead80509e9c82e29e18a21c9dddb7799dc8ff419da185df9d66c1889d0db79b9d0800399ce004839c88fbaf9c74797e9c50ee849c377b129b4118e19b22606b9ae2d0ba9ab9bbc39a6ebf039a6e643a9a49eb4b99b70a95998d69fa99671c77990b950698e8bdc19854aaeb9840066897fd11aa97b4a08a978b969d9748326c96949104963883fd9618fa2395e3c69f95c00f2a958669459570bb8b9542fd2f951da83f94ee543494cb457c94a767f49492baf793ffda4193b1546b933042ac92f472d2921495bd91dca5f991d9f1bd91bf43e1914e67da
  | 7, 10 => 0xaf868d32af5378cdaf13a55aaf11787aae3d6ea5ae1df0f5ada3a8e3ad7fd9f9ad78d524acc3d182ac883682ac827441ac55a121ac286310abee3135abe49c9bab51bbe5ab446848ab3598abab22ae8bab018ff7aaf0cb7daaea2b7eaad909f3aab8cce1aaa5fe6aaa7df487aa50416fa9bf1bb0a91d1ed4a9019348a8cf3e23a85510e3a854fae3a8113b9da7f7c05aa7f55abba7d297c2a7bfada2a7441ef2a721d1eea693548da60383aaa59e925fa570a2f4a564cb95a54a2ad5a524dd76a5209103a4f7e5fca4d15795a4796afaa3f855f8a355e756a320ed79a2e9192aa29cb92aa2461b7aa23e2a67a20e1cdea17bc7a9a168dd89a0f9aeb4a074dcc4
  | 7, 11 => 0xbdfe8f61bde303d5bdc6ab57bdb0ca75bd4a8e41bcbd5b30bc24559cbc242d2bbbfad706bbd7346dbbb2f9c5bb6075b4bb4453b7bb273ed2ba8002ecba692e42ba438066ba309646ba187cd9ba08d5d6b9f7fe08b9e44ad1b9a71d2eb9900c0bb981c6f4b9097ee3b8f5897bb8c22beeb884762cb80f7b03b80714f5b7e60588b7beede2b78b7eaeb6a5d4edb692f57eb684c659b6693e9cb629597db5f99de5b5cbca05b4e67995b4ba5f10b42932d3b3ef1385b3aef31ab378ecb2b32eb265b328d914b2dbb0fcb2c23f2eb2bf2806b2983c36b22ed534b207f2a7b2009b60b1f4dccab1cac194b137e0deb0d88737b0c62442b04f04d4b0177bebb015ebc9
  | 7, 12 => 0xcd2fe4adcd27abd2ccf0eb90ccbfa9b5cca92c4bcc9173a6cc3f9d05cc150069cbb44919cba15ef9cb8e31e5cab863c4ca6452c4c9fa5e86c9e893c2c982a3ddc980b6d8c98043b6c916bd91c9120a05c8e456edc86c584ec83e04c1c7806141c75562dbc752ae29c7345447c719fbe5c704fe60c480f836c46fc9f0c414f9b2c40b25b7c3de4053c3b8f2f4c39f9de7c380d84dc3432688c2f38be6c2c2864bc2b7656ec2af5a7dc286d46dc24c978fc2274a30c1881525c1029866c0fe92c2c0cf4e45c0b07d3ec091edadc07a617dc06fb7b0bffab0babfe7c69abfe5e82dbf763104bf70d84cbf686c20bf538c6cbf4c5994be9feb04be5336d1be2fff87
  | 7, 13 => 0xdc6cffa2dc241db9dbfc5e2adbf66aa1dbd0ac32da878644d9dbd9ebd9d8b611d9c64b7fd9734eaad9360f9bd8e94654d85a5ed4d7d381ffd77b8703d774728cd7689ce3d71f0508d6dac616d6cb06a8d6232f43d5d1b544d596e944d5904e8dd585dc22d57ffb6dd5574b7fd54781a0d51f57ded50839f5d49c18a4d48566dbd429ab9bd416c17bd3f79d20d3cbf8bed3afe6cdd35fe8c0d344e2acd32b41e2d309a9a1d2c56f0fd2a81be4d2994746d1f5a638d1bd4238d1a59703d1a1afcad195620ad18277ead0e010e3d0c9f2e0cfb83b74cf9f8124cf66dbd1cf615ca7cf5a39c0cf3b72c2cf0ceabacecdede5ceae07d6ce61ee99cdc890fccdab8bd8
  | 7, 14 => 0xead66b5bea44239bea28f22de9cb4de3e90f23dce8df5e27e8a955ebe8735510e81fb2d3e79edf37e78cd21de6b35dd5e6a073b5e64ec42ee6298e52e618d89ae5d49e08e586195ee532df29e49b982ae4804c7be47f5872e45a5eece442cd34e3f4709ae3ce9eb3e39e7bf1e32e0aebe306ffeae2df9440e2d91c0be2c36744e2972e6ce26c4d74e2697b54e256bea3e226a750e2142fd6e187f9dce1750fbce16ae4f7e151a343e0fb6577e0689f35e047c40fe01f3f84dfbedb0adf8d7722df7d7bd3df53f479dee67c22decd38b5deb12eedde9eb2a3de7c1911de61b443de405e28de3a57ffde04edcaddc1ca9eddadb812dd3e175bdd2167b0dc734506
  | 7, 15 => 0xf960c8fff93803aff918d7bff901bbaef8d80932f8aaa4eaf8982d12f853365ef8012445f7f9b2e8f7e4d156f78a1231f7466058f6fe521cf6d947e5f6adaaeaf67a467ff60c17bff5d7acbcf5869b00f553222ef4f3f8bef4a9dc6cf4748986f4611808f45f6b81f4356506f3eeb661f3bf4980f3b68dd8f34782eaf3335a80f32b67d7f31a6a13f313688df2e8cb0cf2decf13f223c2edf18def99f1221791f1182d23f117017ef05b3707efb00889efa17d4eef4bbea3ef145c0beef6b1dceef548d5eed02179eeb1ec26ee817b55ee3d40c3ee185f5bee0058a2ed103450ec91faf3ec78a825ec5a1c3bebf8754deba36d6deb7d653eeb371432eae60f57
  | 7, 16 => 0xffbddb58ffa92e5bff8f7af5ff617a14ff164da5fedbd98dfedb0ebdfeb29c66fe2d1fa7fdfdd231fd4a30c9fccb11c7fcbfcb7bfc7b90e9fc6952f2fc30d78cfbebdd0afbd3f4b2fbc10a92fbabc812fb772957fb103719fa0237dff9ec6150f9e645bef99fef4f
  | 8, 0 => 0xf553222ef49f80c6efa17d4ed3c89503c51de0f9bed5b13ebea7fe26b97c9a2db1be7e3fa3438132923820b78782eb1a81a34e67815f13d5715c2b1168b2219f53918ac24e6626c94459b3f03e738ef7389276062cd8dda72721ad531813c59814b0c4af0e59f496
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 2, 0 => 0x18040103b0481206
  | 3, 0 => 0x1053008218240903424c02084008040f403148158220903300802076090240c003044180000003535042030018220cc020081e8a60102304412066010040e003004218040103a04412060018220d093008200060883304412066008040f053008218020103b00402070018220cc020081c0060083c14c0208
  | 4, 0 => 0x18020f403148168062902c34c02030018020ec010081d0020103d00c5205829804100020041c0000001d35042030018220c003004228a60102520412030018020e0030041d022090300081106829804114d1008080000003000c11060018220c0030041c00608830000000264990405053008200040083d00c5205829804108010081e8062901530412030018220c0030041e9260102000c5105a018a40ac110481800608830000000664990407053008200060883500c5205a418a40b053008218020103800c1106a29004060030041d8040103d14c02046010040e0030041e8a60101800000066010040ec12048180000003000c1106
  | 4, 1 => 0xc010081e0a60104000c11066010040e0030441a8062902800c01086088240c0030041c006288430481206001802090d3148080062882414c0208a018a40b053008200000003500c52050018220cc010081c0040083d24c0204a48804040030041c0062884304812060018220cc120481a8062902d00c52050008020f453008100060883414c0208001802110530082000608835008520282980410003044198220903000c01076090240c0030441a8a60102000c01070018020ec010081c0000003424c02080000000c8110481a8a60102000c11060008020e003004200060883000c01070000000cc010081c0060083b0040207
  | 5, 0 => 0x18220c000000128082900800000080018a2080010041c0000001000c51040000000c0030041c0000000800000000000000a000000180080080800c11060018220c8120080a9820900800c1106409004020010041c0000003800c5105a688040200314420006008200105101000000080000000e9220101000000030018021000314414006288200040107a2900406004144068a8010080000006000000074021480a9a20101000000070018a208000000080060883514c020400000004003004140000001800c01040008020e0010041c0000001800000060018220c000000068a60101d20412010000000140414804006088300000001
  | 5, 1 => 0x64990406000000000000000d0085202649904020000001e8082900800c010800000002003044180000003304c020262988404003144168a60101800c5108649904040030041c0000002000c110662988406003044180060883000000046088240d491008080000004500c52050018020f481048040000003520412010000000a411008080060082000c1106a2a00402003044180000002000c51050018a209053148069a20101000000010000000e0000001c000000080000006000000020000001c00000008004010200000002003044180000003000c91080000000c0030041c0000003000401070000000200000010006088353081201
  | 5, 2 => 0x18220c0030041e8a40101800c010700000004003004140060883000000060018a20a00000018000000380000005a2a0040200400405804010380000000a2900407053008228042901500c52050018020e00304418006088300000006a018a40a0000001c0000003000c1106000000020000000e8a40101a04802030000000f403148168a60101800000020000000a0030042000828808000000200000006000000200040883000c51050018020a004004059264101800c510400180208000000000040081800c01070018020a003044180060883000000060000000c0000000a8a40101d14c02040000000c003044180000002000c0108
  | 5, 3 => 0xc00000008002008152041203a2980408003004140000003800000070000000c0020041c0060083800000000000000e000000100060883000c5104a020a402002044180060084314c4201000000020010040800000000004110600180208000000180060084000c110640900403003148040040883000000030018020ac93208080000001800c11060018220d053008210a42101000000020018220c003144140020881800c1106001802100000000d0240100a04802020018220d48104808004088300000000000000060000001d8020103d01052010018220c0000000c0060084324c82034290840481200804008008080000008
  | 5, 4 => 0x18220c003004140060082515002010000000c00000010006288430040207a2a004020000000c0062882000c11060018020e000000180060883000000080000000c0000001c0060083b00402070018220c0030041c00608832148420300000002003144140060883414c02080018220c000000000060084530812020018020f49100804000000100000006a018a404812008040040083a1484202000000040000000c0040883000c01080008220cc130080c0000001000c0107829804100010440c0060083800000010018a2080030041e8062902800401070018020600304418006288200000000a2a00402003044180000003b04c0201
  | 5, 5 => 0xa018a404003044180000003800000030000000e0000002000000030000000600082206003004140080080c14c020840900407053008200000001800c11062088040600000015826010180000005a4082407481048080000002501052010018020e8120080c0020083800c1106001802080000000c0060883304c02010018220c000000040040883324c82010008020f4520080c000000100000000a29804094d20080c0000001800000010018a20a0020441a8a60102000000040018a2114d1008040060883000c01070000000c0010041e8062902b048120600000008000000099264101000c110620880402003044180062882514c0204
  | 5, 6 => 0x10000000080060883000000060018a208003004128062901000c01040018a20a003204080060883520412010018020e003004168a6010250105201a018a40a003044180062882000c01050018220c003144140060082000c010440900407053008200000001800c110662988404000000118a62100800c110600000010000000168a40101800c11060008220c003004100000001800c11060000000c003004140000003800c51080010220c000000140000000000c510800000004852108040000000000c110600000000003144200000003000851020000000a852108040000002800000020018220c00000018006088300000004
  | 5, 7 => 0xc11060018a210003004229020901800c51086090240c0010041c0062882b24c820200000008000000100062881000c11060018a210004144040060082000411060018020e0010041c0062882800000060000000c003144168062900800c01070000000e003144100060883000c110600000000002044180060083b14c4202829804100030041000600838000000720880402000000180000000000000010000000f4c10480e9260102000401070018220d45400804006088300000002
  | 6, 0 => 0xc000000199264101800000040b1004000030041c00000038000000700000004000000180000003000000060000000a0000001a9020900800000040000000c0001840c000000180000007801084030502880000000030000000480004402c50288068082900000000070000000a000000100062881000000028001c400000000180000001514c02030000000c0000001e8a80100000000080018a208000000100000003000000058290a402120188000062882000000060000000c003004100005081800c0108001802114910080a0060100800000070000000c000000140000003800c0104001922074910080800420808000a101
  | 6, 1 => 0xe000000180005080800000070000000d000188040000002b14c420200000003452008040000003000c8103001882040020040c0000003000411030000000e00000014000000280000007000000080e0088040000002000c510800000000000000200000002800000030000000a002144080060082000000060018220c0000001c0020080800000070000000c003004168a401018000000800014206000000140060083800000080000000e0000001000000030000a10200014204000000128a8010080006101828044020031040c0000003000c01070000000c0000001800000038000a1010000000e0020040c00000038380a200
  | 6, 2 => 0x18020e000000140060883000000070001420000000010000000303802200a4880402003004100000003800000060000000e0000840400000034140e2010000000e0000001400000021044020300192204003204068042900800000040000000cc130080c0000002000061010018020800300414006008380000008000000020000001c0062882000c1106001902040030041d8a0510080000003000042074d1008040000002324c82030000000c0041440400030808000000700000004000000000000003800000040018020a0031442000000014000a200000142060000001c000000400081106000042060030041c000000100000006
  | 6, 3 => 0xd000288000000003000c910200000008000000140c01100000000060000000c0000000c0060082800811030020a2020000001c0000002800000020018020e001044180000003d14c02000000000e0000001800000018000000600000004000000200000001000401020000000a0030041c0080080800121000000000c0000001d0840100800000060018020e000000100000002000c51080000000a0000000a8a05100514c0201a6880406000000180000002801051010000000c003004100000001d14802000000000e0002840c140110080000007609804040000001c0000003800000020000000c00000010000000180002102
  | 6, 4 => 0xe0000001000000014000a2010000000c000000120a64100000c8103a020a402000000198040100800801030000000c0000000000640814000e20100000009481008040020080c1480200a29004000030041c0064881800801020900c402003144100060883000c01080000000c000000100064880800000060000000c000000200009080800000050018a20a00300420000708080000001a2990400000000140000003000000080000000e00314414000000100000005000000100000000c0000003000000070001c206003144140000004000000070000000c000000200000003800c51040018220c16200800000000280000004
  | 6, 5 => 0x10a2040000001400000038000a10100000010004004040000001000c91030000c2028521080a0a40900800c0103a600c4020000000c00000030000a103429084040000001c0060083800000040000000c002044180000003800000040000000c0000001000000020000a1030020a2020001840c0009080000000030000c205481048080060883000061010018220d404148020a071008000a101a40824040000001000420818000000700000009000388000001081800000080000000c000284050240101000000058298a402003044182403100000061020018020a000000200060080800c51050000000e0000000c0060084000c5104
  | 6, 6 => 0x8001440000000018000000380000007208804040000001a0a01100000401020000000e0000001800000034000620100000008003144040064881000c0104000000010503880000800808000000600000008000000200000002800000060000000c000000100009080800000020020a202000000100000002800c01080018a2080000000c000000380000000800144020010041c0009080000000040018220c00000004000000280000004a6102404000184040020883000401070000000800000010000000380000004000000100000001a8a05100000000060000000e000000180000002000000030008220200304418000000400000002
  | 6, 7 => 0x1500188040000003300062010000000c0000001c0001081800401020000000d452008028082900000c11060018220c000000100005080800c5105000000100000001a0007100000121000000000600000010004088100006102a6880404000000180000003800000040900c4000e0288040060084000000060000000a162008040062882800c0105001022020e0088000000003800000060000000a0000000800600828000000500014202000384082c40100800000050000000c000000200000002800c81038018a402c01008040000003800000070000000c000000060a0510080000006001002060000840400000000000e101
  | 6, 8 => 0x180210000000181c051000180220000000010004004040000003000c5104001922060000001c00000020000000600000007403248040000002800000080018020a000000118a40900800411030001c206000000090a42100800000040000000e003044180000002000c5104649904040001840800000030000000700000010000000040000003800000070018a208000384080000003848062010000000f45400800000000204802200000000060000001800628820000000780014402000000180c01100800000070700c400000384080001080800000060000000a0010041c0000002800c010800182202000000180000004414c0200
  | 6, 9 => 0xc000000180000002828062000018020e000000000000003000000060001c202003104040005080800021030000000a000000200060883000000070000000e000000100000002000c01080000000e000000120005100520412030018a20a00000020000000300000007000000080000001c0000003000c51050000000e000000180060881800000060000000c0000001c0003080800000060000000a0000001e0a401008000000400000002000000180000003028022008010a402000000180000002d20412030000000c000000180060883000000070000000f050288040005081500c52020000000e00000019826010100002103
  | 6, 10 => 0x10020400300420000000180000004a2990402000000000000000000000060000000e000000200000003000000050018020e000000100000003000000030000000c002044180000002800000060000000f4c104808004008080000005a28144020000001c0000002800c01010000000e0000001c00070818000000300000008002104040000002000000040000000c000000200003080800c0107000042020000001800000040000000000000009453008040000003000000060000000e0000001c0000003c00842010018020e0030041c0000002800000070000000c0000001680629008000000400024202000000098a6210100006102
  | 6, 11 => 0x62900402000000200000002800000070000000c0000000400640818000000700180208000000180000004000000070000c206000000180000003000c81010000000e000000220007100c14c92010000000b40018804004008080085102000242000000001c0000001800000060000000a000000200000003800000080018220c0000001c00000028000a103a2900402003004100060883018022000018a208000000140007081000000070000000a0000001e8a40100d0105200001902040000001d9264101000000060018a20a004004040000002000000040000000a003044180000001000000000000000c000000180000001800c5102
  | 6, 12 => 0xc0032440a0a601000000a1024210040212008804006008100000006000000080a0188040000002800000050000000e0000001c0000003000000070901c4000030041c0000004000000060000000c0e0188040000003000000000000000a0031441400000028000000640900406000084040007080848c02010000000e000184080000003000000060b10040148018804000000180000008001802100000001502401010000a1028299040000000014000000180002103002002020000840c0c01100c140620100000008003144128042900a14842030001c2040000001a0a401000000000800000010000000180000002800c5104
  | 6, 13 => 0xa61024060000001800600820000000400000006000000040000002000411010000000d00320800004208080000006000000080000001c0001081d20412020000000a0000001c0001080800000050020020200000010000000300000007000000008120080c00000030000000500000010000000180000003000c510400180208120088000000002000c11060000000e003044040000003204802010000000c000000080000002800021030001c2060e01880000640818000a10000190206000000140000003800000070018020b4810480c0000002800000080018220c003144110840100800c01050000c20400314420004008180000004
  | 6, 14 => 0x4202000000180000002800000030000000e000000180000003d3041203000000080000001c0000003510812030000000c0041440400000030008110300000010000000040000003800000070000000a0002840a80829008000000609014400000000180000004000000050000000f00038804006088302806201002002020030041c00828808000000700000004000000200000003800000080000000c0000001a8a80100000c91020018220600000010240310080000007000142020000001e0062900800000060000000e000000140000003000061020000000e000000100000003000000070018020a00000018000000200000001
  | 6, 15 => 0x24201000388000000004001051010000000a000000180000002000000050000000e0e0188000000003001001010000000c0000001e906290080000007000000080030441a8840900800c51050000000c002044180007081000000040018a20a00038404000000380000007001802060000001c0000003800000020000000e003044180000003000000070000000e0030041580429008000000600014200000000229a40100800000070018020e0000001c0000003800000070000000ec50188040000003d15002000010a2040000000c00000038000a1030000000a000000101403100000c1106000142040000001c000308180000007
  | 6, 16 => 0xc000000180000003800000068000c4000002840800000040000000700004207491008080000001800c51020018a20a0e0188040000003800c810300000009000188040060083838022000000000a000000200005080800000040018020a00000020000000300080103601084020000001d8001100800000080000000c000000200000004000c0107a2a004000000001c00050800000a1010000000c0010441a0005100800000068280440000210408000000100012100000042040000001a9a20101000000070000000c0000001800000030000000700100206000000202401100000000040000000e00000020008288080000008
  | 6, 17 => 0xc0000001c0000002000000060018a210004144040000003000000070001c204000000180000003000000060000000e0021040aa003100800000070000000e000000100062882800c010400192204000000080000002800c51050000001012028804000000300000005a2990400000000128a01100828062000018220c003144100000003000401070901c402003144040062881000000080000000c0000002000000038000000600014200000000100040080c00c42010018020e000000180000002800411060000000c0000001ea201100800000000000000a000084080000003000061010000000e00314420000000250006201
  | 6, 18 => 0x192202000000140000003000000070000000f0520080400608830000000600000000003204080000002800000070000000c0000840c0000002000000070000000a000000180000002800c0105a41824020010041c0009080d30412030000000c000000100005081800000050018020a0a0188040001081000000070010020e000000141401100000c0104000000100000001c00000040000e103000000080003840a00401008000e1010000000800304418000000400000006000000100002840c00050800000000480014402060088040000003800000040000000e0000001c0000002800c51020000000a0031440400000038480e200
  | 6, 19 => 0x10000000140060080800000060000000e0002840c0005080800000070000000c000000202462900800000060000000a000000100062882514c02000000000c003004140000003001001018290a4020010041c00000030480a2000000000c0000001c00000030000000400080202000184080000002800000040000000a000000180000003800801010018020400314414000000000012101000242000010041c0000003800000060000000e0000000c0000004520c5202000000114c104808006008380000000829904021202880400000020000000700000010001044180000003800000010000000b05200804000000300000007
  | 6, 20 => 0xc000000100082880800000080000c2020000001c0000002c00c92010000000d45400804000000200000005828044020001840c000000300000008800804034c20480800608834140e2000000000d053008000000003000411020001c2054502880400000035308020100000010000000180003081514c02000000c2020002840c00828808480e2000000000c000000080062882204802020000c2020000001c0040080800000060018a2114810480a0a60100a04802020000000c000000080062881104402030018a2080003840c0040081000000060000000c000000180000003000801020000000c0000001c000000400000004
  | 6, 21 => 0x7404148028062900800c01040000000e0000001c0000004000c0104000000074021480800000030000000600100206000000181c01100000c51040018020a000000100000003000000070018220d4910080c0042881000000060000000c000000200000003000000050000000a0030441800000030000000700180206000284000000000d000620180190400000084080060081800c010800000004000000180000002000c11060000000d454008020003100800c010405004403050088000000003001001010000000c0000001000600820000000700000008411008041c011008000000400188204003104040000001800c1106
  | 6, 22 => 0x6000c4020a00880400000020000e102001022020000001c000000384802201070144000000001400000000008010700180208000000198a42900b14c42020000000c000184090a42101000841020000000c000000102c40100000000060000000e000084080000001000c110600000009491008041c0310080000004a21024040020040400000033000a2010000000e000000200000002800c0102a21024040021440c0000002800c51058281440000008404000000300000006000000100031442000000020000a10200000011480188040060084000c11060000000c120288000000003b20c52010000000f05018806000310000000007
  | 6, 23 => 0xcc93208080000003d150020000200202004144060a01100000000080000c202000000180062882000000060000000a000000198a01100800c01070000000e000000000003081000000070020a203404148040000003000000070000000c000000040080080800000060000000400000010140110000000004a68044020021040c000508000000006000000100020040c0062081000000070000000a000084040000002000000060000000c0000002000000028000000600000008000000180000003800c5104409004020000001c00000030000000700004206004004040007081800000040008020200000014006008380000001
  | 6, 24 => 0x18020a0000001800000018000000600014204000000140060083800c01040000000e0010041c00000033208020000000004003044180060081c00062000000000c0030040c00600843000a2010000000200000020000000300000004000000090021480000000028000e102828144000a01880400000034144120160980404000000101c0110000000004000000040002840800000040000000700000008000000100c011000000000600000010000000180000003000000070000000c0000001800608818000610200000010000000140000003800000060000000c0000000c0020083838062000000000c0000001c006288280000006
  | 6, 25 => 0xa01924020000001c006008280081106000000060e0288060a07100000000050000000e000000100020081800000046298840200000004006008280000006000242034530080280429008000000600000010003144140062884000000068000c4020030041c000000380000007000000040000001400000044140a2010000000c000000100000001000000060000000b0500880400000034140e201000000080000001c0000000000000040010020e003204080007081800c1106000242020000001c0080080800000070018a2100000000c000708080000008000000080000001000000030000a1030000000800300414006088300002103
  | 6, 26 => 0xc0021440c0000001000021020001c2040020440c0000003000c010800100206003144200000003001001010000000c0030041c00648814140a2010000000a003004100000002000000070008020ec9320804000108080000002629884060000001800000040000a1030018020a000000128a4010000000007001802080000001000000030000000400000002000000100000003000061030000000c0032040400000020000e1030000000e000000080000002514c820000000008000000200040080800000060000000c0010041c00600840000a1000018a210000000181401100000000030000000e00000010006088300000005
  | 6, 27 => 0x14200003044180000003104402020000c20400304408000000300000007801004020000001e80829000380a2000000000a0000001800428808000000600000004000000180007081800000080018a20a000000100000002c14c5201000000100000001800000030000e101000000100030041c000000300000002000000068521080c0062881800000040008020e0000002280429004140a2000010220c000000000000003c14c020100000006000000101c0510080000006000000040000001c0062882000000060000000a162008069020901800000070018020a120388058a20900d200620100190206000000180000003800c1106
  | 6, 28 => 0xc0000001400000038000000509014403002148040042080800000060018a2060000840400000010000000700000009050288069a201010000000709004400000284080005081000000060000000c000000140000002000000050001c206003204080000002000000060000000a0000000c00000040480e20000000008000000180062884214842010000000c0002840400400808000000600000008000484040000000800000060008020e002144040000004000c01070010a205003208058260101800c110600000001050388000000001a04802030000000e0000001d8a01100904402020000000548104804000000300000004
  | 6, 29 => 0x4000061020010020e000000040000002800000040000c2040000001c0000002000021030018220c000000180000003314c4203000000080000001c00000038000e1030018220c003004068062900800c1106
  | 7, 0 => 0x24200004144000000003800000070000000a000000180060080000000040000000a0000001c0000004000000060000000c0000000c00000010000000800000002000000180000003800c11020000000c00000010000000300000004000000060000001c00000028000000500024200000484000005080000000070000000c000000100000003800000040010a2000000001c000000200000004000142000000001400000040001210100000008000000180000002000000060000000e0000840800070810000000600000008000000140000002800000070000000e000384080064881800000070000000a00028400000000300000003
  | 7, 1 => 0x40021040c006408000000004000042060000002000000030000000400000010002144040000004000801000000000c000000080000003000000060000000e000000200000002000000050000000c000000140007081000000000000000c0000000c00030810000000700190202000000180062881000000080000c2040000001c0000003800801010000000a0000001c0000003000851030000000c000000180000002800801010000000c000000140000001000000060001c20000000018000708000000008000142040000001c00000038000000600000004000000080020081000000080000000c00000020002008100000006
  | 7, 2 => 0xc0000001800030810000000500000008000000140000003001001000000000e0000000c0000003800000070000000e0000001c00000030004010100004200000000180000002800000050000000e00000010000000380000007000142040000001c0000001000000060000000c0000000400000038000000700000008002104040000003800021010000000c0000001c0007080000c01000000000e0000000c00408818000a102000000020000001000000020000a1000000000e00000020004288000000002000000100000001800600808000000400000008004144000000001000000040000000e00000008000000400012100
  | 7, 3 => 0x100000001c00000020000000000000008000000040000003000000060000000e0000001c000000380041103000000080001840c0000002000c9102000000080000001c0005081000000050000000c000000140000004000000040000000e000000100000002800000070000000a0000001c0000001800c81030000000e0000000c0003081000000060001c200000000140000003000401030000000a000000080000002800000040000001000028400000508000000008000000080000001c0082880000c41020000c2020000001c000000300000006000000100000001c0000003000000060000000800000014000000280000006
  | 7, 4 => 0xa0000002000000010000a1010000000e004144000000003800000080000000c0000001400000028000000200000010000084040007080800000040000000e000000100000004000000050000000e000000200000004000000060000000c0000001c0000003000000070020a2020000001000640810000000600000008002004080000003000000000018020400000018000000300000005000142000000840c00050800000000800082202000000000000003000000040000000c0000000c00000038000000700190206000000200000004000000000000000a0000001c0000003800801030000000e00000004000108000000007
  | 7, 5 => 0x800000010000000200000001000000000000002000000020000000300000006002044080000002000000050000c20600000018000000400000006000802040000001000050808000000200024202000000140000003000851020000000c002144080000001000000020000000c000000180000002800000060000001000000010000308180080100000000020000000c00000038000a1000000000e000000200000003800000080000000e000000100005081800000030000000c000000180000002800000040000000c000384000064881000061030000000e000000180000002800000050000001000000014000000400000006
  | 7, 6 => 0xe00000018000000300000006000000080000002000000030000000600000008000284040000003800000070000000a0000000c0000003000c01030000000a00000020000000380000006000000100000001c00000038000000000014200000000180007080000000050000000c000000140060080000000080000000a0000001c00000028000000700014206000000140000002800000050020a200000000180042081000c51010000c2040000840800420810000000600004204000000180005080000121000000000a000284000000003000000080000000c004004000060080800000030000000a00018404000000300000004
  | 7, 7 => 0x4200000000180000002800000070000000e001044080020881000000080000000e00000018000000300000002000000080000000c00000020008410100000010003204080000003800021010000000e0000001c000000280000000001002040000001c0000002000000070000000c000000180005080000000080000000e000000140000003000000080001420000000014000000280000006000242000000001000000040008510100000008000000180000003800061000000000e000284000000004000000060000000e00000018000508000000005000000020000001800800800000e1020000000a00000014000000380000008
  | 7, 8 => 0x182204002004080000002800c010200000010000000200000002800000080000000c000000140000000800000070000000400000010000000280000000000000040000001c0000002000000050000000e000000080000002000c81000000000e00000018000000280000002000000080020040000600818000e1010000000a0000002000000028000000800004204000384080000002000000070000420400000014000000380000005000000080000840c0062881000000060000000a0000001000010818000000100000004000000200000002000000000000000c00000020000000300000006000000060000001c000000000000007
  | 7, 9 => 0xc003104080000002800000040000000c000484000062880800000050000000c0000001c0000003800000040000000a0000001c0000002001051010010220600000018004288180100100000000060032040000000028000000700000002000184080040080000000040000c2040004840000420818000000600000008000000180000004000000030000000a0000001400000030010010100000004000284080005081000000050000000a000000100000003000000050000000e00000014000000380000005000000080000001c0000003800000060000000c0003840c000000080000002000000040000000c006408100085103
  | 7, 10 => 0xe0000000000010800000000300000004000000180005081800c81000001c200000000100000003000000040000000c00000004000000300084102000042040001840800010818000e1030000000800000010000000280000006001002000000000c0000003000000060000000c000000140062881800000070000000c0000001400000018000a1020001c2060000001800070800000a102000000080000001000000038000000700004206000184000000002000811010000c200000000180020081000000050000000e000000180020881800000040000000a000000100000004000000010000000c00038404000000080000005
  | 7, 11 => 0xe0001840c00628818000000400000000000000100000002800000040000000a0000001c00000020000000300004200000000180000003800801030000000c00000020000000300000004000000060000001400000010000e1020000000c000000200062080800801020000000e0000001c000000380000006001802000000001c0005080000000060000000c0000001c0000002800061000000000400000010000908000006101000000040003840c0060881800000050000000c002144000000002000000070000000400000018000000280100100000000080000001c0000003000000070000000c00028404000000100000006
  | 7, 12 => 0xa000000100000003800000060000000c00000008000000400000006000042060003840c0000001800000040000000a00000020000000380000005000822040031440c000508000000005001902000000001400000030000000600014200002004000000003000000020000c2000000001400000020000000000100206000000100000002800411030000000c000000180000001800c0102000000080031040c000000300000004001002020000001000000038000a1010000000a000000100000003000000030000000c0000001800070818000000600000010000000100000003800c91020000000e00000014000000200000000
  | 7, 13 => 0xa00000018000000080000007000000080002840c0000002800c110200014200000000180000003000c010200192202000000080000003000c410300000010000000000000001800401010000000e0000001c0000002000000060000000e0001840c00000030000000700000008000000100000000000000070000000c000000140060881800000020000000a0000000800000030000000000180200003004000003081800000060000000a0000001c000000180000006000042040003840800000010000000000000004000000140000003000c5102000000100000000400200818000a103000000100000000c000000300012100
  | 7, 14 => 0xe0000001c000000380000006001882040000001c0000002000000040000000e0000001400000030000000600000010000284000000003000000040010a20000000010000000000000006000000080000001c0000004000061020000000800000020006008000000007000142000000000c0000003800000020000000e0000001800030800000000500000008000000100000003000000080000000c0000001000408810000a10200102204000000140000003000000020001420600000020000000380000007000000100000001800000030000000700024200000084080064080000000080020a20000018404000000200080100
  | 7, 15 => 0xe000000140000002000000050000000000000004000000300000007000000080000001c0000003000061000000001000028400006488180085100000000080000001000000010000a100000000040021040800000030000000600004204000000180000003800000000000000c0000001000000018000000100000000000000100000001001001000000000c00000004000000380000008000000080000001c00050800000000100000000000484000000002000000060000000e0000001c000000200002100000042000000001800000038000000000200202000384080000003800851020000000a00000004000508180000007
  | 7, 16 => 0x30808000000700190204000000100001080000000050000000e0000001c00000038008010200100204000000040000004000000080000000e0000000400000040000000600000010000000140000001000000070000000c00000014000000380000007
  | 8, 0 => 0x10000000200000000000000000000000000000000000000000000004000000180000000000000000000000800000000000000000000004000000000000000000000000000000000000008000000180000003000000000000000c000000000000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 28
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 60
  | 9 => 52
  | _ => 0
def NN : Nat → Nat
  | 2 => 2
  | 3 => 44
  | 4 => 156
  | 5 => 205
  | 6 => 272
  | 7 => 200
  | 8 => 23
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 2 => 2
  | 3 => 31
  | 4 => 127
  | 5 => 497
  | 6 => 1878
  | 7 => 1050
  | 8 => 26
  | _ => 0
def facts : List SliceFact := [(Restriction9.dom, Restriction9.roots, Restriction9.goal, 8), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 8), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 7), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 7), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 6), (Restriction25.dom, Restriction25.roots, Restriction25.goal, 6), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 179, 8, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction25.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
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
private theorem tagChecked_168 : ∀ i, 168 ≤ i → i < 179 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 168 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 179 → dat.tagsOK i = true := (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split (range_split tagChecked_36 tagChecked_48) (range_split tagChecked_60 tagChecked_72))) (range_split (range_split (range_split tagChecked_84 tagChecked_96) (range_split tagChecked_108 tagChecked_120)) (range_split (range_split tagChecked_132 tagChecked_144) (range_split tagChecked_156 tagChecked_168))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 2 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → dat.check 2 i = true := z2_0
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
private theorem z3_36 : ∀ i, 36 ≤ i → i < 44 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 8 36 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 44 → dat.check 3 i = true := (range_split (range_split z3_0 z3_12) (range_split z3_24 z3_36))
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
private theorem z4 : ∀ i, 0 ≤ i → i < 156 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_12 z4_24)) (range_split z4_36 (range_split z4_48 z4_60))) (range_split (range_split z4_72 (range_split z4_84 z4_96)) (range_split (range_split z4_108 z4_120) (range_split z4_132 z4_144))))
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
private theorem z5_204 : ∀ i, 204 ≤ i → i < 205 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 1 204 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 205 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 (range_split z5_84 z5_96)))) (range_split (range_split (range_split z5_108 z5_120) (range_split z5_132 z5_144)) (range_split (range_split z5_156 z5_168) (range_split z5_180 (range_split z5_192 z5_204)))))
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
private theorem z6_264 : ∀ i, 264 ≤ i → i < 272 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 8 264 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 272 → dat.check 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48))) (range_split (range_split z6_60 (range_split z6_72 z6_84)) (range_split z6_96 (range_split z6_108 z6_120)))) (range_split (range_split (range_split z6_132 (range_split z6_144 z6_156)) (range_split z6_168 (range_split z6_180 z6_192))) (range_split (range_split z6_204 (range_split z6_216 z6_228)) (range_split z6_240 (range_split z6_252 z6_264)))))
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
private theorem z7_192 : ∀ i, 192 ≤ i → i < 200 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 8 192 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 200 → dat.check 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 z7_36)) (range_split (range_split z7_48 z7_60) (range_split z7_72 z7_84))) (range_split (range_split (range_split z7_96 z7_108) (range_split z7_120 z7_132)) (range_split (range_split z7_144 z7_156) (range_split z7_168 (range_split z7_180 z7_192)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_12 : ∀ i, 12 ≤ i → i < 23 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 11 12 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 23 → dat.check 8 i = true := (range_split z8_0 z8_12)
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
end Restriction26
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeae8e8c8eaa8e888eae8e8c8aaa8a888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340282366920938463444927863358058659840, 14, 78)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction26.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (312248685322134634260314060438232410248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [15, 0]⟩, ⟨.and, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114888

theorem PEqualNP.Outside.L_meta_114888 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312248685322134634260314060438232410248 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312248685322134634260314060438232410248 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312248685322134634260314060438232410248 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312248685322134634260314060438232410248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114888.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [15, 0]⟩, ⟨.and, [14, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
