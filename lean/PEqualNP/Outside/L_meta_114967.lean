import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114967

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
def dom : Nat := 0xf000f00000000000f000f0
def goal : Nat := 0xe000a00000000000c00080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (5, 7), (5, 69), (6, 7), (6, 22), (20, 22), (21, 23), (21, 85), (68, 69), (70, 71), (70, 86), (84, 85), (84, 86),
  (4, 7), (4, 22), (4, 23), (4, 69), (4, 71), (4, 85), (4, 86), (5, 87), (6, 87), (20, 87), (21, 87), (68, 87),
  (70, 87), (84, 87), (4, 87)]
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
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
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
  | 3, 0 => 0x7ecd3a246e8cb94480bd3a247e78e8e45ea0d8f480cd1a24
  | 4, 0 => 0x7ebd69628aed7ad3651519f3c6ca2bf5e90d9457ebd19b24afd7aa363d5faf447472c05e8d10e57ebd1a21cafda2336516033466ca2bf668cd9457ecd1a236afd7a744515faf46887abf6c8cd91576d919b28afd7a744395faf566ca2bf4688f0e55eb541b28abd1a23e395faf5a60a2bf669cd9457ed919b20addb2336515faf4664a2bf5e8d11757ec119b28b017a736515f9e3a6ca2bf728cb945
  | 4, 1 => 0xfd7a73651579f3a6ca2bf668d10e5
  | 5, 0 => 0x7ebd19b28259faf466ca05600fd7a318295faf5a8d11467ee17a33651803f5e6c607578ed7a336519faf466ca08600bd19b18015fbd5e8cd9467ebd1a136519faf466ca0d67ee97a336519faf4c8cd9467ec97a336519faf4474d9467ed57a336519faf466cc14680bd19b2839803f465050457ebd1a23651803b5e8cd9457ef17ad3651803f365038457ebd19b28399faf4688d8e672dd7a336519faf466ca1167ec57a336519faf528cd9467ebd1a036519faf4e8cd946
  | 5, 1 => 0x7e8d11e36519faf466ca10600fd794141d5faf4e6ca0e65e8d11f36519faf466ca06600bd19414015faf5c8cd94600bcd940e015faf466ca9467ebd19c36519fbc6c8cd94600bd42336515faf466ca0167ed97a3446d9fb35e8cd9467ebd62336519fb96c8cd94600fd7a344395faf4a8cd9467ebd19b282d9faf466cb1467ebd6aa3651803f5e8ca0a57ebd1a228399faf466cb94600fd19b18115faf466ca02600fd9a336515fbe5e8cd9465ea942336519fb3466ca0e6
  | 5, 2 => 0x1faf466ca0a600fd7a73651403f5e8cd8c5008cd94080140375e8cd9457ebd19b2831802f467cd9457ebd19b280d9faf466ca0f6
  | 6, 0 => 0x1faf466cd1467ebd19b2829803f5e8cd8c57ebd19b28319faf5a8cd9467ebd5233651803f466ca0457ed97a33651803f5e8ca0a500fd79b281d402f466ca0057ef17a336519fb95e8cd94600fd7a336515faf4688d9467ebd19b28399faf466ca136
  | 7, 0 => 0x3f5e8cd945
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xd946329db29f10318bd999b882d989877d76aa570d52cd2c
  | 4, 0 => 0xfae03ea7f1186797ebdf5dffc573f5bbc056ef47b6caf9b3a64f9403a2c34b42a170c92ca0ea773a9e72c51a964d89bd9554f8ec847ead787c59721b7902e2c7756b5afb6f0e16bd6edb9aaa6b50f2a56a662a8b69e36b8f669d09566441de20560165fe5096810f507212e94b8db0844acbbc8312532d4f10c984ac0d64d14b03057a0401b40aef00cc4778
  | 5, 0 => 0xe5778abee39cd4eae2d1d426e1920ad7d4dbe766d0810132c7a66fa2c3885344c0cefb4dc07ae28fbf1239c7baf34367b5940944a95d8ca4a8f630fea836bc5aa4984cce98f8f3ca964d89bd930400dc8ed64b368a9b71d7883bfcf58838732a8804865d87f564f88517e6a47f4908a87c59721b6ca34842685a9384630b3e4b629a7bcf5f4bd8c25926d46a55d94a86525e7efd524f60154c2ce7bf3950f4c23723fb9135d2907932945c6431a43df330fff654304ede762d7dc8561fc4f8a21982df2215bdfd2b159ea566159a5ab515280b2511a91a6b0ff940090ec2e6600d796a090a22dab509ad620006eabf100606d4b403918f480302db0a00b8fa24
  | 5, 1 => 0xfc0dc422fae03ea7f7b5ff19f39781dcf123e449e96cfbb9e67b7a1ae6771dd6e639f709
  | 6, 0 => 0xfd23a97ffc0dc422f7b5ff19e96cfbb9db4e2e32d98e2819b4298564ac4cc0528838732a8160fed566359a51614b6b2d3f511b9026c79dd915280b250d796a0904bad3f3
  | 7, 0 => 0x26c79dd9
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xfe94db89f7171d72f123e449efe3ee25e67b7a1addbebee4dca9a1dbd701e32fd036efedc1f9eb93b6e1c35fb5940944afde9053af79d9a5acce0237a7e47a9e9f03b6789c08996a93a694008e4e85d08ae5434b88a3aa158605ddd672b631617215cab768f4083e66b915705fb9c9ff5563a181527bce504d54edaa42e23c543d6e2bbd32b2ccc231648b562eecd93629f108be26c79dd915c71fcd122d96a011344fb60e06eb290df9e9bc0d4de1fb0c68b38d0595cc8d03f98bc5
  | 5, 0 => 0xb362be3db352ce59ae9dd2ebae31abfaacd77d4fac4cc052a8c5176ea87802b8a873e108a6d964aea12e64f09ff74fd69fe2ca179f29b44f9913b6c9940643229199c6b78739ba5286b456c1839cb4c582551d848160fed580a92ece7ce7f1f47ad9564d7600c49f73ae9a6f706e8afd66359a516273e3df6200a335614b6b2d605acde76002a38d5ef887e25e2d3e1f5b00cb125725d794539bdc874c95d9e94b919514451953c944a557d0427d4492409dad8d3f511b9037f1ee7d373d46d3358e1d55332788c931648b562eecd93626c79dd9265e4e5e22f467b11f500ec61f4b36b51ef0cab01862c72e1129b5230b37f42b098e6c44088e16d904bad3f3
  | 5, 1 => 0xfd23a97ffc9f978ffba68371fb57f8a9fb4568e4faa15712f7171d72f6e5ee4df662678ff5bae4d6f4040dbaf15c3e26ee2b523dec857cefe006cfa3e0005850db4e2e32da279cd3d98e2819d4a261add1852060cea7f39acbde9973cbc01456cb338b59c1b755b8be7223bbbe3f6216bcd82f0fb9aa7bc7b92c23fbb4298564
  | 6, 0 => 0xfba68371f5bae4d6e006cfa3c1b755b8b352ce59ae31abfaacd77d4fa87802b89ff74fd68739ba5273ae9a6f6002a38d37f1ee7d1ef0cab0
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x3000010000300003000030000100000000020000300000c410100003000030000200002c01000000300000c8100000020000100001000000000200000c010000001000030000100001000030000300003c81010000000002000000000000001c4101000030000300003000020000000003c8100
  | 5, 0 => 0x1000020000100000000000000300003000030000000001000000000200002000010000000002000020000100000000030000000003000030000100002000020000300000000000000100001000030000200001000000000000001000030000300000000020000200001000010000000002000030000000002000000000100001000020000100000000010000000000000020000200002
  | 5, 1 => 0x200002000020000100002000030000100003c910200002000000000100000000010000100000000000000000000000000000100002000000000100002000000000200003c9102000010000000001
  | 6, 0 => 0x200002000010000200000000020000200000000000000000001000010000100000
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
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0e0a0e0e0a0a0e0e0e080e0c0a080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320265757102059730301108577278172856320, 5, 69)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xf000f00000000000f000f000000000
def goal : Nat := 0xe000a00000000000e0008000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1246170260807362054288341569560903680, 37, 101)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xff00ff00000000
def goal : Nat := 0xe8008800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(67555025202708480, 49, 53)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction9
namespace Restriction10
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
end Restriction10
namespace Restriction11
def dom : Nat := 0xff00ff000000000000000000000000
def goal : Nat := 0xe800a8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(1324035698926381045275276563951124480, 102, 118)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0xff000000000000
def goal : Nat := 0xe8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f0, 12)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction12
namespace Restriction13
def dom : Nat := 0xff00ff0000000000ff00ff00000000
def goal : Nat := 0xe800a80000000000e8008800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (33, 35), (34, 35), (37, 39), (37, 53), (37, 101), (38, 39), (38, 54), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53),
  (52, 54), (97, 99), (97, 101), (98, 99), (100, 101), (102, 103), (102, 118), (113, 115), (113, 117), (114, 115), (114, 118), (116, 117),
  (116, 118), (32, 35), (32, 39), (32, 51), (32, 53), (32, 54), (32, 99), (32, 101), (32, 103), (32, 115), (32, 117), (32, 118),
  (33, 119), (34, 119), (37, 119), (38, 119), (49, 119), (50, 119), (52, 119), (97, 119), (98, 119), (100, 119), (102, 119), (113, 119),
  (114, 119), (116, 119), (32, 119)]
def dictW : Nat → Nat
  | 0 => 0xee00ee0000000000ee00ee00000000ee00000000000000ee000000000000e000e00000000000e000e000000000cc00cc0000000000cc00cc00000000aa00aa0000000000aa00aa00000000880088000000000088008800000000550055000000000055005500000000330033000000000033003300000000
  | 1 => 0xff00ff000000000000000000000000ff00000000000000ff000000000000f000f00000000000f000f000000000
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
  | 4, 0 => 0xa95435a86435a98725
  | 5, 0 => 0xa98415a9843260a98305a984316a987436a984306
  | 6, 0 => 0xa98435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x62f240dc
  | 4, 0 => 0xf3b57478c52eda6abae85bf2
  | 5, 0 => 0xfea4efb5ee982a38e83debbf5379e59f4bab8f8e3365eb10
  | 6, 0 => 0xdf5e6899
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xf2bbc766df5e6899860702437624261363388df83d38cc491f06a55d
  | 5, 0 => 0xf67630e6e61a8b36e3f8f9e8df5e6899cb4e9612bf38c30ebeb2689aad7f344facbdadea9d4f72159a2d472b91ac171791137ada8737d17a83728d2c8041e50e78d6b3f47843f6326ff210aa51f1c2c451c9d25e515e129646e9ccf941c20fc336c43567334d53f4117bcddd10b0fcf80b9c9a93014ecaaa
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x3225
  | 5, 0 => 0x4473310c4c5184b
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
def facts : List SliceFact := [(Restriction8.dom, Restriction8.roots, Restriction8.goal, 5), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 5), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 5), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 120, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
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
end Restriction13
namespace Restriction14
def dom : Nat := 0xffff000000000000000000000000
def goal : Nat := 0xeaa8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def pairs : List (Nat × Nat) := [
  (97, 99), (97, 101), (97, 105), (98, 99), (100, 101), (102, 103), (102, 110), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110),
  (96, 99), (96, 101), (96, 103), (96, 105), (96, 107), (96, 109), (96, 110), (97, 111), (98, 111), (100, 111), (102, 111), (104, 111),
  (106, 111), (108, 111), (96, 111)]
def dictW : Nat → Nat
  | 0 => 0xaaaa000000000000000000000000aa00000000000000000000000000a0a00000000000000000000000008888000000000000000000000000555500000000000000000000000033330000000000000000000000000f0f00000000000000000000000000ff000000000000000000000000
  | 1 => 0xee00000000000000000000000000ecec000000000000000000000000e0e0000000000000000000000000cccc000000000000000000000000cc88000000000000000000000000cc00000000000000000000000000c8c8000000000000000000000000c0c0000000000000000000000000
  | 2 => 0xfaf0000000000000000000000000fa00000000000000000000000000f8f8000000000000000000000000f0f0000000000000000000000000f0a0000000000000000000000000f000000000000000000000000000eeee000000000000000000000000eecc000000000000000000000000
  | 3 => 0xfff0000000000000000000000000ffcc000000000000000000000000ffaa000000000000000000000000ffa0000000000000000000000000ff88000000000000000000000000ff00000000000000000000000000fcfc000000000000000000000000fafa000000000000000000000000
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
  | 3, 0 => 0xd52074e51874d4d874d51674f51474d65074ed1864d35874d51274b51874dd1874d51c74d52244d55874fc9874d51874d5d874d61854a3d874
  | 4, 0 => 0xd50e24d518712834c385354628ea0d51834d518702ea8c38575461c6bed51875d51872aeb3461d7faa30ebac518750518702775461d754930ebaa4587506a8c3a6a8c391754620ebaa30e65
  | 5, 0 => 0xd51874
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xfbf7e8d2f6b36b68d6f83ca5cd3337fdc80b5792ba9c79d7b3ba84cdaf04bcc8984c60ab762190e372276972644bbe5d6398808b59a9ee645012e91a3f7e256e11f3160c0d728911009ba2f2
  | 4, 0 => 0xeefb2e1ceabe6051e7ff0fa7d0cb992cceaa5551cd5f40bac4f0dddabf6fb868a884d7f8a7c12422a32987418fab096572e6bba7575b7ecb5605db4352db954552d57e073f7e256e3cc9bd3e2fa6186c03fbf3fe
  | 5, 0 => 0x3f7e256e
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
  ⟨dom, goal, roots, pairs, 32, 5, 112, widthAt, 1, 32, 0,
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
end Restriction14
namespace Restriction15
def dom : Nat := 0xffff000000000000ffff00000000
def goal : Nat := 0xeaa8000000000000ea8800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5192217630372313364192902785269760, 37, 101)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xffff00000000
def goal : Nat := 0xea8800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xf0f0f0f000000000f0f0f0f0, 28), (0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction16
namespace Restriction17
def dom : Nat := 0xffff000000000000
def goal : Nat := 0xeae8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f0, 12), (0xff00ff00ff00ff00, 56)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction8.lower
end Restriction17
namespace Restriction18
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeae8ea8800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (33, 35), (33, 41), (34, 35), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (38, 54), (40, 41), (42, 43), (42, 46),
  (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62),
  (60, 61), (60, 62), (32, 35), (32, 39), (32, 41), (32, 43), (32, 45), (32, 46), (32, 51), (32, 53), (32, 54), (32, 57),
  (32, 59), (32, 61), (32, 62), (33, 63), (34, 63), (37, 63), (38, 63), (40, 63), (42, 63), (44, 63), (49, 63), (50, 63),
  (52, 63), (56, 63), (58, 63), (60, 63), (32, 63)]
def dictW : Nat → Nat
  | 0 => 0xf0f0f0f000000000eeeeeeee00000000e0e0e0e000000000cccccccc00000000aaaaaaaa00000000888888880000000055555555000000003333333300000000
  | 1 => 0xffff000000000000ff88ff8800000000ff00ff0000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x21400000e01d80000000000003f7afffffc7f89b6affff39f23b
  | 1 => 0x49300018c18fc135e00031f37fc00c00000003f04950000c60dc4
  | 2 => 0x3f00000fff0001c700007c07c00e380003e03e00
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffddbeb5eb3ffffe44b109113400089052853000002a51299232
  | 1 => 0xffff365ce5cfc7ffffffffffffffffcd973973f1fffd5aed66dcd
  | 2 => 0x7ffffc0fff0483ffff3ffc6fdbfffff8f3e13e92
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0xa87625a85435a97435
  | 5, 0 => 0xa874306a876436a8743260a87305a8743160a87415
  | 6, 0 => 0xa87435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0xf4b35d498b04351c72eec286
  | 5, 0 => 0xc7a95918a126a21a9e09384668c29ff7466a38fd2624cde2
  | 6, 0 => 0xcb5058db
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xd8337799cb60a481cb5058dbaa1743864ce12218
  | 5, 0 => 0xfdcbb879fd6dbe1ff3240c55e6e264acdbe8a029cb5058dbc1317f59afad79d3a9438ef5a1ac64819b9c98728ac917f682179edc7b4160df6c82f499664c34905f2734864d00bdba440cda8134d24ccf340607e12ee046462820a0301679ec4e0ac6ab6405d03a3e048b5e8f
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x243
  | 5, 0 => 0x26a14001125244
  | _, _ => 0
def widthAt : Nat → Nat
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def NN : Nat → Nat
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 5
  | 5 => 27
  | _ => 0
def facts : List SliceFact := [(Restriction3.dom, Restriction3.roots, Restriction3.goal, 5), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 5), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 5), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 64, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 11 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 11 → dat.tagsOK i = true := tagChecked_0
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
def dom : Nat := 0xffffffff000000000000000000000000
def goal : Nat := 0xeae8eaa8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(340277174624079928635746076935438991360, 102, 118)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def goal : Nat := 0xe0e0e0a000000000e0e0e08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(319019586766684685915109528259484712960, 37, 45)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeae8eaa800000000eae8ea8800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (33, 35), (33, 41), (34, 35), (37, 39), (37, 45), (37, 53), (37, 101), (38, 39), (38, 46), (38, 54), (40, 41), (42, 43),
  (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59),
  (58, 62), (60, 61), (60, 62), (97, 99), (97, 101), (97, 105), (98, 99), (100, 101), (102, 103), (102, 110), (102, 118), (104, 105),
  (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (32, 35), (32, 39), (32, 41), (32, 43), (32, 45), (32, 46), (32, 51), (32, 53),
  (32, 54), (32, 57), (32, 59), (32, 61), (32, 62), (32, 99), (32, 101), (32, 103), (32, 105), (32, 107), (32, 109), (32, 110),
  (32, 115), (32, 117), (32, 118), (32, 121), (32, 123), (32, 125), (32, 126), (33, 127), (34, 127), (37, 127), (38, 127), (40, 127),
  (42, 127), (44, 127), (49, 127), (50, 127), (52, 127), (56, 127), (58, 127), (60, 127), (97, 127), (98, 127), (100, 127), (102, 127),
  (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127), (32, 127)]
def dictW : Nat → Nat
  | 0 => 0x50505050000000005050505000000000444444440000000044444444000000003f3f3f3f000000003f3f3f3f00000000333333330000000033333333000000003030303000000000303030300000000022222222000000002222222200000000111111110000000011111111000000000f0f0f0f000000000f0f0f0f00000000
  | 1 => 0xaaaaaaaa00000000aaaaaaaa00000000a0a0a0a000000000a0a0a0a000000000888888880000000088888888000000008080808000000000808080800000000077777777000000007777777700000000707070700000000070707070000000005f5f5f5f000000005f5f5f5f0000000055555555000000005555555500000000
  | 2 => 0xee00ee0000000000ee00ee0000000000ecececec00000000ecececec00000000eaeaeaea00000000eaeaeaea00000000e0e0e0e000000000e0e0e0e000000000dddddddd00000000dddddddd00000000cccccccc00000000cccccccc00000000c0c0c0c000000000c0c0c0c000000000bbbbbbbb00000000bbbbbbbb00000000
  | 3 => 0xffff000000000000ffff000000000000ff88ff8800000000ff88ff8800000000ff80ff8000000000ff80ff8000000000ff11ff1100000000ff11ff1100000000ff00ff0000000000ff00ff0000000000f8f8f8f800000000f8f8f8f800000000f0f0f0f000000000f0f0f0f000000000eeeeeeee00000000eeeeeeee00000000
  | 4 => 0xffffffff000000000000000000000000ffffff8800000000ffffff8800000000ffff888800000000ffff888800000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x491248800000031830218c181e00810428000000007003803807bd952ca1fffffff3832219c19002db36d9fffffff39f3879cf9c07
  | 1 => 0x493249000000031831e18c18e0092a495000000031837418c1b84ffdffefffffffffffe3fffff1ff6d5b6afffffffce7c8be73e47b
  | 2 => 0xffffffffffffffffffffffffffd24c9260000000c60c7863063f8ffffff7fffffffffffffffffe1ff7efbd7ffffffff8ffc7fc7f84
  | 3 => 0x20410a000000001c00e00e01ec0000020000000000000000007800000000000000000000000000000000000000000000000000000
  | 4 => 0xfdfbef5ffffffffe3ff1ff1fe1092a495000000031837418c1b84002001000000000001c00000e036d5b6afffffffce7c8be73e47b
  | 5 => 0x20810400000000c00c00600600092a497000000031837418c1bfc022411a000000001c1ce00e0fec008006000000000007000003f8
  | 6 => 0x71c38e00000003e03e01f01f00124c9260000000c60c7863063f8493249800000031831e18c18fe09ab4d7800000031f37798f9bff
  | 7 => 0x7e03f000000003ffc001ffe0001c70e380000000f80f807c07c0071c38e00000003e03e01f01f003e74f387fffffffe0f887f07c00
  | 8 => 0x1fff0000000000ffffff80000007fc3fe00000003fffe01ffff001f80fc00000000fff0007ff8000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x891224108902484481c00000002a54a944a648b2532472000000000000000000000000000000000193264d18d1868c68c07
  | 1 => 0x112044829429814a14c000000004481120a50a6052853000000000eddbb756bd63eb5eb1dc0000002a54a944a648b2532472
  | 2 => 0x1bb56ed3bdbbaddedddc800000066c59b0e72e697397370000000176cddb6f76f9b7bb7c1c0000004481120a50a605285300
  | 3 => 0xffffffeedfbb7d6bd67eb5eb3ffffffffa24c89242241921120f8ffffffe44a912c4244522122237ffffff80080020000100000088
  | 4 => 0xfffffff56ad5aed66dd36b36e37ffffffd5ab56bb59b74dacdb8dfffffff122448a9429c14a14e23ffffffbb7eedf5af59fad7acff
  | 5 => 0xfffffffe3c78f3e13e89f09f44bfffffff7efdfbf7bf7dfbdfbfdfffffffffffffffffffffffffffffffffe6cd9b2e72e7973973f8
  | 6 => 0xfffffffe3c78f3e13e89f09f44bfffffff7efdfbf7bf7dfbdfbfdfffffff9b366cb9cb9e5ce5cfe3ffffffffffffffffffffffffff
  | 7 => 0xffffffffc07f03ffc101ffe0883fffffff9fbe7ff8dfb6fc6fd9ffffffffe3e78fbe13ec9f09f66bfffffff8f1e3cf84fa27c27d12
  | 8 => 0x3fffffffffe000ffffff8000040fffffffffeffffffffdbffffeffffffffff2bfcbfff154fff8aad
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x2281b698589f79955627d750d589f7943d627de6985
  | 5, 0 => 0x89f6d43cd689f6da60d68a179948f68a06da48f689f75948f689f79960d689f6d548e68a079948f689f6d954d689f79944f689f79a48f689f6d644f689f71948f689f79960f689f6d23ca68a06d960d689f6d850d6
  | 6, 0 => 0x89f6d948f31e27db65848d789f6d948f19c089f6d960d689f6d95523de281b6523cd70227db5123da27db4913ce70227db3c401a27db6523c3789f6d95923de27db6523c9789f6d85123de27db6523c570227db48801a27db6513cd789f6da48f35e27db6583cd789f6d948f1dc089f6d9204689f6d948f05e27db65348f789f6d94903de27de6523cd70227de6523da27db65448f789f6d948f2de27db6523c27
  | 7, 0 => 0x227db6523cd789f6d948f21e27db65244f789f6d96123de27db6523ce70227db48f01a27db6523c470227db64f118089f6d94886
  | 8, 0 => 0x89f6d948f6
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0xe6e1ed23d0333c3b76a8835e6aacf68d5c6b63c9
  | 5, 0 => 0xd6689962c827069ebb42f42fb5189211a6564994818f8d8474664dd36e8118f73beedf102c9c78162aa208b726fa74e6253f137422f30d5118f8fa0e0c0616de0b1085e8
  | 6, 0 => 0xf3760d3cefb0c7a3efaf99b9ecd2362fe030f051da3cbbccd8ce30acd0cf89aec440b303becec5fdbb17b2ebb9bd48c4af529729ac333286a710039398581aeb965dab8c8eaeb0267abee6d46e286f556ca9e23668bb60c35d6416734fc632724f4d38484a3aae7f384f1a15056597f3
  | 7, 0 => 0xbb08db1da7a04a639abdb23591144770620e363f5bdc141a25d3115022f47fdc05c3d06c
  | 8, 0 => 0xba8fe0f3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0xfdbaa915fc409a44f6dd41d1ea40ed31e9615275e4f9e2ace494d89be2d93c4ede024a8bd8ce30acd652dde8d63ce7aed1e3980cd0f94de4cb67ed2cc84c0d1cc7f3baf7c079b822bef3da09be567a1dbcf54861bb2a742cba8fe0f3b92d6b9eb58a4212b508895caf105353ac1f7128ab081de7aa52749aa61c72a2a529661b98d32c6c98438ab99273cda89201336e9196fa4a8fe00f57812cbaff7333f1306578b8de595843ea5174b35b4c95513a4bdc548e3aa03a2938914bb733744ffd30dfa42630cdcdd32eee9a222d650d3e2732fd6a267975e424798f61220243821e5ccf741aea949f196107bb12757061063b3fa8
  | 6, 0 => 0x7e6a531b7a79bc67753b5f2574d8460473fb7fd2718bed016eb3081d6df3834d6c4289196c1941e16bde434f696f06ca6718e7a46665e85f65e71fbc6586eb77638756eb62988b5e61f8ccbd5f7a51055d6f7cdf5c9bbf914ce824914c0889d549cf3cfa4656a77b46354df43f6b10213ef1b8f83c2406903b555e7e365d6c35356b34db33af5dcc3303322332f6e0b03087728c2fde1cf22e696bae2cff8b7e29d296d72837498926f4056326e501e025d3115023cca9152046cd121acbf6281a3f1ecd1761e9d615a6ff00136434e41356c31c11aac3230fcedc0e0f6349030d09478209fa290509baca1f0763656e07512f35071b979105ee353c05ed7011
  | 6, 1 => 0xdb508944dab4b8eed9c3c1a2d935651fd923722bd7d4ae70d6f4b6b3d48296c9d464f1ead330ab63d21f05dbd1a71e7fcef96d1bcd4891edcabb8725c513e6bfc1d1514abf09cfc1ba8fe0f3b811106bb7fe97f5b797f763b745ad36b72287f5b71efd39b1ab5605ab4ec916a7a04a63a56304baa4c8bdd7a2a24f87a2a10d4ea20d68ada1982607a156c845a03bdded9f2ff2d29e7993ff9cddc5ba9c6eeb299bb856859bb575f49b9b028b9b1f5312997e20759860833695e4b162958353cf9480f23e9242a45e91f9ee3e8f035d578e82fe728d576eb58c1424e18bc762188764108c85d9a3b385962c5b83ae03f0830b2e7d82b79ae77f297c2d7ee4c9ea
  | 6, 2 => 0xfcac44e6fb9bb22cfa80cd40fa19d0bbf4c6c3cff4b01ad2f22e46bff1e2c537f0f01717f0d7627bef4fb54be9eae821e8332172e5bcecc4e2de5b50e1478a18de008087
  | 7, 0 => 0xfb22b802f43720a8f21010f8d92d7c52d922681fd40c56a0d00fc450cd4891edc822d3a3c81ff03ec49aec95c00b9db5bb114368ba8fe0f3b09211deb0082ee7a6e5ab919eb6f8a897461c26900c449e89c414e38920ad4486eb166284f87f4267743c3c666231c85d0c603f5bb345d659847931550308e737d73f0433a08544333663a232e3d0e3292ac9b8283aa9202069aead1a52fbfe16c4dd440f481795004b94bc
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0xa408240441100804822010110440203000000074d10080e902090080000002a40824015110080e902090100000000208804054810480000000015344020300000006000000108220100d20412020000000200000000822010000000005000000094d100804000000100000003a40824020000000a902090000000002000000054910080c000000100000001a688040400000014000000210440203a68804034810480c8220100d344020300000003481048069a201015148020300000006411008008220101000000032088040148104804000000100000003a40824014810480a902090000000001
  | 6, 0 => 0x4206000000080020881000000040000420000000000002088000000003001002000020040400000018000a10200108200000184080005080800021010000c2040010440400010800000610000082200000184000000001000000030000c20000008408000000200002100000042000000840c0000001800000040000000a0010040c0000001000000010000c2040001840400400800000610100000008000284000000002000000050000c200000000100001081800401010000000000210400000000200084103000042040010040000010808000000200000008000184080020881800021010000000800018408000000200000004
  | 6, 1 => 0x1082040020040c000000280000001000142020000001000000018000a10300108200001044000001080000411020000000200000010002088000040101000000080000000000000000000a100000000040010040c000000080084103000000060000840400000028000210000000002002104040000000000801020000000400200408000000000006101000802040001840c00000028000a10200000004002004000003081800411010000000a0000001000000020000a10000000008000000140000000000000020008220400210400000000080002102000802000000000c0003080800411000000420200018404000308000000004
  | 6, 2 => 0x8020400000010000000100000001000802000001840000000018000000300082202000184000001081000021020000c20400018408000108000002103
  | 7, 0 => 0x20000000000000008000000000000000000000000000000800000020000000200000004000000040000000800000040000000000000000000000000000000000000040000000400000010000000000000000000000000000000800000010000000000000008000000080000001000000020000000400000010000000300000004000000000000000000000010000000200000000000000080000004
  | _, _ => 0
def widthAt : Nat → Nat
  | 4 => 34
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def NN : Nat → Nat
  | 4 => 5
  | 5 => 17
  | 6 => 28
  | 7 => 9
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 61
  | 6 => 145
  | 7 => 41
  | _ => 0
def facts : List SliceFact := [(Restriction13.dom, Restriction13.roots, Restriction13.goal, 7), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 7), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 7), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 7), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 6), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 35, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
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
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 35 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 24 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 35 → dat.tagsOK i = true := (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 5 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 5 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_12 : ∀ i, 12 ≤ i → i < 17 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 5 12 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → dat.check 5 i = true := (range_split z5_0 z5_12)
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
private theorem z6_24 : ∀ i, 24 ≤ i → i < 28 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 4 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 28 → dat.check 6 i = true := (range_split z6_0 (range_split z6_12 z6_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 9 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 9 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 9 → dat.check 7 i = true := z7_0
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
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeae8ea88eac8aa88
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17361641481138401520, 18, 22)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction22
namespace Restriction23
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal : Nat := 0xe800a800e800a800e8008800c80088
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1324055902107822182753140131936337920, 21, 53)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction13.lower)
end Restriction23
namespace Restriction24
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xeaa80000aaa80000ea880000aa88
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5192217630372313364474373467013120, 14, 46)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction15.lower)
end Restriction24
namespace Restriction25
def dom : Nat := 0xffff0000ffff0000000000000000
def goal : Nat := 0xeaa80000aaa80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(5192217630372313364192902785269760, 78, 110)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction25
namespace Restriction26
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeae8eaa8eae8aaa80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(340277174703306882224190799899808235520, 70, 86)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction25.lower)
end Restriction26
namespace Restriction27
def dom : Nat := 0xff00000000000000ff0000
def goal : Nat := 0xe800000000000000c80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f0, 12), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction27
namespace Restriction28
def dom : Nat := 0xff000000ff000000ff000000ff0000
def goal : Nat := 0xe8000000e8000000e8000000c80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1324035698926381045347052683012341760, 21, 53)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction27.lower)
end Restriction28
namespace Restriction29
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeae80000eae80000eae80000eac80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953139004072225113288479380256849920, 17, 25)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction28.lower)
end Restriction29
namespace Restriction30
def dom : Nat := 0xff00ff0000000000ff00ff
def goal : Nat := 0xe800a80000000000c80088
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(308276084001730439566786560, 6, 22)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction27.lower)
end Restriction30
namespace Restriction31
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeae8aaa800000000eac8aa88
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78919881707896124288626917120, 1, 9)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction30.lower)
end Restriction31
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeae8eaa8eae8aaa8eae8ea88eac8aa88
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 3), (1, 9), (2, 3), (5, 7), (5, 13), (5, 69), (6, 7), (6, 22), (8, 9), (10, 11), (12, 13), (14, 15),
  (14, 30), (14, 46), (17, 19), (17, 25), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (21, 53), (21, 85), (24, 25),
  (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (33, 41), (34, 35), (37, 39), (37, 45), (37, 53), (37, 101), (38, 39),
  (38, 46), (38, 54), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54),
  (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (65, 67), (65, 69), (65, 73), (66, 67), (68, 69),
  (70, 71), (70, 86), (72, 73), (74, 75), (76, 77), (78, 79), (78, 94), (78, 110), (81, 83), (81, 85), (81, 89), (82, 83),
  (82, 86), (84, 85), (84, 86), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (97, 99), (97, 101), (97, 105), (98, 99),
  (100, 101), (102, 103), (102, 110), (102, 118), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 117), (113, 121),
  (114, 115), (114, 118), (116, 117), (116, 118), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126), (0, 3), (0, 7), (0, 9),
  (0, 11), (0, 13), (0, 15), (0, 19), (0, 22), (0, 23), (0, 25), (0, 27), (0, 29), (0, 30), (0, 35), (0, 39),
  (0, 41), (0, 43), (0, 45), (0, 46), (0, 51), (0, 53), (0, 54), (0, 57), (0, 59), (0, 61), (0, 62), (0, 67),
  (0, 69), (0, 71), (0, 73), (0, 75), (0, 77), (0, 79), (0, 83), (0, 85), (0, 86), (0, 89), (0, 91), (0, 93),
  (0, 94), (0, 99), (0, 101), (0, 103), (0, 105), (0, 107), (0, 109), (0, 110), (0, 115), (0, 117), (0, 118), (0, 121),
  (0, 123), (0, 125), (0, 126), (1, 127), (2, 127), (5, 127), (6, 127), (8, 127), (10, 127), (12, 127), (14, 127), (17, 127),
  (18, 127), (20, 127), (21, 127), (24, 127), (26, 127), (28, 127), (33, 127), (34, 127), (37, 127), (38, 127), (40, 127), (42, 127),
  (44, 127), (49, 127), (50, 127), (52, 127), (56, 127), (58, 127), (60, 127), (65, 127), (66, 127), (68, 127), (70, 127), (72, 127),
  (74, 127), (76, 127), (78, 127), (81, 127), (82, 127), (84, 127), (88, 127), (90, 127), (92, 127), (97, 127), (98, 127), (100, 127),
  (102, 127), (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xee00ee00ee00ee00ee00ee00ee00ee0077007700770077007700770077007700550055005500550055005500550055004400440044004400440044004400440033003300330033003300330033003300220022002200220022002200220022001100110011001100110011001100110000ffff0000ffff0000ffff0000ffff
  | 1 => 0x33332222333322223333222233332222332233223322332233223322332233223030303030303030300030003000300022222222222222222222222222222222222222222222222222002200220022001f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1111111111111111111111111111111100ff00ff00ff00ff00ff00ff00ff00ff
  | 2 => 0x444444444444444444444444444444443377337733773377337733773377337733337777333377773333777733337777333333ff333333ff333333ff333333ff33333333333333333333333333333333333333333333333333003300330033003333333333333333000000000000000033333300333333003333330033333300
  | 3 => 0x555555555555555555ff55ff55ff55ff5555555555555555555555555555555555555555000000007777777700000000555555550000000055ff55ff0000000055555500555555005555550055555500555544445555444455554444555544445544554455445544554455445544554450705070507050705070507050705070
  | 4 => 0x707070707070707000000000000000007070707000000000707070700000000070700000707000007070000070700000666666666666666666666666666666665577557755775577557755775577557755557777555577775555777755557777555555ff555555ff555555ff555555ff55555555555555557777777777777777
  | 5 => 0x8888880088888800888888008888880077777777777777777777777777777777777777777777777777007700770077007777777777777777000000000000000077777777000000007777777700000000777700007777000077770000777700007700770077007700770077007700770070707070707070707070707070707070
  | 6 => 0xaa00aa00aa00aa00aa00aa00aa00aa00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a88888888888888888a0a0a0a0a0a0a0a0a000a000a000a000a0a0a0a0a0a0a0a08080808080808080999999999999999999999999999999998888888888888888888888888888888888888888888888888800880088008800
  | 7 => 0xaaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa0000000000000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaa8888aaaa8888aaaa8888aaaa8888aaa8aaa8aaa8aaa8aa88aa88aa88aa88aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa88aa88aa88aa88aa22aa22aa22aa22aa22aa22aa22aa22
  | 8 => 0xc0c0c000c0c0c000c0c0c000c0c0c000c080c080c080c080c080c080c080c080bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb00bb00bb00bb00aabbaabbaabbaabbaabbaabbaabbaabbaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa88aa88aa88aa88aaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 9 => 0xcccccc88cccccc88cccccc88cccccc88cccccc00cccccc00cccccc00cccccc00cccc8888cccc8888cccc8888cccc8888cccc0000cccc0000cccc0000cccc0000cc88cc88cc88cc88cc88cc88cc88cc88cc44cc44cc44cc44cc44cc44cc44cc44cc00cc00cc00cc00cc00cc00cc00cc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 10 => 0xe0e0e0e0e0e0e0e00000000000000000e0e0e0e000000000e0e0e0e000000000e0e0e0a0e0e0e0a0e0e0e0a0e0e0e0a0e0e00000e0e00000e0e00000e0e00000e000e000e000e000e000e000e000e000ddddddddddddddddddddddddddddddddccddccddccddccddccddccddccddccddcccccccccccccccccccccccccccccccc
  | 11 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae8eae8eae8eae8eae8eae8eae8eae8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e88888888888888888e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0e0c0e0c0e0c0e0e0e0e0e0e0e0e0e000e000e000e000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0
  | 12 => 0xeeee8888eeee8888eeee8888eeee8888eeee0000eeee0000eeee0000eeee0000eecceecceecceecceecceecceecceeccee88ee88ee88ee88ee88ee88ee88ee88ee00ee00ee00ee00ee00ee00ee00ee00ecececececececececececececececececececececececececccecccecccecccececececececececcccccccccccccccc
  | 13 => 0xeeeeeeeeeeeeeeeeee00ee00ee00ee00eeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeeeeeeeee0000000000000000eeeeeeee00000000eeeeeeee00000000eeeeeecceeeeeecceeeeeecceeeeeecceeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaacccccc00cccccc00eeeeee00eeeeee00eeeeee00eeeeee00
  | 14 => 0xf0e00000f0e00000f0e00000f0e00000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f080f080f080f080f0a0f0a0f0a0f0a0c080c080c080c080f070f070f070f070f070f070f070f070f000f000f000f000f000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecceecceecceecc
  | 15 => 0xf0f0a0a0f0f0a0a0f0f08080f0f08080f0f0a0a0f0f0a0a0f000a000f000a000f0f0a0a0f0f0a0a0c0c08080c0c08080f0f08080f0f08080f0f08080f0f08080f0f00000f0f00000f0f00000f0f00000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e00000000000000000f0e0f0e000000000f0e0f0e000000000
  | 16 => 0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0a0a0f0f0f0f0c0c08080f0f0f0f0a0a0a0a0f0f0f0f0a000a000f0f0f0f0a0a0a0a0f0f0f0f080808080f0f0f0f000000000f0f0f0f000000000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0a0a0f0f0a0a0f0f0a000f0f0a000
  | 17 => 0xf8f8f8f888888888f8f8f8f888888888f8f88888f8f88888f8f88888f8f88888f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f080f080f080f080f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f08080808080808080
  | 18 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcccccccccccccccccfafafafaaaaaaaaafaf0faf0aa00aa00fafafafaaaaaaaaaf8f8f8f888888888faf8faf8faf8faf8faf8faf8faf8faf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f8f0f8f0f8f0f8f8f8f8f8f8f8f88888888888888888
  | 19 => 0xff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff330000000000000000ff33ff3300000000ff33ff3300000000ff22ff22ff22ff22ff22ff22ff22ff22ff11ff11ff11ff11ff11ff11ff11ff11ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff0000000000ff00ff0000000000
  | 20 => 0xffaaffaa00000000ffaaffaa00000000ffaaff88ffaaff88ffaaff88ffaaff88ffaacc88ffaacc88ffaacc88ffaacc88ffa0ffa0ffa0ffa0ff80ff80ff80ff80ff88ff88ff88ff88ff88ff88ff88ff88ff77ff77ff77ff77ff77ff77ff77ff77ff55ff55ff55ff55ff55ff55ff55ff55ff44ff44ff44ff44ff44ff44ff44ff44
  | 21 => 0xffccff88ffccff88ffccff88ffccff88ffccaa88ffccaa88ffccaa88ffccaa88ffbbffbbffbbffbbffbbffbbffbbffbbffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff88ff88ff88ff88ffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaffaaffaacc88cc88cc88cc88ffaaffaaffaaffaa0000000000000000
  | 22 => 0xffeeffeeffeeffee0000000000000000ffeeffee00000000ffeeffee00000000ffee0000ffee0000ffee0000ffee0000ffecffecffecffecffccffccffccffccffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe000000000ffe0ffe000000000ffddffddffddffddffddffddffddffddffccffccffccffccffccffccffccffcc
  | 23 => 0xffff1f1fffff1f1fffff1f1fffff1f1fffff1111ffff1111ffff1111ffff1111ffff0000ffff0000ffff0000ffff0000fffcfffcfffcfffcffccffccffccffccfff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ffc0ffc0ffc0ffc0fff0ffa0fff0ffa0ffc0ff80ffc0ff80ffeeffeeffeeffeeffeeffeeffeeffee
  | 24 => 0xffffaaaaffffaaaacccc8888cccc8888ffffaa88ffffaa88ffffaa88ffffaa88ffff8888ffff8888ffff8888ffff8888ffff8888ffff8888ffff8800ffff8800ffff5555ffff5555ffff5555ffff5555ffff555500000000ffff555500000000ffff3333ffff3333ffff3333ffff3333ffff3333ffff3333ffff3300ffff3300
  | 25 => 0xffffe0e0ffffe0e0ffffe0e0ffffe0e0ffffe0e000000000ffffe0e000000000ffffccccffffccccffffccccffffccccffffcccc00000000ffffcccc00000000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaa00ffffaa00ffffaaaaffffaaaaffff8888ffff8888ffffaaaaffffaaaaff00aa00ff00aa00
  | 26 => 0xffffff00ffffff00ffffff00ffffff00ffffff00ffff0000ffffff00ffff0000ffffff0000000000ffffff0000000000ffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeffcceeccffcceeccffffeeeeaaaaaaaaffffeeccaa00aa00ffffeeeeaaaaaaaaffffcccc88888888ffffeeee00000000ffffeeee00000000
  | 27 => 0xffffffaaffffffaaffffffaaffffffaaffffffaaffffffaaffccff88ffccff88ffffffaaaaaaaaaaffffff8888888888ffffffaaaaaaaaaaffffff0000000000ffffffaa00000000ffffffaa00000000ffffff88ffffff88ffffff88ffffff88ffffff8888888888ffffff8888888888ffffff8800000000ffffff8800000000
  | 28 => 0xffffffffa0a0a0a0ffffffff80808080ffffffff88888888ffffffff88888888ffffffff33333333ffffffff33003300ffffffff11111111ffffffff11111111ffffffff00550055ffffffff00550055ffffffff00000000ffffffff00000000ffffffccffffffccffffffccffffffccffffffcc00000000ffffffcc00000000
  | 29 => 0xffffffffffffffff0000000000000000ffffffffffffaaaaffffffffff00aa00ffffffffffffaaaaffffffffcccc8888ffffffffcccc8888ffffffffcccc8888ffffffffaaaaaaaaffffffffaa00aa00ffffffffaaaaaaaaffffffff88888888ffffffffaa88aa88ffffffffaa88aa88ffffffffa0a0a0a0ffffffffa000a000
  | 30 => 0xffffffffffffffffcccc8888cccc8888ffffffffffffffffcc88cc88cc88cc88ffffffffffffffffaa88aa88aa88aa88ffffffffffffffff8888888888888888ffffffffffffffff5555555555555555ffffffffffffffff4444444444444444ffffffffffffffff1111111111111111ffffffffffffffff0055005500550055
  | 31 => 0xffffffffffffffffff88ff88ff88ff88ffffffffffffffffff55ff55ff55ff55ffffffffffffffffff11ff11ff11ff11ffffffffffffffffff00ff00ff00ff00ffffffffffffffffee00ee00ee00ee00ffffffffffffffffddddddddddddddddffffffffffffffffccccccccccccccccffffffffffffffffcccccc00cccccc00
  | 32 => 0xffffffffffffffffffccffccffccffccffffffffffffffffffccff88ffccff88
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8a145051428d05fffffffffffffc19c02e0ce01706700f60f980760408202085120a0000000000000003801c01c00e00e01ec1e300ee20410104001003fffffffffffff0600080300040180000002000040fe07f81fc07ffffffffffffffe001fff000fff8007fff0003fff
  | 1 => 0x62c30b0c78b0f0000000000000007c1de03e06f01f07fe0f781ff1c78e1e38f1e1ffffffffffffff83f83fc1fc0fe0fe0ffc1ff03fe30e1838614182bfffffffffffff07807c03c01e01e01c2003806202141050428105000000000000000300e801803400c038400300c4
  | 2 => 0x20410100000000000000000000001c00e00e00700000000000001ffbfeefff3eee7fffffffffffffffffc7fffc73fffff01fe1f1c1f654b152ca15143fffffffffffffce0c886700a433832006420280471e3878e3c787fffffffffffffe0fe0ff07f03f83f83ff07fc0ff
  | 3 => 0x5a06d01b42dd050000000000000339c00f9ce007ce700f79f98076a68d2a34d5b2aa0000000000000643e41f21c50f90f91ef3e314ed244911208101000000000000000c60c0863008430030006000200010208082144828000000000000000e007007003803807b078c03b
  | 4 => 0xdb56d55b6add55ffffffffffffff39f22f9ce297ce7c8f79f98a76b6adaab450a0a00000000000000673e45f39c52f901900320014016d5b55400000000000000000000ce7c8be738a5c00000000000002da16a85b42ea8000000000000019cf900ce7140673e400cfcc500
  | 5 => 0x24a92aa49522aa00000000000000c60dd0631d6831837086067589befdebf7dfbebffffffffffffffe7fe7ff3fc5ff9ff9fff3ff17ff6ffb7fedff77fffffffffffffffce7fffe73ffff39ffffe7e7fffedbf6afdb7eeafffffffffffffff9cf9ffce717fe73e7ffcfcc5ff
  | 6 => 0x7dc3ef0fb876f000000000000003fe3e01ff1f80ff8f801f0e7e00f957d55f2aed5400000000000007fc1ba3fe3ad1ff06e13e1ceb11d7aebebaf5cbe80000000000000f98ff47cc7fa3e63fc27c19fe224992664932666000000000000018c18f0c60f3863063f8c7c3cf8
  | 7 => 0xfdfbefeffffffffffffffffffffffe3ff1ff1ff8fffffffffffffffbf7dfdf7aedf5fffffffffffffffc7fe3fe3ff1ff1fe13e1cff11f7e0003ffe00000000000000000ff8ffc0000003ffffff80000003efc0007ffc00000000000000001ff1ff80000007ffffff0000000
  | 8 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdfff7fedfffffffffffffffffc7ffffe3fffff1ffffe1cfffff7ffbffeffdbfffffffffffffffff8fffffc7ffffe3ffffc39ffffefdf7f7ffffffffffffffffffffff1ff8ff8ffc7fffffffffffff
  | 9 => 0x49324cc0000000000000000000031831e18c1e7000000000000000926000124c0000000000000000063063c00000018c18fe00000001200900240130000000000000000c60000630000318000063e000013569d5a6bd5d78000000000000063e6ef31feb798f9bff37bfaff
  | 10 => 0x7ffc000fff800000000000000003fffffe000000ffffffe0000000fc07e01f80fe0000000000000007ff8003ffc001ffe0003fff0001c70e3c38e1c3c00000000000000f80f807c07e03e03e007c01f8024992664932666000000000000018c18f0c60f3863063f8c7c3cf8
  | 11 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffff8e1c3c00000000000000fffffffffffffe03e007c01f803ffffff800000000000000000001ffffffffffff80000000000000
  | 12 => 0x1b2a58a9650a8a1fffffffffffffe7064433805219c19003210140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x410080000000000000000000000000000001e01e000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x410080000000000000000000000000000001e01e000e000000000000000000000000000000000000000000000000000000010208082144828000000000000000e007007003803807b078c03b
  | 15 => 0x20410100000000000000000000001c00e00e00700000000000000040820200000000000000000000003801c01c00e00000000000000080040010024000000000000000007000003800001c00003c6000010008002004800000000000000000e0000070000038000078c000
  | 16 => 0x8a145051428d05fffffffffffffc19c02e0ce01706700f60f980760408202085120a0000000000000003801c01c00e00e01ec1e300ec081040400000000000000000000007003803801c0000000000000010208080000000000000000000000e00700700380000000000000
  | 17 => 0x80000008000000000000000000000001c000000000000700000001000000100000000000000000000000038000000000000e0036d5b556dab7557fffffffffffffce7c8be738a5f39f23de7e629dadab6aad142828000000000000019cf917ce714be406400c800500
  | 18 => 0x20810a041020a000000000000000c00c00601d0030030006007400495255492a4554000000000000018c1ba0c63ad06306e10c0ceb108204281040828000000000000003003001807400c00c001801d0000100440020044000000000000000000e0000e30000038000038c0
  | 19 => 0x24812a049022a000000000000000c60c00631d003183000606740049025409204540000000000000018c1800c63a006306000c0ce80090048012008800000000000000031800018c0000c600001818000120090024011000000000000000063000031800018c00003030000
  | 20 => 0x80000008000000000000000000000001c0000000000007001fbf7dfdf7aedf5fffffffffffffffc7fe3fe3ff1ff1fe13e1cff12b2e5ab96549aabfffffffffffff37837c1bc75e0de0dc21839d62125495524a9155000000000000006306e8318eb418c1b843033ac4
  | 21 => 0x200880000000000000000000000001c0001c6000000000000000004000000c0000000000000000000003800000000000fe00000000000020000822100000000000000000000000700000003c03c1c1c000000000004000000000000000000000000000000000000780000
  | 22 => 0x20088006088c000000000000000001c0001c6000007f00f071f000401100080110000000000000000003800038c00000e00000e30000802200000200000000000000000007000071800000000001c0000100440020044000000000000000000e0000e30000038000038c0
  | 23 => 0x224189046898d0000000000000001c1ce00fc6700707f60f1f1f6004011000c1118000000000000000003800038c00000fe01e0e3e000802200182230000000000000000007000071800001fc03c1c7c00100440000000000000000000000000e0000e3000000000000000
  | 24 => 0x20810a041020a000000000000000c00c00601d0030030006007400495255492e555c000000000000018c1ba0c63ad06306ff0decebf092a4aa92548aa8000000000000031837418c75a0c60dc21819d62125495524a9155000000000000006306e8318eb418c1b843033ac4
  | 25 => 0x26013004c02b0000000000000000c7c00063e00031f00006f780004c026009805600000000000000018f8000c7c00063e0000def000092a4aa92548aa8000000000000031837418c75a0c60dc21819d621040850208105000000000000000600600300e8018018003003a00
  | 26 => 0x26a93aa4d52baa00000000000000c7cdd063fd6831f37086f7f5884d0a7429a5574a000000000000018f981cc7fa0e63e61ecdefe8ec9a14e852408a80000000000000031f30398ff41cc60c001819d0013409d026815d00000000000000063e60031fe8018f980037bfa00
  | 27 => 0x26ad3ab41020a000000000000000c7cdde63fd6f300300060074004d5a75692a4554000000000000018f9bbcc7fade6306e10c0ceb109ab4eac0000000000000000000031f37798ff5bc0000000000000135600026bc0000000000000000063e6ef00000018f9bff0000000
  | 28 => 0x49324cc9264ccc000000000000031831e18c1e70c60c7f18f879f08204181040818000000000000006006003003c018018003000f0009ab4ead35eaebc000000000000031f37798ff5bcc7cdff9bdfd7f93569d5a4a91550000000000000063e6ef31feb798c1b843033ac4
  | 29 => 0x4002000800480000000000000003000001800000c0000018f000008204181044918800000000000006006003003c0180181e31e0f0e1040830208103000000000000000c00c0060078030030006001e002081060000004000000000000001801800c00f0000000000003800
  | 30 => 0x48024009004c00000000000000031800018c0000c6000018f80000824419104c919800000000000006006383003cc18018fe31e0f3e1048832000000000000000000000c00c706007980000000000000020900004130000000000000000018018e000000060063f80000000
  | 31 => 0x48024009004c00000000000000031800018c0000c6000018f80000900480100080000000000000000630000318000180000030000001200900000000000000000000000c600006300000000000000000024012004802600000000000000018c0000c600006300000c7c0000
  | 32 => 0x49300009260000000000000000031831e0000000c60c7f000000009204981244998800000000000006306003183c018c181e31f0f0e1208922241932300000000000000c6007063071831801fc63e1c7c24012004802600000000000000018c0000c600006300000c7c0000
  | 33 => 0x49324cc0000000000000000000031831e18c1e7000000000000000926480124c0000000000000000063063c31800018c18fe0000000124c000249800000000000000000c60c7800000031831fc000000024980004930000000000000000018c18f000000063063f80000000
  | 34 => 0x49324cc82040c0000000000000031831e18c1e70c00c001800780092649990408180000000000000063063c3183ce18018003000f00124c933001002200000000000000c60c7863079c00001c00001c6024992660000000000000000000018c18f0c60f3800000000000000
  | 35 => 0x49300009260000000000000000031831e0000000c60c7f0000000090048012009800000000000000063000031800018c000031f0000365cb372cb97373fffffffffffffce0cf86707bc33833fc67e1efc24992664932666000000000000018c18f0c60f3863063f8c7c3cf8
  | 36 => 0x49324cc9264ccc000000000000031831e18c1e70c60c7f18f879f0926499924c9998000000000000063063c3183ce18c18fe31f0f3e124c933249933300000000000000c60c7863079c31831fc63e1e7c24992660000000000000000000018c18f0c60f3800000000000000
  | 37 => 0x6dbb6eedb76eee00000000000003de3df1ef1f78f78f7f9efe7df8db76ddc92a455400000000000007bc7be3de3ef06306e10c0ceb112cd040649800000000000000000c67c7b803801f1831fc0000000259a080c930000000000000000018cf8f7007003e3063f80000000
  | 38 => 0xf9d3cf4f3874f0fffffffffffffff83e21fc1f90fe0f801f087e00e3871e1c70e1e000000000000007c07c03e03f01f01f003e00fc01c7000038e000000000000000000f80f800000003e03e00000000038e000071c000000000000000001f01f000000007c07c000000000
  | 39 => 0xfbd7df5f7afdf5fffffffffffffff9fe2ffcff97fe7f8f7ff9fe76f7afbea000000000000000000007f3fc5ff9ff2e00000000000001ef50003dea00000000000000000fe7f8b8000003f9fe3d800000039e3cf8f3d7cfa80000000000001f0ff07f87fc3fc3fc7bff8ff3b
  | 40 => 0x71c38f0e3870f000000000000003e03e01f01f80f80f801f007e01fffffffffffffffffffffffffffffffffffffffffffffffffffffff7efbfbef5dbebfffffffffffffff8ffc7fc7fe3fe3fc27c39fe23af5d7d75eb97d00000000000001f31fe8f98ff47cc7f84f833fc4
  | 41 => 0x73c4000e7a800000000000000003e1fe0e000000f87f8f60000000e7873e1cf0f3e000000000000007c3fc03e1ff01f0ff003fe3fc01ca0e683941e6800000000000000f873007c3f403e1cc007fc7d0038e1c7871c387800000000000001f01f00f80fc07c07c00f803f00
  | 42 => 0x73c79f1e3870f000000000000003e1fe0ff0ff87f80f801f007e00e78f3e3c70e1e000000000000007c3fc1fe1ff0ff01f003e00fc01cf1e7c504082800000000000000f87f83fc3fe1cc00c001801d0039e3cf8800000000000000000001f0ff07f87fc380000000000000
  | 43 => 0x75c3af0eb872f000000000000003e63e01f31f80f98f801f067e00e807401d00e40000000000000007cc0003e60001f300003e0c0003ef5f7d7debf7d7ffffffffffffffe7f8bff3fe5ff9fe3dffe7f9db9e3cf8f3d7cfa80000000000001f0ff07f87fc3fc3fc7bff8ff3b
  | 44 => 0x71e38f8e3e78fc00000000000003e03fc1f01fe0f80fff1ff07ff0e3c0001c7c000000000000000007c07f80000001f01ffe00000003f7efbfbef5dbebfffffffffffffff8ffc7fc7fe3fe3fc27c39fe23af5d7d75eb97d00000000000001f31fe8f98ff47cc7f84f833fc4
  | 45 => 0x77efbfb000000000000000000003e7ffdff3ffef00000000000000efd8001dff000000000000000007cfffbc000001f3ffffc0000001d80ec03b01ec000000000000000f9f0007cf8003e7c0007fde0003af5d7d75eb97d00000000000001f31fe8f98ff47cc7f84f833fc4
  | 46 => 0x79f3cfcf3e7cfc00000000000003f83fe1fc1ff0fe0fff1ff87ff0f3e79f9c78e1f000000000000007f07fc3f83fe1f01fe03e00ff01e70f3c38e1c3c00000000000000fe0f807f07e03e03e007c01f803bf7dfdf7ffdff80000000000001f3ffeff9fff7fcfffffffbffff
  | 47 => 0xffdff77ff9ff73fffffffffffffffffe3fffe39fffff80ffff8e0ffea7ea9fd0fea1ffffffffffffffffe443ffc521fff9003fff1401f80fc03f01fc000000000000000fff0007ff8003ffc0007ffe0003efdf7f75eb97d00000000000001ff1ff8ff8ffc7cc7f84f833fc4
  | 48 => 0xfffbffeffd7ffafffffffffffffffffff1fffff8fffff09fffff88fff0001ffa000000000000000007ffffe0000001ffffe100000003fd5fd57fabfd57ffffffffffffffffc8bfff8a5ffff23dfffe29dbfabfaaff43fa800000000000001fff917fff14bfffe400fffc500
  | 49 => 0x7e07f01480220000000000000003ffc00fffe00731800006060000fc07e01f80fe0000000000000007ff8003ffc001ffe0003fff0001f80fc03f01fc000000000000000fff0007ff8003ffc0007ffe0003f01f807e03f8000000000000001ffe000fff0007ff8000fffc000
  | 50 => 0x7e07f01fc2ff0500000000000003ffc00fffe007fff00f7fff8076fc0fe03f80fe0000000000000007ff801fffc00fffe0003fff0001f81fc07f01fc000000000000000fff003fff801fffc0007ffe0003f03f80f00380000000000000001ffe007fff003fc00000f800000
  | 51 => 0x7e23f88fc67f8c00000000000003ffc1c1fffc60fff07f1ffff1f0fc40001f8c000000000000000007ff8380000001ffe0fe00000001faafeabf55fea80000000000000fff3747fff5a3ffcdc27fffd623f540007ea800000000000000001ffe6e80000007ff9b840000000
  | 52 => 0x7eaffabe9572aa00000000000003ffcddffffd6ff983709f067588fd58203faa000000000000000007ff9bbc01c00fffe6e100000001fab0407f5400000000000000000fff377803801fffcdc200000003f560007ebc00000000000000001ffe6ef0000007ff9bff0000000
  | 53 => 0x7fc3ff0ff87ff000000000000003fffe01ffff80ffff801ffffe00ff87e01ff0fe0000000000000007fffc03ffc001ffff003fff0001ff00003fe000000000000000000ffff800000003fffe0000000003f57fd5febffd780000000000001ffe6effffeb7fff9bffffffaff
  | 54 => 0x7fc4000ffa800000000000000003fffe0e000000ffff8f60000000ff87fe1ff0ffe000000000000007fffc03ffff01ffff003ffffc01ff00003fe000000000000000000ffff800000003fffe0000000003fe00007fc000000000000000001ffff000000007fffc000000000
  | 55 => 0x7fc7ff1ffafff500000000000003fffe0fffff87ffff8f7ffffe76ff8ffe3d70e5e000000000000007fffc1fffff0ff31f003e0cfc01ff10407fe000000000000000000ffff83803801ffffe0000000003fe2080ffc000000000000000001ffff07007003ffffc000000000
  | 56 => 0xfffc60efff860afffffffffffffffffffe0f0078ffffffe00e0188fff8001fff000000000000000007fffffc000001ffffffc0000001ffaffebff5ffe80000000000000fffff47ffffa3ffffc27ffffe23ff40007fe800000000000000001ffffe80000007ffff840000000
  | 57 => 0x7ffc000fff800000000000000003fffffe000000ffffffe0000000fff8001fff000000000000000007fffffc000001ffffffc0000001fffb557fff41400000000000000ffffffe738a5fffffffe4002807fff62a7ffea287fffffffffffffffffffce01487ffffffc840500
  | 58 => 0x7ffc101fff800000000000000003fffffe00e007ffffffe0000000fff8203fff000000000000000007fffffc01c00fffffffc0000001fff0003ffe00000000000000000ffffff8000003ffffff80000003ffe0007ffc00000000000000001ffffff0000007ffffff0000000
  | 59 => 0x7ffffff000000000000000000003ffffffffffff00000000000000ffffe03fffe00000000000000007ffffffffc00ffffffffe000001ffffc07ffe88000000000000000fffffffff801fffffff98180003ffe9007ffd10000000000000001ffffff3180007ffffff3030000
  | 60 => 0xffffffffbd76faffffffffffffffffffffffffffff8ff09f0e7f88ffffffe92a455400000000000007fffffffffffe6306e10c0ceb13ffffffeca15143ffffffffffffffffffffffffff38320064202807ffffff8c283057fffffffffffffffffffffffff83c038400700c4
  | 61 => 0x7ffffff480220000000000000003ffffffffffff31800006060000ffffffe820414000000000000007fffffffffffe6006000c00e801ffffffc00000000000000000000ffffffffffffc00000000000003ffffff800000000000000000001ffffffffffff80000000000000
  | 62 => 0x7ffffff41020a000000000000003ffffffffffff30030006007401ffffffff7aedf5ffffffffffffffffffffffffffff1fe13e1cff11ffffffd2548aa80000000000000ffffffffffffcc60dc21819d623ffffffa48115000000000000001ffffffffffff98c18003033a00
  | 63 => 0x7ffffffe3870f000000000000003fffffffffffff80f801f007e01ffffffff7aedf5ffffffffffffffffffffffffffff1fe13e1cff13fffffffce1d3c3fffffffffffffffffffffffffff83e007c21f803fffffff1c387800000000000001fffffffffffffc07c00f803f00
  | 64 => 0x1fffffffaf5cbe80000000000000fffffffffffffe63fc27c19fe23fffffff5c397800000000000001fffffffffffffcc7c00f833f00
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x408102040000008802404401202200c00c00040000000000000000810204080000011004808802404401801800080000000000000000000000000000000000000000000000000000000000000000000000fe03f80fc07e001f7f000bdf8007ddf0002f7f
  | 1 => 0xe1c3870e1870c1ec1760f607b07b05da0de81da00000000000000181060418004003902481c80a40e4098019802800000000000000020008002000800500400280100140100003004000000000000000040010004001000a008005002002802000060080
  | 2 => 0x54a952a50a285129922c94c29648448a49a10a640000000000000064c993264d3268c68c3463431a31a301c6070c1c0000000000000000000000000000000000000000000000000000000000000000000070e1c3870c3860f60bb07b03d83d82ed06f40ed
  | 3 => 0x54a952a54a285129922c94c2964a648e49e10a6400000000000000a952a54a9450a253245929852c94c91c93c214c800000000000001122448902081042240921108490010282280218000000000000002a54a952a5142894c9164a614b25324724f08532
  | 4 => 0x54a952a54a285129922c94c2964a648e49e10a6400000000000000a952a54a1450a253245929852c908914934214c80000000000000152a54a80000004a648b2530a580000200200010000000000000002a50a942a5142894c9044a614225324324f08512
  | 5 => 0x890220089042029429814a1840a50a60140c610000000000000000b952e54b9454a27b26593d85ac9ec99c93da16c80000000000000156a54a9568a144a6eab2534a5929bab92785299000000000000002a5ea97aa5d42e94c93f4a615fa5324ff4f0857f
  | 6 => 0x890220089042029429814a1840a50a60140c610000000000000001120440112084052853029430814a14c02818c200000000000000022408802241080a50a605286102942980503184000000000000000468518146821014e54d2a72c295395360a6630a0
  | 7 => 0x89022008f1c70e9429814a1840a7ba75b45ee19a00000000000001120440112084052853029430814a14c02818c200000000000000022400003768000a50a600004003bdbb990101000000000000000004480000478c0014a14c000080053dd3ad0202000
  | 8 => 0x8d0a3028d042029ca9a54e5852a72a6c14cc614000000000000001135445513484a528775a9435ad4a1dd4a818d6c800000000000002247881e247083a50a7dd2861ee9429e6d0318768000000000000044811006ed35294a14c0a50c2077b7732eb6b592
  | 9 => 0xcd8b32200000039cb9a5ce5a5200000800800040000000000000019b100019b00007397348002001ce5cdc0080800000000000000003300cc03301880e7204073921039c811073b0840000000000000006ed5b956ed3529deddd6ef6d6b77b7772ef6b5b2
  | 10 => 0xdda8000dda0003bdbbac001000ef6eee4040400000000000000001b806e01b80d4077b0203bd9081dec0883bda420000000000000003468d0a3469a14e84ea27426a13a13a897485a890000000000000066c599166c3121ce5cd2e72d297397370e7634b0
  | 11 => 0xffffffffffffff22408d022415a04244002125001091000212940000000000000001bb56e55bb4d4a77b775bbdb5addedddcbbdad6c80000000000000376adcab469a14ef6eeb77b6b5ba13aa97685a99000000000000006ed5b950000001deddd6ef6d6b00000400400020
  | 12 => 0xffffffffffffff44991660010489089064844632000019009010d1fffffffffffffe44a91aa44b2b588488a4424a5221222344252937fffffffffffffc895235489656b10911488494a4424446884a526ffffffffffffff912a46a902085021222910929488008001000a00
  | 13 => 0xffffffffffffff70e1c7870e38f1611608b087845845824b211e25fffffffffffffecdbb3eecdb6bda95a8ed4ace76a56a3f55e539f7fffffffffffffd9b767dc89656b52b51da959cec4244668a4a536ffffffffffffffa24c8b3204106084483242231920020504500c30
  | 14 => 0xffffffffffffff76fddff72fbdfd6bd67eb5e7bf58d59bebb39efffffffffffffffee9f3afce9e79f2d32cd9698f6cb4cb3e97e23debfffffffffffffdcbd73f5cbef7f58d596ac69eb563564facce7afffffffffffffffba74ebd3a71c78b4cb165a63cb2d32c725f08f32
  | 15 => 0xffffffffffffff76fddff22595ad6bd67eb5e7bf109119a29294dbfffffffffffffeedfbbfe0000002d7acfd6bcf7e00001001000083fffffffffffffddb877e1db8f7c5af5822d79e116bd6192fce7897fffffffffffffbb2aeeabb2ded6b5e2295af294ad788ad5f9ca4d
  | 16 => 0xffffffffffffff76fddff76fbdfd6bd67eb5e7bf5af59febf39efffffffffffffffeedfbbfeedf7bfad7acfd6bcf7eb5eb3fd7e73dfffffffffffffffddbf77fdcbef7f5af59fad79efd63566faece7bfffffffffffffffbb7eeffb871c78b5eb3f5af3dfac22c525d08f32
  | 17 => 0xffffffffffffff890224089046829429814a1c40a50a60141c7101ffffffffffffff022408902289150051828038414014622820e123fffffffffffffddbf77fddbef7f5af59fad79efd6bd67fafce7bfffffffffffffffbb7eeffb871c78b5eb3f5af3dfac22c525d08f32
  | 18 => 0xffffffffffffffa3568d5a35d5aec26cd3613d29b09b31b612f49bffffffffffffff52854a1528a545a85b02d43a816a16c02c18ea03fffffffffffffe850a142851428b00b205807402c02c805801d007fffffffffffffc489122448a3454a14e0a50e305285388a0e38c8
  | 19 => 0xffffffffffffffab56ad5ab5d7aed66dd36b3d69b59b71b61ef59bffffffffffffff56855a1568af45acdb02d67a816b36c02c3dea03fffffffffffffea95ab56a975ebb59154dacb5a6d64546d87ad66ffffffffffffffd5015405502b816b2080b594205ac8200b0f5080
  | 20 => 0xffffffffffffffc183060c1860c3803881c01e00e00e221c207821ffffffffffffff56ad5ab56baf5dacdba6d67ad36b36e36c3deb37fffffffffffffead5ab56ad75ebb59b74dacf5a6d66dc6d87bd66ffffffffffffffd5ab56ad5aebd76b36e9b59eb4dacdb8db0f7acd
  | 21 => 0xffffffffffffffcd9b36600000039cb9e5ce5e7200000800800041ffffffffffffff9b300019b200073973c8002001ce5cfe00808003ffffffffffffff366cd9b3659b2e72e7973979cb9cb9fc73f1e7c7fffffffffffffe6019806603301ce4080e724207390220e7e1080
  | 22 => 0xffffffffffffffcd9b366cd966cb9cb9e5ce5e72e72e7f1cfc79f1ffffffffffffff9b366cd932cd973973cb9cbce5ca1cf63978f3e3ffffffffffffff366cd9b061830e72e7973979cb8038a87281e187fffffffffffffe6cd9b3448a345ce5cf2e72f3952853c8a4e38e8
  | 23 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7efdfbf7dfbf7bf7dfbdfdefdefdfefbfbf7efffffffffffffff7efdfb912cad7ef7efbf7bfbd88488cd1494a6d
  | 24 => 0xfffffffffffffff1e3c78f1e78f3e13e89f09f84f84fa25f217e25ffffffffffffffdfbf7efdfbefdfbdfbefdefef7ef7eff7dfdfbf7ffffffffffffffbf7efdfaf7dfbf7bf7dfbdfdefd67deefafbf7efffffffffffffff7efdfbd5aebd7ef7efbf7bfbddacdbcdb4f7aed
  | 25 => 0xfffffffffffffffe57fd5fe5ffafffc553ffed69fff155bfffb59bfffffffffffffffc07f01fc0fe07ff8203ffd081ffe0883fff4203ffffffffffffffefdfbf7effffffddff6feeffb7f77fcffcfffeffffffffffffffff9fbe7ef9ffefff1bf6df8dfd6fc6fd9ff99ff5f
  | 26 => 0xfffffffffffffffff7ffdfffffffffffdbffffedfffff7ffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffead15e8ffffffffffffed66da05a7bd507ffffffffffffffff1ffc7ff3ff9ffffc4ffffe27ffff32fffff92
  | 27 => 0xffffffffffffffffffffff1e78f3fffffffffffff84faa5fa17e65fffffffffffffffffffff56baf5fffffffffffff6b36f36d3debb7ffffffffffffffffffffc000000ffffffffffffc00002002000107ffffffffffffffffe0007ffc001ffffff0008007ffffff0202000
  | 28 => 0xffffffffffffffcd8b362cd862c39cb9a5ce5e52e72e6e1cec7961ffffffffffffff83060c1830c187007103803c01c01c443840f043fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffeeffdffdfffff
  | 29 => 0xffffffffffffffcc03300cc066039c8101ce4840e720441cfc2101ffffffffffffff8b362cd8b2c9971171cb88bc65c45c7e39e0f1e3ffffffffffffff166c59b065932e22e3971178cb8038ec72c1e3c7fffffffffffffe2cd8b3408a245c45c72e22f1950051c8a483868
  | 30 => 0xffffffffffffffcc03300cc066039c8101ce4840e720441cfc2101ffffffffffffff9b366cd9b2cd973973cb9cbce5ce5cfe39f8f3e3ffffffffffffff366cd98000000e72e7973979c800002002000107fffffffffffffe6cc00066c8001ce5cf200080073973f80202000
  | 31 => 0xffffffffffffffcc9b366cc1668b9c9165ce4e72e7205d1cfc31d1ffffffffffffff99366cd810c1873922cb9c9ce5c00814394070c3ffffffffffffff326cd9a2051a2e7245973939ca9401645270c747fffffffffffffe6099a2660b345ce40a0e7263073902a8e7e18c8
  | 32 => 0xffffffffffffffcd98000cd900039cb9e4001000e72e7f00404001ffffffffffffff9b366cd9b2cd973973cb9cbce5ce5cfe39f8f3e3ffffffffffffff366cd9b3659b2e72e7973979cb9cb9fc73f1e7c7fffffffffffffe64d9b36643361ce48b2e727397392270e7e1cb0
  | 33 => 0xffffffffffffffcd9b36600000039cb9e5ce5e7200000800800041ffffffffffffff9b366cd9b28d173973cb9cbce5ce5cfe29b8e3a3ffffffffffffff366459b364830e72e7921158cb9cb9fc23816187fffffffffffffe6cc8b366c8245ce5cf2422b1973973f80682868
  | 34 => 0xffffffffffffffcd9b366c1964cb9cb9e5ce5e72e00e3b1cb078f1ffffffffffffff9b366cd830c1873973cb9cbce5c01c543940f0c3ffffffffffffff366cd9a2451a2e72e7973979ca9429e45271c747fffffffffffffe6cd9b30008245ce5cf2e72f3900000c80480868
  | 35 => 0xffffffffffffffefdc8d5efd95afdefdf6213529f7bf7fa252d49bffffffffffffffdcaf7abdcbef5fbd8aa7dedad3ef62ab7dfd6b37ffffffffffffff366cd9b3659b2e72e7973979cb9cb9fc73f1e7c7fffffffffffffe6cd9b366cb365ce5cf2e72f3973973f8e7e3cf8
  | 36 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbf7efdfbefdfbdfbefdefef7ef7eff7dfdfbf7ffffffffffffffbf7efdfb75dbaf7bf7dfbdfdefdcbdfc7bf1f7c7ffffffffffffff7efdfb912cad7ef7efbf7bfbd88488cd1494a6d
  | 37 => 0xffffffffffffffefdfbf7efdf7efdefdf7ef7f7bf7bf7fbefefdfbffffffffffffffdfbf7ef56baf5fbdfbefdefef76b36f36d3debb7fffffffffffffffff77fff7ce3cffffffad7defffdbffd2f857997ffffffffffffffffeefff7ecad7ffffff5afbdffbdfbfd1696a6d
  | 38 => 0xfffffffffffffff1e3c78f1e78f3e13e89f09f84f84fa25f217e25ffffffffffffffe3c78f1e3cf1e7c27d13e13f09f09f44be42fc4bffffffffffffffc7871e3c78e3cf84fa22c25e13e13e892c857897ffffffffffffff8f000078f0001f09f440008007c27d120002000
  | 39 => 0xfffffffffffffff5ebd7af5e78f3e9beadf4df96fa6fae5fe17e65ffffffffffffffebd7af40000007d37d5be9bf2c00001001000083ffffffffffffffd7a0003d78000fa6fab0004003e9beb901010007ffffffffffffffaf5ebd7af3c79f4df56fa6fcb7d37d72ff0bf32
  | 40 => 0xfffffffffffffff3f7cfdf3ffdffe37edbf1bfadf8dfb3ff33febffffffffffffffffbd7ef5fbcf5e7fb7f5bfdbfadfedfdcbfdafecbffffffffffffffe78f9e3e79ebcfd4fe27ea7f13f53f897cb5fc97ffffffffffffffcf1f3c7cf3d79fa9fc4fd4fe27ea7f12f96bf92
  | 41 => 0xfffffffffffffff7fc000f7f8003ebfefe001000faffbfe0404001ffffffffffffffefefbfbefffbffd7fdb7ebff5bf5ff6fffe7fd7fffffffffffffffdd5f757dd7f6bfafb34fd7f4a7ebecd6ffcfd26fffffffffffffffafdebf78fbe7df4df76fa6fdb7c27ddafd8bf7a
  | 42 => 0xfffffffffffffff7ffdfff3ffdffebfefff5ffbff8dfbbffb3feffffffffffffffffefffbffe3cf1e7d7fdffebff7ff09f54bf42fccbffffffffffffffdfff7fe8d756bfaffbffd7fefec26ce6da4bd36fffffffffffffffbffeff8000001f5ff7ffaffdf80000400400020
  | 43 => 0xfffffffffffffffbf7efdfbffffff77fdbfbbfedfddff3ff3fffbffffffffffffffff5efdfbf5fffffeeaeb7f75fdbfbaba7fe7f7f7fffffffffffffffdfff7ffdfff7ffaffbffd7feffebfeffffcffbffffffffffffffffbffefffbffefff5ff7ffaffdffd7fdffff9ff7f
  | 44 => 0xfffffffffffffffdfbf7efdf7efbfdbfedfedff6ff6fff5ffd7ff5fffffffffffffffbf0001fbe0007fb7fd8002001fedffe80808003ffffffffffffffefdfbf7effffffddff6feeffb7f77fcffcfffeffffffffffffffffdfbf7efdffffffbbfedfddff6feeff9ff9fffdf
  | 45 => 0xfffffffffffffffffffff0000003ffffffffffff00000800800041fffffffffffffffff8001fff0007fffffc002001ffffffc0808003fffffffffffffff80fe03f81fc0fff0407ffa103ffc1107ffe8407fffffffffffffffffffffdffffffffffffffffffeeffdffdfffff
  | 46 => 0xfffffffffffffffdfbf7efdf7efbfdbfedfedff6ff6fff5ffd7ff5fffffffffffffffbf7efdf3efdf7fb7fdbfdbfedfa9ff6bf7affebfffffffffffffff7efdfbe7dfbeff6ffb7fb7fdbf53fed7ef5ffd7fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 47 => 0xfffffffffffffffe67f99fe6ff37ffc71bffe9cdfff1c4ffffa70ffffffffffffffffc07f01fc0fe07ff8203ffd081ffe0883fff4203fffffffffffffff80fe03f81fc0fff0407ffa103ffc1107ffe8407fffffffffffffffffffffdffffffffffffffffffeeffdffdfffff
  | 48 => 0xffffffffffffffff03f80ff07f03ffe981fff840fffa641fffe101fffffffffffffffe00001fe00007ffd300002001fff4c800808003fffffffffffffffaafeabfa9fd4fff4cb7ffab5bffd3397ffead97fffffffffffffff55fd57f53fa9ffe996fff56b7ffa672fffd5b2
  | 49 => 0xfffffffffffffffefffffaa5d7afffd77fffefffb59159b69eb5dbfffffffffffffffdefffbfdfffffffaeb7ffdfdbffebafffff7f7ffffffffffffffff95ff57f97febfff154fffb5a7ffc556fffed66ffffffffffffffff2bfeaff23fd1ffe2a9fff6b4fff8a20fffda80
  | 50 => 0xfffffffffffffffeffffffefffffffd77fffeffffff5dfffffbffffffffffffffffffdffffffdcffe7ffaeffffdfffffeb9cbfff7ecbfffffffffffffffbffffff97febfff5dffffbfffffc576fffed76ffffffffffffffff7fffff873c79ffebbffff7fffc22c52fd09f32
  | 51 => 0xffffffffffffffff9bfe6ff97fcbfff9e5fffe72fffe7f1ffff9f1ffffffffffffffff30001ff20007fff3c8002001fffcfe00808003fffffffffffffffd5ff57fd7febfffb74ffff5a7ffedd6ffffd66ffffffffffffffffaa0007fac001fff6e90008007ffdbad0202000
  | 52 => 0xffffffffffffffffffffffbffffffffffffffffffddffbffbffffffffffffffffffffffbbfffff71e7fffffd6bef7fffffffd7c2bccbfffffffffffffffff77fffd656bffffffad7deffffedf68b4b536fffffffffffffffffe0007ffc001ffffff0008007ffffff0202000
  | 53 => 0xffffffffffffffffe3ff8ffe7ff3ffff89ffffc4ffffe65fffff25ffffffffffffffffc7f01ffcfe07ffff13fff081ffffccbfffc203ffffffffffffffff80003ff8000ffffe20004003ffff9901010007fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 54 => 0xfffffffffffffffffc000fff8003fffffe001000ffffffe0404001ffffffffffffffffefffbfffffffffffb7ffffdbffffefffffff7fffffffffffffffffd2357ffe56bfffff6884d4a7ffffdf894b526fffffffffffffffffa0007ffc001ffffed0008007ffffbf0202000
  | 55 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffbbff7ff7ffffffffffffffffffffff77ffffe56bffffffad7deffffffff8b4b536fffffffffffffffffeefffff0001ffffff5afbdffffff720602020
  | 56 => 0xfffffffffffffffffc200fff8203fffffe0a1040ffffffe04c4101fffffffffffffffff8001fff0007fffffc002001ffffffc0808003ffffffffffffffffdfff7fffffffffff6fffffb7ffffdffffffeffffffffffffffffffa0007ffc001ffffed0008007ffffbf0202000
  | 57 => 0xfffffffffffffffffd166fff848bfffffe845632ffffffe0d050d1fffffffffffffffff91abfff2b5ffffffc426a53ffffffc4a5a937fffffffffffffffff54abffea14ffffffa534a5bffffffa7852997ffffffffffffffffe0007ffc001ffffff0008007ffffff0202000
  | 58 => 0xfffffffffffffffffddfffffb8f3fffffeb5f7bfffffffebe15e65fffffffffffffffffbbfffff2b5ffffffd6bef7fffffffc5a5a9b7fffffffffffffffff73f7ffef7fffffffac6deb7ffffffadcf7affffffffffffffffffe8b37ffd061ffffff422b197ffffff4702c30
  | 59 => 0xfffffffffffffffffffff0000003ffffffffffff00000800800041fffffffffffffffffffffffff1e7ffffffffffffffffffffc2fccbffffffffffffffffffffffff5ebfffffffffffffffffffdb7bd76ffffffffffffffffff56afffebd7ffffffb59eb4fffffffb2f7acd
  | 60 => 0xfffffffffffffffffffff8904203ffffffffffffa50a68148c6141fffffffffffffffffffff1208407ffffffffffff4a14d02918c283ffffffffffffffffffffc000000ffffffffffffc00002002000107ffffffffffffffffffff8400101ffffffffffff828024004600a0
  | 61 => 0xfffffffffffffffffffffaa5d7afffffffffffffb59159b69eb5dbfffffffffffffffffffff46bab5fffffffffffff6136736d25e9b7ffffffffffffffffffffdcbef7fffffffffffffd63566faece7bffffffffffffffffffffff912cad7ffffffffffff88488cd1494a6d
  | 62 => 0xffffffffffffffffffffff1e78f3fffffffffffff84faa5fa17e65fffffffffffffffffffff56baf5fffffffffffff6b36f36d3debb7ffffffffffffffffffffead75ebffffffffffffed66de6da7bd76fffffffffffffffffffffd5a2bd1ffffffffffffdacdb40b4f7aa0
  | 63 => 0xffffffffffffffffffffff3ffdfffffffffffffff8dfbbffb3feffffffffffffffffffffffff3cf5e7fffffffffffffa9fd4bf5afecbfffffffffffffffffffffc79e3cfffffffffffffe13ea97e85f997fffffffffffffffffffff8f3c79fffffffffffffc27d52fd0bf32
  | 64 => 0x3fffffffffffffffffffffefffffffffffffffffff77feffefffffffffffffffffffffffffffdffffffffffffffffffeeffdffdfffff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x5ea9d186e1cab891866318d5534602b15084ae25ea8cb641577af54e5b1cab897a9a2d8ed5c49a47224e2ae25ea8cb64055ea9d18501dab897a632d8d557aa7461947ea9a4a1fca042577b557a5b1caa692a80281095dee25e95472aef71358b6395712f5545b1cab25348628109534854014084a9a421fca0425
  | 5, 0 => 0x71230da66318c59c4bd51a30e04264d15cac54281099dee24d198b639677b89aebd2d8e59c4bd4d170b642677b89467b2d9099f2e25e98cb631677af5346c2d8e59c4a3451eca042671269186f330c59c4c551a30dc4266eaf5348c281099c4bd582a8b642677af5468f461c59c4a3459eca042662a691283281099dee95ea68b639677b897a7a258dd9dee25e96c923966aa69127b281099c49a3d9d0a0426712f5466d2d9099fee25ea8cb6426712f4c65b280fd9cac04d230a0426652691885281099348a3d9b0a042677b89347b2d8e59929a4a230a042677b897a632e8c597abc53a30a0426
  | 5, 1 => 0x712f5468c389059ded55eac0b64267e3897aa32d9099dee25ea8cb637680b897a9a2d8e59dee251998b6426712f4c65b1f0c59c49a33180b642671268f6752810997ab64d230a041677af5466c2d9099dee251a391871677af54e8c388e597a9a36180b64266aaf5748c281099dee25eac0aa42677b897aa32d8e597a9a419f4a0426652692a8c281099dee262a8d24716712f5728c281099dee25e98cb639675b29328c281099c4bd4398cb6316712f534972d1099c4bd5a268b64265ea69065a281099d0ca4d230a042677b998a9a491c59f8e25ea68b6396712f5345b200c59c4bd51a30e2406
  | 5, 2 => 0x77b88c65b2a0c59c4bd4d184b642671268f65a281099c49a2c150a042663af53486281099dee26298cb63167a3897a632d8c59c4bd4d21cb6396712f4c65b2b8c59c4bd4d244e04267cb89348e461c59dee246198c8426712f57675281099dee25ea8cba4267cb897a9a2d8e594e9a449eca04265eac14e8c28105934833f940843f677b897a982d8e59f2e262a692471666269127b281099dee25e9c8b6396712f5347a281059c4c952230a042671269127c281099c4ca4d230c24267db897a632d8c59348340140844065ea9d18501f0e59dee65ea8cb6426712f4c6602d9099eae25ea68b6396
  | 5, 3 => 0x77b897a9a2d8e59dee23d9d8a039677af560a72d9099c4bd4d1bcb631664a6918842810997aa344a0ca042677af4c65b2b0c59c4bd4d248e23f65ea68b056281099aabd58230dc4265eae94e8c281099989a451eca0426712f546872d9099dec54d23d18716712f5609a2d9059decc51a309842677b898aa34617d9c49a451f0a042671268b254281099dee25e990b631668af5348c2810997aa7461407e37671230cc63280fd9c4bd4d16c7c39677b897aac2d8e59f2e25ea8cb64265ea30d863280fd9c4bd58230d24265ea691283388c59debd4198cb631677b897aaf2d9099dee25e9e892396
  | 5, 4 => 0x712f5588c370e59dee25ea68bc396712f5465b2b90997aa953a30a03764d224f66c2810997aa853a30a039677b897aa32d9099c48c3318c7c3164d259186c331099c49a449ece231677b897a76240e59dee23d98cb6316712f55e8c371099dea3461b0cc426713153490461c59c4b54d230a041677af534832d8e59c4bd55230e239677b997aa3491c59c4bd4d188b04267a389348e461c59dee24d16ca839675a691880281099cec94d230a042677b897a8c350e59c4bd4d16cae39677b898c9a2d8e59e8e262a6924716712f4da632d8c59aabd5e230a0426712f5465b210f99dee25e96c96376
  | 5, 5 => 0x1c49a451ece231677af5465b2b1099d49a461fca04265ea68c05b2b1099c4bd4d230e036677b997a632d8c59a4bd4d230a04265eac14e8c371099ded55ea30e23967e3897a632d8c59c4bd4d1b4b6396712f5568c280e99dee23318cb631677b897a642d9099c4bd4d248e04267128d127b281099c4bd5e2309c4266e2f5608c281099debd3618cb631677af546832d9099c4bd51a30e23f677b897a5b298e59c49a3d964a042677af5345b2b0e59c49646198c642677b89465b2a1099e8e25ea68ba42671268c05b2a1099dee262a8cb64267a3897aa32d9099dee25e9e8c6316
  | 6, 0 => 0x7aba57a9a4614084eef5ea69186c26909ddee25eabd1871213bd1c4bd51a30e231777af54e9a2d94084f015eac14e8c28109d7a9a4620ca042093bbdc4663196ca0427712f55e8c4394084ef9712f5608c27109df8bd4d231067118bbbd7aa3461b0a0427662f5348c281087eeef713151871318c5df2e25eab118501cbb1d7a9a4620ca042777b897aa33896c62ee25ea8d185021105ddee262a68b650213c05c4bd4d1e8a04277a3897a8c3898c62ee25ea691887388e5dde9a4620ce26618bbc1c6bd4d230a042777b317a9a2d94084eef73315348c388c5dded55ea851850213bbd7a6c3196ca042777b897aa3461c462ef4732f5348c388c5df8e24d198b650213b897a9a461407e3d7
  | 6, 1 => 0x77b89609a3316c84ef9712f5347a28109d7aa74d2311250213bbd18833318ca042777b89aebd5816c84ee24d230f66f28109df2e25ea68a042143b897a9a461c47c39777b897aac461c472eef5ea8d1883388c5dded05ea68b650213be5c4bd4d16c8431777af5609a3616c84ee25eac1188727109df2e25ea8d1871213be5c49a461f0a042777b154e9a4614084ee262a69188928109dc4bd562310e501cbbbdc4c551a30904277e3998a9a4614084ecc5ea69188928109df2e262a692450213bd1c4bd51a3090427712f534712d9407eeef712f5609a2d8e5ddebd4620ce26318bbbdc4bd582308c4275ea9d348c281087eeef71315468c388c5dc49a2d95ca850213af5345b2b140843e7
  | 6, 2 => 0x80b897ab04612c84ee25eac1184e210f9d7a9a461c4da6c18bbfdc4a3461eca04277cb897a9a3896c62ee25ea6d186d28109dc4bd56230a03e1cbbbdaabd4d230e231777b897a9a2d90872efc5ea8d188328109ddee24d140842812bb897a9a4ba30e23f7712f5468c439c484ebd4d2310671280fddf2bd5829d1850213bbd8a9a46140842b7712f5609a461c482eef73315468c28109dfee25ea8d2450213bbd6cb54d230a04277a3897a9a491c484ef462a69188328109de8bd4d230a04215bbbdc4bd461c4c83177a3997aa34614084ef953a69187b28109dd6ca4d230a042203af5569a4620ca04277e3898aa34614084f01702f5348c28109dc4bd57a30a0421f3b897c9a461b4a0427
  | 6, 3 => 0x7caf5348c419c462eef712f55893280e5dde9a2d958a850213bbdc4bd4d1c4b639771329348c3814084ee25ea69187d28109dc4bd4d16c843e18bbbd7a9a491c4d8317712f5348c3810860ee25ea8d1871210f9d7a9a461bcd850213bbd7ab053a30e24274d230da6c3314084ebd4d230a042160adddee25aa68f450213be5c49a3316ca0427712f560ac4614082eef672f5345b28109dc4bd4d231107118baf5345b2b958a04277cb898a9a461c462ee25ea691871378c5d7ab053a310e50213b89348c389b4cc3177bbb17a9a4614084ef95ea68d85b28109dc4bd4d230b450213bbdc4bd3196ca031777b897aa34613c84eef712f5468c2105dddee25ea68b64b213bbdc4bd4d24ce2397
  | 6, 4 => 0x77b557aa34614084ee55ea69185021049dfee25ea8d1848213b89186d3318ca042778b917a9a4614084ebd5829d1850210f9df2e662a691850213bc5c4be4d230a0427642f5348c4194084ee25ea8d1871368c5ddee25ea691831123bbd7ab24d16ca04277b3897ab04612c84efc712f53492388c5df2e25eac1184b213bfdc4bd51a30e23175ea30da6c3194084eef4d230f671360c5df2e25e98cb650213b898a9a4621ce231777b89368c3d94084eef712692471330c5dc4bd4d1e8a0421f3b29348c41940844075eadd6c9a4614084ebd4f275348c28109ddee26326918711cbb89348c37998a04277bb897aaf4614084ee25ea30e26d318c5e02e25eac1345b213b897a9a281087c287
  | 6, 5 => 0x77af9348c3614084eef5eabd188328109de2e25ea6d1850213b898a9a4614084407712f5608c4392c84ee24d231005021101dc4bd51a311050213af5346c2d940843e77cb898aa34614084ee262269185021101df89a461ecd850213b897ab74d1e8a0427662f5348c2810880ebd54a9d348c28109de2e25ea691a50213bbdc4bd4d16ca442777af56c9a2d94084eef71268f47728109dc49a461eca042093bbd7a9a4620ce239777b897ab0461a084eeb5ea69187028109ddee2632b118501cbbbdc4be4d230e2317712f534712d8f862ee262a69188a28109ddee25ea48e26318bbf1c49a461ece2317662f5348c4514084eef712691871338c5dc49a3696ca850213b897a9a2d94084407
  | 6, 6 => 0x77af5608c4193884ee262a8d188728109dc4bd4d16cae4218bbbd7a9b461b0a042777af5588c4194072ef471315349228109ddebd46140842b14bbbdc4a3461ece231777b897a8c3b14072ee24d230fe50210fddf2bd51a310650213bbdc4bd519c4b642777af558a74614072eef6caf5348c28109dc4bd4d1e8f250213bbd187b3618ca0427712f5348c3f14084ee25ea30a042160a5ddee25ea6d187118bbbdc4bd51a30e24277fb997aa34614084ee24d198b650210f9da0bd4d230da50213bf5c4bd4da30a0427712f5348c2811084eef5ea9d428c28109dc4c54d230e23e18bbe5c4bd58268b642777b897aa3491c462eef71230f671318c5d7aa94d2310650213bbd348c3619884317
  | 6, 7 => 0x7e389468c3d94084eef712f5345b280e5dd6ca5ea691850213bf17a9a461c4d831777af534922810856efc712f5368c28109ddee24d16ca84218bb89348c3d9c4a03f777b898a9a2810850ee25eac1184b210f9dc4c94d230a04219bbbdc4c54d248e250777a6918713619862eef71230cc63210c5de8e25ea68a042143bbdc4c54d16c84317712f560ab4614084eef74b19348c28109ddee25f230c650213bbdc4c551a30e2427712f4c65b281087ceef7126d186628109df8e25ea8d2450213ba992bd4d230a042777b897a9a461c464e0077b897a632d8c59e8e25ea68b64218bbbd7aa74d208a04277a3897aa3461c484ee255a69187b28109dc4bd4d230a0401e3bd1c49a461f0a0427
  | 6, 8 => 0x77b8934712d95062eef5ea8d1871360c5ddee25ea30c65b18bbbd8a9a461b0a04277e3997a9a461c462ee25ea68a042160a1dc49a46140842c153be5c4bd4d248e2317712f5609a2d9087ceef71230e266318c5ddee262a68e25b18bbbdc4bd582b0b642777b897a8c3899084ebd4d1b0b65728109ddeec5eabd1850213bd1c4bd4d1c4b631777b99348c3899862efc4d230d86628109dc4c551a30a0421f3bbdc4c54d230e23175ea69186c281087eeef662f5348c388c5ddebd461c4d86318bbbd7aa74d1e8a0427712f534712d95c62efc712691871330c5dc4d35ea691850213b897a9a4ba30e04275ea68da5b2b14084eef712f534632d8c5ddebd51a310671213af5348c419c0a0427
  | 6, 9 => 0x77af5348c388c456efc71268b65428109ddee65ea8d187118bbf1c4bd51a3090427712f4c65b2b94084ef45ea691883388c5dc4bd4d140842813bbbda0bd4d230e23175ea691871361407eeee642f5348c28109df29a461ecd850213af53a9a46140841177e3897aa3461c462e0075b29348c281099dee65ea30e26318bbe5c49a461ece23175ea6918893614084eef4d1b0b65428109ddee251a30e26618bbbdc4bd51a309c427712f576ab4614084ef471315348c388c5dde8c36198c650213bbd7a9a281085628777a691850210ac54ee24d198b65728109dc4bd4d16cb050213801d4c94d230a0426712f5348c280fc18eef5ea9d348c388c5dc4bd4d231127118bb897a9a461c4da397
  | 6, 10 => 0x712f5468c4494084efc62a69188328109ddebd5829d184b213bf1ccbd51a30a04277fb897aa3461c484f0171319348c28109dc4bd461c4c6501fbbe5c4bd51a48a0427712a5348c3d94084eef712f5608c23909ddee25ea68a0420c3b897a9a2d964a0427712f534813694084ef473315348c28109ddecc5ea8d1850213bbdc4632d950a042777b89348c3d9c472eef712f5347a25909dc4bd4d230b250213bbd7a9a3d1e0a042777ac1348c3619884eef712f5345b26909dc4ca4d230a0421a3bd5c4bd4d24ca04275ead9348c3694084eef71319468c28109ddebd4d16cac4218bb6d7aa84d230a0427712691871331407eeef6aaf5608c24109ddee25ea8cb650213bbd8a9a4620ce2317
  | 6, 11 => 0x77a6918662b14084eef712c1345b2a109ddebd53a69184f213be1c4bd582309c4277cb89348c3899862ee25ea69185021035dc4bd542690450213bbdd2bd4d230e239777b89588c3d94072ee25ea68f46d28109c00ef712f5345b1cb3bdc4bd4d154a042777b897a50210a450ef571319348c28109ddee246140842a14bbe5c4a3461eca042777b897ab0461a884eef682f5186328109d7ab6542691850213bbd7a9a3896cac3177caf5348c389b062ef471315468c28109dded55ea30a0421cbb897ab04d16cae4277cb897a9b4614084eef5eac1188325909dc4bd4d1b4b64218bbbd7a9a461c4ac317712f5468c389b484eef5ea9d468c28109dc4bd582a51850213b897aac54230a0397
  | 6, 12 => 0x7caf5186c3194084eef5ead9347a28109daabd4d230a0421fbbbdc4bd57a309042777b89aebd461c472ebd4d1b4d85b28109dc4bd4d231147118bbbd7a8c31958a042777b89468c3d9c484ee24d2310e71330c5ddee95eab118501cbbbdaabd4d16ca042771269187b3814084f016aaf5608c28109dc4bd54268f450213be5c4bd461c4c6317712f5348c2810816eef5ea691871360e5dc4bd4d1c4da5b18bbf17a9a2d958a042776b1d7a9a4614084ef9732f5348c388c5d7a9a4621ce26c18bb897ab04d230e23f777b897a9a3994084ee25ea6d188728109ddee25ea8d2471213bbd34662d958a042777b15468c4194084eef5ea8d1850210addf29a461b0cc50213bd17aa34620ca0427
  | 6, 13 => 0x77b897a9a409c462eef712f9368c28109c00ef712f5465b2132f5348c389b07c3176aaf5348c4494084ee25ea69187428109ddee24d140842a143bbdc4be4d234a042777ac14e8c3d94084ee25ea6d1850210f9ddee25eab118481cbbbd7ab64d230e2317712f518873898c62efc712f55e8c28109d7a9a461b0a042203be5c49a2d950a04277cb897aa34612084ef971230cc6328109dc4bd4d1bcb650213b89346d3316ca042777b917c9a4614084ee25ea691871200c5d7ab05429d1850213af5348c451b0a04277cb897aa3461c462ee25ea691870210c5ddee25ea69185b1cba69188736198a042771315348c389b462ee25bad5348c28109ddebd3196cac50213bbdc49a461c4cc397
  | 6, 14 => 0x5ea691850210fc3aeef712f5347a388c5ddebd4d1b0b64218bbbdc4bd4d1e8a039777af5468c389b084eef712f53471188a1dc4bd51a311650213be58a9a4620ca04275ea6918833794084ef9732f5468c28109ddebd4d1408428133bbdc4bd4da34a04274d230d866281087cef471269187b388c5ddee25ea8d345b213bbd7ab04d16cac42777b897aa3461c472eef5b269186628109ddee24d230f87118bb8918873318ca04277cb557ab04614084eef5ea69026c28109dc49a461c4cc3e18bb897aa34621ce231777b898a9a491c462ee25e9b4c65b28109dd4c94d230a0421fbbbdc8bd4da30a0427712f5709a4614082ef4712f53492388c5dc4c54d2311050213af518873618ca0427
  | 6, 15 => 0x7faf5468c4194084ef5712f5348c388e5ddebd5829d1848213bf1c4bd4d1408428777b89347a3314084eef6aaf5608c38909dc4bd51a30e23e18bbbdc4bd4098ca04277e3897a9a2d90862eeb71329348c28109df8e25ea8d1871213b897ab04d1b4b64277e389348c3e14084eef712f5345b1b8c5d7a8c3618ca0421f3b897ab05423096427712f5348c281085aee25ea8d185021101ddee25ea8d185b213b557ab04621ca042777b8934662d90862eef5ea68f46c28109ddee25fa68b650213bbdc4be4d16ca042780b897a9a461c472eef7128d187133109df8e262a692450213bfdc4c551a30a042777b897a8c2710872eea71325348c28109dc4bd461c4c63e18bb897aa346228a0427
  | 6, 16 => 0x5ea6918502110038ed55eac11850210f9ddec54d230e26c18bbd1c4a3461eca042777b897aa32d90862f015ead9348c28109de8bd4d230e26c18bb8992ab4d230a042779b097a9a4614084eef7128d187c28109ddee24d1c4cc5b18bc05c4bd582309c427752f5569a4614084eef71319349328109ddee262a8d2450213c05c4bd56230a0397712f5509a4613c84eef712f5348c350c5de8e25ea8d2450213bbd7a9a389b0b631777b897a632d90862eef6c2f5468c28109ddee65ea68a042143be57a9a2d958a042777b897a9b2d94084ee24d16ca850210f9ddee65ea68b64218bb89bcbd4d230a042777b89608c3d92c84eef732f5468c38909dc48c3318ca0421f3bbdc4bd4da30a0427
  | 6, 17 => 0x712f5345b281087eee25ea69187528109df8e262a69187118bc01c4bd57a30a042777b897a713196c62eef5ea6d188328109d929a4620ca0421fbbbdccbd4d1c4b63177e2f5346c2d94084ef9712f55e8c28109dc4c04d230a042093b89929a461c4a03f77a389348c3899862eef5ea9d1850210e5dde9a36198b650213ba97a9a461c4a03f77cb897a9a461c472ef5712f5588c280e5df8e25ea68e25b18bbbdc4bd5194084287
  | 7, 0 => 0x77af54e9a4614084138003f1c49a461403c007003897a9a461c4a03f777b897ab056230e24287cb897a9a461408405877b897aa34d230e2318003d1c4c54d230a042777b897a9a461a8a0428713357a9a46140844087cb897aa14d230a042877af534713616ca04287cb897a9a46140842e877b897ab84d2309642877b897a9a461408414877b897ab04fa30a0428003cdc49a461403c007003bdc49a2d950a0427003897aab4d230a042777b898a9a461408413877b897a9a46140842f8712f5348c281087e20877b897a9a461408415877b317a9a461408413877af54e9a4614096428003bdc48c3318ca0427712f5348c28108801e8003bdc4bd51a30e231777b897ab04d23084178712f5348c281087e13877b897a9a461c4a039877b897a8c3194084098003bd7a8c3618ca0427
  | 7, 1 => 0x77b317a9a461408431880b89c2bd4d230a042800389949a4614084407712f558a94d230a042877b897a9a461c49a428003e5c4bd4d2303c13777b897a9a461c4621e8003bdc4bd4614084067003e5c4bd4d230e231777b6d7aac4d230a042877b897a9a2d9408431877b897aa3461c4a042877b897aa04d230a042877b897a9a461408402877b517a9a461b0a042877b897a713196ca04287e3897a9a46140843c87cb897a9a461408417877b89a8bd4d230e231877b897a9a461388431877b89aebd51a30a0428003f1c49a46108260077e3897a9a3896ca04287cb897a9a461409a42877b897ab0461409c428003bdaabd58230a0427712f5348c28108801f87c3897a9a461409c428003f1c4bd51a30a0427713297a9a461408440877b8934713316ca042877b897a9a2d940840a8
  | 7, 2 => 0x77b897a9a461409442877af56cac4d230a0428003bd98bd4d230a01e777b897a9a46140841b877b897a9a4614084198003bdc4bd4d16c841377132d7a9a46140844087a3898a9a461408431877b897a9a3896ca0318003bdc4bd460782608777af54e9a4614084318003897a9a461407e1e777b357a9a461b0a0428003bdc4bd461c462087003897a9a461082612777b897ab04d1c4b642877b897a9a461408421877b897a9a461408406877b897a9a46140841080038990bd4d230a042777b89a8bd4618ca0428003bdc4bd4d16ca01e777af53a9a461408413877af570b64d230a042877b897aac50a30a04287cb897a9a461408409877b899abd4d230e231877b097a9a46140841e877b897a9a461c4a0458003bd7a9a2d958a042777af5348c36140841e8003e57a9a461b0a0427
  | 7, 3 => 0x77b897aa54d230a042877b899ebd4d16ca0428003bdc4bd582309c42777b897ab84d230e231877b897aac4d1e8a042877b897ab84d230a0398003e5c49a46108260077cb897a9a3896ca042877b557a9a461c4a0428003bdc4bd56230a039777b897aaf4d230a042877b897aa346140841e8003e5c4bd51a30a0427003bd7aa74d23084137003e5c49a461403c00777af5348c28108622b877b897ab84d1e8a0428003bd7aa74d230a01e7003bdc4c54d2308413777b898a9a461c4a0318003897aa94d230a0427003bd98bd4d23084137003bdc4bd57a30a04277a3897a9a461c4a03187e3897aa3461408431877b897aac4d208a0428783897a9a4614084058003897a9a461087e137003bdc4c54d230a01e7003bdc4bd4d230e23977cb897a9a46140843d8003bd7a8c3614084087
  | 7, 4 => 0x77b898abd4d230e2318003bdc4bd4d14084287003bdc4bd4d16c8431777b898a9a46140842e877af5589a461b0a0428003bdc4bd51a30e2427003897a9a461c0a04277bb897a9a461409a42877b8996bd4d230e23187a3897a9a46140842e8003bdc48c2104c1000777b89709a46198a042800389348c281087e00777b897c9a461408409877b897aac4d230e2318712f5569a46140843f877b897aa64d230a0428712f5348c389bca0428003bdc49a2d9408400777af560ac53a30a04287cb897aa34d230a0428003bdc4bd4d2306209777b897ab0461409642877af5709a461b0a042877b897ab14d230a0428003bdc48c28078100077cb897a9a46140843c877b897a9a461408404877b897a9a461408438877b897a9a461408401877b899abd51a30a0428712f5348c2810880138
  | 7, 5 => 0x3d1c4bd4d230e23177e3897a9a461c484318003cdc4bd461403c08777b897ab05623096428003bd7a9a3616ca0427712f5348c28108803187cb897aa3461408431877af5348c281085c2b877b897a9a461c46213877b89348c389988431877b897a9a46140864287cb897a9a461409c42877b557a9a46140841e877b897c9a461c4a0428003e5aabd4d230a0427003bdc4bd4d1c4b631777b89aebd461408439877b898ab04d230a042877b317ab04d230a042877af5348c389b084318003bd7ab053a30a0427003bd7a9d4d23084137712f5609a46140843f877b897aa34d230e242877af54e9a461408405877b898cb04d230a0428003bd4e9a46140840077cb897a9f4d230a042877b897ab04d16ca042877b897a9b4614084098003bdc4bd4d1e8a042777b2d7a9a461b0a0428
  | 7, 6 => 0x7e2f5348c389b0a0428003bdc4bd582309642777a69187136198a042877b897a9a281086228877b897aa34614096428003f1c4c54d230a0427003bdc4bd3196ca0427003897a9a4610880137003f198bd4d230a04277135d7a9a46140843f877b897aa3461c48431877b897aa3461408439877b89b4bd51a30a042877b89aebd4d16ca042880b89aebd58230a04287e3897a9a46140840c877b897a9a461408422877b897aac4d2309e428003897a9a46140801e777b898abd51a30a0428003f1c4bd4d16ca042777b897a8c3898c8431877b897a9b461c4a042877b8996bd51a30a0428003bdc49a3316ca0427003897a9a46140841f780b897ab84d230a042877b897aad4d230a0428003bdc4c54d230e231777af5348c361408413877b897a9a2d9408409877b897aac51a30a0428
  | 7, 7 => 0x77b897ab04d230e239877b897a9a46140620c800389348c281088000777b898aa34d230a042877b897aaf461409a4287a3897aa34d230a04287e3897a9a461408a42877af54e9a461c4a042877b8934712d950a042877b897a9a461408a0c87e3897a9a46148a042877b8918713318ca042877af5348c36140843187cb89aebd58230a0428003bdc4bd58268b6427003bdc4bd4d230e22e77ab897a9a4614084398003bdc4c551a30a042777b898a9a461c4a042877b317a9a461c4a042877b897a8c281085c298003d1c4bd51a30a042777af518713618ca042879b897a9a46148a042877b897a9a46140840f87e389348c38998a042877b897aa34614084138712f5348c38940843f87cb897ab84d230a042880b897a9a461408439877b897a9c4d230a0428793897a9a4614084178
  | 7, 8 => 0x77b897a9a461488417877b897a9a281085c28877b89348c281085c2a8003e5c4bd461082608777b897a9a461a0a0428712f5348c281087e1e877b897ab056230a039877b89348c38998a031877b897a9a2d940841e8003e5c4bd4d16ca04277e3898a9a4614084318003e5c4bd461403c08777b89609a461c4cc42880b897a9a4614084038003bd7a9a461b0841377caf558a74d230a042877af5348c389b0a031877b89aebd58230e24287b3897a9a46140964287cb897a9a461409642877b897a9a46140841a877b417a9a461c4a04287cb897a9a461c48431877af5609a461c4d842877b8970b54d230a0428003bd84bd4d230a01e77cb897a9a461408439879b8986bd4d230a0428003bd7a9a461b0a01e777b897aae4d230a042877b897a9a461c4a03c877b89a8bd4d16ca0428
  | 7, 9 => 0x3bdc49a4607826007003bdc49a461c46200777b897a9a461c4622e877af54e9a46140841e8003e57aa74d230a0427003bdc4bd51a30a01e777af534712d958a0428003897a8c281087e08777b898aa346140843187caf5348c389b0a042877b897a9a461408416877b897a9a461086217877b897a8c3898ca03187a3897aa3461408431877b897a9a461c496428003bdc4bd2d94084087713357a9a46140843f877b898a9a46140841e8003e5c4c54d230a0427003897a9a461bca042777b897a9a461c48439877b897ab34d16ca042877b317a9a46140841e8003e598bd4d230a042777b899abd4d16ca0428003897a9a461408420777b897aa24d230a042877b557a9a46140841387f3897aa14d230a042877af56cb04d230a04287e3897a9a461c4a03187cb897a9a46140840c8
  | 7, 10 => 0x3bdc4bd461408407779b897a9a461408417877af53e9d4d230a042877af5609a461b0a04287fb897aa34d230a0428712f5609a461408441877b897ab84d16ca042877b897a9a46140842387cb897a9a461408a42877b897ab04d230e23187cb897a8c3898ca04287e3897a9a46140842e8003e5c48c281081000777b897a9a46144a04287cb897a9a46148a042877b897a9a46140840e880b897ab04d230e242877b89aebd50a30a042879b897aa14d230a0428003fdc4bd51a30a042777b897aac461408439877b897ab04d1e8a0428003bd348c3614084007713257a9a46140843f877b357aa74d230a0428003bdc4bd51a308413777b897aa3461c4a0318003bdc4c546140840877cb89348c38998a042877b897aa346140840687cb897a9a4614084038003bd98bd4614084087
  | 7, 11 => 0x7cb897a9a461c4a031877af5348c3614084098003bdc49a461c4cc31777b897a9a461aca0428003bdaabd4d230a01e777b898aac4d230a0428003cdc4bd4d2303c1377cb897ab04d230e242877b317aac4d230a04287132d7a9a46140843f877b897a9a409c4a042877af570a74d230a042877b897a9a461c4620987cb898a9a4614084318003bdc4a3461408400777b8996bd4d16ca0428003bd7a9a461c4d83177d3897a9a46148a042877b817ab04d230a042877b897aa346140842e8712f5589a46140843f8003bdc4bd4da30a042777b897a9a461c4a442877af56c9a461c4a04287e3897a9a461408417800389929a46140843f777b897aac4d16ca042880b897ab056230a042878b897a9a46140840987e3897a9a461409a428712f5348c389408440877b557a9a4614084318
  | 7, 12 => 0x77b897a9a2d9408413877b898a9a461c48431877b5d7a9a461b0a04287cb897ab056230a0428712f5348c2810826128003bdc4bd461c4c63177fb897aa346140843187a3897a9a461c4843187e3897a9a461408409877b897a9a3d1c4a042877b2d7aa74d230a042877b897ab051a30a0428003f17a9a461b0a042777b89aebd4d230e2318003bdc4bd4d140840a777b7d7aa74d230a042877b89348c3314084098003897a9a461408412777b898c9a4614084398712f5348c38140844087a3898abd4d230a042877b897a9a3896c84318003bd348c36198a0427003bdaabd4d23084137003f1c4bd4d2303c137003f1c4bd4d230e2317712f5348c281088030877b897a9b4d230a0428003898ebd4d230a0427
  | 8, 0 => 0x3d1c4bd4d230a04218c3bdc4bd4d230a0421884e5dee266af5609a461408520077b8996bd4d2308413877b897a9a461408a4209c801dee25eab1348c2104e1dee25eac1348c281083d20077b8996bd4d230a01e8003e5c4bd5826918502143bdc4bd4d230a0420f05e400ef712f5348c281148500077b897a8c3898ca042800001dee2461408408003801dee25eab1348c2807a1dee26baf5348c389408520077b897a9a46148a042877b898abd4d230a04218c801f8e25ea6918712810a1dee265af5348c281086320077b89348c38998a0428003bdc4bd4d230a04201c001dee24d230a0420f002000007cb89348c2810800eef712f5429a46140841e977b897aac4d230a04218cbbdc4bd4d230e250210264000077af54e9a4614084e0077af5348c389b0a042877b897a9a46140841306480202e25eac1348c2810a0000077b898a9a4614084e00003bd98bd4d230a0427
  | 8, 1 => 0x3bdc4bd4d230a0420bc3bdc4bd582691850210e6400ef712f5348c281348500077b897a9a4611484138003bdc4bd4d230a0310f4001dee24d230a04209802000ef712f51871281081100077b897a9a4614084058003bdc4bd50a691850214001dee25ea691850210ba1dee265af5609a46140852ef713357a9a461c4a0429003bdc4bd4d230a4500f43bdc4c15ea6918502104e40000712f5348c2810880eef712f5348c38940841e9003e5c4bd4d230e2502143bdc4bd5c2c1348c2810a400ef712f560ac46140850007e3899abd4d230a042877b897aac4d230a04202cbbdc4d75ea6918502107a400f97135d7a9a461408500077b897a9a46108260c8003bdc4ac4d230a0420043bdc4d45ea6918712810a400fc712f5348c281083d00077b897a9a461403c138003bdc4bd4d230e25018c001e6e25ea6918502107a000ef712f5609a461c48500077b898a9a4614084318
  | 8, 2 => 0x3bdc4bd4d230a0421e43bdc4bd4d230e2502104e4000077b89348c2104c00e0077b897a9a3896ca042800001dee25ea8d1850213bbdc4bd582691850210c64000077b89348c2807800e0077b897aa14d230a01e877b89aebd4d230a04209c801dee260af5348c2104e000fc712f5348c281082700077b899abd4614084088003bdc4bd4d230a0421ec001dee24d230a042188021dee265af5348c38940852ef712f5348c28108622e9003bdc4bd46140841e04400000f9712f5185021021ddee25eac1348c28108072ef712f5589a461c4a042977b899abd4d230a0420f4801f2e266af5348c2810a000ef712f5348c2810813000003bd7a9a461b0a0427003e5c4bd4d230a0420f43bdc4bd5c26918712810a4000077b897a9a4607826e00003bdc4bd4d230e2317003f1c4cb5ea6918502143bdc4bd5826918502104e400ef7130d7a9a461403d00077b897a9a4610862138
  | 8, 3 => 0x3bdc4bd4d230e24209c001dee25ea6918712807a000ef712f518502104c110ef712f5469a461408431977b897ab8562691850214bbdc4cd5ea6918502104e400ef7135d7a9a461082700077b89609a461408400800001f8e25ea69184209b801dee26baf5348c2807a1dee25ea69185021078272007cb897a9a4614084138003bdc4bd51a30a04218c3bdc4bd4d230e250210c6400ef712f5348c2813885000003bdaabd4d230a042700001f8e25ea6918500f3bbdc4bd4fa6918502104e4000079b897a9a461403ce0077b8996bd461408408877b89aebd4d230a04218c801dee25ea7d348c2810a000fc712f5348c28108630ef713357aac4d230a042977b8996bd4d230a0420f4801f2e265af5348c2810a000ef712f5609a46108270ef712f5589a46140841e9003e5c4bd562691850214001dee25eac1348c2807a000ef712f5348c280782f00077b897aa34d230a0428
  | 8, 4 => 0x3bdc4bd4d230a04206400000ef712f5184209821c0000712f5348c281087ee00003bdc4bd4d16ca042777b897ab04d230e250214801dee266af5348c2104e0000077b897a8c2807810e0077af558a74d230a042877b89c2bd582691850214801dee25ea6918502590a000ef713357a9a461403d00077b897a9a461083c13800001f2e25ea69184209b801dee25ea691871210c6000ef712f5348c28108730ef7132d7a9a461408413900001f2e25ea6918500f3801dee25ea30a04218822000ef712691871281080100077b897a9f4d2308413877b8986bd4d230a0420f4bbdc4bd5626918502104e5dee266af5348c281086320077b89aebd58230a042877b897a9a4614084310f4bbdc4bd5626918502590a400f9712f5348c2810863000003f1c49a4614084007003bdc4bd5c26918502143bdc4bd4d230a4502107a5dee265af5589a46140852ef7137d7aac4d230a0429
  | 9, 0 => 0x77b897a9a461408413877b8996bd4d230a042877b897aac4d230a0428003bdc4bd461408408777b899abd4d230a042877b897a9a46140841e8003e5c4bd4d230a042777b897a9a461c4a042877b89aebd4d230a0428003f1c4bd4d230a042777b897ab04d230a0428003bdc49a4614084007003bdc4bd4d23084137003bdc4bd4d230a01e777b897a9a4614084318
  | 10, 0 => 0x3bdc4bd4d230a0427
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0xf96fc0def280164fef2bfe3bbd9f8cc6afeb1c1bacd96f02a9212d3797c03db67a2827c57435346a6dc3171665a14bc15acca9034de51f8b497510cb28ad1fdd2832cf881d2ac0c21b4833cf03c1c305
  | 5, 0 => 0x50ef493e5040d3ca4e5f7b8f4c40c7c64a05451b49fbc714477a508346da0a534537e63e448873a54402e84b43d4ef0d433ad89340e12b8a4096f3913ee93b923de0e4ff3c45a2ed3b17ff6e38f31c0f381c90363594063c35356fdc31e6384c31a0cb70318a91d9300d10fa2faee0da2dda80c72d2315b72c093b5c2b0ffa2e2a8eb4242a19aa0929afa4a328bf613c26cb6cfb25deb603251a33cc2335bd7722c682731fd248631f64e2ab1e3b44001e0aa84f1da6fa4f1cad1c9e1ac5c85a151513d81461359a103321e00edd8d870d88a0410d7bce340d2e91480b147d590a6558c009244825087b13b204b7e5d703ddcdf4028d269a021c6926013fdb0e
  | 5, 1 => 0xa700ec16a57b6c0ba55f46e2a11a00c6a0ad9dde9f7bbf729c3e90519bfd76429affe08599c5788d95b566a9940d4d1492d0f7559246710491d751b591bbe7679131448b90e0eaef8f9e33d38f83cf228b1c05b38913280b88b03aa58728a9b4864dbea984207c8082b75bdc7ff2c3e27ee919fd7e0040987a74985977c0b9477705cf0076f834ac763c452575c71f34742925f073cbe03471a7ec137194917d6dbc59766b1d7b0d68d820b6666c914d63bf717f6307282f62e416a862a713595f260a785f24fe065e6c8e515df64db859e5f84e578ea7f6577adb9c57401d1756b996295601a8ad555ff0d355037972547762775404af8f53aeaf53521cb521
  | 5, 2 => 0xff3fa2eefd294f5afa640846fa079299f81ab011f319f086f12f46c8eee3eba5ee1c657bed74bc86ebf22b70e9b7aacfe911080be821af68e7ed484fe5aaf39de5010c3ae471a521e3182942deeaffa1de29d7fcdd7bbfd3dcc7d996dbece982d8766defd7f08e09d67c8874d4ced148d4b69f3dd292ab1cd035bea5cfd2636cceb24c8dcea7187fccee1deeca909111c998e36cc83d51eec5c53268c5a8ea26c5184e28c43e4ae6c42f74c3c3f93d1cc24dca30c14c9955c012eaa7bdae99c9bb828c00b8412c61b7ee98bfb74a4f52b6b42831b1772a83afef3ac1af57a5baad6ab2a7ac9b76e1ac687c54ac43d23fac2167f6a8650f8ca74ff620
  | 6, 0 => 0x1e338c031dfbcb561ce56eb31cc11ec21c3f97c21af94ba81aa64c2e1a78662c199d7b21199cdbd31951f8cc18697a26183aad3a1818a633177038f8167089a8161747b71582a35d1545ecce14bae8b41424b654142453a812d1f0d31296f49312958e531218a9ee114ffd10105eebb810019ad30f687b6f0f5277b00e49300e0e3df4520e1d7cef0dc454d10d44874e0d118da90cc828a50be1b98d09870450096cc67e09682b5e08df0c8b0867710907407fc8071b9cac069571f9068fb51b0662c16105caec5905aec253051cf9c904f7a88b04e44df5047b5810046327510450729e044fe02703ef1682038e258702ef2e20022bec06011613cb00966386
  | 6, 1 => 0x3ea00d7c3e774e423dd4ae8b3dc43bcf3d8ed4613cb332723cae0d323c8862c33bd505b33bb4cc0439e2002738af035a38372ca037f4ee0e37076ed036d714bc3588ad063557c10a34cc2ecb348b3901346bad183469bd3e3457750732bee9b73230656830de35f3307aa07f2f2aaee42f1762b32e9bfc772e3e68e82e15af692df503e42dacbe6a2cc60aee2c55e7f52b65f30a2b1baea52ada05052accdac42ac7c2eb2971b200280334c52763633b2620b3cd25cfa8c525a6fa32253b981425270e2d24e2859c242c9d46241506d923b605da233e35f32317a3f322d38b9a22be917b225e06d820f478521f83616a1f3d519c1f25b6401f00deb51eda3687
  | 6, 2 => 0x55ae8d8a5586ceca558593715584f1af55845046557108f7555ed4405522c8ff54fe528d54a79de85486839f5476ec225426a1fa53dc90b652b3a3b4529bc7185299cc0e521f51a45210edb850fe564150d16591507d99cf504cd23250364aa14faa86164fa9f8234f55e68c4f0e40b64e4ba86e4df990ba4dd9f0794c7f37a14b5f80394b59f4954b18c6d04b04b0694aff5c6f49eb8d3e49e5b74549441b53490d907d47e06d7a47d15459474aaeba46f5f76746e4f60746d3d57145c6598b450bd1a044b1ad7243abb9bc431c27ed430751294281418c42405e62423659554184842b4043b9313feb33593fdadef03fa849963f938eb73f796fe23eeadf3a
  | 6, 3 => 0x6fa0e62b6ed908156ec9dd9e6df6f5356d75e1f46c4c98ec6c398baf6bfedcf06b3c6eeb6b18687d69fadde969eb3f25699340ba69644b9f69187aca68ff9ce368fb88ef68bcb612687c115368065bb567f04cc867e8e47167779b7c676fb65767592c9b675292e566dba8c2669962b365e2679465b29595656288a164e2b8446432ae7f63aecd6262f0162561f005a8615ff51a61441f6f607e05245fcc0ffe5fb9c7655f928d8b5f32b2f15f00a1a75e8e600c5e7b7e955db658c25cf774245cdb86d45cb03f6b5c77c2bf5b8d0e665b4063b85b1ba7c85acfa4e55a3d6c0c5932fa77590d899a58b040245858416f57a2c54f577f313b56ae25c45696c7d6
  | 6, 4 => 0x8f0f9e398f0adac08eb68bc18e63c5068e3255bb8d123c188c3c59a68c2bb8ff8ae7916f8a7da3f88a47849089f5c360891157c1878ecd2e8669acfe84cf41a784ceec6b84ae477c84ada346843f247d843a20d682dddbb481d9076c81c38a9e819c6831815db0bb80a2b3928034a5e77ff89bec7feb4ddc7f56a9827f41e7e87f3604937eb4c47d7e6dd01d7e00c56f7df8bc797df5c4e57dcea2787ca5f6f87c9cd47b7c60c4837bfc15c77bc1e9707b716be07b64d1f27a787c3d79d821a6799507fe796816e77942e5997888828677eb188b772a32d17667e5ba75f4b96975ec8f0973efd3fe73c31d41735335487312b1ca72447b85723abc1971bf7ad2
  | 6, 5 => 0xac6c5455ac2852f8ac13826fabb087f1a9b0d4efa9245f68a80688a1a7b0f212a78f2945a709e01ea700ec16a69b8259a67edbfba6783599a657b98ea561e71ca4cbd081a4717fb1a46f7760a46ec5e4a3b7f626a3708129a2f80896a2dedd6ea20d99dda19e5892a1778eeea0fb32a3a07e4dc0a07df351a0264d499ffb85fa9fe94ef79f0b06669eccc3849e8b61ee9e6439d19e60c5939db515389d389c6d9cdd59ef9bb44ac29b12a1099a79c831990eccc59857e5e197bcd846977bcb45972d8a6c972194a8970634f096d319f896858f1f95cb79d395b93b1c94a2b1a994177827923c657791724d0091074c3b90e0703890451d4190156ded8f363039
  | 6, 6 => 0xca6ae0dfca5184b5c83d51eec7fc8932c7c6fb9bc7ba298ec79d3f08c77f94f8c6a0b17ec6522ce9c6520820c5738c41c535f4c4c4fb4ab8c4d13abdc4cbdbb1c424c5f7c1f69ba1c18ffd0bbfe52984bfcb4db3bf58f7d4bf0d0e33bef64131bed258b2be62a7afbe1c294ebdd992adbd79c1e0bd0efb2dbcb48c96bc0f1db4bbfdbcd8bb7cf7cebae327bbba78e1d0ba1b2973b9ec4abbb97dfe48b940f955b869f044b8614fc4b81290ebb7f31a91b7eeaefdb7a9b58db761df57b68579efb66b36b9b6163eebb47407d2b4439c11b3edefe1b3b9bd6ab26870fbb2619cebb1dc3436b0be14b2b040a595afdfe796afc8d5aeafa243aeaf2917d8ada4e18d
  | 6, 7 => 0xe626b3cae56c7199e5639059e4e54b3de3d715eae3909042e316ebbee2b0a791e2a87935e24d9d4ee1af3807e1665637e0af88b7e089c56ce0424fe4e039e972dff79564dfeb9d49df588f26df3901efde44c4baddde3721dd5d512cdd5c8a6edd550193dd4b838cdd10efe2dbf25366dbd7acdadaf37607daca0cfbda10a3bdd8db04cdd865f438d84be5f1d7bc33d5d752a4c3d5107510d50423b4d4cc0757d4ca177dd44c62dfd3d9e86ad3c10d16d36daae4d3417043d32f3a8ed1611449d130a177d0e4adf3d0dab28ad0a71676d088871acfe323c8cdf567fbcd82d387cd3c19b5ccb9ce84ccb42ed9cc0cc5d1cbc46a88cb182594caf828a6caae37ad
  | 6, 8 => 0xff99156fff764198feaaac27fea05342fe15e29efcd81cfefc10d8dffb4a2619fb1d3502fabc4ba9f88c7208f85fa410f823038bf8167baef6b98087f672febff633d320f5ce1072f5a4f219f5a31a85f58ec959f4cd1a26f44e18e3f3d415b8f366487df22a91d2f22a24c2f2135cb5f20d54f2f16d57fff1413d9ef08959d1f026b764ef217369edcebf2aedb6a06ced80a85dec081b03ebaacb09eb485ed5eb1969baeafa06b1ea8a7f3dea049d02e99e028ce9106ebde84dad35e7d22632e7cd8cbde7546c07e63b2eade62a6f4b
  | 7, 0 => 0x2c05d5ec2ba360312b88aba22a3f3344291b364b28bbb68f283c256028121b1127f25fc925fcc8db245e6b9323652a6520dd86872096e5421f31ef861e8bdee31c01c67a1b774a1f19b9ac9d18882223175e4431162576bc161aee5e16132d23155d1ccb14a55c8813ad6adc1362ceb812c4044d12c3bc1211b739e3104452cf1026a74d0fdaff2a0f21fb120f11a5e80e7c4e5a0de116c00c9088400c7e17480c092a440c0684270bbe5b1a0bae6e060b6b23940a85081d091214980910556d08e8b11f08d5b3b708c3dbf708c0f8b908ad5207079ca36f07658c42067f0a4b0613710f0538948902ef2e2002d3c16602ae2f130228c48d020bae4a001a9246
  | 7, 1 => 0x4f42ab0b4dccae254d8500cc4caf83244c575bf74c05c2c14be677ad4bdbef4f4b42d7094ab2476749cb09b748cecad54885053e484e8b4e459c001b43eb415442b8eeb1420413bc40ebbff840609e85400078113f8d70433ed921173e3caa643decfadc3cfc05413b59da763ad613143aa148663a50a88e39dcc48239bb85c7396b28413964f4003942f8b1386da15a3800f4be37e605ea37dc274637b97ecf375ae477350c99a434c6f0f7348b9b823484fe04344342de33e49cc03338669633300dcc330403b1328fd017325fe2ca31ff734f319b8e5830cb1a8f2fc686ba2f702c282f5bbeb62f0cbb1b2ee2c5372e4bc83a2e2172702db468492d6aa2b2
  | 7, 2 => 0x76648e6575f835ad75b388a2752f661274fb0b6174349aef73adfbcd72cbac767297e21c71948132713f63e6711a722570ac777970ac46e67062b1e26f82c8786ef6cc8e6d52ecea6bf49d356b9ba26969c3cfa068f2fe90673d4006667ef70666753c6d66742a66652ed4da64cf69f2644d32dc63e121ac6218a0c46057fb065fc392f65ec3219c5c864f945c4490c35bc633535b8d0e665b11cd1f5aff2b105adfb81d5a209ca258375ac25820a4d657b65ca0579fa98e564df06a55553ca9553faee454dfb98354c64f7654028ad35376edde530297df52c8c6de5227c60d521bf6f451ece33051c2c76b511de90f50c5ceda50a2e58f4f9f60904f945145
  | 7, 3 => 0xa5686666a4bdf210a49c7ed2a40d109ba34741e5a1e91c7aa17178f7a0614a219fac00d89f2269149d2279779cd6c0c89cb06eaf9c874b129c7516dd9aefa0599a4814b4991b27fb98fe7ecb97a02f169786fdd396f733da96dde1ff9657cfba950b814e9465d043932a879192e8d1e792455a429230a4ae922a4c8b8feec8c28e6cf17a8af0aadf8a093cff89ec182b8982ea8f885d58b387c88f2a87bc354686ff08fe86e1ebb386b604f5860c449285b0b0d783f1de8983a87985837dfbf7836aaf16827624fd8171bdb48056386b7f579ea57e6926327cedbf047b725d927af3ea2a7a47bfb8796688b57918dfa5788882867810250576ec276576e095df
  | 7, 4 => 0xc869666fc7a00fa9c61896e8c5caea91c58124fac507f400c4e4c229c4598fd5c4441e8ac42df26bc3db4fa5c2e4fa1dc27a6b5cc2202a69c18e2560c16982abbf230812be681f3bbe1e59a4be1c69cabe177f63bd5e3df5bd09cf86bcc009efbc32fae8bc2dc915bbaef544bb083435ba945977ba3df6a5ba097ad7b93efce8b8fa71a1b8cc834db8a560e0b889aae2b883ac58b8527257b5ca053fb5a5c65cb562652db5189f96b3864f42b23f3350b183487bb0ac13fab0380906afbfe02daface793af8f543aaea83e2eae861c38add0c521aca1b544abb9369eab8a69b2ab50fdbcab1bee62ab0f763ba9f4de27a9ed9174a92090f2a8dc15bda6dfec6a
  | 7, 5 => 0xefca7bc8ef3e2a81edcdaa5ded7ad4c9ece5a0a4ec79ea45ec300be1eba7fde7eb1b9a90eaf60514eae0dd24ea3e4855e9c5e798e9475033e832b51ee805f7eae7d4cb94e73a5ec4e7391b13e6ab3c5de6643d61e62a6f4be5eb8390e5e98886e5b6492ee5632b2ce3743037e32acb33e2d3b84ae0522c32dfcef419dfa87ddfdf575d0fdeeb9f71dd6ccb47dc9f35f8da6aeeb7da02b148d9d5c2f1d7ddf75dd73279e8d726f30fd6fb7634d5ed6d15d569f46ed50c2b14d2e37a68d2e2a991d2c92c5acfedda7acf7ad979cf790617ce791e3ccd305e9ccd185292cc9e3b9ccc9b804ccb526b92cac74a1fca6f3cb9ca26d134c9e3fc9ac98ae587c910ed04
  | 7, 6 => 0xffbe21e9fc4f595bfc43e1a5fc099cc0fbbcb8bffaa24f5dfaa1fca6fa2b653af99abdc5f8dbf07df86e7d4ef7b99884f7a9a1c1f6cb9ebcf5b58256f58a0b83f537094af5340bdaf4c6d674f4777843f3cb98b0f3499f4df345ed46f3301836f2fab59ef2315ed8f1a6f8f3f11c57ebefe20768
  | 8, 0 => 0x5f941f8d5a4409815a30029159ffe03c5950f1a657db691a54b93f23529923c8502359954fcb43744faa22814f82b7604f66692a4b11b40a490ba46048b221a548685c0e4179ed884026722e3ee191483cd7defb3cab3b713c6175da3c0c633c3b9177683a2fa8e23810fb8d34b0a7fc33e75136314651d02fc4d3552d6425a12b4031802773853723d7257f2342f58f21d7fc3b1eb12ddc1d068fc41cf87dfd1cbcca2d1bc10fb61b4f4f561b184ba21986c9dc1866b64a17419b0117004fd6149f361112a75b1d0fbb5b380e43a6a20da7baf50d7fac5e0d35e6c70c5049be0b2993850a3be3dd099dfa68084ac7d903e47f3b03ddf8a0023b2f1200dcdf5d
  | 8, 1 => 0xcb35c262c4eb4ad0c47e9c4fc2bcb9dbc0a0eae3bf48148cbf2edc2ebc6a7a0dba949c4ab8e4649cb8777ed1b82db93ab7cad13bb7ae280bb5374793b47f8750b44a24b8af74ec45ad7f7afbacc67250aba741d7a8ec3f60a70d01f3a2fe22daa0bf54d2a0758f3b9f8a30819c2d8d1f9be3c788993fb8ef97fa38e19793c34c95df9cd9930dde6190034d1b8ff8c4bd8ca1daac8c02962a89b8d589888972e98706f82d8339980b826cb84980f3754e7df999f07c7bb2c47b55b4627af43a037a22df9379d919fc78bf78cd76c3ecaf74ec57d074a2923973789424718778206dd1fc7e6d257f696cd88bfd6c0f35376ab48e4a67624c80630377975f9b6938
  | 8, 2 => 0xfd5bd256fca68050fc25822ef9357504f79cef54f76ff88df65c08bef3dcb59bf3b6c504f2a2f1a6f12580fbf09f62d2f0559d3befd60c0cef2c4ba9eb1b118eea0b25a9e91ee5f9e8160beee79cd046e6ca4e6ce68949dbe3e85e36e0a42080dd17c87bdce1acd9dcce02e4d774e5d6d6622fb0d32d3fffced11fdccbecae11
  | 9, 0 => 0xfc4a8ea8e49264a9e0009cf6bdf5ef6ab8bf67a7b1eed1ecb1a50c558c85317c807e4b487be40b6460d99f9b5152bc35347272a92e27fb1720ead852
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0xeb264d80ea40c1ace5343c0ad1bda178c94e6872c7bb05e3c51b952dbd06595fb83c27b3b60e887cae9cc248aae5aaeaa1a60a1c9607da6894e2aa87880a59d878f1d6bc7384a16b6e0274195cef8ab326da164211c1f6b1
  | 6, 0 => 0x2297407e22511270216dd25b20fff78420ef6e4d20eb00b820e576701f0555d91cf984ad1c7488231c3acefe1c0b9c421ba270a31a7f29c11a18844b199cebcd1929d0ba17b819af1792f46316521a7114f4850c14dcea0c148bd125143920f51432dd0613f3539612fafdf21103cda90f138e3c0e604fd20deab8cb0d57725c0d562cac0d25f6c10c64a4c40bf95a900bf922a70b32388b0b09635f0a4c9eb90a2c00e409b5a3fe099dfa6809331e7f08e8b11f08d5b3b7089ecf7d0741c57806f3553c0678afd80626844c0608396505ae17c404b4d20a04b3bdfb0451b84e04306902038ace32030a5791028b1f88023b2f1200de250d00dcdf5d00b9723a
  | 6, 1 => 0x4e7eb3974e4ebbaf4cbee9464caf83f04c93a0b94b526e664ab49dc74ab247674a7578f24a01284c49f6e971499e6fb14941ba2c49251664490ba46048d6341e48a727344885053e4809749847d2f550472c6e6c4676462c462dad0845ce1eb745125a7d447f4d91442dfa4e4312a17642f119c741b0016740fe03433ed921173eadce993dd2afbe3db3ce553d7d9c223cd8dc1e3b9347da3a9fb2983a50a88e38fcb76638990d2e37bda3b7372c831f363dfc7635ec5b5f35b73f9d353d282c33d707343239dd022fa633b12e840d252e2172702bf7c2c52b0831032a426daa2a17a3aa29fd869828d16d6527f25fc92604e50d24ead63724144b4922995519
  | 6, 2 => 0x6ee984856ee06f056db508d46d3b15ef6d34e40e6c0f35376a37526f69dea24769d4de84697aa92f6951501e68f1585d68a2eff26890992a6868f44f68308f3566f7ae65661147bd65f3ac56658b777d6516f4b46462b517642d27c863fa92a163e5c37e632aad0962069e6061ee84c861c661ea615c0ba3609904d4609035136032e1a5600b20ce5f75ca995f1e15eb5e9bff2f5e6d80955e5191975e01b3d85d8c0e705d62ad6f5c85bd6f5b11cd1f5a8bb3fb5a427c1759a5d30259122a2e58e8caba586d28ae57cecf5257846da55783e05556261df055c837365590768c53e0b91852fccad651f18bbd51b0f87150a98f0350811b364f7154824e8f39c2
  | 6, 3 => 0x8ca1daac8c8b41a38c359ab08b5c6f8e8b41d8808af0aadf8ab89c548a6842e288f57a4c886057b0885d58b387f09fe787cd0d998771f962873da0858693da61863cbbe785407680853ee8f484fcd2a5847cb0cc8454fbe983bd527e829b54838262f5f08211fa4d8192aef681893f64817136fc813ab43b80c478fe8066e18780345f417f79ace87f3edd657e97350f7de3f7547dd8c53e7d8d04cb7cbd4cde7ca3bb6a7bdcd14e7bc271527a0736ba791c1664791585c9788cf4e8786576ef77f8245877acf7a8778056e975d5ed18750f74797442cae273ced9e872b5d50e7272d5a271eb99b47187782071823e667172d8276fbadedb6f82c8786eeaf370
  | 6, 4 => 0xb2768138b1bd1bdcb0d008d0b00c5ac5aee660a2acc88478aca2536dac894acdac863826ac1dec75abd47df5aabb5aa9aa61e2aaa95312e8a7d1d9b2a7bc51a3a60af457a56a1330a53f8817a3e13862a35a341fa350c07ca2db24dea2567b85a22d49ffa1f0f45ea1ed0d47a14378ef9fd0621b9f3baa209f0e56139ee474669e1f480d9dbf3b8f9c39ce099bb602f59b40e74f9aeb58359a857c8d98c63ac8983769ca9831148e979cdab1978762db972d893895cc21bf9573154c9464779d9408380493ff4b459363607d93422a1393057b179200900091d9fdc8917494f790ce49389029d7058f6ff9838f3cc4a88e947b748e7c1c1f8d8394548d57e686
  | 6, 5 => 0xd543d73ed4e952a3d4d7c08bd4d30201d4a57557d47f64ddd31c0d5cd2efea9ad1931a06d14d33edd13acdd6d017b57cd006f091cf790617cf6161afce244310cde4fc8dcdd6c80fcd3f93c0cbc28aedcba47cdccaca1986ca98f6c7c8e3c2b4c8375a51c6d0b6b3c69a8f6dc63b0f4fc5fbf0b1c5a346f0c568e92fc4788eedc4557c65c39fc5c3c2598907c23db42bc188f00ec15873cac0f8d49fc072d22fbf602c0bbf0ce950bed4e07ebe7fb024be1e59a4bdbedf54bdab6023bc523c72bc1497eebbdabc99b9221733b9076d3bb89a7704b7d310f5b783668ab73f9720b7319b5ab6320a09b60d9279b5afe635b58913eeb4f9a744b47f8750b3caef96
  | 6, 6 => 0xf1bc4ac9f0def804f0af51cbf0abbaeaf05f5a67f050ecd6ef3ce9d4eeeab952ee27f034edbf44a1ed44677becbe01d3ec94cdfeec553062ec0a4833eb93c062eb66b51beade646ee9cf8f29e9a4e745e8afad4be83aca65e7d6a846e7d4cb94e779e3eae6db7b0fe6ca9e4ce69109c1e625983ce5f9bba0e5afb0bce4be28d0e3dbeadce377c854e3587f8ee2a5f2c4e1eb193fe14ea91ee105752fe0e29c46dfb7c72bdf90843edf17cb8ade8cc874ddb952f3dba43849db6a595ddb695c75da5c3b8fd9ecc73fd9e8f72dd9731042d94a4139d91fb066d8709754d84f53b1d7ac3d46d79ebe86d799a914d7859b35d67c87a8d5e13bdfd5dc0291d591630c
  | 6, 7 => 0xffee8b1fffb9a3b3ffad7e87ff3f047efea9f313fe9b7e9efe516ef8fe1bbb3cfd85bb9dfd7348e4fd00ce49fcbd715dfc6dc048fc25822efbfc45c6fb87b235fb5c6c8efabe2ac6fa022430f9d878e3f9c99598f970c6aaf960c6b4f9357504f7eb3d5ef75025d5f5c1e1c3f57bf818f5340bdaf43c85a7f420cefdf3cc540ff3b0200ff28dacc7f25eb116
  | 7, 0 => 0x89f9516087251d3084ac7d908419b650829006f07becab007ab69050792875a07920bd2078efbd0078890ec0766d1f207486867073bd4b70738107f07034aee06d1bb8e06a2691b069fe7d60683b9bf06765e75065bbf090658a384062e30b805e12bd605d9f95c05c9213e05aa141a059437fd057c9398052670a30519c08604d9a7cf04d71f56048b48e0043a422b041bc39103efcedb03e9e3d103e927ee03dfbbbe03ddf8a003bb70d1036691890332de9202e72ec402dbf27602b4293c028d7eca023cc06e023b2f1201c8359101a0c78e013245ac00ffc1b100f8c1d300e948ea00cb500b00b8d35c00b8bc6800b1157500a225d60090351b006c31b7
  | 7, 1 => 0x12b4132a12b0e1e212a98699124bda2f1214297111a227a2118c6d4b118c46061185bfaa11684715115c692e113fb2071127069611210e2b110559af10b5868c1079e678101061c20fec90f30fe0a3c90f9202f30f8420790f6223ca0f11656e0ec130cd0eaf9bbb0e80bd940e686caf0e4fb8b50e35e75f0e26a0940e08a63a0dec2dac0debaf2e0d9fd3b80d8be33f0d72fed60d1c33200d09b6710c9b34fe0c7e686a0c5b3b640c45a8e90c17d9380c14031d0bf568a60be9696d0bdcb1600bc32d4a0bc0d08a0b9d0d810b76769c0b692f3b0b32b5c60b0c7ae60aba17950a77258a0a5c5cd90a057bbf09ab27d409509f590925a99008e4359908a72c0a
  | 7, 2 => 0x1d659d9b1d2cc92f1d2a34b11d0770471ce83cb21c5fd1ce1c48b5b41c319aa71c0fb0121c0643a41ba7154b1ba270a31b536f0a1b4f4f561b4b58f91b3743ce1ae52c4f1abaf0251ab6fefc1a9e91eb1a99b3b01a959ecd1a8ba6531a5ee8db1a4d88561a4a583119e455af19ae387a18e8dcc518c3fe3f18c24ac51872bd5d1869384d184e3ab7184c8f1d1806502417b1f1c8177eda0f177cea5017717e28173f755d1725a9ad17004fd61594ee9e1574a7ef15690e2a153f1a571534abcd152170c7151b4583150a9b1814f554c014f4850c14a7b319149909b7140f0ed4140980091363f21713542e031333840512f8306b12eabd0012e846a912d32fe1
  | 7, 3 => 0x28fc4246287ed5372858b42727d82a5a27af526d27949dc2278ed9b7274e78bd274e11612720858226df9653261c8af825b89ca6254372e9252ace4f2529ba40251a489f25000d3324f1dc5024f1545524c3a7f8249e80f8247f5ff72472d4ab245568a8241cd5ea23e3947a23dc589723b265cd2382a44d235b20ed22b1cab422acc2ac224df2fe21bcc22f218b6748217ed196217bec5d214878cf213065b020ead85220788fb4205e727a204e2fcc204b7c99203ff51a2036e845201bb0d92017e1021ff3dd4f1fe73d601fb992581fafd28b1f9745281f899b8d1f79a22f1f791b291ea79a7d1e77e3c81dd634a01db5eced1dab99971da945201d73e0bc
  | 7, 4 => 0x328686623232d0b932012dba31fcfd0931d4871731c5f95531a714dd3190dc5f31819a1331689c8a31613ce93160f2ae314651d030c77cab304b17333034778f2ff301122fe1a08d2f898a812f750b112f3534182f0e69012eff9d632ed020992e8533da2e7e54a32e7a0d882e6cc0122e3f130a2e3c15a82e36469d2e27fb172df625572dea47f82dadfd892d8519242d6425a12d071ca02ca6a8922c859eb52c70f3cd2c071b9c2bab6e432b8dea7b2b8a005e2b7114252b5c9d4b2b30df8f2afb64332ae19a892aaddf2f2a9d5e432a426daa2a27c4f429fc7cac29e9720629dde4ea298e82ca2983a403295f72a4295508d02925288829226b2b291f8d85
  | 7, 5 => 0x3b0fa0343ad5dd0f3aa231613aa1b0f13a7ddccd3a57c02f3a51f76a3a5031b23a4042773a351e7a3a32be2f39dba33c39b2781b39aae4c23945fbd839443e613939d9e7391d892638f3df8338e0a06938990d2e387d5445384d475f3844973d381ed65a3816e78b3810fb8d37fa6f02377f3dd73777801c376c3164375c353236f7317136ddb69236d1f13a36c3b1d936a2da9e368d485f3679bd593663086935f2780535c86da735b4163c358b58c334c74b6634b43425348fba6c347272a9345ab6b33438e80834324c9d33ae898633ad4712336a91f4336a77e03363817b334a5f933349e345333f118e32f16c0332ee024532d45f9432c0e16632972335
  | 7, 6 => 0x44fe3b4944f4d1ab44b92ce044ad6e6744a5626c4489a33b448907254486c548448231be4454bc154445ba5f442f8ce04411d35443f6e85043a8ca3f43922edc42ba19c742939bb441ff8b2a41eddf3341d70fd741d3c816416f6f62413bce024137778d411da3b7409798c34081ec12403d747c4038267b401d7b9b3fd328313fd24b983fd0c5103fcbd8653fbbdd2b3fb464903fb3f2ac3f9d5ee63f3bf0d53f3a3ff23f352b7e3f1d22013ef16d103ec7cbd73e7771103e3555fb3e29d6b13e26b45e3e0c398b3dc58a483db62f8d3d9719433d81025e3d7d9c223d6c69f63d4d6f4e3cea84683cad51bc3cacf2c93c1b1d873c015fe63c002b623b597134
  | 7, 7 => 0x4e04bd664dfe1f9b4dd47ec34db5ecb64d8202ab4d53db534d3c07334d3bd9974d327f194d15d7204d00499b4ceea4194cdcc3f34cb4ec5e4cb2edea4ca1defe4ca07d654c69e54a4c4d08e64c36f2d54c28b95f4c092d874bea35d44bdfe6ef4b2a0f1b4b0e4d794ac9c6be4a94fee94a73be304a09f4a749fc8ee249c9643a49bd4d0b49b957b94981c6814946c26c4925f42e48caeb5f48c74cea488d3f574875141b486f84c248217f2c47f3ff8347f2a15e47ec303947e2ad1447b9e6f447b87fda4788efc2475281cd46e80787467703be467281084656b542464b421b45f23ab545e172a345d70f9f45ca811045bb241c45b30bca455183d54515633a
  | 7, 8 => 0x586dc39d585b816a581fe15657f5176d57b6c7f957744a92573580135708ed1a56eec64156d41fe1568f65af55f33a1155e5f21255dcb1ca55a4300755914862558f3efb55753779556b744055556c76552fd42c552df22c54f32af154cad220549ea67654845536544c7af05438e4b9541cc95853ed68e853a051c25338ea9c5337eaf95334e5fc531e5a63530f238d52c8713852ac70c7529562f8526871e1522a5e8151fc5ab351df15d151af35be51a0fc485193cd3b5152bc3551031f2250fe25d750d5f10d50b9977950872fcb5044ee1d502359954fcb43744f7fd3844f7154824f5fcdb84f2638cd4eff65874ec8ec124ebea9404e875e694e41bcd5
  | 7, 9 => 0x60d99f9b60bada7e60a9c4376089c7ce607342406032e1a5602243e160098afc5fc7d0f35fb952135f9ad7135f9acffd5f941f8d5f581cda5f4f83bb5f40ee0b5f1609c15ee738fb5ec6f8e15e9bff2f5e82a44c5e712e4e5e6a99a15e21578e5db9c13b5d91c2e05d8c0e705d364f065d12de995d0f280c5cd73e855c8c952d5c8459515c6eff7f5c6db9cf5c59d6065c43e1395c2c673a5c2414715bfde45e5bda49ce5bc3c0ac5ba815635b7e9ad65b106d935ad962665ac7c3ef5ac5c4bc5a96f2825a8d5f165a6eefdf5a6e9e215a38b43459950c415983622e59815730595aeaaa594eb5f8592c1d5f5902640c58dfecd458b17bcf589c23175876e96c
  | 7, 10 => 0x6beed90a6be60f586bc7fa976bba9a116b2ef8c96acc0c626a849cd369e0932769dd5ec9697308a86959f25f6946d17b68f474d468a692b16895608568906bd4688d377d688b67e1682e19ec67df3f5967d01c7f67b59fbf67b42e61675a051e67572db4673fab4766d1074866a94fe066a7182d667adc466678f1276650d9cf6646512565e4294a65dc17ac65d3f9a4659859906560d87f6527a9b76525ff0365242f4d651d05e964f549d664bfd7aa649a30806469f7f464619bf46414bb556410b2bd63e9e48d63c203bd6386dfc763222b4762a54f1b62969530626a3925622efa9a6229cb17622768b361bf121c6173ff8861576c00614a4f2c610f31ef
  | 7, 11 => 0x74af6ecd747ad4567466099474574538742113e673edad5573dd31b473d981e473ab696e73a7ace573a18ccc73868b3973811ae5737fe4c773789424736faf3b7350610b733222967328086d73257ecf73193a717267880271947caa70e5432370ddb0447059c24a702b0ab97020825b6fff2bd06fa68c616f9869236f843cfb6f642ca86f5099bd6efde6bd6ef40c3f6eedc6ab6eeb66f16ea1a15a6e93b71c6e904fff6e59a1636e42b25f6e28eebf6e1a5c066e0e48506e0a03796dd1fc7e6dcb4ca36d9754036d9200016d6fb2026d5782426d2730ba6d253b926cee42d36cc9984a6cc1d2c26cbb5ed46ca4ecfc6c882f616c38737f6c1879816c03ff15
  | 7, 12 => 0x7d4e3ecd7cbec3257cbbadb07cb394f77c84e8077c7e325f7c6c84797c5d058e7c3804af7be40b647bdee2e67bafe2927ba20e8c7b9d69ad7b96c4287b8b82017b602fba7b4336137b1297617b02a50c7af2846f7ad3e8237ac227fc7a6bd4a37a3fbfe07a23b9c87a1bcf4779fedf3c79fbf4d479f08dd17999ac0b7963b2037951c4cd7933ddfc78ff6d3478eed5bc78d8909078c51b477879b2a8782c31347811327f77f52d8077e02b7377bb80ea77b41586777d0d3476dd122b76a72e0676a698b67671361e766140c37656b2707641cd40763416e576075a77760166ee75de5ed4757b427b754e754a753d9d23751961a77509b92374b612af74b5b840
  | 7, 13 => 0x882972d2881d135e8811ec4987a57d978796bdae877cfac68733351c869e05b085b655a5858f0c6685013dca84cb029c84a390ab84996b9e847faa318448f02184429ce5843b20bd83d1d4ed83a0a94e83957fb4838639b0837139aa833b05298304f5fb82eaa06c82db924682c8a9f182bce2ea827bd7ed826cb849825e76a28237060e8228e0da8217bcd081e5add581e13bba81e0115e81b4f33f81623bfd811dfd37810f011980cec41080bd997880bd628d80bd34eb809e2e0880964015808f2873807e4b488025060b7ff3c8af7fcaf5987fcaecfa7fbd8fd37f7db9597f6c07bd7f132cb77ee37cda7ec68eec7eb4f5b57e0903ce7dc8f47b7d7980cb
  | 7, 14 => 0x91090b3d90c433149086c7af903479a2902cfc4c900d2dd58ff8c4bd8ff450278fe33f328fc024098fad9f5f8f9c2e938f806c208f39a2b98ea0edc58e5d24088e455dca8e3e88bc8e2c474f8e2333ae8e1f01a08e028cb38ddb50cd8dc1d5ee8d69ec628d2396ae8d1ad4d68cf798978cd8c9c38ca1daac8ca1b5338c9a3c978c91e9898c85317c8c8381188c200d098c1648998c0e233c8bde98928bd78f428babbb778b9948e28b90c8548b7a7a0e8b503fec8adda8ce8ad3a4768ab748948a5a7bf28a4ecccc8a2641d789c4f5be89bbb13c8987a095895da1b289575b20892609d88913fcfe88e04290889f072c889ae865889184d18867d581882f4a34
  | 7, 15 => 0x9c8d1b719c68191e9c3c9f569c386d979c122c259c05e97e9bbe73269b11eefb9ac54de19a2e88599a09516f999bf73c996b8830993e57b8993a42ea99364130991a65fc98c63ac898bc2b959898faf998961743985c8ae6982b3a1698274bf397fbfdf497f28ed997cb1e4597c2bb1497a174c69793c34c9766b4769724bbae96da8aaa96a0d5159672dbdd96628b4e9643fb8f962ce49e95e2937f95cf5db795c7b493958d3d09956fb0c1955f05319536780694eddd6b94a747a394a744ee94990b78946c2759945a63ed943b95199425c85f93c9e49693c5bf9393bb4a7693893a0a9305cb3592ba77ca92a0108f9252db5c9226f6cf92168f8a920f2762
  | 7, 16 => 0xa541a39ca537bdbea5060388a5032182a4d83195a47edaa3a43c5cdba417a909a3ed6193a3e27e12a3a8ef23a3a7f6f7a3a6a5b5a3961a21a37b5655a36c5929a35854f4a3500a36a34f885fa32377b0a2a94d78a27b4ba0a258ea28a2484fc1a247b094a23ffcf8a23b7522a1efae8da1afd9fba14c44e5a13a7543a0f5d517a0e1ad43a0ddaacea0ba0d73a08c63d1a078ffeba066833ca0425836a02cfc659fcca5c79fba07899fa8f37d9f774fc09f61c60d9f5f5ee89f4ee7ad9ee48d169ee3cc629ed41d539ec185469ebe42839eb575c59e63c0919e01fc259df9cae89d9c9eac9d911d709d750f4f9d51689a9d178d7c9d03540c9cfd31fb9cc33239
  | 7, 17 => 0xafe6703dafadae1eaf8711efaf8388beaf7df278af7605a6aedb2019aed6d24daed466b2aebde774ae4170ffadddeba3adb4b6feadac4067ada6fa3bad751677ad47e5e9ad003b73aca82552ac8d4a8cac7f9beeac32370fac2b3636ac236dc9ac017556abcdda4aab7a745fab38ee70ab37c5e7ab246901ab18dd7fab01481baaf37633aa2f2383aa14397aa9f04727a9ef1aeda9e508eda9a2c84ea96def42a90a49bea9076dbca903e65aa8f688d4a8ec3f60a7f53318a7e2625ba7dbe306a71d5a49a6dff239a6b0facea69bfac8a697ede4a678a189a64eca2ca6359b34a62edbf2a6065364a5e8863ea5cadef5a5c4a36da59bcbd0a5596a14a5453dec
  | 7, 18 => 0xb92b8342b8f275b1b8bf67a7b8b571b5b8831a24b869d37eb82db93ab802bc70b7fffb06b7edbd88b7cad13bb7a526aeb78edef5b7233ceeb70ce46fb7078f21b6adcc7fb689ed4eb67e9a69b678b77ab630e7cfb5e96c33b5e91191b5e6fcf6b59f6a6eb58d36cab576ce45b540b6f9b52d08aeb511673cb4ff54d8b4ef6b02b4a304a0b49bc1f1b46bb480b4536302b4412539b4402750b4236238b3c9f28db3b2543ab3905415b33c33dab2e580d1b2dedc73b2b035f8b291753bb27caea1b21e067fb20faba0b1eed1ecb1ebc03fb1c72e4bb1b11ecdb1a50c55b157eb5db14ac45cb120c492b10611ebb1007491b0eb4786b0bf87e4b05cb178b0272785
  | 7, 19 => 0xc3058ccfc303f0c3c2b40a7dc1ef993dc1def2d7c1965639c180f680c17debc3c1721e02c1712ee8c124079dc0efae25c0da224cc0cbde1ec0c2cc66c08cf551c039d04ac016325fbff2045dbfaeaed7bf99ed13bef66606beed8ae7becd91b6beaff646be830d09be8296b9be705b02be57ed7bbe4c9394be17ca27bdf5ef6abdf52dcbbde0fb67bdbad392bdbaafa6bd55d7aebd36970dbd0b1536bcc14f9fbcbb153dbc8076ecbc719643bc71016bbc5c83ddbc49d3fdbc442b1abc14f9c6bc12f14cbbda2e71bbc632e7bb92ffdfbb499adbba89125aba8646ccba782233ba69b173ba148bbdb9ef58b8b9bff110b96124ecb94723adb933d3ddb9307575
  | 7, 20 => 0xccced479cc8be1b3cc5b6b4bcc33dccecc06dbf2cbfb8543cbe4f546cbc50bcecbaab100cb9d55c1cb8eced0cb7084c4cb705d7fcb218202cb0a4f1acaf7d26bcab0afcfcaaede5ccaab30c6c9b56ddbc9463b43c92bc8afc908aa0ac8ec1715c8c6cc26c8c50518c8c153a4c8c07b0ec84b4898c8453473c8352351c809945fc7fb03cac7ef77bdc7d58360c7b3383fc79b7410c7917028c73a25b7c6c1fcf5c6c1715cc6b29aeac64e38cec5fbf0b1c5f81a96c586adb7c573872cc56f8aa2c538b4f6c5364637c52f153ec51d9ee8c4bfd788c4adb45ec498b9edc4829fc0c4624078c4395fc9c42d28aec3ef3157c3dbaaf1c3da6541c34761d7c314c0d5
  | 7, 21 => 0xd5ad9b8bd5916a65d567d0ccd5612559d531e277d508bacdd4ea0417d4319fcfd4286c68d4047339d402d5a4d4011a6dd3dd1137d3c80de5d32c1cb8d2de6d40d2caaf44d267ff7ed25ee854d1f22779d1ef991dd1e76024d1d2080fd18a1ad0d17f7417d1668491d14249fdd13d63b5d13aec74d12c541cd0bbd37bd0b9ccfad0aa3c19d09abe18d097a293d0611855d0557602d019b764d00ae15bcffdc9aacfb9db81cf6dc58ecf61fa1fcf5cf82dcf540947cf4b7875cf16dbc4cef3967bcedb66edce79413ace787eeece6459fece575219ce3d2434ce39e91fcdbd775ccdb1ea23cd81d748cd4a860dcd3cbdddcd27b567cd1af185cd060448ccec8080
  | 7, 22 => 0xdfe5d65bdf567410df499a27def346c5deddbf48deb28a4ede829871de09f41fdde76d57dd838ff4dd7bb30add1a19d6dd131c61dccf52a4dcce3deedcce02e4dcc3f0afdc3f0656dc0178bbdbcf903ddbaddb42dba68761dba43849db92a115db7d7db0db6440a3db5cccc1dad67bcedace6acadac32d75da80fdb6da294105da1f2dfbd9f3fa8dd9e8f72dd9de8f33d9c67952d9c31aead9aa06f4d99da9d1d97d6980d95d32a2d958914ed933cb34d8d74c09d8bb4d69d8416a51d83b605cd7de099ed79f52c8d776cbaed7470b5bd743b827d71c14c8d70d45d6d7064b0dd6fa1d68d6b5fbdad683c65cd6622fb0d6458336d5dc0c90d5cfc34ad5c79e67
  | 7, 23 => 0xe8728577e85d9883e83992f6e8202d21e80a603ae7ea98a6e7b2dfcbe7b151f4e79b9895e7752a62e732a277e7307590e7273bc1e6f99355e69d68b2e68ac00be687b4c3e68088d5e674f5c5e6253562e5e2f4bde5abf109e5338452e52b5964e4dd90fae4d49ddce4b4cb75e49264a9e4717e4ee4674317e4560231e41a6f43e3e22f13e3bcbcdce3a1bae8e388994fe37685dbe375b7efe36832a1e3587f8ee2f15284e2e04906e29814c1e2977cfee262ecb0e254b33ae2497b21e23c1d7be1ec3727e1ce700fe1bdd91ee1adf2dee193f53de17e72fae15571dbe1430925e138c8abe1049cfbe0f66385e0528f35e031a0fee0311f7fe02656b6e0009cf6
  | 7, 24 => 0xf2bc7eb7f2ae52d9f2a2f1a6f2658af6f23987b5f21ddff0f2143535f1ee517cf1e11a81f1ab8e89f140d8d8f10bb1f8f0d45e45f0c1ff70f0b519a8f023c18ff00c1648efd58caeefd579e7efc0bf40efb6a2d1efaea7f3efad6243ef7b55b3ef6cb9c1ef5947aeef2c4ba9ef0de012eee7bdd7eed0b7eeee6b6440ee229389ee1cf646edcf7893edc3bd61ed4e817fed4c9bfded0fdd63ecc5eafbecb7bec1eca0fd3cec475a7bec388732ebc895efeb24901ceae81e57ea5c8ed3ea55f624ea48c333ea32dc5ee9ec327ae9c5b806e9b77e90e9a7d1e6e986e89ee97ebc8ae9763f82e9034601e8feffc1e8ea737ee8d7d9e8e8c9a407e8c15cd3e89c39d4
  | 7, 25 => 0xfd8c2e70fd5bd256fd527119fc94a001fc76d98afc4a8ea8fc2512d1fc140678fbe055a2fbc09922fba409a6fb9e52a6fb770cf4fb5c6c8efb4a053dfb400940fb34881dfb1f1b67faac9a6ffa80d879fa76edd7fa73bcc6fa5878bcfa488ef3fa2c6a3cf9ae877af9945c23f96e9569f8c0a966f897799ef870af13f831f83df7f7cb08f7f76408f7e316d2f7ddcddff7d9d8f4f7d692d8f7d65d9cf7ab6860f7649430f751ce33f74b7232f7280d74f71c5d18f6e01146f6accfe8f6910a42f5c1e1c3f5b01334f470f737f470a52af457153af4293033f3dcb59bf3a227bcf395392ff37bb097f379ffa3f366067af36248e1f3481141f30f6a5af2f299d7
  | 7, 26 => 0xfff79207ffd5cb2cffd28b01ff9f3b95ff7064bdff66e6b4ff5d9afdff2b1764ff0413a2fec9aafbfe9e18c3fe9df4f2fe7af69dfe620a05fe38a0fafe0e587ffdb15ba6fdb0a701fda2808a
  | 8, 0 => 0x11675b7b11448ad510b499f81050b23c0f6ebcfc0f3e57700ecbb3ca0e92f28b0e81ee330e4fb8b50e417f3f0e24d1280de931140ddb0b910db4c1470d9f6b7d0cfa1c960ce3a1940cd260b50cc041780c7c5c2c0c3e92340bd7b74b0bd00dad0b1be5f90b172fa80b0869270af0fb1a0ad60ace09fa9e2a09ebdb2b0909560e08f86c7308b603750872c606079868f007710613076a49b506d4a10706a074e90656bb360644431b05e0a7e50414db550413f7c602b61992028c0c57023a6123020de1b801b0605f016dcc22014df15e0130edf9011295f001045c7a00de6d8100de250d00c1da4c00b084d1008213cc007314780046e71f0037ac0000173af1
  | 8, 1 => 0x23118a282300b10122e9eb6b22cc87d8228e34cd225ac53f21c9c502216ebe182163d27c20b115b52083192e203da2e61f4f14e61eeb40381e9935611e32c8bd1dc0855b1d90ce5d1d7eef7d1d3529e61d2354dc1cd98f451c8006ca1c59441b1be6619c1bcc21c51bbb5a841b3864871b2a1b441adf64641ad2d1481a83070a1a68275a1a2beea618d54444184541d617e28e5a17ded4c91792595d1722cc2d16e6f0031663104316358f38159c4985158359ff1567d7e41549b688154661ab14f566e314b9c6cf149a3047148bf6d11450421913b047101379cd9b137204e1135b70b11350c6a713104e3e12f83c5b12db873b12a84d06125528501211f221
  | 8, 2 => 0x33ff95e233fc92fb33f2621c338d78363316b08e32f9421c328b6f7731e092cf31b3a4e731a832a4319a6640317a79d3316c405d31695f9d31608b22315e6d0d31068c8b30270e302f9ab8592f626d3d2e9f1a022e7c70aa2e61ab732e0b513b2d21dd342d17b1c32cfe8baa2ce940be2ce5cc8a2c91b97a2c89ff622c34a3f12c2107d92b8df1b82b6d45022a9d5e432a950ad32a2be57a299fad67299086d829860cfb292a725a290dad4228b524ff28aa56f7280a416127928d5d275e4f8b2625bb48260a344226090c9525998c7824f646f424bd5bfd2478b27c24739666244f8538242c3cd824188f4423f3ea9723c969c6237879ae235b4fbf23372a76
  | 8, 3 => 0x437bd12c435d02584330aad443078f8a42e6806942dbd62342a55cae429b4c394279d60442557668416f468741015d3940f323c340c863e5408cc3d1406c6b6f406280f640233f1b4003b0793ff3b1183fc26b603f3bf0d53f1d96c23f16798a3f15bd663ed789053eb2da7b3e9dade73e7b4a083e41963f3e3944cd3e0b1cca3daf50223cdd7ed43c8c6c9d3c3cbf563c369c323c34df3a3bfdefc83bfafc1e3b66303d3af1b8743acd28b63ab3211d3a27b2b73a1bee3939e982553960505639126c7e388dcca53878c85f384527ab3827ee0d37fb621437b3d72f379886053763afe43751041d372c3fc8367185c235f247c435976d0c3549db89347c5318
  | 8, 4 => 0x55fee27c5575377955265a0254d0b2f8549420bb546ba13c543b020354314da953f405c653cb4be353a4418f5381864c5351cf4e533f63ac52df7c0652cf270752caad675200b96a51f39fd2519ed554516d1ac950faf0315022823a4fc6e7994f96a1804f0a01ab4ee2bc574eac42e24e9b85bb4da98e344da8f4434cbc5d704c8dec6b4c45d5dd4bdba01e4b9c8d104b90ba874b351fe64b20205c4b185ace4b11f0af4b0b20564a7894774a7578f24a74d7b549f9e127496bcee64900857748e733bc48bed9b248b258ef48938a1b4804d5fc47f3ac87472e7e7746d85e8846332378462e98eb452200974510a4ff44e8257944d5a8ca448907254418190b
  | 8, 5 => 0x65044cf06502caa064b99d7b648737326462b50a64622438645cca88644bc561643d719b641b04216410b2bd640412ce63b8310f63b6c334630997f962d8b2b4620e5e0562024a2361d1a33761c86f056190b62a617824c86105122060a608e66097cf70607c867160658b225fd269615fb9fdae5fab27c35edbf8195ebb67595eb2743b5dfabd505d918e7d5d619b3f5c51b5f85bfde45e5bfd8f8c5bcd77f65b9baf7d5b99bfbe5b010d7c5ab747e55ab618ce5a9be19e5a583a1159c099e659277086591d08e259122a2e58dd22bd58c8d45758c4358d58c343a458b5df255894d29f58808de45844edd05760eeba5718d6e3570461155651ed8f56337407
  | 8, 6 => 0x751961a774ea29927492c59d744c5cc7743f0c277415e3527402973073dc2e1473cc1dbb72903af67268cf16723fed657212fac571a56517719fd7cf71892d89715c1a07714f526b70f3e5f970d44f52708e54b06f8de9936f4ece2e6f2fff5a6f1918b96e0f76f86e0c18906db70c7b6d6e766c6d24b0d56d0b25336cfcf5106cc1d2c26cbc71756cacef1a6c9eb5a46c6a5c636c078e116b98395b6b57cced6ae8ba686abd5e5c6abd067b6a9e37a76998abfb69371e0d68a3ec48688bdf69680069e867daac3967c29c5a678dbf05677f1198670c5de267082afa66ee380766c6fe0366a025b86669df0d6656f2b56622c69765c7801a65a7f1b465266fab
  | 8, 7 => 0x86e8295986afaf73866edea0864bd7ce85b5c98c85544cfb8514c83384fd79cf84cf08ca84cb029c84abef3184a2e5e68497328f8454fbe983bfafce83ae581183a7478f839a5b0b836e47d0835cdcbc83530d0e82a0e467827d5e6181dd16ed8193b2e781893f6480cf09a4805b32b880349195801d00d080056adc7f256fea7ec29cd87e584fb77e2ce4147dfe730f7dc7ba307db4ad787dac4b4b7d56af557d20d78e7d10b4f17ce5377a7ccece6f7c8277537c03ef607b65c4107b493b557b1cf2827ae6790d7ad3bdb17a9692c779c4b23d797bf145788a64f777ea4f61779f56d97796625a77874d4e778056e977623a57773e5d8b75b8cdbf759e6f81
  | 8, 8 => 0x98c63ac89855ba27983eef0297383e08972bf8fb972ac9ef97188d8f96e546a69619302194ca98ed944f7e299429c94c9425c85f93b96263932e2af592a7c90f9299023c9291b91792575625923cdc0f92168f8a920856149201b64591be907d918d9c9d914f548791341b44912dd936912708dd90f3fe1890a871e5906cd1d19035213a8fc696028f63c2f08f46e4898e8444958e5b58088da4a0398cb9acb98c91e9898c7af5e38c59be348c1f5b428be55dee8bdcf9e08ba359878b31208a8b04dcf58ae75af38aafdb068a5dfa538a225a3f8a05908d8a02fe108912d88688e3b4d6889f072c888994d188553b9e884897f58813bdbe8810e076871d45c0
  | 8, 9 => 0xac3eaf1eac103e19ac06c499ab887303ab3ba194aab81ef7aa94425da9e68176a834aa9da7ed4b39a78fea8da7412e11a740fcbaa71401f5a6efef84a6c1f16da6b9760fa5def07ca55cca38a4f191e9a4517c53a3a58a7da36c5929a332df2fa315ebbba2f89961a2cc2624a25e27d1a227ae5ca219cce5a1f99f92a0f68528a0ccfbc8a0a4390aa0120929a002903a9fffde659fb5a3069fa6f5999f9478ea9f161c089eff3b5c9ee48d169e3bcc189e27089f9e1dad089e0f73929d34bf6a9cfae44c9c8a990b9c76cc119c4f5c8e9b9120009b8041769b659e819ac54de199fc660d99fac0f599f9873899b818a899aa0465995c7e0798e7254598d8ebcf
  | 8, 10 => 0xbff50283bfe5cb00bfd55b2dbfa8576fbf5be81cbf351ba0bf100d5abed9bcd6beaff646bea81983be71a00ebe0d633fbdd4b347bdb68179bd392e7ebd0f9ed7bce2d9c6bcd3fec3bc87d7f0bc873f25bc00cc2dbb9df91bbb354a2ebac8c868bac284fababe7ac0b9b91e99b96f5902b942eb94b8c595c8b7dee2b4b7ca3328b7b85af0b68033b8b5f3f617b5d464eeb5303672b4e670dbb4cd6360b4839dc9b47e50d6b42bd361b3ede505b3ce74f9b326933db2d2d6a2b2c8d7a1b2be76c8b1eed1ecb132484ab0dea830b0d076d1b0a205ccb035bc26b0354eefaf260a10af1d0939aee2f3eeae78da55ae3896beadfadfd9ade15bcfad88bb71acb235f3
  | 8, 11 => 0xd186c1d0d17670d6d1706509d127b6c5d1269f72d09d23cad07e75c4d004750ecffd0e34cf7084efcf6d155acf511c5ecea57d58ce6ba23ace2cc8fdcd9f8b86cc9ff8cacc8d94e3cc69bd2ccc464840cc0e228bc9fd13e2c96ef595c95bff45c9351a77c9054ba2c8e7d80ac8b6410cc89c7f9fc888a0d0c85a2fcbc852ba08c81f031ec80e3117c7b25522c6de340fc6b17d96c4f802ddc4da37fbc4ba2247c4abe8d1c4963d96c4214646c404dde1c3f62800c3e7cb06c3da6541c34a362ac31187b3c2c75249c2bf3a08c29e5fdac26484bcc21abf25c1e8a94dc1965639c149ce2ac0efa638c0d480dec089b454c054da1dc0285a94c01a211ebffbfdb2
  | 8, 12 => 0xe439958fe3f997afe37248aae348632de342017ce311e9b8e3016284e2e760aae2df2e6ae2d24b33e2a2ceeee1ffb00fe1adf2dee0c0605de0930053e084ee8ce0507bd8e0152f3adf46d827df030dccdeeafdf8dee2234fddab8c32dd84ae39dd778287dd5b2d26dcd90103dcb44a84dc887696dc796054dc78aa70dc724c46dc6a7cd2dc6412d0dc480f84dc0f25badbf056e6dbaddc7bdb21a509da943fc1da6730a7da41b0e6d9cab7a8d9a671bad8c0ed42d840fac4d8327811d81a0aa0d7de6a8cd7a911f4d73a36a7d64eeca0d5b97e78d58cdd46d4a39d1dd477408fd44210b9d3a829acd3833d98d3607d44d279f976d2491cbdd2461d6ed1e06120
  | 8, 13 => 0xf470f737f410ce99f39b6382f34cd559f32f362cf2f683f7f1eac91bf1c76d4bf191ebe5f1578a1bf146191bf0b02ae4f08585f2f0764fc6f04f0c7df04a7ac4eff21729ef10c195eeb29575eea9ec6cee1bda18edfdd747ed71a877ed508937ed28ea7aecfa7975ecdd5995ec5cb156ec0f9158ec0e68d9ebb2ce38eb960920eb7e7db9eb773a4ceb3a2fb7eb13f301ea4bb160e9a79f97e9763f82e97364a9e962135ae8bb30b8e8ac9d5be87f90a4e7d3c92fe7d16286e7cae9a3e7b2ef8fe7752a62e77428f5e770f61de7631a8ae7497a36e72ff55ae7188e54e70ad7efe6fbc93ce69177c2e66e16dbe63c48d1e5ccaf69e53efb9de45822c9e4435d46
  | 8, 14 => 0xffc21532ff8bf32eff823013ff53bb8dff29201cff10122aff061810fec64c93fe49a1c1fe249547fdf1af4ffda2f005fcf578c6fcd759f5fc4a8ea8fc37445ffbb4247afb9d6c1cfb8b5289fb40125cfa660d3ffa379c3afa2d26f0f949de1cf8bba07ef8154f0df7b9b46cf6efe800f6cffd84f6ae4aa9f699840ff63adbedf606c43af5c32c37f5c1e1c3f5bcfea3f57eb712f566aea4f541f297f53d9a00f51ce90df5081cf4f5081779f4babccef49da91f
  | 9, 0 => 0xfd8c2e70f9034649f8a07337f7c0f4dcf5c1e1c3e6e8fb92ddcf75e4d5e99f61d5db65ebcf043061c8e7d80ac1fff3ebc1d182e6c055872ab81f6c9eb7e8f329b1418643af6b4932a85a4709a1649e549ed41d53979e5bba95c6afa98aab6e5f805f7c747c18378277cfa2d2757b427b68906bd4672e5f966151ff5460f664b3529ec3a151f7e0ff51bc40eb4faac72242e3220139d9d4113939be7b388dcca529120b7428166d1d2675dec51c0587e8154374e00c6f8f7606716fb106379493
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x80081e5501205000000058851481f226010162145207c40824058851481f0860901e0145203000000059110080882201000010c103c298040545104800822010161480205c690040b9540481710a2903e3440202
  | 6, 0 => 0xc40824078c10480f2220101000c5107c02924018430480c000000380145101c608240441100800006288300000006000000020051441300a6900d15042040028a20e003104080000002801451040000000400404417282090280000002ca21a405943048140000002e40062032088040b8d1008131020901e34402030000000d90304810822010163440205c818a4079441481400a288390440200ca082404000000080000003e40c9200c608240000304417222010160145203a28824018d10080f2a62900e014d204c028a40641100810822010162041203a2a084098810481400a28830014d1070000000c0000000c0000003650c1202
  | 6, 1 => 0xc40824040000001f00a290263041202c029a40800314418006008100040103000000000000000f1a20101e3440204c21824098430480c0000002d3504204c688040b8d10080b106090265440203c888040590104813102090165105202c888040a4110080c00000008010c103c4082408003144188220102000c5106c028a408411008131a2010200000003c028a4060043041082201019044020300000004000000171a20102800401030021820800314408006288380000007ca21a40b454308131a20102e4041204c80824019110080b102090180000007208804080051441a8a8010190440202820804084110080c0080081e2041203
  | 6, 2 => 0x28a20c0000000b2a629025150c203c4082406411008031820900e40412020000000a00524403286090165440204ca08240588104814000000300000001c68804059010480e086290263440203c60824019130080b2062901e3041203ca082404411008080000001e44402020029a2039410480c8220101e51052020000000a0053441b00a2901e4041200000000084110080b2040900640412030000000590104807102090180041105000000059010480c822010000000003c4082405805348100000002e4440202a2a184079441480b00a2902640c5200c40824060000001082201008014d10720880402000000140000001650c1202
  | 6, 3 => 0x80207952148031820901e40c1204208804040010040f00a2901800c5107ca18240b8051481000a688300104104000000080051441f206290180145104c80824060051440c000000162041201208804060000000f1a20101001041040000000a000000172220102800000010000000b901048108220101e2440200ca20a40a00410410000000351504204c028a40800000000000000100145107c80824079410481482201026014520300080206000000171020902e01452030028a20c0000001c000000262041203c80824098810480c00000010000000620880405881048000000003c30c52040008020400000014822010000000005
  | 6, 4 => 0xc80824060000001c00a6883801451042088040b805148128a80101e10c1204000802078400880b1a20101650c1202629884098c10480c00000018000000500080204005144032220102e5105205c80824078051480c822010200105101208804078810481000000018010c1030029a20c0051440320609018014d1070028a207805248031020902e3440204002182079010480c0000003800000050000000c0040040f202090200145101ca98a40800514418822010180145107c60824080010440000a2883430c5204c68804058d50080f102090100145107c68804078d1008132062901e014d2040029a20d8810480b086090265440203
  | 6, 5 => 0xa2882400411008132020901e014d2010028a20e000000080000003e2041203c68804058c10480b282090100000002000000098d10080800000026204120400000004000000068a86102104402020028a20d8053481000a288190440203000000019410480b2060902640412000000000b943048171020901e40412020028a20c0000000e8a80101800000070000000641100808000000310440203000000060000000b2886902e50412020028a20c0000001c00a2883000c5107000000040051440f00a290210440202ca9884094543081000a6880801451060018a20d881048131060901800000050000000a00000008000000310440203
  | 6, 6 => 0x208804079410481700a2901e20412030020020788104808000000162041201c80824078810480c00a2880e014d204c80824078d1008088220101e20412022088040a4110080f0860901e1540203208804078810480f1a2010190440201c2980409901048140000002801451070028a20e0031440b10209018014d104a6a084080051440c000000062041204c68804040031441b1020902e5041205000000044110080f1020900e40c1204c8082406000000048220102800000070008220200000010000000300000002c408240600404417102090100000004000802080050040c0000001001451018618a4080053441b102090200145106
  | 6, 7 => 0xb0860902601452040000000e000000140000000e15402030000000a0000000b2a6290200145106c4082408003044040000002e50c1202c21824060000001b2062902634402010000000d90008813288690100145103000822000000001c822010000000000c68804080001841400a688363041203000000078c1048171820901e50c1205
  | 7, 0 => 0xc680c404000000180020880e24402000028a2000051441800a688080041103000000080000840c000000380006103c2182400003144100001081514062000700440200008400000308290440200002002060051441000a2880524c5200001822038021480312031000000000720880407911008070860901e4440201c01924000000001400a0081e4440202001802078051480e9220100000000070000000e003144080000003e10c92000029a2080003840b288290164440201c8082404000000100000003000000060000000c0000001f1020901904402010000000d450188068a011000014d10400004206000000032a2010080145106
  | 7, 1 => 0x791100804000508000006102001882080000840b2062900650412020000000c0040040c008608200140103a4804400001044171820901e40c92000000000c000000198a2090100000003a280c4000000000f1820901000000030018a2078d10080800000026510d202000042040030440c0000000801051020020220a411008040000003e44402020018a2000e018804140110060145201c48804018d10081000868808000000520880404003144172a0110180041105000000040000001f28609010014910000280207805248032020901a148120000000007950088031a20101e2041201c21024000010440f2040900640c5203
  | 7, 2 => 0xe1a20480328209010014d1070028a20e000084168a03100001401030018a2060000001f00a290000000001c6882405810188000060081000000070000000e00414417120110000145104c8082409450088032a4290006840200c810240000000018006208200000006c68804000001840c000000380105102c688040200018408002088080040102208804040051441c00a288252406200c48804000000001b0a0110063440202000802060000000c00010818000000620880409805248028a0310000145103000000058910080000a288310440202c000c4000000001c140310062440200c48804018d100800002088060145200
  | 7, 3 => 0xc207911008080000003000000030000000a0000000c82201000004010200218207944148080000001000000052088040400008408002088200041102a298a400c9214800006088163041200c2182400000000140020082800401040d10a4001a2148028a07100000000040000c2040051440f1a2010080002103a4880401805248031a2010063440201000000040000001c00000030014d106000802000000000f2062900314c12020000000c0051441c00000000014d104000000060051441000a288180000002000000000043040f222010100000005c4082404411008069207100000c51040008020745048804000708100145100
  | 7, 4 => 0x60000001a9260900604062000000000188104800000308180000006a28804000000001c00000008000000600004204000000131a011010380a2000d080405943048080020882800000070000000e0001840c0c0110000000000000000018d10080700a29009044020100000004000000088220100000021000028a202000084130a0110061002200c6880401901048031a20101620412010000000a0010040f1a2090100006102c4082402005144180001081e5041202000000000000001c0000003800000060000000f840088002407100e20412020000000c00534418008088164081200a488240180524800000308264081200
  | 7, 5 => 0x20043040f10209018010c103000000098440480b2860901000000070000000a4110080300a69008010110200082207451008000060880000021030028a2079521480000a28820014d1040000000a00008414822010163440202208804000041441400010810000610400000006000000100c0110000000004c898240400000018000000200002102208804019443480800a2882000000010000000c003144131a20102644402012088040400204403222010080006100208804020000001a8a201006404120000004209891008028a4290000145104002802060000001f12209000000e105000000014d100804346090100000003
  | 7, 6 => 0x18220600000018000000164041203c080c400411008000000003001051010028a20d9031480000808810014d101c68804000051441800000036344020100000004411008040060882e54402000000000c0031441a8a01100000061020028a20000000018000000380002103c028a4000051440c0020081000000040000000e003004132020900e10022020001c2080030440b00a290000000006c68804024110080f2064900601452040000c20b8053480700a2900e3440200c40824041a104803282090100002101c8082400003144100000001801451010001c20a00104400002088000000005c8082401881048128a05100000c4103
  | 7, 7 => 0xc8082402000000180000001e40812000000000e0000000f282090165440203a280c401902048000c01101000000070000000e00000008822010060149200c60824039030481000a008190440202208804018021480300a6900838022000028a2060000001b2020900104402000000c2054910080000a6883000000070001c20349018800002088260145201ca1824040000001c8220102600c92000028a2060000000c0020081e54022000000000d843048080060881d14062000029a2080051440c0062881d14022000029a20c851048031020900e34402020000000e000000100000002524c1200c40824058d100800822010000000003
  | 7, 8 => 0xa28804018051480300a2901800c5102000802080000000b122010000040103c6880400852048001c0310100040103c48804000051441000200818010d105a498a40000000008002088000000006c4082406852048000001082e54402000010a201944348081c011005140e20020880404000000143420901028022000018a2059010480b1020901514c92000028a20f9110080882201008014d1070700c40145214800000000165041202c8082400000184080000002000000070000c2000030040b204090000000000070044040000840c342010061081200000000058d10080c000000380040103c488040149008800000708180000006
  | 7, 9 => 0x7952148028a209000380a200c018a400000000172886901630412020008020780524800000308180000007c20044000030441400a2883000c5104a28824019430480b2820901000000040000420b8d1008000000003e010d2020020820800000018000000110440201c818a401800188080000003600c5201000822060003840c0000003038062026490a4000000001f2220101000061020000c20400414414000908280000003000000058c1048071220100651052020700c4018d100800000000206841200c000c4019410480814031006014d2010d08240241100808000000060145200c68804058910080000a6882000c4103
  | 7, 10 => 0x29a203951008000060880801451030018a20b802148003442900048022020000000e000000131a20102068812000029a20e0010040e8a2010080000003c0292400000000072a011001044020000182207805148000000003e01452010d18a4040000000f1201100000000060029a209902048003420100000000040000000f891008000020081640812000020020600000013202090060006202ca804402000000140020881e4041202a281c4018810480400628820000610200000008004044140020082e50c1202000000020000000400000038014d101c4082409950088071220100000c1104000822080000000c000308206841200
  | 7, 11 => 0x8020600000008000000380101105a290a4000000001f0a0110010440203c818a4078d1008008220100650412020000000f8901880034209000480e202c60824000000000f1a20100800c11030000420400104407182090100000007c218240000404404240310162041202002182079500880000a6883524412000018a20e41100804342010160145203208804020000841000a2882000000030000000d491008030840900000000060000000c4110080b1a2010000002102c68804000000000f00a290064440201c808240000000018000000380100103c6880404000000171220100650c1202208804020000001400a2880e2041203
  | 7, 12 => 0x30044024110080292031000010c103208804020000840c00800818014d1070028a20c0000000b00a2902000000000000c20a411008069201100514c1200c029a403881048080000002e04062020001c2080000001f1a2010100000005000000060000001c0020880001001030000000c005144068a4290000006102c8082407891048000020881e2041204208804040010040c3460900e0406200c2102401881048000080081e344020200292200000000180000003e0145203c81924014900880000000008010c104c20044000010040b0082901000000070d080400000000100020081e44402010000000b8d10080d8a2090100100103
  | 7, 13 => 0x28a20f9510080000030808010c1030020220a00000007206290010440200c68804000000001800000038000e102000000040051440e8a0110064440202c40824040010040c00a2882000411020028a206060088000001081000000010028a207944148080001080000061032088040180514800000308162440200c8082400000084171a2010000000002a480c4000000001c0000002524c1200001822040010440c00000028010c103a2992401805148000020081000000060000000c0000000f102090065440200a28804018432480000a2883654852000029a209903248000020881001451030000000a000184131a2010080145104
  | 7, 14 => 0xc8082400411008028a05100000000060000000e00104410002088000100103c68804020040040c000308180000002c68804020010040b1a20101001451040000420b9531480400a288265402200c4082403911008040001081640c92000028a207805248031a2010080000006c6880401891008010a2090000000007000000060010440300a490000000001c80824000000001f2a20100e014d204ca182404000000188220100640c5200a298a4000001840c0086882e54852000008220b450388043420900000401040000c204000000108220101640c12040000c2018d01880b102090080000006208804018d100800000000300000006
  | 7, 15 => 0x218206005144100003081000411040000c20a0030441400a6882620412010000000a120088040000002d240e200000000060051441310209016014d201a480c4000000001400a2881800021050000000f4521480000a2880e20412020000000b8d10080b282090100006103000822060010040c00a6880e44402010008220a0000001e92209006204120200024205805348040020081e11012010000420a000000098a609016110d202c22024034900880300649006510d202c81924000010040c0080081e40812000000c2040001840e8a64900000c510300000004005244031020901e14022002088040580514800000108163041200
  | 7, 16 => 0xc02924018051481000a0081e50c1202c40824041a1008032203101644402010000000e0051440c000000300000002c029a408005144000000001000000060028a2060000001b1220100000021050008020800314410000000300000007c40824099110080b2820901601452040028a2020000000c0020881e2441200ca20a404000000140000003000000010900c4020e008800002008280000000a28824000010040c0007081800000010018a20c41100804000308280000005c40824000000001292071000010c1030028a20e4110080700a2900800000010000000e00514418000000362440200c688040285204800006088210440202
  | 7, 17 => 0x420800000014822010000140103000802061a2048008220102600c52000028a207805148071220100644402020029a20c0001840c000000380145100c028a403890088003420100600c5200ca20a4054500880000a6880e24402000018a20d881048040000003800000056490a4018900880320409006014d201ca90a400000000140000001e34402020000000c0000001f28609010000610200004204000000031a20100000000070000c207890188003460901000000070028a20f951008001c0310000012102000802060000840c0000002800000040028a2060003840300a4900000c51020000c2060000001400a288351441200
  | 7, 18 => 0xc888040200048414000000200000006050044001a10480800030810014d101000042060000001b12201006014520000000001453048000020082654402010000000f8d10480b2886901650412020000c2080000840c002088180041103c8082400002144000001082650c12020028a2080003840b2020900000c11040001c2078052480000a2881e4041204000000098053480400a008180006105000000088510480300a490063440202c4082405903048128a40900514062000028a20e0031040c0001080000000040000000a0000841000000010010c1030000000a0051440c000908110440202a290240000534418000000310440200
  | 7, 19 => 0xc207903148000082082654c5201000000020000001310209008000e1040000c20b901048000000003028022000000000f0d3148088220100000c51020000c202001004131a2010090440201c480c4018d1008071a031010280620000024205805148070a01100640812000008220780514800000000180000003ca804402000000071a2010052440200c688040584204800000108180145103000042064110080b202090161002200c818a4000043040c0001082800000060028a2080050040d0a40900620412010028a2060031440800000036014920020880400005244000001080e00852000000000200018410822010190440201
  | 7, 20 => 0xc68804000600880b1020901d1441200a298a4000000001f08649006408120000004207950088000000003e40c5200ca0824040051441e9a03100d2402200000000094500880000a688301802200c6082404000000100000001904402000028a201805348100060882e34412020001c20a4110080300a2900104402030000000b80018800000308180145103c010a400005344101403100000000030300440400000010000908280000005208804040031441310209010010d1020000000d45008803206490000100103a68044020000000f2220100800c5107c68804000000001b2a01100000401050018a2060000001b286090100105105
  | 7, 21 => 0xc81024000000001f00a29006344020300192200411008131020901640812000028a2079430480b2062901e40c9200c21824080050040c0000003e4041200c218240400524400006088100000000c68804020000001c0080081800000070028a2080051440292031005140a20000000008000084141c01100624402000002420a0053441000a4880634402000d08240189100800000000190440202c40824038d10081000a0081d140e200c018a4058051480f000310000000003a280c4019110080b12201006404120000000009951008000062880e4041200c68804099010480c00a2881e01452000028a20394414808000000100000006
  | 7, 22 => 0x1c2060000000a92031000004010420880406005144180000002e54022000008020980018808822010000012101c6880405951008101c03101000401020020020780514800000108180000007070144000010040c000000086840201c6880400000000100000002800c01040028a2039443480b202090200000007c818a40149104800000000300000004000802078d1008040000001800000020008220588104808000000080000003c60824000000840c0062883068852002088040041100800000308280000007208804020030440800a28818380620000182209450288001c0110100041103000042060040040f086090000000002
  | 7, 23 => 0xca082405911048080062883000000020000000d4d04880400a4880000000000000000e0000000c0000001800411030029a20e000000172a20100e3440202a480c4000051441b1020901640c1204c080c401881048000000003000000040029a20949008800000000100000004001802079500880320209018380a200000000058d1008042401101000c1104c028a4020051441b2a0110200000000c010a40190204800006288200000006c88804058d1008000001082800000030028a2020010440800a688380000006c28044000010440f122010062041202000822019441480b2062900000411030021a20400314414000308100000003
  | 7, 24 => 0x8020800100410002008190440200c010a401805348131020900800000050020220a0040040f2020902000000060000c206000000180080081e2041204c4880400005144000020881800000070900c4040030440c00000030004010300000007493148000020081800000070020220a0000001b20209015240e200208804041a31480800a2880e3041204c028a403891048031220100000000030018a2038910080000208811044020400004209805348071020900800c1105c8880404005344102403101650c1202c8102401951008000000000624402000000000c00000018000000365105202c488040000000007222010080040103
  | 7, 25 => 0x78001880000a288265041202c4082402000184032020900620412010008220b4910080300a690080000004c080c40400000018000000363041202c4082404005144180000002d140220100000006000000010a20900000401030000000012038808000000080002105a29024000000001b122010062440200c6880401903248000000002e4041200a2982400411008071a20100800000070d102400c9214800000000361402202208804040000840882201000000000500000000005344180009081624402000002420a00000010006088080000002ca08240545100800000000280006102c88804034520480000a288060149200
  | 7, 26 => 0xc008688280006104c40824040010040f00a2900d2402200c080c4058051480400a2881e54c52040020220a41100800000108280145104c48804000000001800828810014d104
  | 8, 0 => 0x6000000040060881000411000000000a0000001c0001080000411020028a2000000840800010800000210000004206005144000003080001451030000c200000000000007080000061010018a2040010441000010810000000300192200000384040000002800000060020220400000018006288200145100000802040000001800010800000610300080202000084000000001800000030000000a00304408000000200006103001822000031440400868810000000300014200000000180005080000021030010a200001004080020080000c510200000006000384100003081000061000000000600018410000000200000005
  | 8, 1 => 0x28a200002144000020081000c11040000c20400434404000000300041101000802020000001800868810000210400004202000000040000003000021010029a2020004840800010800014510000004202005144040003081000000030001c2000001840000000020000210100000006000084000005080000c510200000008000284000000002000000030020220200038408002088100041100002022020000001800010810000000400000000004344040000002800000040018a2000000001000030810000610000000008000484040007080000c51010000000c003044040000001000061000008220000414408006088080040101
  | 8, 2 => 0x600008408000000000000004000000080000000800000030000000100000008000084100020080000121020001c20000008404002008080145104000042020000840800030808000a1000000c20200534404002088080000006001822020000000c00030810008510000000008000184040020881000000060021a2040031440c0042880000000060001c20000314400000000280000004000142000003840400000018004010300000008003044000000003000000040000c2060010440c0000000800061010029a2080000840c0007081801451030018a200001004040040880001051010008020200204400000108000000003
  | 8, 3 => 0x80031440000a4880000c1102000000060000000c00648800000000600024202000000100000002000c51020010a200003044000000002000401000000c200000000100007081000000060000c200000000180020880800061040018a20000008400000000100002101002022040000000c0020081001491000001c20800204400000108000006103001022000000000c000000180000003000000060000001800828810000000200000008002144000060881000121020000000600000010000000200002100000822040051440000030808004010000000006000184040000000000061020000420600104410006088100000003
  | 8, 4 => 0x1822000000000800a48800004110100024202000084080020080800121010000c2000000840400000018014510100024204001004040007080800000030010a2000031440400010810004010200102200000000140060880001011010000000c0000000c00208808004110000182202000084000082880800000030000000800000000000000300000006001022000030440400030800000000300192200000000080000002000000000000000a00314408000308080000006000000060000840c00000018000a10000082200005244000020081000021010000000a001044080003080000021020000c20200008400000000300000003
  | 8, 5 => 0xa0010040000030808000210100080200004144080000003800000040028a2020000000c0000002000000030018a202001004100020880800c51020018220400038400000000200012101000000000000840400000038010d102001922000000840400030800000e101001822080010440c0001081000000040000420000038408000108100000005001822020001840800a4880000000060000000e000000100001082001451040000c204004144040000002000c91000000c2000003840c0000001800000060000000a0041440800208810000000600082200000184000003081800c11030008220000000010006288080006102
  | 8, 6 => 0xa003044040020881000021010018a2000000840000a2880800000060028a200000184080000002000021000000000200434404000108000085100000802040031440400010820000e1000001c202000000180000002000c11000000c2060010040c002008080006100000042000051440000a6880800000050000000a000000140020881000411000000000c0000001400010810000000400182200000000140000001800811000001c204003144000000001800000030001c200000184000003080800061010000c202000000100007082000061000000c202004044080000003000000030000000600104400000000180006102
  | 8, 7 => 0xc200000000080080880800000030000000c00000000000108180105102000000080051440c000108000012101002022040000000c000000180000003000242020000000c00000028010d1010018a200000184000086881000c11010000c202000000040000001000851000000000a000284000060881000000030029a202000184080001081000021000008020000514400002088080000003000802000000001000200818000000400004200000184100060881000021010020a2020031440000200810000000400082204004044040003080000061000001c204000484080042880000000040000420400018410000000280040100
  | 8, 8 => 0xa0003840000000018000a10000192200000000100001080000000070010a200000384000020881800c51010000c2040010040c006288080000005001822020052440000200800000000600004204000084000062880001451000018a204000184000003080800c9100000000040043440400030800000610300202204001044040020880800000030008220400018408000000200040100000000060010040000a6880800401010018a20600018400006088100002100000042000051440000000030000210000004206000284000062880800c1104000000040000001800050800004110000000006000000180001081000c5102
  | 8, 9 => 0x600204400002088000040100000242040001840800408800010510100000006000184080000002000401000000c2060010440000808808010d10200182200000184000003082000851000010a20000314410000000300041100000042020010040800a28808000000300102200000184080001080800021030020a2040010041000608800000610000192200000184040003080800021000000c200000084040000002800000040000c202000384080005080000411000008220200100400000108200006102000000040000000c00a488000000005000042040000001800000020000210000182204000084040082881000c5100
  | 8, 10 => 0x1c204000000100020880800c110000292200000000140003080000411010029a2080001840400030800000000100182200002144000020881000851000001c2000000000c0060882000121010020a202004144040000002800061000018a20400414408000108180145103001022000000840000000010000610000182206000184080003081000401010000420200514404000108080145101000042000001841000010810010d1010000000600434404002088100000004000042000000001000000028010110200000008000084080000000800c11000001c2020001840400000030014d1010018a20200008410000708000040101
  | 8, 11 => 0x6001044080001080000c11010028a20000104400000000300002101000822000001840c006288000041104000142000003840400010810000000400202204001004080042880000000070018a202001004100062880000061010020a2020053440400000018000000300004200000184080003080001451000000c2080000000c0000001800061000018a2080000840c006488000101102001822000000001000070818000610000192200001004000000003000000040000420200100404000708000002100000042020051440400000030000000400004204001004080007080800c51030000000c00304408004088000149100
  | 8, 12 => 0x1c2040051440400000030004010100000006001004000000002800c5102001822020000001c0001081000c11020000000c000084040062882000000040000000a000184080040880001051020000000a0000001400000018000610400014200000000100000001800c9100000000060021440000000018000610200080200000184000000000800000040001c200000000180000002000401020021a204000184080001081000411010029220000314400000108100149100000000060003840000010820000610100202202000184000005080000061020000000c0000000c0020080800121020000000800000010004288000000005
  | 8, 13 => 0x28a2080010040c000108100000003000242020000000c0064880000c51020000000000048408000708080081100000042020030440400010800000e1010000c2000010040000000018000e1020000c2040001840c00030808014910000080204001004000000001000c11030020a20200324400008688080000003000802000021440000000038010510100000006000084000000003000000040008220000104400000000180041103002022020000840800000018000000000000006005244000080880800000050000000a0000000c00a68808000610100000006004044080020881000121010000000200008404000308100002101
  | 8, 14 => 0x811000000c20200204400002088180006101000042020001840000a2880800061020000000a0010440000200820001210200000008000184000062880000000060029a208000000100060880000021020000420000100400000000200002100000822000010440400000030000610100102200000184000000003800021000018a2020000000000a28800004110400004200003044000000001801451000010220000404404000108200000004
  | 9, 0 => 0x60000000400000008000000200000000000000040000001000000020000000000000000000000180000002000000000000000000000008000000000000000000000080000000800000020000000800000004000000100000001000000000000000000000010000000400000006000000000000000000000010000000000000000000000180000002000000020000000000000000000000400000002000000040000001000000020000000000000000000000000000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def NN : Nat → Nat
  | 4 => 20
  | 5 => 191
  | 6 => 564
  | 7 => 413
  | 8 => 160
  | 9 => 15
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 22
  | 6 => 483
  | 7 => 1683
  | 8 => 941
  | 9 => 48
  | _ => 0
def facts : List SliceFact := [(Restriction7.dom, Restriction7.roots, Restriction7.goal, 9), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 9), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 9), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 8), (Restriction24.dom, Restriction24.roots, Restriction24.goal, 8), (Restriction26.dom, Restriction26.roots, Restriction26.goal, 8), (Restriction29.dom, Restriction29.roots, Restriction29.goal, 7), (Restriction31.dom, Restriction31.roots, Restriction31.goal, 7)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 258, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction26.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction29.lower⟩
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
private theorem tagChecked_252 : ∀ i, 252 ≤ i → i < 258 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 252 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 258 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48))) (range_split (range_split tagChecked_60 (range_split tagChecked_72 tagChecked_84)) (range_split tagChecked_96 (range_split tagChecked_108 tagChecked_120)))) (range_split (range_split (range_split tagChecked_132 tagChecked_144) (range_split tagChecked_156 (range_split tagChecked_168 tagChecked_180))) (range_split (range_split tagChecked_192 (range_split tagChecked_204 tagChecked_216)) (range_split tagChecked_228 (range_split tagChecked_240 tagChecked_252)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 20 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 8 12 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → dat.check 4 i = true := (range_split z4_0 z4_12)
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
private theorem z5_180 : ∀ i, 180 ≤ i → i < 191 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 11 180 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 191 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 z5_84))) (range_split (range_split (range_split z5_96 z5_108) (range_split z5_120 z5_132)) (range_split (range_split z5_144 z5_156) (range_split z5_168 z5_180))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 564 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48))) (range_split (range_split z6_60 (range_split z6_72 z6_84)) (range_split z6_96 (range_split z6_108 z6_120)))) (range_split (range_split (range_split z6_132 (range_split z6_144 z6_156)) (range_split z6_168 (range_split z6_180 z6_192))) (range_split (range_split z6_204 (range_split z6_216 z6_228)) (range_split z6_240 (range_split z6_252 z6_264))))) (range_split (range_split (range_split (range_split z6_276 (range_split z6_288 z6_300)) (range_split z6_312 (range_split z6_324 z6_336))) (range_split (range_split z6_348 (range_split z6_360 z6_372)) (range_split z6_384 (range_split z6_396 z6_408)))) (range_split (range_split (range_split z6_420 (range_split z6_432 z6_444)) (range_split z6_456 (range_split z6_468 z6_480))) (range_split (range_split z6_492 (range_split z6_504 z6_516)) (range_split z6_528 (range_split z6_540 z6_552))))))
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
private theorem z8_156 : ∀ i, 156 ≤ i → i < 160 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 4 156 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 160 → dat.check 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_12 z8_24)) (range_split (range_split z8_36 z8_48) (range_split z8_60 z8_72))) (range_split (range_split z8_84 (range_split z8_96 z8_108)) (range_split (range_split z8_120 z8_132) (range_split z8_144 z8_156))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_12 : ∀ i, 12 ≤ i → i < 15 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 3 12 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 15 → dat.check 9 i = true := (range_split z9_0 z9_12)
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
  · intro i hi; change i < 0 at hi; omega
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
def target (x : Fin 7 → Bool) : Bool := (312248723351729720163225315972433357448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [16, 12]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114967

theorem PEqualNP.Outside.L_meta_114967 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312248723351729720163225315972433357448 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312248723351729720163225315972433357448 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312248723351729720163225315972433357448 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312248723351729720163225315972433357448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114967.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [16, 12]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
