import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114487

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
def dom : Nat := 0xf000f0000000000000000000
def goal : Nat := 0xe00080000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (77, 79), (77, 93), (78, 79), (78, 94), (92, 93), (92, 94), (76, 79), (76, 93), (76, 94), (77, 95), (78, 95), (92, 95),
  (76, 95)]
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
def dom : Nat := 0xff00ff000000000000000000
def goal : Nat := 0xea0088000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(74277535725078705208798740480, 90, 94)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xf0f0f0f00000000000000000
def goal : Nat := 0xe0a080800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xffffffff0000000000000000
def goal : Nat := 0xeaa888880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (65, 67), (66, 67), (69, 71), (69, 85), (70, 71), (73, 75), (73, 89), (74, 75), (77, 79), (77, 93), (78, 79), (78, 94),
  (81, 83), (81, 85), (81, 89), (82, 83), (84, 85), (86, 87), (86, 94), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94),
  (64, 67), (64, 71), (64, 75), (64, 79), (64, 83), (64, 85), (64, 87), (64, 89), (64, 91), (64, 93), (64, 94), (65, 95),
  (66, 95), (69, 95), (70, 95), (73, 95), (74, 95), (77, 95), (78, 95), (81, 95), (82, 95), (84, 95), (86, 95), (88, 95),
  (90, 95), (92, 95), (64, 95)]
def dictW : Nat → Nat
  | 0 => 0x3f3f3f3f00000000000000003333333300000000000000003030303000000000000000002222222200000000000000001111111100000000000000000fff0fff00000000000000000f0f0f0f000000000000000000ff00ff0000000000000000
  | 1 => 0x77777777000000000000000077770000000000000000000077007700000000000000000055ff55ff000000000000000055555555000000000000000055005500000000000000000050f050f00000000000000000444444440000000000000000
  | 2 => 0xc000c0000000000000000000bbbbbbbb0000000000000000aaaaaaaa0000000000000000aa00aa000000000000000000a0a0a0a00000000000000000a000a0000000000000000000888888880000000000000000880088000000000000000000
  | 3 => 0xe0e0e0e00000000000000000e0e000000000000000000000e0a0e0a00000000000000000dddddddd0000000000000000cccccccc0000000000000000cc00cc000000000000000000c888c8880000000000000000c0c0c0c00000000000000000
  | 4 => 0xeeeeeeee0000000000000000eeee00000000000000000000eecceecc0000000000000000eeaa00000000000000000000ee00ee000000000000000000ee0000000000000000000000ecececec0000000000000000eaeaeaea0000000000000000
  | 5 => 0xff88ff880000000000000000ff00ff000000000000000000fcccfccc0000000000000000faaafaaa0000000000000000faaa00000000000000000000f8f8f8f80000000000000000f0f0f0f00000000000000000f000f0000000000000000000
  | 6 => 0xffff00000000000000000000ffa0ffa00000000000000000ffa000000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xd400fff9200017e7fffcffc3fecccfff9c7871c787fff07f01f
  | 1 => 0xf777ffff3e7dfaaabfff25cdb511100060818600aa80000736d
  | 2 => 0xfeaafffff1924e140003e0320132300063860e1555000368c92
  | 3 => 0xffffffffffffefe00003ffc001c3c0007c07f07fd7ffffffc9f
  | 4 => 0x440000006180080000000c000000000000000000000000000
  | 5 => 0x80000001801aaabfff25cdb40554000039b68028000000360
  | 6 => 0x2aaa0006d19244140000c032000200000006000444000060c10
  | 7 => 0x8cc0000c1e3810000001800000310000007867f557ffff8c92
  | 8 => 0x20f0000601fc04000000c00000abb8001b47cf04ee800067f7d
  | 9 => 0x2bff0006dfffe5600000dbc000abe8001b47f91080000307000
  | 10 => 0x410000180e00099980031c3c7133300063878e2060000c00f00
  | 11 => 0x70f0001f01fc0e1e0003e03f81aba8007b47c920ea800c07f6d
  | 12 => 0xfe00003ffc001c3d0007c07f63800000f80000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x7dc6fc3fc0000ca8c6871800007303b01f
  | 1 => 0x76ab3e5d60000a8125892000011020910400002a0496248
  | 2 => 0x801481000000100290200000023153940e0000400a40800
  | 3 => 0xd41dad4900001a83b5a9200003407625200000473a7b81f
  | 4 => 0xffff4d4864e39fffe821001c03fffcaf894adbffff90c1005a0
  | 5 => 0xffff811481a01fffeffd6fdffffffdffadfbffffffb8c5847e0
  | 6 => 0xffffabf6d3b6fffff432d03683fffeafdb4edbffffc4aa60d14
  | 7 => 0xffffcd5ce5e39ffff9839ca823ffff3573978e7fffd5fb69db7
  | 8 => 0xfffff19f89fc1ffffe03f12903ffffbffbdfdffffffffffffff
  | 9 => 0xffffffffffffffffffc3ffe923ffffefff6ffbffffff0fffa48
  | 10 => 0xfffffe1fff491ffffdffdefeffffff3573978e7fffe08e40f00
  | 11 => 0xfffffbffdbfefffffe33f13f83ffffaffb4fdbfffffffffffff
  | 12 => 0x1fffffc3ffe923fffff77fb7fe7ffffe0ff6a48
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x227913
  | 3, 0 => 0xba99114a668d14ba67914ca37d14baa991489e6d54
  | 4, 0 => 0x32ba96555ba96d5396ea679915cae8585572bea6d55c296d54d6ea646d55ba99954572b296d45a668db5572ba9811502ea6645328df6d55ba999b4572a678d15baba5b55699a26d55cae6d52572a5b54d5cae81b4d72a635515caeaa74572b9d6d55
  | 5, 0 => 0xcaea5b5446caea5c6d56032ba92c65caea606d56caea675516caea5b5d56caea5b548602ea666d55ca99e36d56cb1a5b5536ca9a1b5546032b9b2c15032ba99d15caea676d16caea5b54a6caea5b5426caea5b5456caea5b5956caea5b54c6caea656d56caea5b5476caeb296d56caea5b54f6caea5b5436032a551805ca96da5546caea5b5506caea585516032a636d55cafa5b5516caea5f6d56caea5b5526
  | 5, 1 => 0xba99e66d56caeb696d560326d50405
  | 6, 0 => 0xcaea686d56032ba95465caea5b5466caea676d56caea5b5536caea5b6956caea5b54b6032b9b5415caea5b5516032ba96cb5
  | 7, 0 => 0x32ba96d55
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xd0d47c4a
  | 3, 0 => 0x78904ef93c81fdc9200db86b1bb349de0bdad5b2049f3bbc
  | 4, 0 => 0xdb850d7adb807fe5c11c037cb70a55ffaf935132ad2108bcac5b0e6b9ac71c279a132b21704cbd3b701b66e953ab96d64f7e09504cfc4357454bcfef4130258728bc8ea028a8a10f2752c3b121c1672f1ef6e89a14a4a7d81017f274
  | 5, 0 => 0xf4e6c2eee8c20537cf534ea7cc139ea4bea7efb6b2316e3ba3e6265ba390ee4d8d12dcb38832eaf38776564879168f616b0259e56431d47b603cba5c5c7568fc55c6157d550d644b51872ff6426cb7543eb8167f3c75a1a03b534ae4387a09763775321d2c658e4024c591872148028613a096b9112e82ce10bb9ac50ba622bb040584b602707fab0188952e
  | 6, 0 => 0xba785626b37eb4c8accf61499040286e838f5f3b69e71864689dfa8c618a00e92f712e282182753b
  | 7, 0 => 0x22cfbbc8
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xf1b090f7b69699d2575ba90429d031c8
  | 4, 0 => 0xe045a511df8470cfc415f420acb5421fa33e60309fc11e3784f9245684822723839b14f57bb7fb815ecf36b94da0b59a4914f24248287351452ac2712f8dd91422cfbbc8163f75990f85063f0ba622bb06227382
  | 5, 0 => 0xf697b409f3599eb1ef014d96dafefaa4d404d687d0a3d9a3c18f8786bcb485fcb3416a3db200d2f7ae70b8c5accf6149a69ff7dd9bd7e54a8fc3a6858b9428047b19899c76c7d7f276bdd68176868ba26c6cb6f168e77a3c689dfa8c671c151757cf784a5696da214b5adc3549e3316b48a8213445f791aa42ff2bd53e8e57b43b1ace5d33cb57c13278d1d62cd1b66328120b952686a441262262e4249080df22cfbbc81bdb792f184ed58d17eddaa6134f3041128592aa11c213920bcdc5020b3159c50a42b67209ec0b2109dba5bd09932a0904820646032612ff009e0e67
  | 6, 0 => 0xdbb087b7c5afca76b1009e939701c6439599a29c8f85ef42814d988f6e345c514b5adc3549f567c141444c4422cfbbc80b28ec4a04b73a70
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x82102402411008021840900c3081202
  | 4, 0 => 0x10440200208804010c104800000000000084101000000030c104800000000090440200000000010910080000408808008410200000002000000080000000800000000000000400204406182090000000002
  | 5, 0 => 0x2008000000001000000040000000400000008000000000080200003104000060080000061000000000000018400000108000000002000000020000000400420800004010000000002001004000001080000801000000c2000010040000000010000a10000004200000000000064080000000020000420000320400000000000006100000000020000000400030800008410000000000000000080000000000000020008220000000008000000000000002000000020000000800070800000210000082200000000040000000800c0100
  | 6, 0 => 0x1000000000000000000000000000000100000000000000080000001000000000000000000000000000000000000000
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
def facts : List SliceFact := [(Restriction0.dom, Restriction0.roots, Restriction0.goal, 6), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 5), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 51, 6, 96, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xf000f000f000f000f000f000f000f0, 4)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction0.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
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
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 51 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 3 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 51 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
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
end Restriction4
namespace Restriction5
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeaa8888800000000e8a88888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(79228162495817593519834398720, 25, 89)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0xffff000000000000ffff0000
def goal : Nat := 0xeaa8000000000000e8a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(79226953588444722964369244160, 25, 89)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0xffff0000ffff0000
def goal : Nat := 0xeaa80000e8a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction6.lower
end Restriction7
namespace Restriction8
def dom : Nat := 0xffff000000000000
def goal : Nat := 0xeaa8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeaa8aaa800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(18446462598732840960, 46, 62)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction9
namespace Restriction10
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
end Restriction10
namespace Restriction11
def dom : Nat := 0xf000f000f000f000
def goal : Nat := 0xe000a000e0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17294086451893370880, 13, 45)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0xf0f0f0f0f0f0f0f0
def goal : Nat := 0xe0a0a0a0e0a08080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17294086455919964160, 22, 30)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xff00ff00ff00ff00
def goal : Nat := 0xea00aa00e8008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17294086455919964160, 25, 29)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xf0f0f0f0
def goal : Nat := 0xe0a08080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(4026593280, 22, 30)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xffffffff
def goal : Nat := 0xe8a88888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(4042322160, 17, 21)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0x2222222222222222
def goal : Nat := 0x2220222020200000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (5, 21), (5, 37), (9, 41), (13, 29), (13, 45), (17, 21), (25, 29), (25, 57), (33, 37), (33, 41), (49, 53), (49, 57),
  (1, 21), (1, 29), (1, 37), (1, 41), (1, 45), (1, 53), (1, 57), (5, 61), (9, 61), (13, 61), (17, 61), (25, 61),
  (33, 61), (49, 61), (1, 61)]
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
end Restriction16
namespace Restriction17
def dom : Nat := 0xaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaa8aaa8a8a88888
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(9838263505978427528, 1, 3)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0x3333333333333333
def goal : Nat := 0x2220222020200000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(2459565876494606882, 20, 21)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeaa8aaa8e8a88888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (1, 3), (2, 3), (5, 7), (5, 21), (5, 37), (6, 7), (9, 11), (9, 41), (10, 11), (13, 15), (13, 29), (13, 45),
  (14, 15), (14, 30), (17, 19), (17, 21), (18, 19), (20, 21), (22, 23), (22, 30), (25, 27), (25, 29), (25, 57), (26, 27),
  (26, 30), (28, 29), (28, 30), (33, 35), (33, 37), (33, 41), (34, 35), (36, 37), (38, 39), (40, 41), (42, 43), (44, 45),
  (46, 47), (46, 62), (49, 51), (49, 53), (49, 57), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62),
  (60, 61), (60, 62), (0, 3), (0, 7), (0, 11), (0, 15), (0, 19), (0, 21), (0, 23), (0, 27), (0, 29), (0, 30),
  (0, 35), (0, 37), (0, 39), (0, 41), (0, 43), (0, 45), (0, 47), (0, 51), (0, 53), (0, 55), (0, 57), (0, 59),
  (0, 61), (0, 62), (1, 63), (2, 63), (5, 63), (6, 63), (9, 63), (10, 63), (13, 63), (14, 63), (17, 63), (18, 63),
  (20, 63), (22, 63), (25, 63), (26, 63), (28, 63), (33, 63), (34, 63), (36, 63), (38, 63), (40, 63), (42, 63), (44, 63),
  (46, 63), (49, 63), (50, 63), (52, 63), (54, 63), (56, 63), (58, 63), (60, 63), (0, 63)]
def dictW : Nat → Nat
  | 0 => 0x33333333000000003300330033003300303030303030303022222222222222220fff0fff0fff0fff0f0fffff0f0fffff0f0f0f0f0f0f0f0f00ff00ff00ff00ff
  | 1 => 0xa0a00000a0a00000a000a000a000a00088888888888888885f5f5f5f5f5f5f5f5f005f005f005f0055ff55ff55ff55ff55555555555555553333333333333333
  | 2 => 0xc0c0c0c0c0c0c0c0c0c00000c0c00000aaaaaaaaaaaaaaaaaaaaaaaaa0a00000aaaaaaaa88888888aaaaaaaa00000000aa00aa00aa00aa00a0a0a0a0a0a0a0a0
  | 3 => 0xecec0000ecec0000eaeaeaeac0c0c0c0e0e0e0e0e0e0e0e0e0e00000e0e00000ddddddddddddddddcccccccccccccccccc00cc00cc00cc00c8c88888c8c88888
  | 4 => 0xeeeeeeeecccccccceeee0000eeee0000eecceecceecceecceeaaeeaacc00cc00ee00ee00ee00ee00ee00ee00cc00cc00ececececececececececccccececcccc
  | 5 => 0xfa00aa00fa00aa00fa00aa00f0000000f8f88888f8f88888f0f0f0f0f0f0f0f0f0f00000f0f00000f000f000f000f000f0000000f0000000eeeeeeeeeeeeeeee
  | 6 => 0xffff0000ffff0000ffa0ffa0ffa0ffa0ff00ff00ff00ff00fcfcccccfcfcccccfcccfcccfcccfcccfafaaaaafafaaaaafafaaaaaf0f00000faa0aaa0f0a00000
  | 7 => 0xfffffffff0f00000ffffffffccccccccffffffff00000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xbf3f7e7ffffffe7fe3fcffe0ffd9ffb3ffffffff38fffe7c7fffecccd999ffffff9c78cf3e383871e1e3c3ffffffc1fc1f80fc03f
  | 1 => 0x5555000000000192e55c00000028285050000000c802819c03b011112222000000608110c041c380202455400000001c03870cedd
  | 2 => 0x70f0e160000001f01f03f818e07fffefafffffffffffffe3fc4fffbfb7557fffffffc7f8f1e6245aaab5557ffffff25cabe72cedd
  | 3 => 0x40000000000000000380000000000000000000000000001fffffeeffffffffffffffff1e3
  | 4 => 0x101000000000000e01c0000000080800000000000700e000000000008280000000000000e01d8000000110000000000000000e1c
  | 5 => 0x88811100000000c188006181004000800000000060000030000004048aa8000000038070e19dba0202000000000001c038000000
  | 6 => 0xfefedd55ffffffff1fe3c7989115552aaa000000368d50634c48882810500000001806803006200100020000000001800000c0000
  | 7 => 0x2a0054000000006d0000c6800004c48888000000067c4e030c08022204660000000306200187c78100020000000001800000c0000
  | 8 => 0x20a061e0000000601a00f81fe0105020a0000000300d00600c400aaa95770000001b46a831a7e7c5554aaa8000000da35418d3122
  | 9 => 0x2bab55540000006dfabcc6989115803b0000000036f0007f70000aaa9d7d0000001b46a83fa7fc443428280000000c1f439803100
  | 10 => 0x4c0098000000018e0003070000206040c0000000c00e01800f8010002000000000600000c0000005756effc000000dbf579fdffff
  | 11 => 0x4000a0a000000180000338076020004000000000c0000180000013002600000000638000c1c0000999933300000031c39860e3e3c
  | 12 => 0x6aead5d4000001ed1ea3c69f912680dd55000000c7700f9fb3b75340660000000063b807c1c000080010000000003000006000000
  | 13 => 0x7f00fe00000001ffe003ffe000387870f4000000f80f81fc0ff71c3c38780000007c07c0fe07f80dd55baa8000003de35478f3122
  | 14 => 0x3fffcc00000000ffffff8380001fffd5550000007fffff31a6244fffe0000000003fffff8000000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x7cf9ee37e3fc6be0ff8000000033fc9f18d7fe3456fdc000000019324a8c68cd1a28386000000003871cc0ec1d807c03f
  | 1 => 0xa9500092c5582004480000000050a1004842889803200000000022449020911244518300000000152a481258ab2628c98
  | 2 => 0x160c509789312ec10e0000000008e1e73a7b87743f80fc0000000400100520400a1040000000000152a481258ab2628c98
  | 3 => 0xfffffffe9802c08640011342047fffffff4181084006008807803fffffff95aa6f894aa912aa6ce00000002c99a56f3666dd961c3
  | 4 => 0xfffffffefff9beb7effc6aadfbffffffff7ffc005bf7fe1002243fffffffb8f0c62c23c45e03f81fffffffd3665a90c9992269e3c
  | 5 => 0xffffffff1224954c18828619127fffffff880240a608014308003fffffffbffeffadfbff5efbffffffffffdfff5816fdffa668c98
  | 6 => 0xffffffff56adbf6d3aa6ceb9b3ffffffffab56dfb69d53675cd9ffffffffd0a1465a0680b306681fffffffead5b7eda754d9d7367
  | 7 => 0xffffffffdc07e1ef7003dff2047ffffffffffe4affffff530ead3fffffffe6cdb5739732e5d7c79ffffffff300d839ca0072ea408
  | 8 => 0xffffffffe3c719f89f13fc1fe07ffffffff1e28cfc4f89760ef03ffffffff7effffbdfbbf7ffeffffffffffbd5fffdef54fbff76f
  | 9 => 0xfffffffffffdbffffffeeebdfbfffffffffe03f0fff801fff9023ffffffffdfbefff6fedffaffcffffffffffffa33fffffdd83bd0
  | 10 => 0xffffffff9806c1ce50039752047fffffffc18308e40e01ca0f803fffffffe00180720400e504801ffffffffffffffffffffffffff
  | 11 => 0xffffffffe3c719f89f13fc1fe07ffffffff1e300fc4f89da0b203ffffffff7abfffbdea9f7feedfffffffff366dab9cb9972ebe3c
  | 12 => 0xffffffffd7afbfed3ea7debfb3ffffffffffffffffffffffffffffffffffffffb07fffffedd5931fffffffff7ed83fdbfb76eac98
  | 13 => 0xfffffffffc07e1fff003fff2047ffffffffdfbeeff6fedffafff3ffffffff8f1c67e27c4ff07f81ffffffffbd5fffdef54fbff76f
  | 14 => 0x7fffffffffff60ffffffdbab263fffffffffff6fffffffbbaf7effffffffffff003fffff8400890
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x306953
  | 3, 0 => 0xd6b8534d6c6144db16954
  | 4, 0 => 0xc6eb1a5575c5a5505e75ae1557abec6955eb5b18557ad726905
  | 5, 0 => 0xe35b2b8156d71b2b6956e37b1a54b6e35d2c5956e36ada5506d6b6954906035c6c6955e2cae36956e35b6c6956df5b2754d6e35cac68f6e35b2ba0d6e35b1c6956e35ae16956e2fb2b6956df5b1e6956e35b2b6156e35add6956e35cab6906e35b1f6956e37b256556d6cae76956e35ada5456df5b246956e37d615d56e3575c6956dec9e26956
  | 6, 0 => 0xe37d6c6da55c0e35b2b6896038df5b092180df5b1a4896038df55480580df56954816038d6c99a55b8df5b1a54c7e37b1a65545f8d6cada5487e37d6c69511f7d6c6954887038d6b6954180e2cada5406e35b2b69955c0e37b152006037b1a55201b8df5b236957df5b1a65549f8d6cada5517038dec8da55b8df56975507df5b1a55245f8df5b1a54a7e37d6c85a55c0e35b2b5486035b2b6954980df5b154886e35b2ba5a55f8df5b1a54e7df5b1a5d549f8df5b1d6957
  | 6, 1 => 0x38df5b1a5467e35d2cada55c0df5b152076038df5b2835b8d6cae86957e37d6c69515f8d6cada5957e35b2b69509f8d72b2b6957e37d6c95a55c0e37d5a2416e37d6a69541f8d6cada5497038df575a55b8deca9a5517038d6c6950980df5b276956e35b2b6953df8df5cec6957e35b2b69535f7d6c69548d7038dec68901b7d6ca9a5527038dda54101b8df6b1a5507df5b1a55241f8df5b1a5437
  | 7, 0 => 0xe37d6c6896038df569505b8df5b1a5487038dec69501b8df5b1a6557e37d6c69545c0e35b2b6956038df5b152180df5b1a5526e37d6c69755f8df5b286957e37d6c69525f8df5b1a54d7e37d6ca9a55f8df5b1a5507
  | 8, 0 => 0xe37d6c6956
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x84cc41a9
  | 3, 0 => 0xc01b85ed17a930ad0752ea26
  | 4, 0 => 0xff57092a76fdd6d352c6c1b8297945851aadc93f16572b09
  | 5, 0 => 0xff205246f4626053f0477c89dc641ba4d040cac1cbfda69dc8851614c21aa030910bbf19880e5fd9804940827668d4fa700b79a86a68ad465c97155858db5d6c4dcb99124ade2b7a4974fadc4838bb5b3f46981b38d5cbb331c3e47729a7bc441ff4e9e61b2dab13076105a1
  | 6, 0 => 0xfb4886cef6ff20f8f666cbc8f3c4784df3438370f25dc3abeca2f6a5eb3e7feae9b3d966d7ebff10d3a549ead169199ecd753d6dc839cecdc09f9c82bf6135abb6316f06b0e64ab3ae6ff92bad3da28da86231afa60d45cba0b944ae9e97aa2990daa9f58c9785d180b259ce8080b2677ebd9e247b8beeec79e22d467416534a726c91a4718e13ed6a838aac618dcf6a5ad35f2f5a68d83e55f7ee514e34bace49affe634682e874467e4f2b44d48d85433de13241a777964132db613f7643833f65af193c576a83381073092b028c7a1f2ea7841d84e5de1a5336a618ebac0c1540ca390eb5da290b780aae
  | 7, 0 => 0xfc194177f4a3a5d5d82f0282c70ba1b6c3de8bc7be8e7eb49fbbfa0f9c8a4ad79ae0893190ecee5a709f26c34ad0e0c02a9945e022f058df0ece9a02
  | 8, 0 => 0x1d179d62
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xb7b12902
  | 4, 0 => 0xee1a2cf8e6e800adb96e2f0478021b7c5c52b9f04cd93e394a39c8a011ef2d770e1fbeb108c77128
  | 5, 0 => 0xbb9bf47fb98526d2b839e017b7c05f37b6960993aeb40c2ca892d726a825cae5a34a5a079fbbfa0f9ee6a9b89ed77b369ae089319a16bfa09590e00a90a512ff8c9febc18c25622885010d7776f41e5375ed0b8d723786eb720880ed718d641c6d2d100f6c6a511f6714f4d066eefd41650ab9db6498171563790fa0623983f261be2cf1601fc19f5ecfa9145e8e25c05bbeaf1e525e94c34af53202483aeed846f4353a4602ba9c436b04c03f7643833f5cf8233a70f448316b29f32d29676628e64342271e42401f6aba151d179d621cec992416231e6e15bceff81360a0ec115334560fa472bd0e6dfece0c5eb2120c1743610ace1174073bd2830639a306
  | 5, 1 => 0xfd26ccfdf9987b00f97aa5a7ef56ffbcec3c9aeae8ca812fe65bbe62e5cddc39e584b3cde2516bd0e202e0a7de89ce21da8b1911d315c402c961505cc8f3126cc8ac4eb5c839cecdc6cf043ac610ff2bc3fa3b6ec04a1382bd3f2f52
  | 6, 0 => 0x5452b5ad5296b1a9507167554f6502714e9c11fd4d779c124d4bb28e4d0f68634cbf415c4b43e6224ad0e0c0490d4c92489c2b3446f324fc4679405046314f9f4342b564427c17964251e6c141e1fb353eda51e23e1fbc343b7861213af7f3c7391d642438f797d238b001f237e1e1b63764b64032d1661f320b83732f692ff82f4144942e41ee062d0430532c644d532966957729490be72788dc7525816e3824eaa76a235c5d90201c0d9420154fce1d179d621bc1582e1ac7017f19bda8e919709d9f18a671f2180207cd13d971cf13914b0712f8c3e00de422fe0a2ca8ba09ccb221095d8e77072bbdb9061c8d01055cd66c03c96992025cb0ca0019b970
  | 6, 1 => 0xb3c73a14aef3f911abd10e74ab78d07fab1d5773a9a2cde2a9239f2fa77e5d6fa70abfe9a5f4dd4aa594b58ca4d93016a3f8f0b6a2eb4b04a2b495c59f23ad559ec802419c7b3cf4987b747b98317d8496f48f3296474f5f95bb7c9a94a1f2e092fdcce491bde8229172f6af9145428290a512ff90999a7e8f7106508f4d05248972e6b4896f8b808933625688eff2ad86da872e86afcbe081d6074a7f271ce67eae91037c35d1d97bb1b9d879e6595078d3bf4b7748028276f41e5374390d817257b12a6ed3acdd6e3595286d99689c6c5a704269fe99f86892d293663b457864af3e6d62e0572062c9df2d5d4d2534592e268b57977ec5569d7d0755bf1178
  | 6, 2 => 0xfb0ad37cfadeeae7fa335bebf9d4f6bcf76da860f5c0234df51330f5f373a908f32bc1eff2ede6a1efd07ccdefbd2108ef75e924ef642440eec31b09ee681292ee5b9354ec0308b3eb21dd71eb0e6dd3e9e5d106e9261172e83835d2e7ec662de7e157e4e4ca4b6de4709823e3e20dbbe3850b54e2914ad1e1f5a7f4e11cdd0ae0049949dfbcfb42df4b5b42dda1999cdb74171ed8f6ffc3d8848f65d82f0282d676da21d5606a94d492b436d3e34ee0d1aa087dcf07de02ce0092aaccb12295cad33f65c92521ccc899cc8fc6d3823ac6bdd370c5159d4ec3bec62cc08d16f4c001652abf18f92bbed0e5d2be1f0121bbd66d1aba863e63b5aacd85b4efba77
  | 6, 3 => 0xffd66a99ffba5bc5fea2b330fce5ccbefc31ce9ffbfd8da8
  | 7, 0 => 0xf2c2b5abe396e8cbd689c9ded31ab4cbcff254fccad33f65c488faf2ac9ce7e7a9bff0a6a59371c19c350ceb8b94a2a87d15ff187bfe5683778eff3e726ed4486d58f1a2661921ec5fd8adcd513ef2334b5c35fd48f4e7a1411a697f3d5d087d37e1e1b6282bf17b1d179d6211a81a810ea0e5d509119b5f040b6f33
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x53108204
  | 4, 0 => 0x28a8010151500202a6a00404004204120064101d1500203a2a004074d40080a8a80101000c8103
  | 5, 0 => 0x210203502108040084082000c8103a0a10403454008080084082000c81030000000a000000000000002800000020000000200000016a02090080000002000000060021040800840808000000400000005082008040064081800000050020020600000008006408180100102000000020000001298209008010010300000006000000180084080800c81020000000a00000018000000280000005841004020000001400000028000000500210202004204100000002800811020000000a0000001400000010000000000200206000000140000000514802010000000a000000180080081001081040000000400000014008008100000002
  | 5, 1 => 0x40084082001001000000000b48104804008408200100102a819040200420404006408180000000001902074540080c00840820000000300190206004204040000002801081010000000c0040040a8a6010080000005
  | 6, 0 => 0xa004204040000002000061010000000c0032040c00030800000000300000006000000180000002800000050020020600320404000000300000002001802000000001400000028000210100004200000000180000001801081010000000600000004000000280000002000142000020040400000030000000600000004002004000000001000000020000000a0000000c00800810000000300000000004004000001080800000030000000000000014002088000000006000000080002840400000028000000200000004000000100000000000000010001c200004004000000000800c81010000000200000018000000080000000
  | 6, 1 => 0x8404000000100000004000000040000001800000030000a10100188202004004000000001000000010000000a0000000c00000010000000300000008000000100084080800000040000000c003204000000003000411010000000a0000001000000010000000200000004000000140080080000c010000000004000000080000003000000010020020000420404000000100000003000000020000001000000000000e10100000008000000080000002000000030000000c00008404006408180000004000000040000001800000010010810100000002000000040000003000000000019020600000010000000200108101
  | 6, 2 => 0x80040040c008408080000002001002000000000800840808000000400000006000000100000002000000050000000c0000000c000000000000005000000040042040400800800000e10100000004000000080000001800000010000000c000000000000001801001000000000c003004040000000000000000000000400000014000308000100100000000020042040400000030000000600000008000000100000001800000020000000a004004080000001000000020000000600000014000000280000002002002000000001400840808000610100210202000000100000003000000010000000a00000008008008100000006
  | 6, 3 => 0x2000c81030021020200000018000000300000005
  | 7, 0 => 0x8000000300000002000000040000001800000000000000200000008000000000000000000000000000000c0000000800000010000000200000000000000000000000000000040000000800000000000000100000002000000080000000000000000000000000000004000000000000001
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
  | 3 => 3
  | 4 => 6
  | 5 => 27
  | 6 => 59
  | 7 => 15
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 1
  | 4 => 10
  | 5 => 87
  | 6 => 198
  | 7 => 31
  | _ => 0
def facts : List SliceFact := [(Restriction7.dom, Restriction7.roots, Restriction7.goal, 7), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 7), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 6), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 6), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 6), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 5), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 59, 6, 64, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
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
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 59 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 59 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true := z2_0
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 27 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 3 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 27 → dat.check 5 i = true := (range_split z5_0 (range_split z5_12 z5_24))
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
end Restriction19
namespace Restriction20
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeaa8aaa8eaa888880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(340282366841710300949110269838224261120, 69, 101)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0xff00000000000000ff000000
def goal : Nat := 0xea00000000000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4), (0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction11.lower
end Restriction21
namespace Restriction22
def dom : Nat := 0xff00ff00
def goal : Nat := 0xe8008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(4026593280, 25, 29)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction22
namespace Restriction23
def dom : Nat := 0xff00ff0000000000ff00ff00
def goal : Nat := 0xea00880000000000e8008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (9, 11), (10, 11), (13, 15), (13, 29), (14, 15), (14, 30), (25, 27), (25, 29), (25, 89), (26, 27), (26, 30), (28, 29),
  (28, 30), (73, 75), (73, 89), (74, 75), (77, 79), (77, 93), (78, 79), (78, 94), (88, 89), (90, 91), (90, 94), (92, 93),
  (92, 94), (8, 11), (8, 15), (8, 27), (8, 29), (8, 30), (8, 75), (8, 79), (8, 89), (8, 91), (8, 93), (8, 94),
  (9, 95), (10, 95), (13, 95), (14, 95), (25, 95), (26, 95), (28, 95), (73, 95), (74, 95), (77, 95), (78, 95), (88, 95),
  (90, 95), (92, 95), (8, 95)]
def dictW : Nat → Nat
  | 0 => 0xee00ee0000000000ee00ee00ee00000000000000ee000000e000e00000000000e000e000cc00cc0000000000cc00cc00aa00aa0000000000aa00aa00880088000000000088008800550055000000000055005500330033000000000033003300
  | 1 => 0xff00ff000000000000000000ff00000000000000ff000000f000f00000000000f000f000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x52a00006c39a0000000000003eb57fffe4f196ad5fff9379cd
  | 1 => 0x2f7e000dfcffe40c0001801f0030600007801e152a0006c8632
  | 2 => 0xfe00007ff8001c38000f80fe0264c0018f183c
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffefbd6fd7bffffcb3896895c000410a40a100000510924988
  | 1 => 0xfffffffffffffffffce7e97fa3fffe5ae78e5e7fffaef6db677
  | 2 => 0x1fffff07ff8403ffff9cfd2ff47fffcb5cf1cbc
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xa8624
  | 4, 0 => 0xa95435a86435a98725
  | 5, 0 => 0xa984326a984306a9843160a98305a9874360a98415
  | 6, 0 => 0xa98435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xefb419f1
  | 4, 0 => 0xcc14c566a6cf550e57ddb2b2
  | 5, 0 => 0xfb07e29d719c589853bf93602ac56e170ef8edcf033d0efb
  | 6, 0 => 0x1ac9aed4
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xaf6bf06faaed49e9a71b0d206d701ef21ac9aed411d1585703a015c7
  | 5, 0 => 0xfcb12d7cf68b2176eb016d8be5440a45da444a61d8500d52c9dcd871c4832d29bba9d762b2724932b0fe9901ad547b43a3e7e4d2a03dc7149f6eaa3188f00be686c1d88d815bc2657f44ffd861e10b7055edd6ba49f7d6ae49efb56a41ef5acd3bc94ec71e1107811ac9aed40f1b05c20bf7825500e804b3
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x2d09
  | 5, 0 => 0x170550f0c5f0422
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
def facts : List SliceFact := [(Restriction21.dom, Restriction21.roots, Restriction21.goal, 5), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 5), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 96, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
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
end Restriction23
namespace Restriction24
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xea00aa00ea008800ea00aa00e8008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338958310939602478784803873775702507520, 9, 41)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction23.lower)
end Restriction24
namespace Restriction25
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeaa80000eaa80000eaa80000e8a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340277174624079928654192539534171832320, 25, 57)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction25
namespace Restriction26
def dom : Nat := 0x22222222222222222222222222222222
def goal : Nat := 0x22202220222000002220222020200000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(45370982256125128459323715114407821312, 25, 89)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction26
namespace Restriction27
def dom : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaa8aaa8aaa88888aaa8aaa8a8a88888
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(181483929024500513847133123963609712776, 1, 3)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction26.lower)
end Restriction27
namespace Restriction28
def dom : Nat := 0x33333333333333333333333333333333
def goal : Nat := 0x22202220222000002220222020200000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(45370982256125128461783280990902428194, 20, 21)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction26.lower)
end Restriction28
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaa8aaa8eaa88888eaa8aaa8e8a88888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 3), (2, 3), (5, 7), (5, 21), (5, 37), (6, 7), (9, 11), (9, 41), (10, 11), (13, 15), (13, 29), (13, 45),
  (14, 15), (14, 30), (17, 19), (17, 21), (18, 19), (20, 21), (22, 23), (22, 30), (25, 27), (25, 29), (25, 57), (25, 89),
  (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (33, 37), (33, 41), (34, 35), (36, 37), (38, 39), (40, 41), (42, 43),
  (44, 45), (46, 47), (46, 62), (49, 51), (49, 53), (49, 57), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59),
  (58, 62), (60, 61), (60, 62), (65, 67), (66, 67), (69, 71), (69, 85), (69, 101), (70, 71), (73, 75), (73, 89), (73, 105),
  (74, 75), (77, 79), (77, 93), (77, 109), (78, 79), (78, 94), (81, 83), (81, 85), (81, 89), (82, 83), (84, 85), (86, 87),
  (86, 94), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (97, 99), (97, 101), (97, 105), (98, 99), (100, 101), (102, 103),
  (104, 105), (106, 107), (108, 109), (110, 111), (110, 126), (113, 115), (113, 117), (113, 121), (114, 115), (116, 117), (118, 119), (118, 126),
  (120, 121), (122, 123), (122, 126), (124, 125), (124, 126), (0, 3), (0, 7), (0, 11), (0, 15), (0, 19), (0, 21), (0, 23),
  (0, 27), (0, 29), (0, 30), (0, 35), (0, 37), (0, 39), (0, 41), (0, 43), (0, 45), (0, 47), (0, 51), (0, 53),
  (0, 55), (0, 57), (0, 59), (0, 61), (0, 62), (0, 67), (0, 71), (0, 75), (0, 79), (0, 83), (0, 85), (0, 87),
  (0, 89), (0, 91), (0, 93), (0, 94), (0, 99), (0, 101), (0, 103), (0, 105), (0, 107), (0, 109), (0, 111), (0, 115),
  (0, 117), (0, 119), (0, 121), (0, 123), (0, 125), (0, 126), (1, 127), (2, 127), (5, 127), (6, 127), (9, 127), (10, 127),
  (13, 127), (14, 127), (17, 127), (18, 127), (20, 127), (22, 127), (25, 127), (26, 127), (28, 127), (33, 127), (34, 127), (36, 127),
  (38, 127), (40, 127), (42, 127), (44, 127), (46, 127), (49, 127), (50, 127), (52, 127), (54, 127), (56, 127), (58, 127), (60, 127),
  (65, 127), (66, 127), (69, 127), (70, 127), (73, 127), (74, 127), (77, 127), (78, 127), (81, 127), (82, 127), (84, 127), (86, 127),
  (88, 127), (90, 127), (92, 127), (97, 127), (98, 127), (100, 127), (102, 127), (104, 127), (106, 127), (108, 127), (110, 127), (113, 127),
  (114, 127), (116, 127), (118, 127), (120, 127), (122, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0x303ffff0303ffff0303ffff0303ffff0303333303033333030333330303333300ffffff00ffffff00ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff00ff00f0f0f000f0f0f000f0f0f000f0f0f000aaaaaa00aaaaaa00aaaaaa00aaaaaa003333330033333300333333003333330000ffff0000ffff0000ffff0000ffff
  | 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00ff000f00ff000f00ff000f00ff000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa05ff05ff05ff05ff05ff05ff05ff05ff0505ffff0505ffff0505ffff0505ffff03ff03ff03ff03ff03ff03ff03ff03ff03330333033303330333033303330333
  | 2 => 0x1111ffff1111ffff1111ffff1111ffff11113333111133331111333311113333111111111111111111111111111111110fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff0fff0fff0fff0fff0fff00000fff00000fff00000fff00000f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0c0ccccc0f0fffff0c0ccccc
  | 3 => 0x222222222222222222222222222222222222000022220000222200002222000022002200220022002200220022002200202020202020202020202020202020201f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1313131313131313131313131313131311ff11ff11ff11ff11ff11ff11ff11ff11331133113311331133113311331133
  | 4 => 0x30f030f030f030f030f030f030f030f03030f0f03030f0f03030f0f03030f0f03030303030303030303030303030303030300000303000003030000030300000300030003000300030003000300030002a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a22aa22aa22aa22aa22aa22aa22aa22aa2222aaaa2222aaaa2222aaaa2222aaaa
  | 5 => 0x33ff000033ff000033ff000033ff00003333ffff3333ffff3333ffff3333ffff33333333333333333333333333333333333300003333000033330000333300003300ff003300ff003300ff003300ff00330033003300330033003300330033003300000033000000330000003300000032323232323232323232323232323232
  | 6 => 0x50505050505050505050505050505050444444444444444444444444444444443f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f00003f3f00003f3f00003f3f00003f003f003f003f003f003f003f003f003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3737373737373737373737373737373733ff33ff33ff33ff33ff33ff33ff33ff
  | 7 => 0x555555557777777755555555777777775555555555555555555555555555555555550000777700005555000077770000555500005555000055550000555500005500ff005500ff005500ff005500ff005500550055005500550055005500550050f050f050f050f050f050f050f050f05050f0f05050f0f05050f0f05050f0f0
  | 8 => 0x5f005f005f005f0000000000000000005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a575757575757575757575757575757575700570057005700570057005700570055ffffff55ffffff55ffffff55ffffff55ff55ff55ff55ff55ff55ff55ff55ff55ff000055ff000055ff000055ff00005555ffff5555ffff5555ffff5555ffff
  | 9 => 0x707070707070707070707070707070705fff5fff5fff5fff5fff5fff5fff5fff5f5fffff5f5fffff5f5fffff5f5fffff5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f00000000000000005f5f00005f5f00005f5f00005f5f00005f00ff005f00ff005f00ff005f00ff005f005f005f005f005f005f005f005f00
  | 10 => 0x8800880088008800880088008800880080808080808080808080808080808080777777777777777777777777777777777777000077770000777700007777000077770000777700007070000070700000777700007777000000000000000000007700770077007700770077007700770077007700770077000000000000000000
  | 11 => 0xa000a000a000a000a000a000a000a000a0000000a0000000a0000000a00000008f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a88ff88ff88ff88ff88ff88ff88ff88ff8888ffff8888ffff8888ffff8888ffff8888888888888888888888888888888888880000888800008888000088880000
  | 12 => 0xa8a88888a8a88888a8a88888a8a88888a8a80000a8a80000a8a80000a8a80000a888a888a888a888a888a888a888a888a800a800a800a800a800a800a800a800a0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a080808080a0a0a0a080808080a0a00000a0a00000a0a00000a0a00000
  | 13 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa88aa88aa88aa88aa888888aa888888aa888888aa888888aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000000000000000aa00aa0088008800aa00aa0088008800aa000000aa000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
  | 14 => 0xaaaaaaaa88880000aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa80808080aaaaaaaa00000000aaaaaaaa00000000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000a0a00000a0a00000aaaa0000aaaa00000000000000000000aaaa000088880000aaaa000088880000
  | 15 => 0xaaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa8888aaaaaaaa88888888aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaa0a00000aaaaaaaaaaaa0000aaaaaaaa00000000aaaaaaaaa0a00000aaaaaaaaa0a00000aaaaaaaa88888888aaaaaaaa88888888
  | 16 => 0xafafafaf8c8c8c8cafafafaf8c8c8c8cafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0000afaf0000afaf0000afaf0000af0faf0faf0faf0faf0faf0faf0faf0faf00af00af00af00af00af00af00af00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 17 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000c0c00000c0c00000c0c00000c000c000c000c000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb0000bbbb0000bbbb0000bbbb0000bb00bb00bb00bb00bb00bb00bb00bb00b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0afafafafafafafafafafafafafafafaf
  | 18 => 0xcc888888cc888888cc888888cc888888cc00cc00cc00cc00cc00cc00cc00cc00cc000000cc000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c88888c8c88888c8c88888c8c88888c8c80000c8c80000c8c80000c8c80000c888c888c888c888c888c888c888c888c800c800c800c800c800c800c800c800
  | 19 => 0xcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf00ff00cf00ff00cf00ff00cf00ff00cf00cf00cf00cf00cf00cf00cf00cf00cf000f00cf000f00cf000f00cf000f00ccffffffccffffffccffffffccffffffcccccccccccccccccccccccccccccccccccc8888cccc8888cccc8888cccc8888cccc0000cccc0000cccc0000cccc0000
  | 20 => 0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0cfffcfffcfffcfffcfffcfffcfffcfffcfcfffffcfcfffffcfcfffffcfcfffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0000cfcf0000cfcf0000cfcf0000
  | 21 => 0xddddffffddddffffddddffffddddffffddddddddddddddddddddddddddddddddddddccccddddccccddddccccddddccccdddd5555dddd5555dddd5555dddd5555dddd0000dddd0000dddd0000dddd0000ddccddccddccddccddccddccddccddccdd55dd55dd55dd55dd55dd55dd55dd55dd00dd00dd00dd00dd00dd00dd00dd00
  | 22 => 0xe0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0e0e00000e0e00000e0e00000e0e00000e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e000e000e000e000e000e000e000e000dfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdf00df00df00df00df00df00df00df00ddffddffddffddffddffddffddffddff
  | 23 => 0xeaea0000eaea0000e0e00000e0e00000eaea0000eaea00000000000000000000eac0eac0eac0eac0eac0eac0eac0eac0ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea000000000000000000e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0
  | 24 => 0xeccceccceccceccceccceccceccceccceccccccceccccccceccccccceccccccceca0eca0eca0eca0eca0eca0eca0eca0ec00ec00ec00ec00ec00ec00ec00ec00eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0eaeac0c0eaeac0c0eaeac0c0eaeac0c0eaea0000eaea0000eaea0000eaea0000
  | 25 => 0xee00cc00ee00cc00ee00cc00ee00cc00ee00aa00ee00aa00ee00aa00ee00aa00ee00aa00ee00aa000000000000000000ee000000ee000000ee000000ee000000ececececececececececececececececececccccececccccececccccececccccececa0a0ececa0a0ececa0a0ececa0a0ecec0000ecec0000ecec0000ecec0000
  | 26 => 0xeeaaeeaacc00cc00eeaaeeaacc00cc00eeaacc00eeaacc00eeaacc00eeaacc00eeaa0000eeaa0000eeaa0000eeaa0000eeaa0000eeaa0000e0a00000e0a00000eeaa0000eeaa00000000000000000000ee88ee88ee88ee88ee88ee88ee88ee88ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee000000000000000000
  | 27 => 0xeeee0000eeee0000e0e00000e0e00000eeee0000eeee00000000000000000000eecceecceecceecceecceecceecceecceecceecceecceecc0000000000000000eecccccceecccccceecccccceecccccceeccaa00eeccaa00eeccaa00eeccaa00eecc0000eecc0000eecc0000eecc0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 28 => 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee0000eeeeaaaaeeee0000eeeeaaaaeeee0000eeeeaaaae0e00000eeeeaaaaeeee0000eaeaaaaae0e00000eeeeaaaaeeee0000aaaaaaaa00000000eeeeaaaacccc0000eeeeaaaacccc0000eeee8888eeee8888eeee8888eeee8888eeee0000eeee0000eeee0000eeee0000
  | 29 => 0xeeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeeeeeeeee0000000000000000eeeeeeeeeeee0000eeeeeeee00000000eeeeeeeecccccccceeeeeeeecccccccceeeeeeee88888888eeeeeeee88888888eeeeeeee00000000eeeeeeee00000000eeeecccceeeecccceeeecccceeeecccceeeecccceeeecccc0000000000000000
  | 30 => 0xf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0f000f000f000f000f000f000f000f000f0000000f0000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee00000000eeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0
  | 31 => 0xf5f55555f5f55555f5f55555f5f55555f555f555f555f555f555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f30000f3f30000f3f30000f3f30000f300f300f300f300f300f300f300f300f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0f0f08080f0f0a0a0f0f08080f0f00000f0f00000f0f00000f0f00000
  | 32 => 0xfa00aa00fa00aa000000000000000000fa000000fa000000fa000000fa000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0f8f88888f8f88888f8f88888f8f88888f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0f888f888f888f888f888f888f888f888f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5
  | 33 => 0xfaaafaaac888c888faaafaaac888c888faaaf000faaaf000faaaf000faaaf000faaa0000faaa0000faaa0000faaa0000faaa0000faaa0000f0a00000f0a00000faaa0000faaa00000000000000000000faa0faa0faa0faa0faa0faa0faa0faa0fa00fa00fa00fa00fa00fa00fa00fa00fa00aa00fa00aa00fa00aa00fa00aa00
  | 34 => 0xfafaaaaac8c88888fafaaaaac8c88888fafa0000fafa0000fafa0000fafa0000faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0f0f0f0f0f0f0f0f0faf0faf0f8f0f8f0faf0faf0f8f0f8f0faf0aa00faf0aa00faf0aa00faf0aa00faf00000faf00000faf00000faf00000faaafaaafaaafaaafaaafaaafaaafaaa
  | 35 => 0xfc000000fc000000fc000000fc000000fafafafafafafafafafafafafafafafafafafafaf8f8f8f8fafafafaf8f8f8f8fafafafac8c8c8c8fafafafac8c8c8c8fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0f0f0f0f0fafaaaaafafaaaaafafaaaaafafaaaaafafaaaaaf8f88888fafaaaaaf8f88888
  | 36 => 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0cc00fcf0cc00fcf0cc00fcf0cc00fcccfcccfcccfcccfcccfcccfcccfcccfcccf000fcccf000fcccf000fcccf000fcccccccfcccccccfcccccccfcccccccfccc0000fccc0000fccc0000fccc0000fc00fc00fc00fc00fc00fc00fc00fc00fc00cc00fc00cc00fc00cc00fc00cc00
  | 37 => 0xfefeccccfefeccccfefeccccfefeccccfef0fef0fef0fef0fef0fef0fef0fef0fef00000fef00000fef00000fef00000feccfeccfeccfeccfeccfeccfeccfeccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcccccfcfcccccfcfcccccfcfcccccfcfc0000fcfc0000fcfc0000fcfc0000
  | 38 => 0xff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00aa00aa0088008800ff00ff00ff00ff000000000000000000ff00aa00ff008800ff00aa00ff008800ff000000ff000000ff000000ff000000ff000000ff0000000000000000000000fefef0f0fefef0f0fefef0f0fefef0f0fefef0f0fefef0f0f0f0f0f0f0f0f0f0
  | 39 => 0xff30ff30ff30ff30ff30ff30ff30ff30ff0f0f0fff0f0f0fff0f0f0fff0f0f0fff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00fa00fa00f800f800ff00ff00ff00ff00fa00fa00c800c800ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00ee00ee00cc00cc00
  | 40 => 0xffaa0000ffaa0000ffaa0000ffaa0000ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00ffa0ff00ffa0ff00ffa0ff00ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0ff88ff88ff88ff88ff88ff88ff88ff88ff888888ff888888ff888888ff888888ff555555ff555555ff555555ff555555
  | 41 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffccffccffccffccffccffccffccffccffccccccffccccccffccccccffccccccffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0ffaaffaaffaaffaaffaaffaaffaaffaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaacc888888ffaaaaaacc888888
  | 42 => 0xffff0000ffff0000ecec0000ecec0000ffff0000ffff0000e0e00000e0e00000ffff0000ffff0000e0a00000e0a00000ffff0000ffff0000cccc0000cccc0000ffff0000ffff0000a0a00000a0a00000ffff0000ffff00007070000070700000ffff0000ffff00000000000000000000fff0fff0fff0fff0fff0fff0fff0fff0
  | 43 => 0xffff8888ffff8888ffff8888ffff8888ffff8888ffff8888f8f88888f8f88888ffff8888ffff8888f0f08080f0f08080ffff3030ffff30303030303030303030ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000f8f80000f8f80000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000f0a00000f0a00000
  | 44 => 0xffffe0e0ffffe0e0e0e0e0e0e0e0e0e0ffffccccffffccccccccccccccccccccffffaaaaffff8888ffffaaaaffff8888ffffaaaaffff8888fafaaaaaf8f88888ffffaaaaffff8888f0f0a0a0f0f08080ffffaaaaffff8888eeeeaaaacccc8888ffffaaaaffff0000aaaaaaaa00000000ffffa0a0ffffa0a0a0a0a0a0a0a0a0a0
  | 45 => 0xffffffffa0a00000ffffffffa0a00000ffffffff88888888ffffffff88888888ffffffff77770000ffffffff00000000ffffffff55555555ffffffff55555555ffffffff00000000ffffffff00000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffeeeeffff0000eeeeeeee00000000ffffececffffecececececececececec
  | 46 => 0xffffffffeaea0000ffffffff00000000ffffffffddddddddffffffffddddddddffffffffccccccccffffffffccccccccffffffffcccc0000ffffffffcccc0000ffffffffcc00cc00ffffffffcc00cc00ffffffffc8c8c8c8ffffffffc8c8c8c8ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffaaaa0000ffffffff00000000
  | 47 => 0xfffffffffcfc0000fffffffffcfc0000fffffffffaaa0000ffffffff00000000fffffffff0f00000fffffffff0f00000fffffffff0000000fffffffff0000000ffffffffeeeeccccffffffff00000000ffffffffeeee0000ffffffff00000000ffffffffeeaa0000ffffffff00000000ffffffffececccccffffffffececcccc
  | 48 => 0xffffffffffff0000ffffffffffff0000ffffffffffff0000fffffffff0f00000ffffffffffff0000fffffffff0a00000ffffffffffff0000ffffffffe0e00000ffffffffffff0000ffffffffa0a00000ffffffffffff0000ffffffff00000000ffffffffff000000ffffffff00000000fffffffffcfcccccfffffffffcfccccc
  | 49 => 0xffffffffffffffffa8a8a8a8a8a8a8a8ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffffa0a00000a0a00000ffffffffffffffff8888888888888888ffffffffffffffff7070707070707070ffffffffffffffff3030303030303030ffffffffffffffff0000000000000000ffffffffffffccccffffffffcccccccc
  | 50 => 0xffffffffffffffffccccccccccccccccffffffffffffffffcccc0000cccc0000ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffc8c8c8c8c8c8c8c8ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffaaaaaaaa88888888ffffffffffffffffaaaaaaaa00000000ffffffffffffffffaa00aa0088008800
  | 51 => 0xffffffffffffffffeeeeeeeeccccccccffffffffffffffffeeeeeeee00000000ffffffffffffffffececececececececffffffffffffffffececccccececccccffffffffffffffffe0e0e0e0e0e0e0e0ffffffffffffffffe0e0a0a0e0e0a0a0ffffffffffffffffe0a0e0a0e0a0e0a0ffffffffffffffffdddddddddddddddd
  | 52 => 0xfffffffffffffffffafafafaf8f8f8f8fffffffffffffffffafafafac8c8c8c8fffffffffffffffff8f8f8f8f8f8f8f8fffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f00000f0f00000fffffffffffffffff0a0a0a0f0a0a0a0fffffffffffffffff000f000f000f000fffffffffffffffff0000000f0000000
  | 53 => 0xffffffffffffffffffffffff00000000fffffffffffffffffcfcccccfcfcccccfffffffffffffffffcfc0000fcfc0000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xccc1998333066600000000000001c3980387c3c070e6001c7c780202055408081550000000000000038070073bba00e01c0033b7615542aa85550aabffffffffffff0172ae02e777405cab801676ec07f80ff01fe03fffffffffffffe001ffc003fff8007ff0003fff
  | 1 => 0x91ff23fe47fc8ffffffffffffffc21fff843ffff087ffe1e1ffff22aa45548aa9155ffffffffffff8439570873bba10e55c3c33b763ffc7ff8fff1fffffffffffffff07fffe0fffffc1ffff807ffffc7878f0f1e1e3c3ffffffffffffe0fe0fc1fc01f83f83f00fc03f
  | 2 => 0xbf3f7e5efcfd797ffffffffffffcffc7f9ff823f3ff1fe61f827f65fecbfd97fa2ffffffffffffff9c47ff388fffe711ffcc04fffe7c7cf8f9f1f3e3fffffffffffff0ff0fe1fe07fc3fc3f87fe07fca8a95152a2a5457fffffffffffe12e15c25c0ee84b8570f2c0dd
  | 3 => 0xb3336666cccd999ffffffffffffce3c679c783c338f19e7e3838661e0c3c187830f00000000000001c07c0380ff80701f00fc0ff00040408a8101222a00000000000000700e00e077401c03878606e808081550202455400000000000000e01c01ceee8038070f0cedd
  | 4 => 0xbf3f7e7efcfdf9fffffffffffffcffc7f9ff83ff3ff1fe7ff83fe7e00fc01f803f000000000000001ff8003ff00007fe000fff0002cffd9ffb3ff67ffffffffffffff38fffe71ffffce3fff9f8ffff99ffa2aa67fe8aa800000000000071fffcc231111c7fff3013122
  | 5 => 0xd4ffa9ff53fe27ffffffffffffff243ffe487fffc90fff8047fffa8ab5156a2ac455ffffffffffffe48157c903bbb92055f0083b775152a0054548801ffffffffffffc902a19200003240a860100005fffbfff7ffefffffffffffffffe7ffffcffffff9fffff3ffffff
  | 6 => 0xf777ee67dddfb99fffffffffffffe7ceffcf83c3f9f3bffe78387aaab5446aaad511ffffffffffffe4b957c97038392e55f3cb03077d7ef87df5f9e1fffffffffffffcff2ff9fe00ff3fcbfe07e01feaaad505aaab1417ffffffffffff92e55f25c00ee4b957c02c01d
  | 7 => 0x10102aa04048aa800000000000001c038039ddd00700e1e19dba020004000801100000000000000003800007000000e0003c300000000028000020a000000000000000000000077000000007807600000004400000110000000000000000000000e0e0000000000e1c
  | 8 => 0x4040808101020200000000000003000806001c00c002018001c000202055408091550000000000000038070073bba00e01c3c33b7404040aa810122aa00000000000000700e00e777401c03878676e808081550202455400000000000000e01c01ceee8038070f0cedd
  | 9 => 0x4c4c9899313262600000000000031c0986381c3cc7026181c1c788999133226644cc000000000000608730c10f879821cc3008f8f1111222244448888000000000000c10221820707304088601070e2200440088011000000000000001820003040000608000c020000
  | 10 => 0x50f0a1e143c28780000000000003203e06407fc0c80f819e07f80a0a141428285050000000000000640140c803b819005033c03b0140028005000a000000000000000c80001900000320000678000022a2c5558a8b555400000000000182e45f05ceeee0b917cf2cedd
  | 11 => 0x5f00be017c02f8000000000000033fc0067f8000cff0019ff8001abff57feaffd5ffffffffffffffe4bfffc97ffff92ffff3cbffff5556aaad555aaabffffffffffffc972af92e777725cabe79676eaa805500aa01540000000000000192e00325c00064b800cf2c000
  | 12 => 0x7070e0e1c1c38380000000000003e00e07c01fc0f80381fe01f80cccd999b333666600000000000078c198f183c3de30663c0c3c7bdddfbbbf777eeeffffffffffffff9f3bff3e7f7fe7cefff9e7efefafdf5fbebf7d7fffffffffffff9fe5ff3fceffe7f97fcffceff
  | 13 => 0x4ccc9911333264400000000000031c3986386020c70e6181c60405554aaa95552aaa0000000000001b46a8368c4446d1aa0c34c48bdddfbbbf777eeeffffffffffffff9f3bff3e7f7fe7cefff9e7efbb807700ee01dc00000000000001f3e003e7c0007cf800ff3c000
  | 14 => 0x70f0e1e1c3c30780000000000003e03e07c07fc0f80f81e007f80e1e1c28387860a00000000000007c07c0f80c401f01f03c00c40133326464ccc9918000000000000c70e618e180f31c398607181e26664ccc999933300000000000018e1cc31c3e1e638730c0e3e3c
  | 15 => 0xfefefffffbfbfffffffffffffffffe3fc7ffffffff8ff1ffffffffdfdfaabf7f6eaaffffffffffffffc7f8ff8c445ff1fe3c3cc489f803f807e00fe00000000000000ff8001ffe0003fe0007ffe0003f007e00fc01b800000000000001ff0003fe00007fc000f0f0000
  | 16 => 0xffffffffffff7fffffffffffffffffffffffffffffffffe1ffffffffffebffffefaffffffffffffffffffffffc47fffffffc3fc4fdfc03f807f00de00000000000000fff001ffe0003ffc00787e0007f7ffefffdffbbffffffffffffffff1ffffe3fffffc7fff0f3fff
  | 17 => 0x70f0e16000000000000000000003e03e07c063c000000000000009b9b36666e6dd9900000000000063bf37c77c3c38efcdf3fbc387fffffddffffff77fffffffffffffffffffff8f8ffffffffff8f1b87870b0e1e1c2c0000000000001f01f03e031e07c07c0ff031c0
  | 18 => 0x7fffff7600000000000000000003ffffffffe3e30000000000000fe01fc03f807f000000000000007ff800fff0001ffe003fff0001c3c387870f0e1e0000000000000f80f81f01ff03e03e07f81fe0387870b0e1e1c2c0000000000001f01f03e031e07c07c0ff031c0
  | 19 => 0x4ccc9999333266600000000000031c3986387c3cc70e6181c7c79fffffefffffffbffffffffffffffffffffffc7fffffffffffc7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbfffffeeffffffffffffffffffffff1f1ffffffffff1e3
  | 20 => 0x7f00fe0130026000000000000003ffc007ff8000c7000181c0000fe01fc0000000000000000000007ff800fff00000000000000001c3c387870f0e1e0000000000000f80f81f01ff03e03e07f81fe0387870f000000000000000000001f01f03e03fe00000000000000
  | 21 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffbf807f00fe01fc00000000000001ffe003ffc0007ff800fffc000
  | 22 => 0x8f0f1e1e3c3c787ffffffffffffc1fc1f83f803f07f07e01f807f01fe03fc07f80ffffffffffffff8007ff000fffe001ffc000fffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 23 => 0x8000000200000000000000000000001c000000000001c0000000000000000000000000000000000000000000000000000002cccd999b3336667ffffffffffff38f19e71e0f0ce3c679f8e0e1808081110202444400000000000000e01c01c0e08038070f0c0c1
  | 24 => 0x8f0f1e9e3c3c7a7ffffffffffffc1fc1f83f9c3f07f07e01f9c7e00000110000004400000000000000000000038380000000003870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 25 => 0x200000008000000000000000000000070000000000007000000004000000100000000000000000000000e000000000000e00
  | 26 => 0xa000000000000000000000000000001dc000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000007800000000004400000110000000000000000000000e0e0000000000e1c
  | 27 => 0xa8000082a0000000000000000000001ddc0000001e01db80000014000010500000000000000000000003b800000003c03b0000000000000200000000000000000000000000000000007800000000005000004140000000000000000000000ee00000000f00ec0
  | 28 => 0x10002000400880000000000000001c0000380000070001e180000200040000000000000000000000038000070000000000000000004000800000000000000000000000700000e0000000000000000008000000200000000000000000000e0000000000038000000000
  | 29 => 0x10100000404000000000000000001c03800000000700e0000000020200000808000000000000000003807000000000e01c000000004040000101000000000000000000700e000000001c038000000008080000202000000000000000000e01c0000000038070000000
  | 30 => 0x10102000404000000000000000001c03803800000700e0000000020204000808000000000000000003807007000000e01c000000004040000101000000000000000000700e000000001c038000000008080000202000000000000000000e01c0000000038070000000
  | 31 => 0x10102aa0000000000000000000001c038039ddd00000000000000202055400000000000000000000038070073bba000000000000004040800101000000000000000000700e00e000001c038000000008081000202440000000000000000e01c01c0000038070f0c000
  | 32 => 0x303060e0c0c18380000000000000e00601c01fc03801807e01f800202055408091550000000000000038070073bba00e01c3c33b7404040aa8101000000000000000000700e00e777401c038000000008081550000011000000000000000e01c01ceee8000000000e1c
  | 33 => 0x33334444cccd1110000000000000e3c67984020238f19e60202056666cccd999b333ffffffffffff9c78cf38f078671e33cfc7070ccc019803300660000000000000038f00071e0000e3c001f8e0005999b3736666cdcffffffffffffe71e33ce3cfe19c78cf3f1cfc3
  | 34 => 0x5500aa015402a80000000000000325c0064b8000c970019e58000a0a141428285050000000000000640140c803b819005033c03b01111222244448888000000000000c10221820707304088601070e5999b3776666cddffffffffffffe71e33ce3cfef9c78cf3f1cfdf
  | 35 => 0x888111022204440000000000000183100306020060c40018604010002000400080000000000000003000006000000c00000300000020004000800100000000000000000c0000180000030000018006aaad555aaab5557ffffffffffff92e55f25ceeee4b957cf2cedd
  | 36 => 0x800100020004000000000000000180000300000060000018000010002000400080000000000000003000006000000c00000300000020004000800100000000000000000c00001800000300000180000400080010002000000000000000018000030000006000003000
  | 37 => 0x2000400080010000000000000000c0000180000030000060000004140828105020a0000000000000180680300c400601a00c00c4008001000200040000000000000003000006000000c0000180000004440888111022200000000000000c188018301003062000c3020
  | 38 => 0xafff5ffebffd7ffffffffffffffcdffff9bfffff37fffe61ffffe5554aaa95552aaa0000000000001b46a8368c4446d1aa0c34c488a8015002a0054000000000000003680006d00000da000186800015002a005400a8000000000000006d0000da00001b400030d0000
  | 39 => 0xb3b36766cecd9d9ffffffffffffce3f679c7e3c338fd9e7e3e38661e0c3c187830f00000000000001c07c0380ff80701f00fc0ff00c2c185830b06160000000000000380d807018f00e03601f818e0181830306060c0c0000000000000700300e001e01c00c03f001c0
  | 40 => 0xbbff77feeffddffffffffffffffcfbfff9f7ffff3efffe7fbffff7776eeeddddbbbbffffffffffff9f7eef3efc7c67dfbbcff7c78eeccdd99bb337667ffffffffffff3ef19e7de0f0cfbc679fee0e19d803b007600ec000000000000007de000fbc0001f78003fdc000
  | 41 => 0x6eeedd55bbbb7550000000000003de3dc7bc6222f78f71e1e6245fdfdfaabf7f6eaaffffffffffffffc7f8ff8c445ff1fe3c3cc48933326444ccc9910000000000000c70e618e180831c39860718105fdfbfbf7f7efefffffffffffffe7ffbfcfff1ff9ffeff3fff1ff
  | 42 => 0x7e00fc01f8037000000000000003fe0007fc0000ff8001e1e0000f5f5eaabd7d6aaa0000000000007f47e8fe8c445fd1fa3c34c48bfbfbf557efedd55ffffffffffffff8ff1ff1888bfe3fc7879891387870a0e1e18280000000000001f01f03e031007c07c0f003100
  | 43 => 0xfefffdfffbff77fffffffffffffffe3ffffc7fffff8fffe1e7ffffdfdfaabf7f6eaaffffffffffffffc7f8ff8c445ff1fe3c3cc489faabf557eaadd54000000000000ff8d51ff1888bfe35478798917f7f7eaafdfdbaabffffffffffffff1fe3fe31117fc7f8f0f3122
  | 44 => 0x80018002000600000000000000003000007c00000c000007c01fffffeeffffffbbfffffffffffffffffffffc7c7fffffffffc78dc3c385870f0e160000000000000f80f81f018f03e03e07f818e07fffffafffffbebffffffffffffffffffffff11ffffffff0ff13f
  | 45 => 0x800108820004220000000000000180000301c1c0600000181c3810002000400080000000000000003000006000000c00000300000222046408881190000000000000060c400c1f080183100061f10004000c401000310000000000000001800003e0e0006000003e1c
  | 46 => 0x8001a000000000000000000000003000007dc000000000000001110233044408cc000000000000030620060f8780c1880030f8f0222046608881198000000000000060c400c1f0f0183100061f1e04440888111022200000000000000c188018301003062000c3020
  | 47 => 0x90012002000400000000000000019c000338000060000018000012002400000000000000000000003380006700000000000000000222046c088831b0000000000000060c400c1f7801831007e1f70004000d001004340000000000000001800003ee00006000f03ec0
  | 48 => 0x98913ba2624cee800000000000019f13833fdfd067c4e1f9fdfa131222204c48888000000000000033e27060c0400cf89c030c08026204c409883310000000000000067c400cf808019f1007e781004800900120064000000000000000ce00019c0000338000fcc000
  | 49 => 0x2aaa55d4aaa95750000000000000da3541b47e22368d5061a7e445554aaa95552aaa0000000000001b46a8368c4446d1aa0c34c488828107220a041c8000000000000300d00601f870c03401801f8e105020e041408380000000000000601a00c03f001806803003f00
  | 50 => 0x2aaa55dcaaa95770000000000000da3541b47e3e368d5061a7e7c5554aaa95552aaa0000000000001b46a8368c4446d1aa0c34c488a8015222a0054880000000000003680006d07070da000186870e15002a005400a8000000000000006d0000da00001b400030d0000
  | 51 => 0x20a0414082818500000000000000c03401806200300d007e062004000814100030500000000000001800003003b80600000fc03b008001028000000000000000000003000006007700000000000000100020004000c000000000000000600000c000001800003f00000
  | 52 => 0x2100420000000000000000000000c1c0018380000000000000000414083c105030f0000000000000180680300ff80601a00fc0ff00828107820a061e0000000000000300d00601ff00c03401f81fe0105020f000000000000000000000601a00c03fe00000000000000
  | 53 => 0x21a1414086850500000000000000c1f439806200307d0e6006200434086810d031a0000000000000183e80307c40060fa00fc3c40084010802100620000000000000030700060e0000c1c001f86000108021000000000000000000000060e000c1c0000000000000000
  | 54 => 0x2aaa5554aaa9d550000000000000da3541b46222368d507fa62445400a9415003a500000000000001b40003683b806d0000ff43b00a8015002a0074000000000000003680006d00000da0001fe800010d0a1f54342c7d400000000000060fa1cc1ffee983e873f0ffdd
  | 55 => 0x2b00560020004000000000000000dbc001b7800006000001800005600ac0000000000000000000001b780036f00000000000000000aaa957d2aaa75f4000000000000368d506d1ff88da3541fe9ff115552afa000000000000000000006d1aa0da3ff10000000000000
  | 56 => 0x2b01560004040000000000000000dbc039b7800000700e00000005602a801580aa000000000000001b780736800006de01cc340000ac015802b00760000000000000036f0006de0000dbc001fee00015802b005600ec000000000000006de000dbc0001b78003fdc000
  | 57 => 0x2b0156aaac05daa8000000000000dbc039b79ddd36f00e7fb9dba5602ac01580bb000000000000001b780736f00006de01cff70000ac055802b01100000000000000036f00e6de0000dbc0380600001580ab00120220000000000000006de01cdbc00003380700c0000
  | 58 => 0x2bab0000aeac0000000000000000dbf57800000036fd5e0000000575600015d580000000000000001b7eaf00000006dfabc0000000aea95d52baa775400000000000036fd506df8888dbf541fef89115d52baa000000000000000000006dfaa0dbf1110000000000000
  | 59 => 0x2bab57feaaa95550000000000000dbf579b7ffff368d5061a62445756affc00000000000000000001b7eaf36ffffe0000000000000aead5802bab000000000000000036fd5e6de0000dbf57800000015d5aaaa5756aaa80000000000006dfabcda31111b7eaf30d3122
  | 60 => 0x4000800100020000000000000003000006000000c0000180000005756affd5d5bbff0000000000001b7eaf36ffffe6dfabcff7fffcaead5ffabab000000000000000036fd5e6dffffcdbf57800000015d5abff111023300000000000006dfabcdbffff83062000c3e3c
  | 61 => 0x4888911122224440000000000003183106306020c60c4181860408181031206040c4000000000000600700c00f839801c03000f871000202240008088000000000000c00001800707300000600070e206040c081810300000000000001801c03003e00600700c003e00
  | 62 => 0x50d0a1a143428680000000000003203a06407dc0c80e819e07d80999933326664ccc000000000000638730c70f8798e1cc3038f8f130026004c009800000000000000c700018e000031c000607000026004c00980130000000000000018e00031c0000638000c0e0000
  | 63 => 0xfefefd55fbfb7557fffffffffffffe3fc7fc6222ff8ff1e1e6245fdfdfbabf7f6eeaffffffffffffffc7f8ff8fc45ff1fe3c3cfc8b7776eeeddddbbbbffffffffffffcf7eef9eff7f73dfbbe7f7f7eae805d00ba0174000000000000019ee0033dc00067b800cfec000
  | 64 => 0x4c009801300260000000000000031c0006380000c7000181c0000999933326664ccc000000000000638730c70f8798e1cc3038f8f1030206040c08180000000000000c00e01801f003003806001f007f7f7eeefdfdbbbbffffffffffffff1fe3fe3f1f7fc7f8f0f3f3e
  | 65 => 0x400080a000000000000000000003000006001dc00000000000000800100020005000000000000000600000c0000018000033c0000133326664ccc9998000000000000c70e618e1f0f31c3986071f1e26664ccc999933300000000000018e1cc31c3e1e638730c0e3e3c
  | 66 => 0x410082000000000000000000000301c00603800000000000000008181035206050d4000000000000600700c00fbb9801c033c0fb71030206840c0a1a0000000000000c00e01801f703003806781f602000405080014140000000000001800003000ee0600000cf00ec0
  | 67 => 0x41c101010704040000000000000301f838006000c07e0e0006000838107020e051c0000000000000603f00c07f80180fc033c3f80104020804100a200000000000000c0700180e000301c006786000208041008001000000000000000180e00301c000600000c000000
  | 68 => 0x4ccc9999333266600000000000031c3986387c3cc70e6181c7c78980131426005c50000000000000638000c703b818e00033f83b0130026004c00b800000000000000c700018e000031c00067f000020e0c1d58383475400000000000180fc1f01feeee03f07cf0fedd
  | 69 => 0x4d011001340440000000000000031dc038300000c7700e01800009a0134026805d0000000000000063b800c7700018ee0033fb0001333266e4cccb9b8000000000000c70e618e1f7f31c39867f1f7e26664cdc999933300000000000018e1cc31c3efe638730c0e3e3c
  | 70 => 0x4dcc9b993732ee600000000000031df9863bfc3cc77e619fdfc789b9937326664ccc00000000000063bf30c77f8798e1cc3038f8f134066aacd01baaa000000000000c7700f8ee77771dc03e7f676ea680cc009a0330000000000000018ee01f1c000063b807c0e0000
  | 71 => 0x6000c00180030000000000000003c00007800000f00001e0000009b9b37766e6dddd00000000000063bf37c77fbfb8efcdf3fbfbf537366664dcd9998000000000000c77e6f8e1f0f31df9be071f1e26e688889b9a22200000000000018efcdc18301063bf3700c3020
  | 72 => 0x6aaad555aaab5550000000000003da3547b46222f68d51e1a6244d401a8035006a000000000000007b4000f680001ed0003c340001838307060e0c1c0000000000000f00f01e01f803c03c07801f80305060a0c1418280000000000001e01a03c03100780680f003100
  | 73 => 0x6cecd9d9b3b36760000000000003dc3d87b87e3cf70f61e1c7e78d941b2836506ca00000000000007b8680f70c401ee1a03c38c401abab5756aead5d4000000000000f68f51ed1f88bda3d47869f9135606ac0d581ab00000000000001ed1c03da3e007b4700f0d3e00
  | 74 => 0x6eeeddddbbbb7770000000000003de3dc7bc7e3ef78f71e1e7e7cdd99bb337666ecc0000000000007bc730f78f879ef1cc3c3cf8f1baab7556eaadd54000000000000f78d51ef1888bde354787989137006e00dc01b800000000000001ef0003de00007bc000f0f0000
  | 75 => 0x6faadf55beabfd50000000000003dff547bfe222f7fd51fffe244d9d9b3f36767cfc0000000000007b87b0f70fff9ee1ec3ff8fff1b0036006c00f800000000000000f70001ee00003dc0007ff000035756afad5d5ebe8000000000001ed1ea3da3ff17b47a8ffd3fe2
  | 76 => 0x7000e001c0038000000000000003e00007c00000f80001fe00000e001c00000000000000000000007c0000f8000000000000000001bf337e66fccff98000000000000f7fe61efff0f3dff987ffff1e37e66fcc99993330000000000001effcc3dffe1e638730c0e3e3c
  | 77 => 0x70f0e1e082810500000000000003e03e07c07fc0300d006006200e1e1c3c000000000000000000007c07c0f80ff800000000000001c3c387800000000000000000000f80f81f01ff0000000000000038007000e001c000000000000001f00003e000007c0000ff00000
  | 78 => 0x70f0e1e103020600000000000003e03e07c07fc0c00e018007c00e1e1c3c206000800000000000007c07c0f80ff81801c00000c001c3c387840c08180000000000000f80f81f01ff03003806001f00387870f041408280000000000001f01f03e03fe01806803003100
  | 79 => 0x74f4e9e9d3d3a7a0000000000003e43e87c87fdcf90fa1fe47fb9e667cccf999f333fffffffffffffc78cff8f0787f1e33ffc7070dc3c387870f0e1e0000000000000f80f81f01ff03e03e07f81fe0387870f0e1e00000000000000001f01f03e03fe07c07c00000000
  | 80 => 0x7000e089c0038220000000000003e00007c01c1cf80001fe01c38e1e1c3c387870f00000000000007c07c0f80ff81f01f03fc0ff01c0038007000e000000000000000f80001f000003e00007f800007f7f7eaafdfdfaabffffffffffffff1fe3fe31117fc7f8fff3122
  | 81 => 0x7100e201c4038800000000000003e1c007c38000f87001fe18000e1e1c3d387870f40000000000007c07c0f80ffb9f01f03fc0ff71c3c387a70f0e1e8000000000000f80f81f01ff73e03e07f81fee387870f0e1e1c3c0000000000001f01f03e03fe07c07c0ff03fc0
  | 82 => 0x7888f111e223c440000000000003f83107f06020fe0c41ff86040e3e3c7d78f8f1f50000000000007c3fc7f87ffbbf0ff1ffc3ff75c4078aaf101e2aa000000000000f8700ff0e7777e1c03ff8676eb880a000e2028000000000000001f0e01cc000007c38073000000
  | 83 => 0x7cfcf9f933326660000000000003fc3f87f87ffcc70e6181c7c78f999f333e667ccc0000000000007f8730ff0f879fe1cc3ff8f8f1ebebd7d7afaf5f4000000000000fe8fd1fd1ff8bfa3f47fe9ff13d557aaaf555eaa8000000000001fd1aa3fa31117f46a8ffd3122
  | 84 => 0x7f00fe0000000000000000000003ffc007ff80000000000000000fe01fc026004c000000000000007ff800fff00018e00030380001fc03f8000000000000000000000fff001ffe00000000000000003e7e7cfcf9f9f3f0000000000001fe1fc3fc3ffe7f87f0ffe3ffc
  | 85 => 0x7f00fe00a8015000000000000003ffc007ff800036800061a0000fe01fc0040008000000000000007ff800fff00000c00000300001fc03f8000000000000000000000fff001ffe00000000000000003f807f005400a800000000000001ffe003ffc0001b400030d0000
  | 86 => 0x7f00fe01fc03f800000000000003ffc007ff8000fff001fff8000fe01fc026004c000000000000007ff800fff00018e00030380001fc03f804c009800000000000000fff001ffe00031c00060700003f807f0080010000000000000001ffe003ffc000600000c000000
  | 87 => 0x7f00fe01fc03f800000000000003ffc007ff8000fff001fff8000fe01fc026004c000000000000007ff800fff00018e00030380001fc03f804c009800000000000000fff001ffe00031c00060700003fa27f4488891110000000000001ffe443ffce0e608110c020e1c
  | 88 => 0x7f01fe0130026000000000000003ffc03fff8000c7000181c0000fe03fc01580aa000000000000007ff807fff00006de01cc340001fc07f8001010000000000000000fff00fffe000001c0380000003f807f4400000110000000000001ffe003ffce0e0000000000e1c
  | 89 => 0x7f88ff9822204660000000000003fff107fffc3c060c400187c78ff55fea95552aaa0000000000007ffea8fffc4446d1aa0c34c489fc07f807f01fe00000000000000fff00fffe0003ffc03fffe0003f80ff009a033000000000000001ffe01fffc00063b807c0e0000
  | 90 => 0x7fff0001fffc0000000000000003fffff8000000fffffe0000000ff99ff326664ccc0000000000007fff30ffff8798e1cc3038f8f1feaff802bab0000000000000000fffd5fffe0000dbf5780000003fd57fee5554abb8000000000001fffaa3ffff1f1b46a830d3f3e
  | 91 => 0x7fff0001fffc0000000000000003fffff8000000fffffe0000000fffe0003fff80000000000000007fffff0000001fffffc0000001fffff807fff0000000000000000ffffffffe0003fffff80000007ffffeaaffffbaabfffffffffffffffffffe31117ffffff0f3122
  | 92 => 0x7fff4141fffd0500000000000003fffff9806200fffffe6006200fffe2223fff88880000000000007fffff060c041fffffc030c081fffc4447fff1110000000000000fffffe0c18083fffff80618103fff8100fffe0000000000000001fffffc01c0007fffff0000000
  | 93 => 0x7fff1201fffc0000000000000003fffff8338000fffffe0000001fffffaabfffeeaaffffffffffffffffffff8c445ffffffc3cc489fffd5557fff5554000000000000fffffe6d1888bfffff98698913fffaa00fffea800000000000001fffffcda00007fffff30d0000
  | 94 => 0x7fff5755fffc0000000000000003fffff9b7e222fffffe0000000fffeac03fff80000000000000007fffff36f0001fffffc0000001fffd0807fff0000000000000000fffffe60e0003fffff80000003fffaaaafffeaaa8000000000001fffffcda31117fffff30d3122
  | 95 => 0x7fffdc01ffff7000000000000003ffffffbc0000ffffffe1e0000ffff0403fff80000000000000007fffffc070001fffffc0000001fffe6007fff9800000000000000ffffff8e00003fffffe0700003fffc000ffff0000000000000001ffffff0000007fffffc000000
  | 96 => 0x7ffffe01fffc0000000000000003ffffffff8000fffffe0000000fffffc03fff80000000000000007ffffffff0001fffffc0000001ffff8007fff0000000000000000fffffff000003fffff80000003fffeeaaffffbaa8000000000001ffffffde31117ffffff0f3122
  | 97 => 0x7ffffe01fffff800000000000003ffffffff8000fffffffff8000fffffc03fffcc000000000000007ffffffff0001ffffff0380001fffff807fff8000000000000000ffffffffe0003fffffe0000003fffff00fffe2000000000000001ffffffffc0007fffff00c0000
  | 98 => 0x7fffffff33326660000000000003ffffffffffffc70e6181c7c78fffffffe22244440000000000007ffffffffffff8204430083871fffffff80000000000000000000ffffffffffffc0000000000003fffffaafffeaaa8000000000001fffffffff1117fffff30d3122
  | 99 => 0x7ffffffe00000220000000000003ffffffffffff0000000001c38fffffffc00000440000000000007fffffffffffe0000000003871fffffff80000000000000000000ffffffffffffc0000000000003fffffff00000000000000000001ffffffffffff8000000000000
  | 100 => 0x7ffffffe22204440000000000003ffffffffffff060c400186040fffffffc08080000000000000007fffffffffffe00e01c0000001fffffff81010000000000000000ffffffffffffc01c0380000003fffffff00000000000000000001ffffffffffff8000000000000
  | 101 => 0x7ffffffeaaa95550000000000003ffffffffffff368d5061a6244fffffffd5002a000000000000007fffffffffffe6d0000c340001fffffffa0a04140000000000000ffffffffffffcc034018018803fffffff11102220000000000001ffffffffffff83062000c3020
  | 102 => 0x7ffffffe22204660000000000003ffffffffffff060c400187c78fffffffc40008440000000000007fffffffffffe0c00000303871fffffff80800188000000000000ffffffffffffc003000001f0e7ffffffffdfdbaabffffffffffffffffffffffffffc7f8f0f3122
  | 103 => 0x7ffffffeaead5550000000000003ffffffffffff36fd5e61a6244fffffffd5d580000000000000007fffffffffffe6dfabc0000001fffffffaaaa55dc000000000000ffffffffffffcda3541869f9f3fffffff5554aaa8000000000001ffffffffffff9b46a830d3122
  | 104 => 0x7fffffff30026000000000000003ffffffffffffc7000181c0000fffffffe00040440000000000007ffffffffffff8000030003871fffffffc0c08180000000000000fffffffffffff003806001f003fffffff80010000000000000001ffffffffffffe00000c000000
  | 105 => 0x7fffffff37366660000000000003ffffffffffffc77e6f81c7c78fffffffe6e688880000000000007ffffffffffff8efcdc030c081fffffffcccc9998000000000000fffffffffffff1c3986071f1e3fffffff99993330000000000001ffffffffffffe38730c0e3e3c
  | 106 => 0xfffffffffff80000000000000007fffffffffffffffffc0000001fffffffeeaadd54000000000000fffffffffffffde35478798913fffffffdc01b800000000000001fffffffffffffbc000f0f0000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x6cc1a83661a80c999019343c03266400d34780000000000000000ffc3f87fe3f81dbff03b6efe076ffc01f6ffc00000000000000009502004a8200122ac0244460048ab001444c000000000000000007f01e03f81e000ffc001bbb8003ff0001bf7
  | 1 => 0x8fe23c47f03c211ff84237f70847fe18037ee00000000000000010a840085400042156084232010855830022400000000000000001ff87f0ffc7f03b7fe076ddfc0edff803edff80000000000000003870e61c38e60760ec0ec01f81d83b007c03f
  | 2 => 0x70e1cc3871cc0ec1d81d803f03b07600f807e00000000000000001fc0780fe078003ff0006eee000ffc0006fdc0000000000000003c78f31e3c730bf0fe17e06fc2fc3f863e05f800000000000000050a14028504012c1582580cc04b0560c28098
  | 3 => 0x1932654c99254634668c683c318d19a3a2838600000000000000031e0c618f0460c23c41846f80308f107406f000000000000000007cf9f73e7cf71bf1fe37e0ffc6fc7f8ebe0ff8000000000000000cff33e67f93e31affc635bfb8c6bff1d15bf7
  | 4 => 0x1f3e7dcf9f3dc6fc7f8df83ff1bf1fe3af83fe0000000000000003e00f81f00780df8001bf011037e00075f002000000000000000067f99f33fc9f18d7fe31adfdc635ff8e8adfb8000000000000000cff23e67f93e31affc425bbb8c6bff1515bf7
  | 5 => 0xfe03c07f03c001ff80037770007fe00037ee00000000000000000a8000054000001560002220000558000224000000000000000000000000000000000000000000000000000000000000000000000fff3fe7ff9fe37effc6fdbff8dfbff1d7dbff
  | 6 => 0x1932654c99254634668c683c318d19a3a28386000000000000000102040081000042044084030010811030002000000000000000001c38730e1c7303b07607600fc0ec1d803e01f800000000000000010204008104002404804800c0090120028018
  | 7 => 0x2a54a8152a481258ab24b19984962ac9c519300000000000000005401502a009024b000496111092c00138a1020000000000000000a1428050a1004842889086601210a227006400000000000000001122440891240824449048c0c2091124228c18
  | 8 => 0x2040801020401000802001800400200840180000000000000000076eddabb76daacf9df59f37b6b3e77d7cf376c000000000000000bd7af35ebd734bf2fe97e66fd2fcbfa73e65f800000000000000157f55eabfa5e92cffd259fffa4b3ff4e29fff
  | 9 => 0x264c9893265890c899219183c43226484d187800000000000000045991522cc952093324127878824cc908a78f0000000000000000891220448920412224824606104889211460c00000000000000011004408802408240010484042090004228408
  | 10 => 0x28f0a31478431211e22423fc04847889c03f8000000000000000050a14028508024214448433009085113803200000000000000000a002805001004840009082201210002700200000000000000000152a540a9524092c559258ccc24b1564e28c98
  | 11 => 0x2f00bc17805c12fc0025f88884bf0009cf881000000000000000055fd57aafe97a4b3ff4967ffe92cffd38a7ffc000000000000000a952a054a9204962ac92c6661258ab271464c0000000000000001500540a8024092c00125844424b0004e28408
  | 12 => 0x3870e11c38611610e22c21bc0584388be01b8000000000000000066cd9ab366daa8d99b51b34b6a3666d4cf356c000000000000000a952a054a9204962ac92c6661258ab271464c00000000000000017af5e6bd7ae697e5fd2fccdfa5f97f4e7ccbf
  | 13 => 0x4001002000802902005204000a408014104000000000000000000800200400100520400a4080014810028208000000000000000000eddbb576edb559f3beb3e6f6d67cefaf9e6ed8000000000000001d80760ec0360b3e00167c4442cf8005f3c408
  | 14 => 0x40f1032078832903e25207740a40f894107780000000000000000800200400100520400a40800148100282080000000000000000011834628c1a62a728654e500f29ca19507501e0000000000000002066815033415481cca903a1a520732a083a34
  | 15 => 0x4001a82000c829020076b4888a40801d554810000000000000000800200400100520400a40800148100282080000000000000000010006a0800320a40801dad22229020075552040000000000000002000801000401481002902000520400a082000
  | 16 => 0x47ff1fe3ff9fe9efffd3df77fa7bfff41ff7fe0000000000000008e1e39c70f39d3dc3ba7b807f4f70ee83f80fc0000000000000011c04708e0270a7b8014f700229ee00507f004000000000000000207f81f03fc1f481ffe903bbbd207ffa083bf7
  | 17 => 0x5831610000002f12625e243c00000001000000000000000000000b266cad9334ade6ccdbcd878779b336f65870c000000000000001204480902200ac48895890602b122256410400000000000000002408901204401589112b120c0562444ac82080
  | 18 => 0x5933654000002f3666de6c3c30000001000000000000000000000b202c85901485e6c00bcd810179b002f65800000000000000000163c58cb1e28cbc4f89789df02f13e25ec1de00000000000000002c18b0960c509789312f121e05e24c4bd821c0
  | 19 => 0x6245883122c8394a897295818e52a25c555830000000000000000be7efbdf3f7bdffcffbff87ff7ff3fef7f87fc00000000000000167fd9fb3fe9fbcdfff79bdfdef37ffdecbdfb8000000000000002c99b2b64cd2b79b336f361e1de6ccdbd961c3
  | 20 => 0x6a01a83100c83b5a0076b4888e52801d554810000000000000000d4035000000076b400ed691100000002000000000000000000001a14680d0a300ec4a89d896603b12a277416400000000000000003428d00000001d89513b12cc00000000800000
  | 21 => 0xfffffffffffffff90a04308502304014008026401005002202681fffffffffffffff09102504882501022002048480408800104890000000000000001a956a0d4ab20ed6aaddad6663b5aab775564c0000000000000003500d41a80641dad003b5a44476b400eeaa408
  | 22 => 0xfffffffffffffff97ae5fcbd73fc4ed5d89da67f13b57622fa6fffffffffffffffff2bfcaf95fe6f894bff1296eee252ffc4556fdfffffffffffffffe56a95f2b54df129552252999c4a55488aa9b3fffffffffffffffca802a05401a02520004a40000948001154000
  | 23 => 0xfffffffffffffffa0c0821060421001802003c004006008403c01fffffffffffffff40010020008020000040010008000010801003ffffffffffffffe76e9df3b74df1ad5da35a9f9c6b5768eaa9f3fffffffffffffffcedd3be76e9be35abb46b53f38d6aed1d553e7
  | 24 => 0xfffffffffffffffa7ce9ed3e75ed0ed9da1dbc3f43b67684fbc7ffffffffffffffff4d993526ccb52193324327878864cc909a78f3ffffffffffffffe9b304a4d984a432664040d0d10c9990020d1a7ffffffffffffffd3004c09802c08640010c84042190004268408
  | 25 => 0xfffffffffffffffb7aadfdbd57fd4ed54a9dae6f53b552a6faedffffffffffffffff6e01b83700f829d80053b1010a760014df1023ffffffffffffffed7ab5f6bd5df529752a52f99d4a5d4a9aafb3fffffffffffffffd870618c38318a00e01401f202803805301f40
  | 26 => 0xfffffffffffffffb8f0e30000001611e22c23fc00000001000001fffffffffffffff71e08638f0462c23c41006e80b08f105406f03ffffffffffffffee00380700180584000b082201610002f802007ffffffffffffffdbf76fedfbbfea76eed4edf3fa9dbbb537df7f
  | 27 => 0xfffffffffffffffbefcfb9f7e7b96d9fb2db3ffc5b67ecbed3ff9fffffffffffffff7bf5efbdfaefad6bed5ad7fceb5afb57d57f9fffffffffffffffef6abdf7b55df5ad552b5abb9d6b554afaabb3fffffffffffffffdc78718e3c318b08f11611fe02c23c45f01fc0
  | 28 => 0xfffffffffffffffbf00fc1f807c16fc002df88885bf000bef8811fffffffffffffff7e01f82600b02df8005bf111086400129a1023ffffffffffffffefc03f00000005bf000b7e22200000004000007ffffffffffffffdf802a0fc01a0b7e0004a40002df8001554000
  | 29 => 0xfffffffffffffffbffe541fff3416fdff89491105bf7fe2aa9121fffffffffffffff7ffc863ffe462dfbff1006ea0b7effc5406f43ffffffffffffffefff84a7ffc4a5bf7fe040d4d16fdff8220d5a7ffffffffffffffdfff000fff800b7effc0008882dfbff0400890
  | 30 => 0xfffffffffffffffbffefc1fff5816fdffadf99985bf7fe9cd1931fffffffffffffff7ffdf83ffe002dfbff5bf3330b7effc3002243ffffffffffffffefffa607ffd605bf7fe86464616fdffa33464c7ffffffffffffffdfff2befff9beb7effc4a5bbbadfbff1555bf7
  | 31 => 0xfffffffffffffffbffeffcad537d6fdffadfbfff12955232aa6cffffffffffffffff7ffdff8000002dfbff5bf7ffe0000002000003ffffffffffffffefffbff7ffcdf5bf7feb7efffd6fdff8eaadfbfffffffffffffffdfff7e0fffbe0b7effd6fcccc2dfbff5f7cc98
  | 32 => 0xfffffffffffffffb8f0e31c78631611e22c23fc0584788be03f81fffffffffffffff7ffdffbffeffadfbff5bf7ffeb7effd7df7fffffffffffffffffefffbff7ffc005bf7feb7efffd6fdff86004487ffffffffffffffdfff7fe9b32d4b7effd6fdfffa193324a69e3c
  | 33 => 0xfffffffffffffffbffe57dfff37d6fdff894b7775bf7fe2aab7effffffffffffffff7e65fabf32faadf8cd5bf1796b7e3357df172fffffffffffffffefc03f07e01f05bf000b7e22216fc002fbe2047ffffffffffffffdcf973ae7cb3ab1af35635fe1ac6bcd5f15fc3
  | 34 => 0xfffffffffffffffbf00fc1f807c16fc002df88885bf000bef8811fffffffffffffff71e1c638f0c62c23c45847f80b08f117c07f03ffffffffffffffe9b326a4d996a432664864f0f10c9992134f1e7ffffffffffffffdfff7fefffbfeb7effd6fdfffadfbff5f7dfff
  | 35 => 0xfffffffffffffffc48912a24492a983105306424a60c414186449fffffffffffffff880220440120530400a6080014c10028308003fffffffffffffff020408810208a40c0148190029030050419007ffffffffffffffdfff7fefffbfeb7effd6fdfffadfbff5f7dfff
  | 36 => 0xfffffffffffffffd5ab57ead5b7eda754db4e667b69d5363ae6cffffffffffffffffaa02a85501685b4c00b6980016d3002c758003fffffffffffffff56ad5fab56dfb69d536d3999eda754d8eb9b3fffffffffffffffe850a19428519681a02d033205a0680b183340
  | 37 => 0xfffffffffffffffd5ab57ead5b7eda754db4e667b69d5363ae6cffffffffffffffffa1428650a1465a0680b40cc81681a02c60cd03fffffffffffffff400500a00280b408016810002d020058c10007ffffffffffffffead5abf56adbf6d3aa6da7333db4ea9b1d7367
  | 38 => 0xfffffffffffffffd7ff5febffbfedefffdbdf77fb7bfff63ff7fffffffffffffffffab56afd5ab6fdb4ea9b69cccf6d3aa6c75cd9ffffffffffffffff56ad5fab56dfb69d536d3999eda754d8eb9b3fffffffffffffffea80aa15405a16d3002da60005b4c00b1d6000
  | 39 => 0xfffffffffffffffd9b3676cd9a76f3766de6e7c3bcdd9b7b2e787fffffffffffffffb1e2c658f1465e27c4bc4ef81789f12f60ef03fffffffffffffff62c58cb1628cbc4d897899f02f13625ec19e07ffffffffffffffec18b0960c509789312f121e05e24c4bd821c0
  | 40 => 0xfffffffffffffffddff77eeffb7efb7ffdf6f7f7bedfff7baf7effffffffffffffffbb76efddbb6fdf6eedbedcfcf7dbbb6f75cf9ffffffffffffffff74cdd5ba66d5bed99b7db0f0efb666deeb0e1fffffffffffffffee80ba17405a17db002fb60405f6c00bdd6000
  | 41 => 0xfffffffffffffffd5ab57ead5b7eda754db4e667b69d5363ae6cffffffffffffffff891225448925530620a60c8494c1882830c893fffffffffffffff12244a89124aa60c414c190929831050619127ffffffffffffffefdfbff7efdff7ffbfefff3ffdffeffbdff3ff
  | 42 => 0xfffffffffffffffd501542a80b42da6005b4c000b6980163ac001fffffffffffffffab56afd5ab6fdb4ea9b69cccf6d3aa6c75cd9ffffffffffffffff42850ca1428cb40d016819902d034058c19a07ffffffffffffffe850a19428519681a02d033205a0680b183340
  | 43 => 0xfffffffffffffffd5ff57eaffb7eda7ffdb4f777b69fff63af7effffffffffffffffab56afd5ab6fdb4ea9b69cccf6d3aa6c75cd9ffffffffffffffff56ad5fab56dfb69d536d3999eda754d8eb9b3fffffffffffffffea80aa15405a16d3002da60005b4c00b1d6000
  | 44 => 0xfffffffffffffffe0c1823060c23903807207c00e40e01c507c01fffffffffffffffbb76efddbb6fdf6eedbedcfcf7dbbb6f75cf9ffffffffffffffff62c58cb1628cbc4d897899f02f13625ec19e07ffffffffffffffebd7aff5ebdff6f7aeedef33fdbdebbb1ff37f
  | 45 => 0xfffffffffffffffe6cd9ab366dab9cb997397c3ce72e65c5d7c79fffffffffffffffcc03306601b0739400e729011ce50038ba9023fffffffffffffff93264ac9934ae60e41cc1f093983907161f127fffffffffffffff366cd59b36d5ce5ccb9cbe1e739732e2ebe3c
  | 46 => 0xffffffffffffffff8f1e30000003f13e27e27fc00000001000001fffffffffffffffefdfbff7effffbdfbbf7bfcffef7eefcfffdfffffffffffffffff9b366acd9b6ae72e65ce5f0f39cb997175f1e7fffffffffffffff344cd59a26d5ce58839cb616739620e2eb62c
  | 47 => 0xfffffffffffffffff01fc3300d83ffe007ffc888e72801d5d4811ffffffffffffffffe03f80000007ffc00fff91100000002000003ffffffffffffffff3e7cef9f3cefe4fc9fc9ff93f93f27fe1ff27fffffffffffffffc78f19e3c719f89f13f13fe07e27c4ff83fc0
  | 48 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe257fff257fffffa60ea69fffffe930ead3ffffffffffffffffe27faff13fafffc41fffb2b3fff107fffb167ffffffffffffffff80fe1fc07e1fff003ffe4447ffc00fffe408
  | 49 => 0xffffffffffffffff5ebd7faf5f7fda7d4fb4fe67f69f53e7afecffffffffffffffffeb57aff5abeffb4ea9f69dccfed3aa7cf5dd9ffffffffffffffffdbb76eeddbeef72f65ee5f9f3dcbd979f5fbe7fffffffffffffff870e19c38719e81e03d03f207a0780f383f40
  | 50 => 0xffffffffffffffff7efdffbf7fffdefddfbdfe7ff7bf77e7ffefffffffffffffffffef57bff7abfffbdea9f7bdcdfef7aa7cffddbffffffffffffffffdf377aef9bfaf7be65ef7f0f3def9979fff1e7fffffffffffffffb80ee1dc07e1ef7003dee4047bdc00f3fe408
  | 51 => 0xffffffffffffffff8a1e33c50e33f13407e26ec0fc4d01ff06e81ffffffffffffffff1e3c678f1c67e27c4fc4ff81f89f13fe0ff03fffffffffffffffe3c78c000000fc4f89f89ff000000004000007fffffffffffffffc00f01e00701f89003f124407e2400ff82400
  | 52 => 0xfffffffffffffffff01fc0000003ffe007ffc8880000001000001ffffffffffffffffbf7effdfbefff6fedfedffcffdbfb7ff5ff9ffffffffffffffffe3c78cf1e38cfc4f89f89ff03f13e27fc1fe07fffffffffffffffc78f18000001f89f13f13fe00000000800000
  | 53 => 0xfffffffffffffffffff433fffa33fffffda07750ffffff6b077a1fffffffffffffffff43fe7fa1fe7ffe80fffdd91fffa03fffdd23ffffffffffffffffc07f0fe03f0fff801fff2223ffe007fff2047ffffffffffffffff80fe19806c1fff003ffe444739400eaea408
  | 54 => 0xffffffffffffffffdabf7fed5f7ffb754ff6eee7fedd53ffaeecfffffffffffffffffbe3ee7df1ee7f6fc4fedff81fdbf13ff5ff03ffffffffffffffff407d0fa03d0fed801fdb2203fb6007feb2007ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 55 => 0xfffffffffffffffff01fc3300d83ffe007ffc888e72801d5d4811ffffffffffffffffe03f80000007ffc00fff91100000002000003ffffffffffffffff7efdffbf7dffedfdbfdbff9ffb7f6ffebff3ffffffffffffffffefdfbe000001fdbfb7fb7ff38000000800000
  | 56 => 0xffffffffffffffffffffc1fff003ffffffffd9985bf7fe1801121ffffffffffffffffffea87fff687fffffb69a221fffffed75a243ffffffffffffffffeafffff57fffffd53fffbbbffff54ffffbb7fffffffffffffffff80fe1fc07e1fff003ffe4447ffc00fffe408
  | 57 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff87ffff87ffffffffb331fffffffffb263ffffffffffffffffffff0ffff60fffffffff6663ffffff77564c7fffffffffffffffffffe1fffec1ffffffffeccc7fffffeeeac98
  | 58 => 0xffffffffffffffffffe57ffff37ffffff894b777fffffe2aab7efffffffffffffffffffc007ffe007fffff0002221fffffc1002243ffffffffffffffffeafffff57fffffd53fffbbbffff54ffffbb7fffffffffffffffffd5ffe000001fffaa7fff7778000000800000
  | 59 => 0xfffffffffffffffffffffead5b7fffffffffffffb69d5373ae6cffffffffffffffffffffff8000007fffffffffffe0000002000003ffffffffffffffffffff0fffc00fffffffff6663fffff86004487ffffffffffffffffffabffffdbffffffeda7bbbffffffb5d7bf7
  | 60 => 0xfffffffffffffffe001803000c03902007204800e40801c504801fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00ffffffffffffffffff86004487fffffffffffffffffffff9b36d5fffffffffffff39732eaebe3c
  | 61 => 0xfffffffffffffffe48992b244d2b983107306c24e60c41c586c49fffffffffffffffcd9b3566cdb5739732e72f879ce5ccb8baf8f3fffffffffffffff9b366acd9b6ae72e65ce5f0f39cb997175f1e7fffffffffffffff060c11830611c81c03903e00720700e283e00
  | 62 => 0xfffffffffffffffe8d1a23468c23b13a27627d80ec4e89dd07d01fffffffffffffffcd9b3566cdb5739732e72f879ce5ccb8baf8f3fffffffffffffff9b366acd9b6ae72e65ce5f0f39cb997175f1e7fffffffffffffff300cc19806c1ce50039ca404739400e2ea408
  | 63 => 0xfffffffffffffffe601983300d839ca007394808e72801c5d4811fffffffffffffffc1830460c184720700e40f801c81c038a0f803fffffffffffffffbb76eaddbb6aef6eeddedf6f3bdbbb7775f5e7fffffffffffffff700dc1b806c1ded003bda44477b400eeea408
  | 64 => 0xffffffffffffffff7abdffbd5fffdef54fbdee6ff7bd53e7feedffffffffffffffffeddbb776edf77b97b2f72fcf9ee5ecbcfafdf3fffffffffffffffd7af5febd7dff69f53ed3f99fda7d4f9ebfb3ffffffffffffffff366cd59b36d5ce5ccb9cbe1e739732e2ebe3c
  | 65 => 0xffffffffffffffff8f1e30000003f13e27e27fc00000001000001ffffffffffffffff003c07801c07e2400fc49101f89003fe09003fffffffffffffffdfbf7fefdffff7bf77ef7f9ffdefddf9fffbfffffffffffffffffbe6ef5df37f5ef7ccbdefe1e7bdf32f3ffe3c
  | 66 => 0xfffffffffffffffff01fc0000003ffe007ffc8880000001000001ffffffffffffffffdfbf77efdf77fb7f6ff6fff9fedfdbffafff3fffffffffffffffe3c78cf1e38cfc4f89f89ff03f13e27fc1fe07fffffffffffffffc78f19e3c719f89f13f13fe07e27c4ff83fc0
  | 67 => 0xfffffffffffffffffff57ffffb7ffffffdb4f777ffffff6baf7effffffffffffffffff83fc7fc1fc7fff00ffff911fffc03ffff823ffffffffffffffffc07f0fe03f0fff801fff2223ffe007fff2047ffffffffffffffff80fe19806c1fff003ffe444739400eaea408
  | 68 => 0xffffffffffffffffefddbbf7efbbfdbfb7b97f7cff6fedefd7ff9ffffffffffffffffde3f67ef1f67fb7c4ff6ff91fedf13ffaff23ffffffffffffffff807e0fc03e0ff6801fed2223fda007ff52047ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 69 => 0xfffffffffffffffffff57ffffb7ffffffdb4f777ffffff6baf7efffffffffffffffffe03f87f01f87ffc00fff9111fff003fff9023ffffffffffffffffbf7eefdfbeeff6fedfedfff3fdbfb7ff5ffe7ffffffffffffffff7efdd9b36d5fedfdbfdbffe739732eaebe3c
  | 70 => 0xfffffffffffffffffcdfebfe6febfff997fffcbcfffe65ffffc79fffffffffffffffff9bfd66cdb57fff32ffff979ce5ccbabaf8f3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffdeffbffffffff7fffff
  | 71 => 0xffffffffffffffff001c03800e03d02007a04800f40801e704801ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffef7fdffffffffbffffffffffffffffffffffffabffffdbffffffeda7bbbffffffb5d7bf7
  | 72 => 0xffffffffffffffff5abd7fad5f7fda754fb4ee67f69d53e7aeecffffffffffffffffea03a87501e87b4c00f699001ed3003cf59003fffffffffffffffc3870ce1c38cf40f01e81f903d03c079c1fa07fffffffffffffff850e19c28719e81a03d037207a0680f383740
  | 73 => 0xffffffffffffffff6eddbbb76fbbdcbd97b97e7cf72f65e7d7ef9fffffffffffffffed43b676a1f67b9680f72dc91ee5a03cfadd23fffffffffffffffd7af5febd7dff69f53ed3f99fda7d4f9ebfb3ffffffffffffffffae0eb1d707b1ed3c03da7e007b4f00f3d7e00
  | 74 => 0xffffffffffffffff7efdffbf7fffdefddfbdfe7ff7bf77e7ffefffffffffffffffffef9bbd77cdfd7bdf32f7bf879ef7ccbcfff8f3fffffffffffffffdeaf7fef57fff7bd53ef7b9bfdef54f9ffbb7ffffffffffffffffb80ee1dc07e1ef7003dee4047bdc00f3fe408
  | 75 => 0xfffffffffffffffffabffffd5ffffff54fffeeeffffd53fffeedfffffffffffffffffdfbf77efdf77fb7f6ff6fff9fedfdbffafff3ffffffffffffffff807e0fc03e0ff6801fed2223fda007ff52047fffffffffffffffefdfbff7efbffdbfb7fb7ff3ff6fedffd7fe7
  | 76 => 0xffffffffffffffff801e03c00e03f12007e24880fc4801ff04801ffffffffffffffff003c00000007e2400fc491000000002000003fffffffffffffffff37faff9bfafffe65ffff2f3fff997ffff1e7ffffffffffffffffe6ff59b36d5fffccbfffe5e739732eaebe3c
  | 77 => 0xffffffffffffffff8f1e32850a33f13e27e27fc0b40d017306681ffffffffffffffff1e3c638f0467e27c4fc4ff80b08f107406f03fffffffffffffffe3c78c000000fc4f89f89ff000000004000007fffffffffffffffc78f19e3c719f89f13f13fe07e27c4ff83fc0
  | 78 => 0xffffffffffffffff8f1e33c78e33f13e27e27fc0fc4f89ff07f81ffffffffffffffff1e3c678f1467e27c4fc4ff81f89f12f60ef03fffffffffffffffe3c78cc18308fc4f89f89ff03903807541f007fffffffffffffffc78f19e3c519f89f13f13fe07e27c4bd83bc0
  | 79 => 0xffffffffffffffffaf5eb3d7aeb3f5beb7eb7fd8fd6fadff57fb1ffffffffffffffff267caf933cafe6ccdfcd9787f9b337fe5970ffffffffffffffffe3c78cf1e38cfc4f89f89ff03f13e27fc1fe07fffffffffffffffc78f19e3c001f89f13f13fe07e27c40c00880
  | 80 => 0xffffffffffffffffecdfabf66fabfdb997fb7cbcff6e65ffd7c79ffffffffffffffffbf7effdfbefff6fedfedffcffdbfb7ff5ff9fffffffffffffffff6afdffb57dffedd53fdbbb9ffb754ffebbb3ffffffffffffffffc00f01e00701f89003f124407e2400ff82400
  | 81 => 0xfffffffffffffffff01fc3f80fc3ffe007ffc888fff801fffc811fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7eefdfbeeff6fedfedfff3fdbfb7ff5ffe7ffffffffffffffff78fd9fbc7d9fedf13fdbfe47fb7c4ffebfc8
  | 82 => 0xffffffffffffffffc89f2be44f2bf93107f26ca4fe4c41ff86c49ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffabffffdbffffffeda7bbbffffffb5d7bf7
  | 83 => 0xffffffffffffffffefdfbb366dabfdbfb7fb7ffce72e65d5d7c79ffffffffffffffffd9bf57ecdf57fb732ff6f979fedccbffaf8f3ffffffffffffffff7efdffbf7dffedfdbfdbff9ffb7f6ffebff3ffffffffffffffffed5fbff6afbffdbaa7fb7773ff6ea9ffd7767
  | 84 => 0xfffffffffffffffff01fc1300583ffe007ffc88843200094d0811ffffffffffffffffe03f86201907ffc00fff9111ca5003aaa9023ffffffffffffffffc07f0000000fff801fff22200000004000007ffffffffffffffff7efddfbf7ddfedfdbfdbffe7fb7f6ffebffc
  | 85 => 0xfffffffffffffffff01fc3b80fc3ffe007ffc888f7b801f7fc811ffffffffffffffffe03f86601b07ffc00fff9111ce5003aba9023ffffffffffffffffc07f0cc0360fff801fff22239ca0075752047ffffffffffffffff80fe15405a1fff003ffe4445b4c00b9d6000
  | 86 => 0xfffffffffffffffff01fc3f80fc3ffe007ffc888fff801fffc811ffffffffffffffffe03f87701f87ffc00fff9111ef7003eff9023ffffffffffffffffc07f0cc0360fff801fff22239ca0075752047ffffffffffffffff80fe19806c1fff003ffe444739400eaea408
  | 87 => 0xfffffffffffffffffabffffd5ffffff54fffeeeffffd53fffeedffffffffffffffffff57fff7abfffffea9fffdddfef7aa7effddbfffffffffffffffffeafffcd136afffd53fffbbbf9cb107575b167ffffffffffffffffa2fe0891241fff44bffec4c2091124a28c18
  | 88 => 0xffffffffffffffffffffff366dabffffffffffffe72e65d5d7c79fffffffffffffffffffffffff6fffffffffffffffffffef75efdfffffffffffffffffffff07ffc00fffffffff66616fdff86004487ffffffffffffffffe6ff49b32d5fffccbfffe5e2193324a69e3c
  | 89 => 0xfffffffffffffffffcdfeb366dabfff997fffcbce72e65d5d7c79fffffffffffffffff57ffd5ab6ffffea9fffdddf6d3aa6e75cd9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 90 => 0xffffffffffffffffffe003fff003fffff8001110fffffe0801121fffffffffffffffff9bfd66cdb57fff32ffff979ce5ccbabaf8f3ffffffffffffffffffff0fffc00fffffffff6663fffff86004487fffffffffffffffff7fffdfbffffffeefffff7ffbdfbbfbfff7f
  | 91 => 0xffffffffffffffffffe983fff583fffffa191918fffffe8cd1931ffffffffffffffffffcaffffe6fffffff1296eeffffffc5556fdfffffffffffffffffffea0fffc00ffffffdad6663fffff86004487ffffffffffffffffff801fffc01fffffe9028887fffffa482890
  | 92 => 0xfffffffffffffffffff433fffa33fffffda07750ffffff6b077a1ffffffffffffffffffeafffff6fffffffb69eeeffffffed75efdfffffffffffffffffffc4afffe4affffff4c1d4d3fffffd261d5a7ffffffffffffffffff7e1fff801fffffd6fcccc7fffff0c00890
  | 93 => 0xffffffffffffffffffffc3fff003ffffffffd998fffffe1801121ffffffffffffffffffeafffff6fffffffb69eeeffffffed75efdfffffffffffffffffffd5ffffedfffffff6d3dddffffffdaebdfbfffffffffffffffffffaa1fffda1fffffeda68887fffffb5d6890
  | 94 => 0xfffffffffffffffffffffffff003fffffffffffffffffe1801121ffffffffffffffffffff87ffe007ffffffffb331fffffc3002243ffffffffffffffffffff0fffc00fffffffff6663fffff86004487ffffffffffffffffffeffffffffffffffdeffbffffffff7fffff
  | 95 => 0xfffffffffffffffffffdc3ffffc3ffffffbdd918ffffffeffd931ffffffffffffffffffff87ffe007ffffffffb331fffffc3002243ffffffffffffffffffe60ffff60ffffffce56463ffffff37564c7ffffffffffffffffffc01fffe01ffffff902c887fffffe682c90
  | 96 => 0xffffffffffffffffffffc3fff583ffffffffd998fffffe9cd1931ffffffffffffffffffff87ffe007ffffffffb331fffffc3002243fffffffffffffffffff80fffc00fffffff896643fffff86004487ffffffffffffffffffeffffffffffffffdeffbffffffff7fffff
  | 97 => 0xffffffffffffffffffffc3ffffc3ffffffffd998fffffffffd931ffffffffffffffffffff87fffb07ffffffffb331ffffffbbab263ffffffffffffffffffff0ffff60fffffffff6663ffffff77564c7fffffffffffffffffffe1fffec1ffffffffeccc7fffffeeeac98
  | 98 => 0xffffffffffffffffffffff122c83ffffffffffffe52a25d555831fffffffffffffffffffffa244907fffffffffffe82444928a3063fffffffffffffffffffff000000ffffffffffffc0000004000007ffffffffffffffffffffffffdbfffffffffffffffffffbdd7bf7
  | 99 => 0xfffffffffffffffffffffdbf77ffffffffffffff53b776b6fbefffffffffffffffffffffffa6ccb57fffffffffffe864cc929a78f3fffffffffffffffffffff4c0160ffffffffffffd0c80025342047ffffffffffffffffffffe56a9bfffffffffffff894aa91955367
  | 100 => 0xfffffffffffffffffffffe24492bffffffffffffa60c415186449fffffffffffffffffffffbffe6fffffffffffffeb7effc7556fdffffffffffffffffffffff7ffc00ffffffffffffd6fdff86004487ffffffffffffffffffffee3c119ffffffffffffac23c41d01bc0
  | 101 => 0xfffffffffffffffffffffead5b7fffffffffffffb69d5373ae6cffffffffffffffffffffffd501687ffffffffffff6d3002e758003fffffffffffffffffffffa1428cffffffffffffed03405cc19a07fffffffffffffffffffff56adbfffffffffffffdb4ea9b9d7367
  | 102 => 0xffffffffffffffffffffff366dabffffffffffffe72e65d5d7c79fffffffffffffffffffffe6cdb57ffffffffffffce5ccbabaf8f3fffffffffffffffffffffcd9b6afffffffffffff9cb997575f1e7fffffffffffffffffffff56adbfffffffffffffdb4ea9b9d7367
  | 103 => 0xfffffffffffffffffffffffffb7fffffffffffffffffff7baf7efffffffffffffffffffffffffe007fffffffffffffffffc3002243fffffffffffffffffffffefdffffffffffffffffdefddfdfffbfffffffffffffffffffffffdeaffffffffffffffffbdea9fbff76f
  | 104 => 0xffffffffffffffffffffff300d83ffffffffffffe72801d5d4811fffffffffffffffffffffe6cdb57ffffffffffffce5ccbabaf8f3fffffffffffffffffffffc18308fffffffffffff903807541f007fffffffffffffffffffff800601fffffffffffff20400ea82400
  | 105 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6fffffffffffffffffffef75efdffffffffffffffffffffffefdffffffffffffffffdefddfdfffbfffffffffffffffffffffff9b36d5fffffffffffff39732eaebe3c
  | 106 => 0x1ffffffffffffffffffffffffe007fffffffffffffffffc3002243fffffffffffffffffffffef57fffffffffffffffdef54fdffbb7ffffffffffffffffffffffdc07e1fffffffffffffbdc00fbfe408
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x9e3e92e7c49ebe9267b49ebe1967d49ebe9ca5949ebe9c8594
  | 4, 0 => 0xb14f5f49a39ad9676fa4d2097073d8ca68c4b89a3be9ba785c1d15f09a412e26eb5b5e1a17233d7d398b2b89adbd9ba785c3cf1f497412e1a7ab74d20967afa6fa68f0baa9ebe9267c5c94d1f29a412eaa7afa4b9f171371adaf0d0b5b9ebb572595c24f56e9a412e1a7af54d2096b73d5c9e8b2b619ebe9c0595c44f5f0cb412e0ab6d15c9657553d7d398b2b6bacb4572595c4dceb6b4372d927afa4d1cd7133d8b32cf0b6bab34572595c2cf5ea9a412e2684fa701e170f3c7aa6904b3d7d3a9be595
  | 4, 1 => 0xc4dd6b6b4372e269afa6a9e170cfa6726904b89adc2596785c34f6329a312e1a10fa4d20970d497d268d8b659c3e934825b4cf5f4e02cae0a7ef84d20967afa76b80b2b869ebe9ce595c4cf60ae03c2e1a7afa49a097436bada44deb3d7d37ce85959ebe9c6e02cae267b2b601e167afa701e8b2b869ebe92e825
  | 5, 0 => 0xb5d65f4dd4b209b493d7d3a9c0596c959668fa4d209b055b7d2f134826c156e7afa6c165ad76a9ebe126826c4dd6b72b5e209aa33d7d380e8596b5cf618fa4d209aeb599ebe9e4596b5cf5f4df41165b21659ebe934826c4d6e7b2b619e1b053d7d3e126826b5d6e7a8f409a1ad7679ebe134826b5d65f49a41145ad75b9ebc572596b5d3e7ac04d209ad75b68ae5347f6b5d6e6ad15c965ad7597d2f134826b5d667afa6c165ad75ba7c2134826cbcf5f4e04d1e1b136badaf11e686c4d6e129a3c189ad7669ebe990826c4daeb6d15d165b1375a6be9aa826b5daa7af865209ae1499ebe934736
  | 5, 1 => 0xb5d5a7af25c965b13759ec5996826b5d667a9a4113db053d8cbe134626b5d6e28d84d1b1b05087d3e134826b5d667ab941165aeb597d34534826c4dceb74d5a209ad75b9eae5025969ebe9d4e06f165b133d82ba9c0596c156df4dd4b209b135b9ec7996786d561e7afa4ba09ad73d7d3c9be596d3d967afa4d209b2f6badb4572596c94f5f4e04d1e1b1d6badc2934826c95967afa4ca09b135ba1415d8826b5d6e79104d189ad75fa13e9de826c4dd684fa70209b136bafc15a2826b5d667af54d209ad75b9e3e92e826c4d6e9afa6c1d9ad7569eae504596c156df49a41145ab33d7d268f0736
  | 5, 2 => 0xb5d59a2b94d209ad7599eb2d1e826b5daa7b034d209b136badc21346869ecd5f4e03a165aeb579ebe996826c4dd6b6d15c965ad75b7d34500596c1515f09a41189ad7599ebc972596b5d4a7a9a4113db053d81be934826b5be9bed14d209b133d7d3adc0596c156e7a9a4113daf73d7d3a530826c14f5f49a41151b55879ebe9ce596c156e7ab941165b03499ebe934736b856e7afa65209b55879ebe926826c4cf62c9a3c189b1373a6be9aa826c4d09f4e03a165b133d7d3a9c2596c14f5f0b94d209b135ba13e9e4786c14f5f0cb4d209ad76a843e134826accf5f4f24d1e1ad75ba7cf586596
  | 5, 3 => 0xb5d667ab74d209b55877d33934826c14f5c0b94d209ad75968ae534826d55aeb6d15c965ad7599ebe922826c4dbab7425ca09ad7599ead134826d561e7b194d189b135b9ec7196826d561e10fa4d209b5587a4be9346c6b5d6e9ebc4d209b133d702e534786b5d6620fa4d1b1b055b9eb2d1e826c4d227afa4d1cdb136badb451e686aa4f5f49a3c1cdad73d982d934826b5d6df4f068965ad75b8a42134826b5d6e93144d1b1ad75e9ec1534826b6cf5f49a41151b055b9ebc972596adcf5f49a3c1c9ad73d8cbe934726b5d5a7ab74d209acb3d9b3e934826adcea38fa4d209aa33d7d3a9c0596
  | 5, 4 => 0x9ecd5f4ea70165b136bafb4572596b5d6da2d05c965b1d6ba2c5934826d0daeb75048a09b196badb4572596b5d6e7a9440989b136eadbe9a4826bd4f5c0b94d209b035b9ebe92e826c14f61afa4d209b053d7d35534826c4d09f4ea70165ad73d7d2fd34826c4dc6b73d619a1b135b7d375ae826c4cf5f4d54d1e1afb519ebe926826c4cf656fa701e1b136b9ec15c2826c156da2b94d209b055b9ebe922826c156e7ab44d209ad760a2be134826c4cf5f4ec70165ad7589ebd534826b5d3e7b194d1cdb13659ec4d34826c156e20fa4d1b1b135b68ae534786cbcf5f4e03a165b136eadcf574826
  | 5, 5 => 0xc4daeb6d25c965aeb569eae534826b5d6e78fa6c165b3d3d7d3a9c0596cbcf5f4ea70165ad7599ec15e4596d54f5f4e03a165ad73d7d3c5c0596b5d9a7af865a09b136badaf134686cfd967afa4d209aeb599ebe9ba826bacf5f4df4d209ad76a9eca51c826bed467b194d189afb51843e934826b84f5f4e74d1cdaeb5b9cbe9ba826c14f5f09a41095b135b9ecad86756c95967afa4d1cdad76a9ec6534606c14f652fa47209b1375adcf5726e6d0daea10d4d209b053d8cbe934606b5d767b054d209b135b9eb0904686b84f5f4e94c209b133d8c3e934736b5d567ab44d209b1371adcf574826
  | 5, 6 => 0xc64f5f4e03a165ad73d7d38102596b5d667afa49a09b055b9ec4134626b75667b054d209b053d7d3e1e4596c4dd6b73d5d209ad75b9e3d534826b5d65f4d84d1b1ad75b8a3752c826b5cf5f49a4114db1375add0972826c4dc67b2b60209aeb599eae534826bad6e6efa6ea09b136eadc15a2826b5d767afa79165b055b9ec15e4596c0d6e92fa4d1b1ad7599ec4134626c4dd6b73d619a1b135ba53e9ba786c4d7e7b0576209ad75b9ec6994826b5d667afa4ba09ad7579eb2d1e826b5cf5f4d44d209ad75b8a2f134826c4cf5f4e239965ad7599ebe994826d24f5f4e04d1e1b136e9ec15c0826
  | 5, 7 => 0xb5da9f0d14d209b376badb4572596b5d9e7ab64d209b553d7d3a9c0596b5d4e7b194d189ad75da13e934826bccf5f4d54d209b055ba141534826c13e9f0d14d209ae13d8cbe934736b1cf5f49a411e1ad753a2be134826c75aeb7454a209b1372adcf574826b2cf5f49a401e1b053d7d38104596b5d65f4d141165ab73d7d3c134786b75767afa4d209ad73d6fae534826b5d6a7b0579165ad75b84a68fe626c4cf5f4e03c165b055b7d361346c6b5d6685054d209ad7689ebe134826d561e7af54d209b496badb4572596c4d6e7acb61209b053d7d32134826b5d667afa73965ad76a9ebe1e4596
  | 5, 8 => 0xc4be9c0d14d1e1ad75ba8b4572596b5d6e78fa48a09ad75b8a441346c6b5d6e78b44d209b136bafcf574826bad467af865a09b135fa13e9d8826c95967af94d209b055b9eb0d34626c156df4f268965b136ea13e9c0826b5d6a85054d209ad759a13e9e4596c14f5f4c04d209af53d7d38104596c4dd67b2b60209b136badc2596596c4cf5f4c04d1e1b135ba6be9b0786c14f5f4f270165ad7599eb0d34626b5d65f4f268965ad7597d33934826b756a7b054d209add599ebe9e4596b5d527afa65209afd3d86be934826c156df4d141165ad7599ec6534626b5d6610fa4d209ad759a4be9346c6
  | 5, 9 => 0xc4d367afa701e1b055b7d26904486c4d6e7b05791e1b133d7d398e8596bad667afa65a09ad75ba7cf526826b5d727af84d209b133d8bbe934736c4dd6b70568a09b233d7d380e8596d561e7ab74d209ad7599ebe986596b756684fa4d209ad73c86be934826b5cf1f4d54d209b1371adcad78826b5daa7ab64d209aef3d7d30134826b5d5e7afa65209b053d5cad934826b5d667a9a410e5ad7499e3e934736d24f5f4e03a165ad7597d26904486bd4f5f4f270165b04fa7034534826c14f5f4b64d209b055ba13e9e4596c4cf5f4e94c1e1b193d7d3a9c0596b5d7e7b0577a09b13759ec15c0826
  | 5, 10 => 0xc4cf5f4e13a165b053d7d3e194826c4dd6b70965a09af4fa7034534826bd4f5f4b64d209b1375adbe9a2686c0d6e7af54d209b1375add3568826c156e7afa61965b136eadb45725969ebe9c0de3a165b133d82b80e8596
  | 6, 0 => 0xd0daeb7107d268d8fa3b5d6e7afa49a09f496badcf5f4ca413e26b73d82bc8e8597c4d967b1d7d26904f89b5d7df4f268965ed75b7d3c9a2d02cbe26d75ba13c972597cbd6e7afa4d1e0e6faab5d6e7afa61965f2f6badbe9ba96413e26eb5b84a6904627b5d6e7b05793b8b2f89adcf632fa4d1e5ed7519ec35f49a413ea2ff5b9ebe934827b5d467afa6aa6904fa4b5d6e7b0579165f196badbe9e4d12cbe26b74d9ebe9e4787c75ae7b164d208c4f89adcf6568f411d5f136badcad789a413e5ed73d8cbe934737c4daeb73d61a3cd0f94b5d6e7a9441189ed75b7d269044b243e26eb5b9ebe9e4687d55aeb6fa4d20890f6badcf66a9a4113ded73d9abe934822a3e26eb5b9ec7996627
  | 6, 1 => 0xb5d7e7b357d3c8b2f6ba8cf5f09a41095f436b9ec35f49a413e92d75b7d361346c7cbdaeb73d5ca08b2f6ba8cf652fa47209f1d6badcf5968f413e5eeb5b7d34534827b5d6e7afa65208e2f6badcf66acb47a09f4975adcf5729a413daea33d8cbe934607c4daeb6fa4d20890f89bad6df4bc4d209f1375adcf656c3413dadf4e068b4134827b5d6e7b35792e4b2f89b5cf657194d1cdf136badbe9a4822cbe26d75b9eae91e827d25aeb73d88268c4f89adcf5f4c34d1e1f436badcf5f491413daeb73d993d534827c4cf5f49a4c1e0e6fa4b5d6e7afa4ba09f135b9ebe994823a3e5eeb3d7d38134827c4dd6b7337d37504f89b5d6e7af25d165f1b6badcf5f4ca413e5ed75b9ebd534827
  | 6, 2 => 0xc4d6e85054d208e8faab5d6df4bc4d209f556badcf5f4d82cbe26eb5b9ec7996827c4daeb74647a08d0fa3b5d6e7b194d189f1375adcf5ea9a413e26d75f9ec15e4827d25aeb74282a6904fa9c056e7afa4d209f476badc21f49a413e26d75b9ebe98c827c4d6df49d4d208e8f89b5d6df4f269165f1375adcf596b9413e5ad75b7d33934827c4dd6b6fa6ea5904f92adcf5f49a3c1cdf13759ec65f49a39be92d75b9ebe9ce597d25ae7afa70208b2f89b5cf62ccb4d209ed75b7d269047e28be26e35b9eb2d1e827cbd6e7afa79268f0f97b2cf5f49a411e1ed73d9ab81729a413e5ed73d8b26904627d25aeb73d7d24d04faab5d6e129a41189f496eadcf60a9a413e26eb5b9ea3d04687
  | 6, 3 => 0xd55aeb6fa6ea5904f6bafcf60a9a411f9f2f6b9eb81729a413eaad73d8cbe934737c4d6e7afa749d0b2f6badd467b0579165f276badbe9789a413e26eb5b9eae504597c4d6e7afa70268f0f6b9ec3616fa4d209f496b9ebe9e4e02cbe5ad73d7d3a530827c4d6e7afa6c268f0faab5d6e7a8f411a1f2f6badcf5968f413dae7afa7037904597c4dae7b0570208b2f89adcf63c9a3c189f136badb45729a2cbe66d75b9ead134827c4daeb7447d32904f89b5cf5f4ea70165ed75b7d269044823be92d75b7d34504597cbdaeb73d792e4b2f6badcf66ab74d209f136ba2c593482313eaad75b7d26904517b5d6df4dd4b208fcf6badcd5a2b94d209f136badcf5286c313e6eeb5b9eae534827
  | 6, 4 => 0xd25aeb73d61a68c4fa4b5d6df4f268965ed75b9ea69047e27be26d75ba2b2d1e827b5cf5f49a411f8a8f9db5d6e7acb47a09f496badbe99c9a413e5ed75b883e9346c7b5d6ea33d88268c4f89b5d6e129a41095f135b9ec15e4ea2cbdaea33d7d3e1e4597c4daeb70568a08b2fa4b756e7afa79165f1d75add15f49a413e4ed75b9ea3d04687d55aeb73d7aa6904f89adcf5f4dd411e1f136badcb9669a413e26d73d7d38504597c4d6e913d7d26904f89b5cf656c047a09f496b9ebe9809a413e26d75b7d26904447d25aeb73d8ca68c4f89b5cf666fa65209f2d6b9ebe9ce9a39be4ab73d7d3c934787d25aeb7087d26904f89bacf62c9a41189f496badd25f49a363e4acb3d7d26904787
  | 6, 5 => 0xd55ae7b164d208c4fa4b5cf5f4e94c209c01899ebe9c09a3c3626eb5b9ebe196827d55aeb73d4d2089efaab5cf5f49a41151f1375adcf5968f413e26d75b95c41346c7cbdae933d7d268e6fa4b5be9c0d14d209f137d9ec65f49a39be26b7427d3c8e8597d55aeb73d5ca08b2f8eb5d6e7a9441189f1374adcf56e9a413e26eb5b7d375a2827b5d6ea2fa6c268d8f6badd09f4f277165f4b6badcf60af22cbe92d75ba13e9e4597c4dd6b73d792e4b2f89b5cf5f4e065209f1d6badd163c9a313e5ed75b9eadd34827d55aebf3d82a6904f97b5d6da2b94d209ed73d7d3c9c0de2cbe26d73d82bc9c0597c4d6e12fa4d208f0f6ba8cf5f4c84d209f2f6badcf5689a413e26d75b7d27504597
  | 6, 6 => 0xb5d6ea2fa68a08b2f89b5cf6570d4d209ed6fa70379a29a413e26b6fa4d208e8487b5cf5f4e94c208e2f6b9ebe9bcb64d209f496badcf534821cbe26eb5b883e9346c7b5d7e7afa791f8b2fa4b5d6df49a41121f2b6badbe9ba96413e26d75b9ec4134687c4daeb73d7923cd0f6badbe9ba96411adf1373adbe9ba96413daeb751a141534827d25ae7afa73a68e6f6ba8be9f0d14d209ed75b9eb2d1e823f3e26eb3d702e534827c75d6b73d8f268c4fa1b5d6e7b104d189f135b9eae534823c3daeb6fa6eb712c827c4cf5f4e94c208e8f89b5d6e0af268965ed75b7d2690451283daea33d7d38104597c4dae7afa79384b2f6ba4cf664fa4d1cdf2f6b9ec35f49a413e5ed73d7d35534827
  | 6, 7 => 0x626d75b68ae4b2d8cb5d6e7ab941165f136e9ebe9c0822cbe26eb499ebe934737b5d6e7b357d32904f899ebe9c09a3a165f456badcf5ea9a413eaad75f9ebe9e4597c4d6e7af25ca68f0fa4bad6e7afa65a09f136badcf59694413daeb73d9ac15e4597b5cf5f4e74d1cce2f89adcf630fa4d209f2f6badcf52882313daea33d7d3c9c0597d55aeb73d65a3d04f89bad6e7ab74d209f1b6fadcf5f49a413e26d75b7d26904497c4dd6b6d15ca6904f89b2cf5f49a411a9f133d7d260e8732cbe92d75b9ebe986597cbdaeb7458f268c4fa5b756e7b054d209f136b9eca5f4e0413e92dd5ba13e934827d55aeb73d792e4b2f89bad6e7ab44d209f135b9ec713482313e9ab73d8e3e934827
  | 6, 8 => 0xc4dd6b72b7d34504f899ec59f49a411e1f1375add367ab9413e26d75b9eb2d1e827d55aeb73d7d24504f89b756df4d141165f136badcf5a2b92cbeaad75b9ead134827c4dae84fa70208b2f89b5d6e8a9441189f556badc41f49a363e62ed5b9ebe934827c4dae7b164d2084af6badd467ac34d189f1d6badcf6209a313daeb7517d3c9a2597b5d6df4ce66a6904f8eb5d6e8b1e4d209f276badcf5968f413e26d73d95be1d2827c4dd6b6fa7a37504f97bad6e7b1e4d189f136badca5f4d1413e26d75b9ec11d2827c4dd67b0d7d26904f89bacf5f4d54d209f136bafcf572822cbdaea33d7d30134827c75aeb73d7d32904fa5b5d6e85054d209f556b9eb81729a413e26eb3d95be9c0827
  | 6, 9 => 0xd55ae7afa6aa6904f89add09f4f275165f136badbe9a2b92cbdae7afa602f934827d1d6e7afa4d208f2f89bad6e7a9441189ed75b9ecd5f4e72cbdae7b357d38104597cbdd6b7097d26904f6ba8cf572b64d209f556ba4cf5f49a39be26d75f9ebc972597c4dae7b315b26904f8cb5d6e7af25c965f135b9ecadf4f23c3e8ed73d8cbe934737b5d45f4e068a6904f6badcf66afa49a09f136e9ebe9e4e02cbe3ed75ba33e934827b5d7e84fa4d208fcf89bad6e8b1e4d189ed7519ebe96c9a413dae7afa74ba130827c4d6e7b0f7d26904f89b5cb5f4d14d209f556badcf56e9a413e26d73d97be924827b5d6ea3427d3c8b2f97bad6e7afa6ea09f556badb45729a413e26cb3d7d3c934787
  | 6, 10 => 0xd55aeb7458f268c4fa4b5d6df4dd4b209ed75b883e9346c35be5eeb5b9eae534827d25ae7b197d268e6f6badd467afa61965f135b9ea3d0474343daeb7357d34504597cbdaeb73d7d36d04fa4bad6e7afa79165f136badcf5869a343daeb7517d26904487c4dbab6fa79344b2faab5d7e84fa4d209f2f6badcf6209a313daeb73d993e92e827c4d6e7afa701d0b2f89b5d09f4f270165f135b7d269047428b80325659ebe934826c4dbeb7447d26904f89b5d6df49c4d209f135b9ebe9b09a3b3e92d75b7d26904517c4daeb73d95b0504f89b5d6e7b194d1a1f2f6badcf5f4ca413e26d75b95af11e827d25aeb6fa5e26904f89adcf5f4c34d1d5f496badcf5f4d82cbeaad73d86be934827
  | 6, 11 => 0xd25aebf3d82a6904f6badcd5f4ce4d209f136badcf60ae9413e267afa7538134597c4daeb73d8f32cacf6b9ec65f49a399c5f136ba1cf5f09a413e5ab73d7d26904777cbdaeb6fa4ea6904f8eb5d6e7b194d189f136badcb1f496413dae7b357d30134827cbdae7afa70208b2f6badcf66b194d189ed75b9ac21f49a413daea33d7d3e194827c4daeb73d5d26904f6badb45a0b94d209f49759ebe9c09a413e26b73d95a3d04787d55aeb73d4a208c4fa4b5d6e7af54d209f2b6badcf5689a413e3ad75ba2be134827c4d6df4dd4b208e8f89b956e7a9441189f1d6badd15348f413e5ed75b7d361346c7c4dceb73d5a26904f6b9ecd5f4f270165f136badd15f4ca413e92b73d7d268f0737
  | 6, 12 => 0xd256e7afa79268f0f89adcf534823a13df136b99c49f49a413e92cb3d7d26904787c4cf5f49a411d0a8f89b756e7b0579209f136badcf63cca313e36d75ba23e934827c4dae7b287d3a504f6badcf5f4ca411f9f1371adcf5869a313e26eb5b9ebe9b6827cbdaeb6fa68a08b2fa4b5d6e7a9a4113df496b9ebe934822a3dae7afa4d208a8527c4daeb73d7d3c8cef89bad6e7b104d189f496badcf572822cbdaeb73d82bc8fc597d25d6b6fa68a6904f89adcf5f4cb411e1f2b6b9ebe9aa9a413e3ad75b9eb0d34627c4dc67afa6026904e00c4cf5f4e03a165b477d9eccdf49a413e26bf3d82a6904747c4dce7afa6aa6904f6badcf66ac34d189ed75b9abe9e4d12cbe26eb5b9ebe994827
  | 6, 13 => 0xb5d6e6afa4d20890f97b5d6df4ce4d209f376badcf572822cbe26eb5b7d27534827c4daeb73d8db2904faab5d6e7afa4ba09f496badcf5e4b92cbe26eb3d7d38104597b5cf66afa73a68e6f6badd2664fa4d1b1f2d6badcf56e9a413eaad75b9ebe994827cbdae7afa6026904f6badd45f49a41145f2f6badcf6329a313e5ed75b843e934827cbdaeb7497d268d8f6badd45f4bc4d209f2f759ec59f49a413daeb7519ebe9b0597cad6e7afa4d208ecf8bb5d6e7a9a4113df556badcf60af22cbe26eb5b7d361346c7c4daeb72c7d24104f6b9ecd5f4e94c209f2f6b9ebe9e4e02cbe26d75b7d2c534827b5d467afa7c24d04f6b9abe9c0d14d209f133d7d3e1347839be26b73d7d2690e827
  | 6, 14 => 0xc4de2b73d7d32904f97b5be9c0d14d209f556badbe9b09a363daeb74282a69047e7b5d6df4bc5da6904e00c4daeb73d410c9b136badbe9a2622cbe26bf3d7d3c8e8597c4daeb7458ca68c4fa4b5cf5c0b94d209f1375adbe9a2822cbe267b337d268f0737c4dae7b2b6026904f6badd45f4dd4b209ed75f9ebe9e4ee2cbe92d75f9ebe9e4597c4daeb72b8426904f89adcf5f49a41041f136b9ecadc08f413e26b73d65a3d04747b5d6e7b357d30cb2f89adcf5f4ea70165f1374adbe99c9a413e26b73d7d25104787c9d6e7afa4d208eafa4b5d6e7acb47a09f136badcf656b8413e3ad75b7d26904487d55aeb73d88268c4f97b5d6e7ac34d189f2f6badbe9e4d12cbe82f95b9ebe934827
  | 6, 15 => 0xd55aeb74282a6904fa4b5d6e7ab74d209f13759ebe9809a413e92d75b68ae534827c4dd6b73d8ca68c4f97b5cf5f4e74d1cdf136b9ec15c09a413e26eb5b843e934827d25aeb73d7d24504f89bad6e92fa4d1b1f556badbe93a9a413daea33d7c2e534827d25aeb73d5a26904f89b5d6e56d147a09ed7519ebe1969a413e26e93d7d3a530827d55aeb73d7d39cb2f9bb5d6e7af25c965f556b9ebe9c0822cbe26d75b9eb2972827c4daeb73d479b0d0fa4b5d6e20fa4d1b1f137dadcf5f4ca413e2ad75b9fbe934827c4daeb74561a68c4f89bacf5f4f270165ed7519ec65f09a313eaad75b9ebe926827cbdae7afa74a6104f6ba8c21f4f84d209f1375adcf5e8cb413e3aeb5b9ebe996827
  | 6, 16 => 0xcbdd6b73d7d32d04faab5cf5f4f270165f136badc293482313e26fb5b9ebe926827c4daeb70568a6904f89b5d6e7a9a31119f496b9ec35f49a413e92d73d7d35534827b5d468af84d208c4f89b5d6e129a31165ed7519ec0df49a413e26b73d8bbe934827d55aeb6fa68a08b2f9ab5d6e7ab74d209f376b9eb81729a413e92d7499ebe934737cbd6e7b1c7d26904e00c4cf5f4ea70165b496eafcf5f49a413e26eb5b9eb0d34627c4d6e7afa4d1e03ef6badd467a9a4113df1375adbe9e4d12cbe3ad75b84a6904627b5d467afa4d208a8f89bad6df4ce4d209f135b9ebe9ce9a3c3e26e93d7d39d34737c4cf5f4e04d208f0f6badd467ab941165ed73d70379729a413e5ed75b7d26904487
  | 6, 17 => 0xb5d6ea33d65a3d04f89adcf63a9a41185f136eadd09f4f2413eaad75b7d33934827c65ae7afa70208b2f89b8d6df4bc4d209f1371adcf656c3413e26b73d7d3a534787c4cf5f4f270268f0f6badd09f4f23f165ed75ba8cf5e4b92cbeaad73d7d30134827c7daeb73d47a08d0f95b5d6df4d84d1b1f556badcf6329a313eaad75b843e934827b5d267afa4d1cce2f9bb5d6da2b94d209f136badcf5726c2cbeaad75ba4be9346c7c4d7e84fa4d208e8f89bacf5f4e94c209ed75b7d361346c35be26e75b7d361346c7b5d6e6afa4d208a2f89b5d6e7b295ca09f136badbe93c9a413e96d75f9ec1534827c4dd5f4e068a6904fa4b5d7e84fa4d209ed75b9abe9789a413e26b6fa68a6904787
  | 6, 18 => 0xc4daebefa68a08b2f6badbe934823f121f276badcf5869a313daeb6fa68b4104597c4daeb7425ca08b2faab5be9c0d14d209f135b9ebe9ce9a3bbe26eb4d9ebe9c0827c65aeb6fa68a08b2f6b9ebe9aad34d209f1375adcf60af2413eaad75ba13e9e4597c4d6df4f268a68f0f6ba8cf5c0b94d209f276b9ebe9809a413e26e35b9ea3d04687ce5aeb73d7d32904f89b5d6e12cb4d209f1375adbe93482243e5ed75b84a6904627c4dd6b7457d32d04f6b9ecd632fa4d1cdf3b75adcf5f4cb413e26df5b9ebe994827c4daeb6fa68a68d0f89bad6e7b2b5ca09ed73d7d3a530823f3e26b7458f268e8627c4dbab73d5ca08b2faab5d6e7ac34d189f13759ebe9ce9a39beaad75b7d3c9a2597
  | 6, 19 => 0x65ed75b9ea3d04687c4daeb73d5d25104f6badd25f49a361aded75b9ecd572822cbe92eb5b9ebe9ba827c4d6e7b134d208f0faab5cf5f4e74d1cdf136badbd1346c343daeb75168ae534827c4dbab73d792e4b2f89bad6e7afa63a09f136b9ecbdf498413daeb7519ebe922827b5d6e11077d26904f89b5cf5f4e03a165ed75f9ecd60a9a413daeb7519ead134827c65ae7afa79380b2f89b5d6e7b1e65965f136badcf574822cbe5ed75b7d2f134827c4df6b73d8ca68c4f899ebe934823c0f5f476badcf5f4ca413eaad73d7d3a530827c4df6b7087d26904f6badd4620fa4d1b1f136badc793462243e26bf3d7d3c9d4597
  | 7, 0 => 0xc4daeb73d7d37504598c4daeb73d7d269041b8c4daeb73d8cbe934628c4daeb73d7c26904688c4dd6b73d8cbe934828c4daeb73d4d23d04688c4d6e7afa4d208f03e8c4d6e7afa7a2690478800626d73d7d3a530827c4daeb73d7d3e194828c4dd6b73d7d26904058c4daeb73d883e9345f800626d75b9ea69045d7c4daeb73d82a69043e800626d6fa7034534827c4daeb73d7d3c9a2598c4df6b73d95be134828c4daeb73d7a26904258c4dae7afa6aa692c828c4daeb73d7d33934828c4dae7b317d38134828c4daeb6fa68a6904738c4daeb73d7d36934828c4d6e7afa4d23d0475800626d75ba13e9e459700626d75b95a3d04047c4daeb73d95b0d3482800626d95b9ebe87c2d7c4daeb73d8f268c4598c4daeb73d5ca69046c8c4daeb73d7d26904278c4daeb73d97be934828
  | 7, 1 => 0x626dd5ba13e934827c4dae7b3394be934828c4daeb73d8f32d34828c4dae7af84d208e662800626b73d8e3e93482700626b6fa4d208f0047c4daeb73d7d26904658c4dd6b73d7d26904428c4daeb73d7d32d0456800626d75b9ec78c42d7c4daeb6fa68a6904198c4daeb73d8aa69045f8c4daeb7097d26904598c4daeb73d7d26904038c4d6e7afa4d2590476800626d75b7d26904487c4daeb73d7d28904598c4daeb73d65ae534828c4dd6b73d943e93482800626d75b82a6904047c4daeb73d7d269045c800626eb5b9ecad1e827c4daeb6fa6ea692c828c4daeb73d7d30d34628c4dd6b73d7d30d34828c4dae7afa703453482800626d75b9ebf50425700626b73d4d208f00f700626d73d7d39d34737c4daeb73d5ca69041b8c4dd67afa4d26104738c4daeb73d7d26904338
  | 7, 2 => 0xc4dd6b7337d269046c8c4dae7b2f8b3e934828c4daeb7458f26904628c4daeb73d5ca6904598c4daeb73d7d32534828c4daeb73d7d3a50458800626b73d7d269043f7c4daeb73d99be92e828c4dae7b167d269046c8c4daeb73d7d269042f8c4daeb73d7d2690407800626eb5b9ec1534827c4dae7b167d269042d8c4daeb7409ebe93482800626d75b84be9343e7c4dae7afa7026930828c4daeb73d7d32904628c4dd2b73d953e934828c4daeb73d4d23504628c4daeb73d7d2913482800626eb5b9ebe99682700626d93d7d2687c007c4dae7b16833e934828c4daeb73d94be91e828c4daeb73d7d26904488c4dae7afa7c269042c8c4daeb73d7d269045d8c4daeb73d7d3e126828c4d6e7afa4d2610477800626d75b9ebe986597c4daeb73d7d26904648c4daeb73d7d269044d8
  | 7, 3 => 0xc4dae993d7d3e134828c4daeb73d7fbe934828c4df6b73d8cbe93482800626d75b7d0f85a047c4dae7afa79a690473800626d75b7d3c8b2047c4dd6b73d7d36134828c4dae7afa7a38134828c4daeb73d99c7934628c4daeb73d5ba693082800626d73d8f268c4007c4dd6b73d8f2690462800626d75b9eae5343e7c4daeb73d7d3750457800626d75b9e8f85a0f7c4d6e7b2b7d2690478800626d75b9ebc8b20f700626d75b84a6904627c4daeb73d7d2690c828c4daeb6fa68a6930828c4daeb73d7d26904398c4daeb73d80be934828c4daeb73f7d26904258c4daeb73d7d2690401800626d75b7d25104047c4dc6b73d4d23d04628c4d6e7afa4d208f00f800626d75b84be9042d7c4daeb73d95a6904378c4daeb73d7d3d1e4598c4daeb73d7d26904028c4daeb73d95be9d2828
  | 7, 4 => 0xc4dd6b6fa4d259046c8c4dd6b73d7d26904698c4daeb73d5ca691e828c4daeb73d7c32d34828c4daeb73d893e934828c4daeb73d65a691e828c4dd6b73d7d269043c800626d75b7d2f13482700626d75b9ebe9b0597c4daeb73d7d2f534828c4daeb73d5cacd34828c4daeb73d7d269041a800626d73d70269040f7c4daeb73d84a6904628c4daeb73d8cbe134628c4dae7afa602691e828c4daeb6fa6eb4534828c4daeb7337d269042a800626eb5b9ebe928827c4dd6b73d7d2690425800626d75b9eae5042d7c4daeb7087d3e13482800626d75b7d269045b7c4daeb73d792e534598c4daeb73d7d2cd34828c4daeb7447d26904608c4dd6b73d92be934828c4dae7b337d269042c8c4dd6b73d7d38134828c4dd6b73d7d26904378c4daeb73d7d26904218c4daeb73d7d26904188
  | 7, 5 => 0xc4daeb73d8b26904628c4daeb6fa6c2692c6c800626d75b68a69040f7c4dae7b167d26904598c4daeb73d7d2f134828c4daeb73d7d26904548c4daeb73d7d3c8b20f8c4daeb73d7d26914828c4daeb73384be934828c4daeb73d7d2691282800626d7097d26904007c4daeb73d82bc90459800626eb5b9ebe87c2d7c4daeb73d7d3290473800626eb5b9ebe9e459700626d75b9ea3d04687c4dae7b337d2690460800626d75b9ecad04357c4daeb73d95a3d046c8c4daeb73d7d3d122828c4dae7b167d26924828c4daeb6fa7a3453482800626d6fa7026904047c4df2b73d7d3cd34828c4dae7afa4d23904738c4daeb73d7d2c134828c4daeb73d7d269040d8c4daeb73d61a691e628c4dae7afa7033134828c4daeb7107d3d1346c800626d75b7d26904517c4daeb73d7c2e534828
  | 7, 6 => 0xc4daeb73d7d2690423800626d75b9ebe8b2157c4daeb73d82a69046c800626d73d410b41e00700626d6fa4d0f808007c4daeb6fa6ea59046c8c4dd6b73d95bd134828c4dd6b7499ebe934828c4dae7afa70269040f8c4dd6b73d7d269045f8c4daeb74999be9346c800626eb3d7d3813482700626d75b9ebd534827c4daeb73d94be92c828c4daeb73d7d35934828c4dae7b0d7d3d13482800626d75b9ec79344c7c4e02b73d94be934828c4daeb73d95be9e459800626e55b9ebe92882700626d73d4d0f81e007c4dd6b73d7d26904158c4daeb6fa68b313482800626b73d7d268f073700626d75b7d3752c827c4daeb7457c26904628c4daeb7157a269046c8c4daeb73d8f2692c628c4daeb7454d23d04628c4daeb73d81be934828c4daeb73d7d2690451800626d73d8cbe934737
  | 7, 7 => 0xc4daeb73d7d2bd34828c4daeb73d7d2690428800626d75b9ea69044f700626d73d7d26904547c4daeb6fa68a69040f800626d75b9eae50459700626eb5b7d34534827c4daeb7097d2692c828c4daeb6fa7a3753482800626d73d8b3e9042d7c4daeb73d8f268c45f8c4d6e7afa4d208f0618c4dd6b73d95be92c82800626d6fa410b40800700626eb5b4d2081e047c4dae7b2b7d38134828c4daeb73d7d2690434800626d75f9ec1534827c4daeb73d7d26904678c4dd6b73d7c2690462800626d75b7dbe9042d7c4d6e7afa4d208f06c8c4daeb73d8f268e6628c4dd6b73d4d23d04628c4daeb73d5ca6904628c4daeb73d99ae534828c4d6e7afa4d208f02d800626d73d5ca6904007c4daeb73d913e934828c4daeb7439ebe93482800626d73d8b3e9343e7c4daeb73d903e934828
  | 7, 8 => 0x626d75b9ebc972597c4daeb7097d26920828c4dae7afa702d934828c4d6e7b1e7d26904788c4daebf3d82be934828c4daeb73d4d25104628c4daeb73d7d269042b8c4daeb73d7d26904388c4daeb73d7d26904248c4daeb73d5ca692c828c4dae7afa7c3a534828c4daeb73d7d26904268c4daeb7097d26904738c4daeb73d8f26904258c4daeb73d7d251046c800626eb3d7d2085a007c4dd6b73d792e534828c4daeb73d7d269044e8c4dd6b73d7d34534828c4dceb73d7d36134828c4daeb7499ebe934698c4daeb73d95bcd34828c4daeb73d7d3d534828c4daeb72b7d34534828c4dd6b73d7d269043a8c4daeb73d7d268d8688c4daeb73d702e53482800626b73d7d3c934787c4daeb73d7d2690414800626eb3d7d2687c00700626cb3d7d2690478700626d73d8b26904627
  | 7, 9 => 0xc4dd6b73d95be9e4828c4daeb73d92be91a828c4dbab73d7d3c90459800626d75b7d26904197c4dd6b73d7d32d0462800626d73d702e534827c4dd6b73d94be934828c4daeb73d7d26904668c4daeb73e9ebe934828c4daeb73d86be934828c4daeb73d7d35534828c4daeb73d5ca690473800626d75f9ebe9e4597c4daeb73d7d28d34828c4daeb73d7d26904178c4dae7b3395be134828c4dae7b338b3e934828c4daeb72b7a269046c8c4dae7afa4d25504738c4daeb73d7d269044f8c4dd6b73d7d3cd3482800626d75b9eb2d1e827c4daeb73d7d3c8d8598c4daeb73d7d2e50459800626d75b9ecad1e3e7c4daeb73d7d32d04598c4daeb74e9ebcd34828c4daeb73d94be9e4828c4daeb73d7d3a504598c4dceb6fa4d259046c8c4daeb73d7d2a534828c4daeb6fa4d208c4488
  | 7, 10 => 0x626d75b9ec15042d7c4dae7afa74a610473800626d75b68ae534827c4dd6b73d7d28934828c4daeb73d8cbe93460800626b73d7d268f03e7c4daeb7427d3c904598c4daeb73d7d3c97259800626d75b9ebe922827c4daeb73d7d26904198c4dd67b337d3e134828c4daeb73d883d134628c4dd6b6fa7a269046c800626d95b9ea687c0f700626d75b9ead134827c4dae9d3d99be134828c4dae7b337d3a53482800626d75b9ec15343e7c4daeb73d7a2690468800626d75b883e9346c7c4dd6b73d7d37534828c4df6b73d7c26904628c4daeb73d7d3053482800626d75b7d269040b7c4daeb73d8f26930628c4dae7afa70269046c8c4daeb6fa5e2691e828c4daeb73d95b0d1e828c4daeb7097d269040b8c4dae7afa70269042d8c4daeb73d7d26904128c4daeb73d923e934828
  | 7, 11 => 0xc4d6e7afa7c26904788c4daeb73d7d2b91e828c4daeb7097d26930828c4dae7afa702e534828c4d6e7afa4d23d0478800626d73d86be93482700626d73d7d35534827c4dd6b73d7d2690440800626d73d7d26904177c4dae7afa74b8134828c4d6e7afa7c26904798c4daeb73d7f3e93482800626d7499ebe934737c4daeb7457d26904568c4dd6b73d95be930828c4dae7b167d2692c82800626dd5f9ebe934827c4daeb73d7c2690425800626b73d7d208f02d7c4dae7b197d3e134738c4daeb73d7d32934828c4daeb6fa68a69046c8c4daeb73d94be91c828c4daeb73d7d269043b800626d95b7d2687c047c4daeb73d7d32d1e828c4daeb6fa68a69042d8c4daeb73d7d269040b8c4dd6b73d90be934828c4daeb73d7d26904208c4daeb73d7d2ad3482800626d75b9eadd34827
  | 7, 12 => 0xc4dd6b73d7d269044c800626d75b4ea69040f7c4daeb73d7d28134828c4daeb6fa68ae53482800626d75b8f268c4047c4df6b73d7d3cd34828c4daeb73d7d32904608c4daeb73d7d2d134828c4daeb73d7d3dd34828c4dae7b2b7c26904738c4daeb73d7d26904088c4dae7b167d2690473800626d75b9ebe9e4557c4dae7afa4c208e6598c4daeb73d7d31134828c4daeb6fa79a69046c8c4dd6b73d7d269042c800626d75fa13e93482700626d75b9ebe9283e7c4dd6b73d7d26904118c4daeb73d8226904738c4daeb7457d26904608c4daeb6fa7a269042a800626d75b9ebe904287c4daeb6fa5127534828c4daeb73d7d28534828c4daeb73d99cad1e82800626d73d95a3d04007c4daeb73d7d36d34828c4daeb73d7d2a934828c4daeb7457d269044c8c4daeb73d68ae534828
  | 7, 13 => 0xc4d6e7afa4d208f0628c4daeb73d81269046c8c4d6e7b337d26904788c4daeb73d99bd534828c4daeb73d7d36534828c4daeb72e7d34534828006267afa4d208f0007c4dd67afa7c26904738c4daeb73d7d26904438c4daeb73d8f268c44c8c4df6b73d7d2691c828c4d6e7b1d7d26904788c4daeb73d933e934828c4daeb73d99c1534828c4daeb73d7d269041e800626d73d82a6904007c4daeb73d7d2b134828c4daeb73d7d2c93482800626d75b9ea5104627c4df6b73d94be934828c4dd6b73d7d26904608c4daeb73d8f268c4568c4daeb73d7d269045e8c4dfeb73d943e934828c4dae7afa7026904598c4daeb6fa6726930828c4daeb73d5ca6930828c4daeb73d7d26908828c4daeb73d7d31534828c4daeb73d7d269046d800626d75ba2c7934627c4daeb73d7d2dd34828
  | 7, 14 => 0xc4dae7afa702691e828c4daeb73d7d26d34828c4daeb73d95a3d0473800626eb5b9ebe9ba827c4dae7afa73a693073800626d75b4d0f81e047c4daeb73d7d26906828c4daeb73d7d2e134828c4daeb73d7d2690422800626d73d7d381042d7c4dd6b73d7d26904688c4dae7afa7938134598c4daeb73d7d32134828c4daeb73d7a2e534828c4daeb73d7a32d34828c4daeb73d7d26916828c4daeb73d7d29934828c4dd6b73d7d26904138c4dd6b74c9ebe934828c4df67b337d3e134828c4daeb73d7d33d34828c4daeb73d7d3e1e459800626d73d7d381343e7c4dae7b33943e934828c4daeb7217d269046c8c4daeb6fa68a6904598c4daeb73d8f268c4608c4daeb73d7d269040c800626eb5b9ec7934627c4db2b73d7d2b934828c4dae66fa7c269046c8c4d6e7afa4d208f0708
  | 7, 15 => 0xc4daeb73d7d2a134828c4dae7b167d2693082800626d75b9ebe994827c4df6b73d7d2690411800626d75b7d345042d7c4daeb7467d26904688c4dae7b1b7c26904738c4daeb6fa7934534598c4daeb73d7d38104598c4dae7afa7c26904698c4daeb73d7d2b92c828c4dd67b337d26904738c4dd6b73d7d375046c800626d75b5ca6904047c4d6e7afa4d2590478800626d75b9ec15e459700626eb5b84be934827c4ddab73d7d2b934828c4dd6b73d7d269042a800626d75b410b41e047c4daeb73d7d29534828c4daeb73d8da6904608c4daeb73d7d26904168c4daeb73d7d269040a800626d75b7d345343e7c4daeb73d7d2d534828c4daeb73d99be928828c4daeb73d7d269044a8c4daeb73d7d3313482800626d73d7d25104007c4dd2b73d7d39d34828c4dae7afa7c38134828
  | 7, 16 => 0xc4daeb73d95bc91e82800626eb5b9eae534827c4dae7afa74a6930828c4daeb73d65a3d04628c4df6b73d7d26904608c4daeb73d7d27d34828c4daeb73d7d269041c8c4daeb73d7d269041d8c4d6e7afa4d208f073800626eb5b9ea085a0f7c4dd6b73d7a2690462800626eb5b7d2687c047c4dd6b73d84be93482800626d75b9ec4134627c4daeb73d82a6904738c4daeb73d873e93482800626d75b9ebe904317c4daeb6fa4b208d8598c4daeb6fa7c3453482800626d73d7d0f85a007c4daeb73d7d3c8c4598c4daeb73d99be9e459800626eb5b9ea687c0f7c4daeb74b9ebe934828c4daeb6fa68a691e82800626d73d7d3c8b2007c4dd6b73d7d3c90459800626d75b9ebe92e82700626d73d7d269045a7c4daeb6fa68acd34828c4daeb73d7d26904418c4dd6b73d7d26910828
  | 7, 17 => 0xc4daeb73d8f268c42d800626d75b7d27534827c4daeb73d7d30134828c4daeb73d7d2b53482800626d69a4103c08007c4daeb6fa4d255046c800626d75b9ebe9ce59700626d73d7d38104597c4daeb73d92be91e828c4dd6b73d95be134828c4daeb7457d32d34828c4dd6b73d8b3e934828c4daeb73d95ae534828c4daeb73d82be9e459800626d75b9ebe926827c4daeb6fa4d235046c8c4d6e7afa4d208f03f800626dd5b9ec153482700626d73d7d269040a7c4daeb73d7d269040e8c4daeb73d8fbe934828c4daeb73d7d3c9c0598c4dd6b73d7d269041f800626d75b7d361346c7c4df67afa7c2690473800626eb5b7d2085a047c4dae7afa7026904628c4dae7b287d26904738c4dae7b337d38134828c4dd6b73d7d39d34828c4daeb73d5ca69040f8c4daeb73d95c4134828
  | 7, 18 => 0xc4dae933d99be934738c4dae7afa702692c82800626d73d7e3e9042d700626d75b7d26904637c4daeb73d7d2690a828c4daeb73d7d27534828c4dd6b73d7d2e53482800626d75b7d34504597c4dae66fa4d208e66c8c4dd6b73d7d32d34828c4daeb7419ebe934828c4daeb6fa4d20898488c4dd6b73d7d3a534828c4dd67afa7938134828c4daeb73d91be934828c4d6e7afa792690478800626e35b9ecad1e82700626d7167d26904047c4dc6b73d7d30d34828c4dae7b167d269040a8c4daeb73d79a6904628c4daeb73d47a08c4598c4db2b73d803e934828c4daeb73d883e93462800626d75ba141534827c4daeb73d82bc934828c4dd6b73d883e934828c4daeb6fa68a6904628c4daeb7337d34534828c4daeb73d7d2510473800626d6fa68a6904007c4daeb73d8f268d8628
  | 7, 19 => 0x626d75b9ea69041b700626d73d7d3013482700626d75b9ec6534627c4dd6b7457d26904628c4dae7b337c2690462800626d75b843e93482700626d75ba4be9346c7c4daeb6f44d208d862800626eb3d8b3e934827c4dbeb73d7d26904608c4dd6b6fa7934534828c4daeb73d7d34504598c4daeb73d7d29d34828c4daeb73d7d3c93468800626eafa4d20808007c4daeb7097d269046c8c4daeb73d8f32d34628c4daeb73d5cad934828c4daeb7097d269042d8c4daeb73d7d26904098c4dd6b73d7d2b934828c4dae7b117d269046c800626d73d7d3c9c0597c4dbab73d82be934828c4daeb6fa7034534828c4daeb73d7d2d934828c4daeb709833e934828c4daeb73d7d3c8e6598c4daeb73d4d23904628c4daeb73d7d31d3482800626eb3d4d2081e007c4daeb72c84be934828
  | 7, 20 => 0xc4daeb73d7d26904068c4daeb73d5ca69042d8c4d6e7afa4d208f06a8c4daeb73d843e934828c4daeb73d95c6534828c4daebf3d7d3c904598c4daeb7337d3753482800626d75b9eb0d3462700626d75b7d3c9a2597c4daeb73d7d26904458c4daeb74c9ebe92a828c4daeb73d7d26904298c4dae7afa702690417800626d75b7d33934827c4daeb73d833e934828c4daeb74282be934828c4daeb73d7d2b93082800626dd5b9ebe9e4597c4daeb73d5a2692c828c4daeb73d963e934828c4d6e7afa4d26104788c4dceb73d93be934828c4dd27afa4d26104738c4dae7afa7026904738c4daeb6fa68a692c828c4daeb73d95a3d043e8
  | 8, 0 => 0xc4daeb73d7d3e134823048031375adcf5f4f84d20a00189bad6e7afa4d23d05000c4daeb73d7d2e53482800626d75b9ebe9969a414003136badcf5f4e94d20a00189b5cf5f4f27026905000c4daeb73d95be9343e8c4daeb73d7d26904621f4e26d75b9eccdf49a410fa40189b5d6e7afa410b41f000c4dae7afa4d2087c008c4daeb73d7d3d13482314803136b9ebe9e89a410023136badcf5f4f24d208e720000626eb5b9ebe9042d7c4daeb73d953e93498414803136badcf620fa4d20a3136badcf600fa4d2087d200c4daeb73d7d2687c0f8000031375adcf5f49a1f3e26d75b9ebe9f09a410467136badcf5f49a411b05b389b5d6e7afa4d2085a1f900626d75b9ecadf09a414003136badcf62cfa4d20a00189b5d6e7b2b4d23d05000c4daeb73d7d2610459800626d75b7d3e13482024003136badbe9348f410123136badcf656fa4d208b3200c4daeb73d7d2085a2c8
  | 8, 1 => 0x626d73d95be93482004626d75b9ebe9e89a411ce40189b5d6e7afa4d2080b000c4daebf3d7d26904598c4daeb73d99be9348207c803136badcf534964103e00189b5cf5f49a4103c01189b5d6e7afa4d208c460900626eb5b9ebe934823140031375adcf666fa4d20a00000c4dd67afa4d20800f89b5d6e7afa4d208d859900626d75b9ebe93494414003136badcf5f482168aa3136badcf5f4f268a6905389b5d6e7afa4d208c44c9c4daeb73d7d2692c821f4e26d75b9ebe934823115a7136badcf63cfa4d208d9200c4daeb7457d26904628c4daeb73d8f3e9348216c803136badcf5f49a4620a00000c4dae7b167d26904e00c4daeb6fa7934534828c4daeb73d92be9e89a414803136badbe934823101200000c4dadf49a4101000e00c4daeb73d7d2b93482800626d75b9ecadf48216c003136badcf534823103e00189b5d6e7b334d2081f00000626d73d4d2081e007
  | 8, 2 => 0x626d95b9ebe934821f4626d75b9ebe934823610a40189b5d6e7afa4d208af189b5d6e7afa4d259040f9c4daeb73d7d3e13482364803136badcf5f49a410d63136badcf5f49a47a08d9389b5d6e7b1e7d26904599c4daeb73d7d3e1348216c8031375adcf5f49a4b20a3136badd3a7b337d26905200c4daeb73d7d2690442800626d75b7d2690473024003136badcf5f482360b600189b5d6e7afa410b43f000c4df6b73d7d3e13482800626d75b9eca1f49a4140000189b5d6e7b2b47a09f136badcf666fa4d25505200c4daeb73d7d30d34828c4daeb73d7d2690473204803136badcf534823983e00189b5cf5f49a4c208e7000c4daeb73d7d268d83e8c4daeb73d7d3c93498414e26d75ba64f666fa4d20a40189b5d6e7afa4d0f85b189b5d6e7afa7a269045f900626d75b9ebe9e49a2cc003136badcf632fa4d20a3136badcf6672b7d26905389b5d6e7afa4d208e63e9
  | 8, 3 => 0x626e95b9ebe93498414003136badcf5f4e04d20a00189b5d6e7afa4d2086f000c4daeb73d7d36134828c4daeb73d7d26930821f4803136badcf63c9a4118a3136badcf5f4f44d26105200c4daeb73d7d231042d8c4daeb73d7d269046c314803136badcf5f49a2c8fa00189b5cf5f49a411b001189b5d6e7afa4d208c42d9c4daeb73d99be9348216ce26d75b9ebe9e8f34d20a40189b5cf5f49a410b401189b5d6e7b2b7d2690473900626d75b7d3c93482024003136badcf63cfa410b63136badcf5f49a411ccb1200c4daeb73d7d2690455800626d75b9ebe95c9a1f4626d75b9ebe934823983e40189b5d6e7af24d2081f000c4daeb7337d269046c800003135b9ebe934823c3803136badcf63cfa4d0fa3136badcf5f49a411ccc1200c4dd6b73d7d26904738c4daeb73d7d269046c2bc8000189b5d6e7b054d209f136badcf656fa4d25905389b5d6e7afa7a3c934829
  | 8, 4 => 0x626d75b9ec1534822cc003136badcf534821f03e00189b9d6e7afa4d25905000c4daeb73d7d2690415800626d75b9ebd1348207c003136badcf5f4f84d0fa00189b5d6e7aa24d2081f000c4daeb73d7d2691e3e8c4daeb73d99c79f49a414803136b9ec79f49a410023136badcf5f4f44d2087d389b5d6e7afa4d208d869900003136badcf5f43e16be26d75b9ecadf4f24d20a40000c4daeb73d7d3c8b2f89b5d6e7afa65a690462900626d75b7d2693082024626d75b9ebe934821689640189b5d6e7afa4d20861189b5d6e7afa79269040f900626d75b7d2692c82364003136badcf5f49a411a63136badcf5f4f84d208b3200c4dd6b73d7d3c93482800626d75b9ebe934821e4003136badcf534984103e00000c4daeb73d7d25104e00c4daeb73d7d2690425800626d75b9ebe9045916c003136badcf5f49a410da3136badcf64efa4d25905200c4daeb73d92be934828
  | 8, 5 => 0xc4daeb73d7d269043e07c803136badcf5f49a310fa00189b5d6e7b337d2687d00000626d73d7d2687c00700626eb5b9ebe934821f40031375adcf5f4f44d20a3136badcf63cfa4d25905200c4daeb73d803e9343e800003136badbe9a29a413e26d75b9ebe934823617e40000c4daeb69a4103c08e00c4daeb73d7c26904628c4daeb73d95be93498414803136badcf5348f4118a3136badcf5f4f84d23d05389b5d6e7afa4d208e66c9c4daeb73d7d26904622cce26d75b9ebe9869a47a0a7136badcf666fa4d208b3389b5d6e7b1b7d2690473900626d73d7d2690459004626d75b9ebe93482398b640189b5d6e7b2b7a26905000c4daeb7499ebe93482800626d75b7d269043e024003136badcf5f49a4117e00189b5d6e7afa7c2085b189b5d6e7afa4d261040f900626d75b9ebe91e8216c0000189b5cf5f4e04d209f136badcf632fa7c26905200c4dd6b73d7d26930828
  | 8, 6 => 0x626d75b9eca5f49a414003136badcf5f49a4b0fa3136badcf5f49a411ccb3200c4daeb73d7d2085a25800626d75b95be93482024003136badcf5f4f34d20a00189b5d6e7afa47a08b3000c4daeb73d7d2687c3c800626d75b9ebe9343e1b4003136badbe934820781200189b5d6e7afa4d0f86f189b5d6e7afa7a2691a829c4daeb73d7d3e134823148000189bad6df49a41011f136badcf5f49a47a08c5389b5d6e7b337d2691e829c4daeb73d7d3d1348209ce26d75b9ec79f49a411ce40189b5cf5f49a47a0801189b5d6e7afa79269046c9c4daeb73d7d3c9348216ce26d75b9ecadf49a410fa40189b5d6e7afa411885b000c4daeb73d99be9042d800003136b9ebe9042d003803136badcf5e4b94d20a00000c4dd6b73d4d2081ee00c4daeb73d7d34534828c4daeb73d7d3a5348239ce26d75b9ec15f49a411667136badcf666fa4d2080b200c4daeb73d7d269043a8
  | 8, 7 => 0xc4daeb73d99be9348234c803136badcf534823603e00189b5d6e7a9a410b41f189b5d6e7b1e7d26930829c4daeb73d7d269046c1f4803136badcf5f49a411023136badcf5f49a47a08e7389b5d6e7afa4d2087c2d900626d75ba13e934822cc626d75b9ebe9e89a410b67136badcf5f4f24d208b3200c4daeb73d7d208e62d800626d75b9ec85f49a414626d75b9ebe9ba9a411b27136badcf62afa4d208d9200c4daeb73d7d2893482800626d75b9ea69108207c003136b9eccdf4f84d20a00189b5d6df4f44d208d9189b5d6e7b337d2690462900626d75b9ebe934731f4003136b9ebe934823100200189bad6e7b2b7d26905000c4dbab73d7d26904598c4daeb73d7d3e13496414803136badcf5f4dd4d20a00189b5d6e7afa4b2085b189b5d6e7afa792e534829c4daeb73d7d26930823648031375adcf5f49a4103e00189b5d6e7afa4d23905189b5d6e7afa73a6930829
  | 8, 8 => 0x626d75ba64f5f49a414003136badcf5f49a4c0fa3136badcf5f49a411b01f20000626d75b9ec7934627c4daeb7499eccdf49a414e26d75b9ebe934821683e40189bad6e7afa4d208d9189b5d6e7afa4d208c45f900626eb5b9ebe9348216c626d75b9ebe95c9a410fa40189b5d6e7afa4d208b1000c4dae7afa7c26904738c4daeb73d7d2690473314e26d75b9ebe9f0f24d20a7136badcf5f4f24d23d05389b5d6e7afa6c2692c82900626d75b9ebe93482304003136badcf5f4964116600189b5d6e7afa792085b000c4daeb73d7d269044c8c4daeb73d7d269042d164803136badcf5f49a1f0ea00189b5d6e7afa792687d189b5d6e7afa4d2590462900626d75b7d269042d024626d75b9ec41f4f44d20a40189b5cf5f49a4b20801000c4daeb73d7ebe9042d800626d75b9ebe934822b40000189b656e7afa4d0f9c0189b5d6e7afa4d20859000c4daeb73d7d26904118
  | 8, 9 => 0x3136badcf5343e07b803136badcf5f4f4410b600189b5d6e7afa79208b3189b5d6e7afa4d2085a2a900626d75b9ebe934884140031375adcf63cfa4d20a3136badcf5f4f84d23905200c4dae7b337d2690473800626d75b9ebe9e89a1f4003136badbe934822c81200000c4daeb7097d26904f89b5d6e7afa7926904629c4daeb73d99be9e49a414e26d75b9ebe93496411ce40189b5cf5f4f24d20801000c4daeb73d7d269042e800626d75b9ebe93482154626d75b9eca5f4f84d20a7136badcf5f49a411ccd3200c4daeb73d4d208b20f800626e35b9ebe9348f414626d75b9ebe9f0f34d20a40189b5d6e7afa4d208d1000c4daeb73d7d2692a828c4daeb73d95be93482364803136badcf5f498410b600189b5d6e3cfa4d20809189b5d6e7afa4d208b23e9c4daeb73d7d3d134822cce26d75b9ecadf49a410b640189b5d6e7afa4d23505000c4daeb73d7d26904138
  | 8, 10 => 0x189b5d6e7afa792692c82900626d75b9ebe934820fc0000189b5d6df48216811c0189b5d6e7af84d2081f000c4daeb73d7d39d3482800626d75b9ea691e8207c626d75b9ebe934984118a7136badcf5f49a411641f20000626d75b9eae534827c4daeb73d99be9e69a4148031375adcf5f49a4116600000c4daeb73d410b41ee00c4daeb73d7a2690462800003136badbe9343e023e26d75b9ebe9f09a410fa7136badcf5f4f27026905389b5d6e7afa4d23d043e9c4daeb73d7d3e1e89a414e26d75b9ebe9e89a47a0a40189b5d6e7b097d26905000c4daeb73d7d2087c2d8
  | 9, 0 => 0xc4daeb73d7d269046c8c4daeb73d7d269042d8c4daeb73d95be934828c4daeb73d7d269040f800626eb5b9ebe93482700626d75b7d2690404700626d75b9ea69040f7c4daeb73d7d269043e8c4daeb73d7d3d134828c4daeb73d7d26930828c4daeb73d7d3c934828c4daeb73d7d26904738c4daeb73d7d2692c828c4daeb73d7d26904628c4daeb73d99be93482800626d73d7d26904007c4daeb73d7d3e134828c4daeb73d7d2691e82800626d75b9ebe9042d700626d75b9ebe9343e7c4daeb73d7d26904598c4daeb73d8f3e934828
  | 10, 0 => 0x626d75b9ebe934827
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xd3119c30aa86dfc09d74cf7e44ab711e0a7eaac3
  | 4, 0 => 0xff684d4dff0e95b4fa356f36f8d39012f56b0d8af44274a6f408aa50f3bf80dbe27dec1ae055dfd9dd505915dbdfb399d95c6e97d85b59cfd815deafd4cbd682cb6abc95cb56bbc8c9080744c7d632dfb4220f2eaf495ea7a64e2fb8a196fbe39f37b98098be0cd494e04d509475cf528bf4e0088a2111348324c56e7c937e9f6ffe0a406c0e57af6aa07d2f5f05773055125d354f0b58bc4abd255f46a1d17f468138eb424fe70f38751d62353a84c032e63d572bebe4d52b0d42fb25c9750323a1c1271b88d051132a05e50973c308
  | 5, 0 => 0x2df9aa962da261b72cab13772c8de65a2c0e32612b654d762a6e416f29d2a8fe285a681e27f72eab279c037e2783883025161316250389cc24f19b8724717c64235e6d392335bd77230c7d652194234b20df9f7520632a541e82a6211e3b44001e1def0d1da9c4681c3bed5f1b565b521b209ea41afd31b2187af04c1863d0d41800b0c71751a32b163a09161638000a1605f2bb142238bd13f6920b11b5836311903b21118ce24c1175038010957e520f9db8960f7e329f0e5f1a210d397c930b658dfd0b41038b0a87bc830a6558c009443e7f09229dbb08f0906c08e2df9808641df904a02e52032ed9a8023321d7021c692601a3b47000cc2493002c0cee
  | 5, 1 => 0x5751a5d75750d7de55f13e5455b081055486d40f54722cc95404af8f52e0f57c5286763251c40142515ddd4e512412f85092740a4ff486a84ff0b45a4ef68b134ecc6b1d4dba7e5b4bd055854b98eea04b2eaf1b4b0921c14acf576b4aafb36b4aa42ec24a801ca24a7f2ee3481a8e8047e0961a470f3055467476f2465d6fe9463f714841e128c44171f3874150d9274019b0153fb4ae0f3ee84e1f3dd36e443d957d103d6aba533d05c8fc3ccded693cb743163ba4b47039c075c639a309ab3999535938fb1c413783a3be3666d6c53582bc083576c27735688c913521a47a3507fd6432fbd75e310fab0c308daae43033ac38300953942f6dbfd52e58bd0c
  | 5, 2 => 0x8f83cf228f42125c8f40243c8f1a3daf8eb31b938eaabe418b5c45a5898be570893f6eef89006d9988768fef87b9ca9085b9e42a846630a383133fab81eaa6c7818a9fb481786a64812483f280d36826803c24897fdb573b7fc22a857e96a7507dfcec437b37511d7aa5960c7a4edee379b4a050766e348175fe3a87759f5adb74c19c9b73cbe0347331317a730f53a9729854b671a7ec13711b40dd707579c86ea534fd6e8e73196cec26a56cbd942769afe9ea69a36c8268dcc2766852790966c0dc7b66038bf064c25b906487b87662c5e35461878f185ff657cb5f78dba05df02f1c5dac7cfc5d6f06c05d4cdb565d0616a95cc92ba85a0b2f0d57ee8ce7
  | 5, 3 => 0xc0d3380fc028814dc00fd6d0c004322bbfd81ff9bcd1f7c6bc7498e7bc52c605bc2f31f1b94c1231b933e17cb8c1a9c1b851c55cb7840df7b771ebe6b5ce85a3b58dc854b2122db8b1b95c7eb197bc31b15558abb0cb06c0afd1cdf7af8d7c38af3d63b6ada1fddcac26c164abd4450fab59dac2a9275f20a910483ca88d715da87d5da9a6421090a58bee72a54874a0a424c86ea3e96b3fa3bcea80a28b812fa27819e9a196c93fa04fb7f69fd30d289fce4adf9eb322199e8215c39cf7d4ba9c3f52519bc020909ac0ea8a9833125196fa521b96898c8c95fc7eba95696f359506c782947b9255938cf04592b8b633925265a39235da489102a59190232fba
  | 5, 4 => 0xefc09540ee9accd2ee61492aed1d562fed1a447eecfbc4c1ec9bde89e9a1939be8c63253e7c77593e73c79dce6e8e6bde6512a28e6265826e5f7c5a8e5d90266e5167826e4ed1367e4d043d9e3e60549e357dc4ae32ebefee2a9b6a5e1856a83e17ef530e110c539e0727208ddec824add806933dd254a2fdc0ee246dbf18d53db140d8ddae011cddac1c099d986ccd2d930894cd8a07c95d8817631d828e074d803ab45d5c83080d59fa387d24f9174d1e7fe20d0d71ffbd02d4883ce827c4ccdebda84cb35134eca3090d7c8ccf08dc8cafe87c8b2ce31c88a4138c76603d9c6cf62d8c5be84b3c5a25ef9c4e33668c2a32aa3c29ba22dc1730949c1393ef3
  | 5, 5 => 0xfe53ead8fc281e75fb68aecef9c4bbe2f92668b1f8f39a15f5c398f6f4dc7814f3fe490cf319f086f2f416f8f2db9baa
  | 6, 0 => 0x1a7a2e2019b4aeb019b3bc5c1911da3818697a261852554317f7f67a17cde1b516136db215eae283154ce26813c77bdb139d78a812d0671a1232d75211f20fa411747412111585860fd712b60f9f0bfe0eccd2a00e778da50e4f24cf0d3616750c530a190ba087d10b6b92440af93cb50ada4f3d0a4c9eb90a455e930a37261609cdac600932253e08cf9a9707e0763d074ed50a071b9cac0680edf20662c161065f098b0635360c05fbe97e05c3f86405b40bc0058fcd74057c5163056a2ced054dbee505447e9004f7a88b04c56fd30466afa4045d0c4f0438f2d003fa692802dc739902ca7fe501a462fa0123cfa800d1b9d200b4cd36008daac90007d0ef
  | 6, 1 => 0x374d0016371683df36d714bc354b7fc035286b2634504b4e342d89c9341c0ace33bc03d73328daab324f5c8730bbfb04307f375430227c342fdc617b2f9d43f62f84c8a82f5ed3622f2aaee42e1109b72db78b602d8ec1212c32709e2c2788a32b65f30a2b5b5f962b4693542ab1dd4c2a407c8a29ba3ac429add79e29a11ea628731bb2286eed0a283cdfbb2798a888273a2ccb2641d8f925e9b6be25d9f9fb25d72405253c658b25194015246bac6a2424690922d38b9a22a5e5e421ba404d21ae7a26210768f71facf9d01faa088b1f52e3a31de4c27c1da559c01d71627e1d68f88c1d277ead1ce595c41c4b1aa51c25aec11b627e541abe88bd1a83f644
  | 6, 2 => 0x4d9c313d4d017edf4c80f3674c2f07b94bf762c64bd040594b8ef2234b07096f4ada63e54a9523394a245f774a0cd7f749ba90be49a921574967873d4864f2db481da6f647e06d7a47b272424770e04a471883b2460c5d934574c2e1454cde8e4423076b43abb9bc4299bcda4281418c41daee7941b789de40dc2e33405799c23f4c8e803f2401873eeadf3a3ed7da2a3ec3bccd3e6f8a413dffc4283debed113dd89f5e3c9be74d3c8862c33c7995fd3c596da83c5845023c34ffcf3be118f33b883cae3b0390ce3afddb983afd17d63a14f1aa39cdfc0239b1a6833944d2de3935627c390d37253891fa68381157f8380cc99837fdab4d37d2ff4237cfde19
  | 6, 3 => 0x675292e566dba8c266988f1a668cf48d663f94076600207a65ce785565bcc3b064f9613b63b404cd6327342f62b47800621b515e61b6bb0e618d8c58615b2945612d781360ff6f3660d44ef75f939e285f5e4a645e3c80b15dfa1b2d5d82a70c5d592de25d2c7c6f5d0f88b35ceaea775cb709a25c8ebedb5c1f4ad85b93801e5b3355615aed196b5adf838c5abb227f5a4551fa5a41305b59f19c99599e7db958b04024581f2ad25790547256bcf70055eab3ee5563319f552c6a3054e2f0c354d77e4354bf5caf5420f4875289a564522bdada52100a5751fce85750bcfc434f9d768c4f55e68c4e9d0af74e5eb0614df990ba4dd954444dd1fd0d4da36a8f
  | 6, 4 => 0x7ef481277eb4c47d7e6dd01d7ddbabf27d46e9907d401d007d1a01fb7cc2dd137c8c60f27c7630077c2b7a7d7bfc15c77b3c0e2579d821a679c7362379a5673d79a0eff77995a831799507fe7958dc6c7942e599790bbe8a79029cc678e0182478b66d7077df43b2769df526769dd00c767cad0875b5034774fcd0547440ccff742c1f4c7414a162740ad21773f936e973be7c18736d341a72447b85722d44cb71b12a62708905076f3d03a96f0f9af16ed59a366e585b3e6e49e0076e2fce456e0981e46d059a7a6cec14d26c83ca636a5f94956a1045db69e42db369d67bf969848db56955fb3768ff9ce368bd7341684ca7fe684517b768282b5467577a4c
  | 6, 5 => 0x9b70786b9b6fbd989b5c38c49aa80d009a61ffbc99dcc3db99d2509c98faf99c98e9e9c498b26fe397b8976597219ff396b45c0b96a55bec957cc30894b8493393ff4b4593a72dbf9397c44d93275cbf92dea2f092d5adae92709927919bf9ab913668c39107407790fbe415907352a0900caee58fbf55f78f2c8bae8efd91238eaa447a8e9a71168d5335328cae5ad08c98f0c08c8e73ca8a0be4e189978213883e65658826a29b873cb2e0872af7908669acfe864f6925862e4b088600f098856314eb84ada346849b45f984499aa684467bc4836683a682d2e56b81ff4e4c8167e3ad812586dc803112ff7fd8b3897fbc5e0a7fad3d357f8a50bb7f2313a5
  | 6, 6 => 0xb58f2442b5613c90b55c3dfcb49c7a6cb47377b5b45316d1b4047aa2b266ecb3b24777b3b2336809b1a5e24bb1822997b1131eebb10b1b0ab096dae4af6e4200af3477aaaec82ac8aec613dbae961d79ae5498b3ae1d3fb7adf70d90ac25e348aaa52e9aaa71784fa9b0d4efa96d2479a80e5d5da8051ca9a758c0d7a6f14097a6078024a5e0cb73a5c6c7eba5c60645a5b9a906a5280a4da52366b9a522fadca4c17e52a475a60ba44307eba3f0f60da389010ba344d3c6a31db159a2f910f1a1f3e2b1a1e0dbb0a10801bea0ea8a04a06c694da0640abc9f37d5839ec99be79ea81fee9e28047b9e1c7a039e0c70189cd3eb419cbc87f09c93faf79be3a3a7
  | 6, 7 => 0xce89b305cdeb6626ccc5af93cc4a4154cc496b8ccc38f6abcc33ee18cb20d2a8cb0bed18cae70852ca3b005cc99fd5cac97ab5cbc8f30392c8c3d6f6c87d9ff6c85c978bc858b6e0c80572a3c7c17baec6f1b0e2c68a74a9c65b094ec5bf27fbc5a97f97c5636597c51e1118c4d83dc1c462f747c3f57834c396b9ebc3311234c2b1547bc1f69ba1c1c46938c17d2f79c148f469c04c1fb3c014fee0bfa62c5dbf925393bf759c54bf3b91b3bf3b2db1be2e3b49bda63dd4bd79c1e0bd0a34b0bc895e5ebc8945b0bc1e5e92bb16e0c0baf2a07cba0b0171b97be53fb9571315b8b1e28fb87ae913b7cbbc13b79c3839b77f61a0b6ae06e8b68579efb59582f2
  | 6, 8 => 0xe786b5d1e778c106e7546c07e6b25328e5268aa7e4b2d775e41547ade3815a12e3444320e316ebbee3104760e2643583e23943f2e207bd94e1e7f17ce0bf5898e0bcbe98e09e7d92e089c56ce0858e42e038d1d2e01587efdfda9ac1dfa3d352df6f47bcdec4a6cede544b4cddde6c1ddda92c49dd9cda25dd2c577add1c6f3cdb157d35db01eb87d9cb62f6d9b11d78d9089318d6e7940dd67084a5d641f227d625a7ced5905ce4d55e1827d4ea1a28d4da17a3d4623611d3c9d892d378eb7dd2e7b366d2cff101d2843eddd2609790d25c6ed4d250a084d2380a97d22cfcbbd2297e17d113cd38d09eef24d0539f5ad047ca3cd013ce7ccfbffca7cf80a33a
  | 6, 9 => 0xfed1659cfecd0944fe9bbfcbfe77fb2efe538adffe181fc4fd8a0d43fbdfac09fb560e12fb4a2619fad9bd0bfa77786afa17b9d6f9e66f51f8e6d49bf8e071dbf8868289f823038bf7650d08f75025d5f71dd672f6c0d133f6af0000f5dc1114f5b40ddff598384ff5964167f472f6f4f44e18e3f41f23c8f3c53646f3bdba3ff384750ef366487df347b239f2d4655bf255b3fcf1fb2fa7f1e45889f0f667e6f0236f4af018e820ee816912ee22d242ec66669febf339fdebab0f93eb3333e2ea1167bcea10f5e4ea08ea30e9a8a5fbe968df7be935fadae90c9867e8a78a53e893ad27e84dad35e7ff1d80e7eb8753e7d69087
  | 7, 0 => 0x1869384d17e87e4417db094d1772e65d170488d416bd62bd16a6bbfa15c74bcc15c280ac1547f0f51506159014554740143c71b513baa86813ab8d3e139d78a81348eb4712e846a912ab8a2a12a98699123b3b9911f5a4a611f0daeb11e6198e110cac61110559af11049d2310b0667c1055cc19104452cf0ee828d50db54d5d0d65140a0cd0bf8e0bceed8a0b666c9f0af5805d0ac657090ab6453f0a08f996087fccb50865dabb0851ba36084a3628071cd20a06a2691b0613710f059437fd04e53be204c9f26a048eca0e046ffa9e04628468040e5ca103ef9c220336e15e02ef2e200293f713027538170224898301c0569e00ffc1b100fa8a5300786949
  | 7, 1 => 0x3610ad1235a47e73356ce604350c99a4350c8a16344342de3314561032fffb693291bf37327bef8c32283a8131f3f21e319b8e582f60bc212eff9d632ea2d93e2e36469d2e2e3d2a2de02b022d6737792c8b27a72b12df282a3a9068296ddcfc28c3ad6927ccac1427cba3b427c40c0c27b0bb2b278ed9b726c413d926c225bd262a60322603b595253cda25245e6b9323d93b702360b948232ba64a231934cf23177abc224d26ce222c28df220b342c21d5daf421a7d7f72179947a209292792083e7a9201b38ad1fab20e41f9caaf31f3252a31f04d30f1edac8511ec8f0451e8f61481e7338171e380f421bbbeee519d106dd1900f4e218f1983d189e0f97
  | 7, 2 => 0x47a30083475eb21f467c0d4f4676249e462c948045d70f9f455183d54515633a450dda4e44a5626c44a455984489a33b446e47374407492543a4f07142ee3b0a425d4f9042390775422a36194209df6e4085c1413fd4a0693fb464903f9c1e593eef05493eea1cbf3ea7c3673e42b90e3defe9833d8866ff3d7d9c223d4d67523cfe8b1b3cbae4283cad51bc3c71687e3bf961d33bd152e83ba66df73b3aabe03b089e913ae07a083aa231613a3163f339a7684f392025ca38cba2a038a7d11138a753a0387da0ea38255afc37fb465c37e605ea37a309bc377f3dd7375ae477372e9e203707a3cb367dd0473655a4f13651229336482f75362d5bd2361792c8
  | 7, 3 => 0x6045c53a5fd523fc5ec3219c5e9bff2f5d974a875c864f945beab7235be205375aa1f55a59fdbef559b137c558897d4f58678f3758375ac257b2bc0a5799db1156fecba256eec64156cf85cc568a514f566264155653a1c35650c0c755ea3bb9556b7440552fd42c551201fb54c64f7654a8f4bf5410abf653b3476353a96e5f53759118530297df523fc59f522a5e8151ece33051e30b9951d5886d51d57b1a50c2a587507174b34f4bac404f1612234e53fb844e1f9d9e4dc93b654d6e76fb4d4b17094c598a0c4c28b95f4bec7e734bdfe6ef4b0e4f5e4ac48e834a7bdef94a18beec49d33956499378174965ea20493323c0490ba9af486f84c248173e96
  | 7, 4 => 0x7c5c54df7bde762b7b9d69ad7b8112ca7b6851df7af3ea2a7abeeac67a8fc3f6795078827929e2eb78fb506d78eed5bc7888828678544fc177f14323779769b977478d377718314076d2ad4a75de5ed47423f50873f936e973d981e473a18ccc72c602c072c58df87262221e7214634671d19824707c7b257054cce26fd377e46f82c8786ece9c6c6e6ea3746e0ae8336e0a03796d827dc56d28bf6b6cc7299b6c5c1e9c6c03ff156b5d9f72697855f868ccdbde68cbe1076859ec6f67990855678e7ff76778b3eb66dc9fc36692461a65dc3036658c80be656f38bc646e80116427a4c3626d2d61622efa9a6185cdfa61519892614e90c36144541b6067f013
  | 7, 5 => 0x92a1476492a0108f9225b6b6920f2762920131ce91eed27b91c03ffd90bcf23090b632b3903f32ba8fd0b3378fb09c8b8ef739538ec66e478eab40b68e1bb8208e028cb38d6240388d39e5fc8c2f30e48c26046c8c1f48968bffe6cb8bbc7e3a8ba806448b1474218adda8ce8abc3b9e8a85e00a89a1b27d8987a0958969b3fc892609d888392d6d87c88f2a878dcbf187750d6386ef6e6a86b604f5869e05b0868a3aee8672fb6a862ede0385cac4f685afa58a859b0a0384f903a1846d0b1983400c4c82db924682ce1ed18208c27f81a9f4b48101b6f68041b8bc7fca52fe7fa99b9f7f4aa3967eb288987e14f8d07e0dd5017e0903ce7d315ca37ccc7934
  | 7, 6 => 0xaabf5452aab0a21daa83b43eaa4e5aacaa3241b9aa315f39aa1a2f88a9eddf93a995b76da9811645a87dd5e2a81a1978a6e39142a66fd81aa6359b34a6065364a5c0f5b8a5c0afa3a5aa61c6a536506da533bc12a4bd4952a3f4ed17a32fcedca2a94d78a2904d8ea247b094a246836fa212ede2a1c613cda1760350a084f134a04153339f2dd0989eea33e79ee3cc629ecb6db69e9b5aaf9c2a07829c1440d99b5740779b566b499b29825a9b068ec79aefa0599aa3482b9997dc6a99669ddb992c1173991b27fb98f5b91698bc02e298a91cdf987ca4199802e64297fd07fd973cee2696936ab5965a489495f0c3de943356d294299f2a938a3b3a92ba77ca
  | 7, 7 => 0xc4adb45ec45f699fc44de86dc3336889c3058ccfc2b5a94ac27db3a1c27a6b5cc20c41e9c2020accc1f6bde8c1d04c6dc19c2562c16982abc157df27c0c2cc66c0a93660c013fa16bf0ae59cbecd91b6be8296b9bdc39020bd4d309dbcde3732bcbb153dbc98b988bc89feeabc45a1b8bc31745dbc207a34bb9c25e7bb984937baf833a1ba846311ba194a24b9d1d8b5b96807a9b8831a24b7194f4bb6a59122b63e1031b630e7cfb5ff72c3b5a5c65cb5651b66b4b51984b3d91ab0b3b2543ab2f6f34ab12551f5b0c9866eb0a643aab05578a7b0272785afe6703dafd51da8afc888ddaf7df278ae737f24ae3b769cae2d1b49ac4c4d5cab7186d6aaf235f0
  | 7, 8 => 0xdd200cf4dd06bf32dc6b04c9dc1f880adbaddb42db2cc10fdb285661dad13179da87d5c6da6dd63bda5356a9da1df9b9d94ef92cd7de099ed7a3fc97d768c2edd6b1e9bdd63cd693d5a326c2d58e6228d51671b9d508bacdd4f18d90d490280ed465453ad43c3b8ad3b65625d3941f38d37ab611d3340de0d277c3a2d1f57c37d1233925d0cb303ed057e8b4d02f3625cfab21b9cf4d1956cf16dbc4cef3967bce42b5cece2f3f49cdf20381cdf1c3f8cb9b1f00ca4b2076ca2ed9aac8ed1e39c8e3bb46c8b9aa71c86cee37c869666fc8453473c809945fc7e4c7b7c7e2fa7ac7ccd8a1c7a00fa9c76bc746c71ed5a7c6b29aeac5c1b846c5bdc6f9c518db47
  | 7, 9 => 0xf5b58256f52ff459f4b3b052f46c3f7af3b3e4cdf38b176ef3514d18f334ac54f2e2e949f2b8f7e6f2ae06dcf297bf19f1f45d19f166306df11c8516f0ddc7d3f04a31b4f023c18fef9c280bef703caaee960b10edeb19acedcdaa5ded5813cbed4e817fecb02e4eeca11568ebc895efeb8b7705eb1c1dd0eb0f88d5eb05ab56eaf1987bea4ee0fae8e6811be89004ffe811a72ce7f8a7d2e7e66d76e7a5d679e712f540e70a6ea2e6b7bbe8e6872edee61678cee5d961dce5ad5d69e54ca4cfe3d81501e3813bb6e2ef1cbce269837ee1a8fbd2e1a55b0fe191d363e1665daee15571dbe138c8abe08cf081e08afb25e04f5b11e049007adfe5d65bde61acbc
  | 7, 10 => 0xffc6ad6dffbe21e9ff07c51ffe7d000efc5e0c13fc4f595bfb1cb002facadc56faa24f5dfa2b28f3f9ee2a74f9d6c24cf9afb849f97e11fef94f7c05f870af13f83a6f67f7d692d8f7c78db2f7b411f3f79b90a6f780e050f75040dcf739b7a1f72385faf68cd995
  | 8, 0 => 0x316c405d30fae6fb30bbfefc2d6425a12afe8f892ab77d3a2a950ad329d40014298d9c392951fc2528e8776f28b524ff2867bbc12625bb48260a344224e1973524bd5bfd201dca421d0dc18d1cd684401bcc21c51b4f4f561b4d2e0f1b184ba21a67b98d1a2beea61986c9dc17004fd6148bf6d1141ef26513e352511379cd9b11b5f326116f8f4b10cf79b51050b23c0f74b3680e80bd940e43a6a20e417f3f0e24d1280de931140db4c1470d7fac5e0d77857f0cd260b50c3e92340c082de3092fa0fc08f735470872c606076a49b505bdb651053e39f60414db5503e47f3b02d81b0102883e7f0238056b0224f7e3020de1b8016dcc2201045c7a0046e71f
  | 8, 1 => 0x5ed1f0945ebb67595eb2743b5b7e9ad65b010d7c5a5e36e45a53c1d359ffe03c59c22dac5950f1a6591d08e258808de45844edd0580dde4e57db691a5594c6a354b93f2353f405c652335a2e4fcb43744f66692a4ebd91194eac42e24e94a4f84e8955164da98e344d5761904d10fdb54ab0cd164a7578f248a9effc4804d5fc473acf7245fbdd3f42e6806941d2ba7241a420be4112dc8441040b28406c6b6f406280f64026270e3eab66733e3190923daf50223c3cbf563c0c633c3be6f4f23b15cef03a5fe96c3a4ebc2a3976f12738e097ae37a253e137526d9b35f247c435976d0c352e2a5c34b0a7fc345b5df933e75136335fc52331d5c51331a832a4
  | 8, 2 => 0x8b31208a8a5dfa538a225a3f89b8d58989848d2688d7417d8811fef184abef318454fbe980a60626801d00d07ef496157eeda17b7e54807f7d51b0c97d458f287d20d78e7ceecddf7ce5377a7cbc0efb7c7bb2c47c03ef607a3fcd337a3fbfe07a22df9378dbb979788a64f778166bf177ea4f61778056e97777b7717669d88d759e6f817415e35273a4171873789424736897a9723fed65721f221d719fd7cf713dd40870d44f526d6e766c6cef759b6cd88bfd6c9eb5a46c0f35376baab2a467082afa66ee38076637286665c7801a6568cfe1652528ee6502caa0641aecb66410b2bd60fb2eb9608f9fc260658b225f9b69385f941f8d5f3bbf1d5ee8150d
  | 8, 3 => 0xc11f8816bfb33fd6be71a00ebe55b070b9b91e99b92736f6b8f31f33b8777ed1b7cad13bb7ca3328b7ae280bb42bd361b2f024d0b1de8627b020f96faff810b7afaa3173ae9922c9ae19ea50adf24027ade15bcfad88bb71ad712125acb235f3aca85e22aa14397aa740fcbaa71401f5a69e6a00a699eb9ba670b501a4b08e36a3292f8ca0f68528a0a4390a9f161c089e0f73929c8e39ce9c8a990b9c76cc1197fa38e197383e0897188d8f96100360960fd34d958baaa4956fbdb795341da3950f3b3b94fcd59894ca98ed944f7e29930dde619208561490a871e5906cd1d190034d1b8ff8c4bd8f7eae638f46e4898e3a1e4c8cb9acb98cb65e248c91e989
  | 8, 4 => 0xf04f0c7deff21729efd60c0cedfdd747ed83200decd9301aea88a74fea3a9133e9a79f97e91ee5f9e9137b26e8bb30b8e87f90a4e849cc8ce8160beee7978be7e7752a62e74121dae4de89a6e311e9b8e2b1ea10e0a62c1cde69b789de545d02dda5b298dd84ae39dd778287dd17c87bdc6a7cd2dc6412d0da905ee0d98f96bbd933cb34d73a36a7d6ce7d0ed697600fd63a1f08d58cdd46d521e9aad511b8b5d3e049e2d32d3fffd279f976d2582459d1b141b7d09d23cacffd0e34ce4d24e7cd9e00d8cbe14664cb35c262c8ab97f9c81f031ec4f802ddc4eb4ad0c4c66b10c47e9c4fc476d9c7c4214646c404dde1c3e7cb06c373f89dc1965639c12647a8
  | 8, 5 => 0xff53bb8dfd5bd256fca68050fc00e577fb9e52a6fb60cfe1fb0a1c8ffa2d26f0f9357504f88898f6f880938cf699840ff65c4847f65c08bef606c43af57eb712f566aea4f5597891f4b962fbf40563c6f09f62d2
  | 9, 0 => 0xfd8c2e70fc4a8ea8d5db65ebcf043061cd579cfdbdf5ef6ab7e8f329b1eed1ecb14186439ed41d538c85317c757b427b68906bd451f7e0ff51bc40eb5152bc3539d9d4113939be7b347272a92e27fb1720ead852154374e0
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xd7abfa03d6afc5accd0663a4b8bb5cb08ed005d37c2be11c75d96b0873fd757c2ff95af2227f29e2171a92551397b86f
  | 5, 0 => 0xfcc4f185f5fc1c3cee729f01ee2d09dcee092986e6baddc4e66ccbaad5033f8bc71d66dfc284bb22c00e724fbc43d761b88031a1b7ac5722b6f0894cb438c3e1ae5dcf20ae2428f0a5ffac58a14d05e4a11e58d39e28047b92caa2a991e23bec917232c1910048988983316b8907b3d284340cce78e60a9771c08d455706288653357efc523cedc451b448154c80f3674c16b3af493af4823ab9b48c39f7271236d93cdf350c04a93254efe62f551cff2ca8b1052267dff2225105a41f3472b41cfa3fe519a0b2c416443d2f132750dc
  | 6, 0 => 0xb85ea1b0af192930ae8828f0a5ba6720a26f1820a07cb5709b9d54109991bf2095793e30940f6eb08b4b54b08876286087fccb50878e54007df872207ba197d07756cb207718ca00767169e07203b1b070a889a06e8fef006e1509806ad0a8a0697fb2a068d528306546a1906369ddb05aec2530591190e055c5d37054228aa052ae88a0514139904b4d20a04b17fe6047fe7b70451b84e0450ff1a044fe027044920480446863c038ace32037779940347b48a034553bd0335ffb5032da9dd031631f702e48a9602de5228026090e102599bad023b2f120232f1ca022bec0601eea80d01e53453018bc1f600d769b5005d70c0003308d6001b497c0008672b
  | 6, 1 => 0x18efbc27186f0778184d189a1842232317b1d32f16c4fd2a165e65bf15bc6f9815b9eaca1539bfd41513575c1503823814ef739114e91e6414e6b48b1494bf481455b1761411fc5413b18afb139a092413918088138dff73134f1323130bd40a12e252b012d1f0d312d11baa12bcd97112a88410129e59cb1206be1e114fa9751131441910efccba1068a2931055cc19101c598a100df4c810024edd100246f90fa876b80f8826bc0f687b6f0f62b5400e8568740e604fd20e56d9b90e55fac80e3c7f7e0e377f3c0e25ae320db626ae0d6b70070d54256e0d533f9a0d44874e0d3c5e940d24ad1c0d1112f90d0b823b0cd944150ca3cd540c43c14f0c19e5ca
  | 6, 2 => 0x2853bb7a27d1721e27a339b42748754a26eaaf3b2697a0c2266971592660d953262d8b6525a2873d257a4231256d7b2b254ecd1124b03cb423ecd5c423ccae0f23bfc72e23564e102315f8a8230518772223af7a220b342c2204436321eedb5021e8044421ba9a312188715c2171a35320f8827e1f71bab31f3252a31f25c1d81ef3b5dc1ec1a66e1e93fadc1e59d8bd1e35b3371d9d76731d6a33d71d6733531d5a4ef01d2221201cbebe9b1c8ed6351c77b8801c7488231c2321af1b9d31881b7f167a1b62697e1b4d2e0f1aa64c2e1a7f29c11a5a0e231a4a11a01a3efc9e19e331b519b1505a1967f857195ee6a41937e0ae19329ec51900f4e218fad948
  | 6, 3 => 0x35b13c2c35b12cca3521c9aa351aba2334d69c6434d0445a3450b3c83436b54833e07e1533b1eb973322c9a032ff889b32bee9b731bcbffc30e8e4ed2ff4384d2fdbed902f9695bb2f823d542f7cd66c2f3dcfc12ee9b9092ec380502ec16ab32e84817b2e7bb9222e2e3d2a2dcd277e2dbb60522d7f658f2d6f1ccd2d5f579d2d15def52cbd528f2c9a30cd2c5793c62c143c112bd22f902bd18e4c2b360e6c2afe50902af71b2e2af150282aedc9272ad636da2ac39dab2aa39c972a9891822a7fccd22a70f5ae2a1670f82a052b9329f9596a29d42baa29ad80a4298de6b229589aed295869af293d5fb228c4c3952895c3c92893b80f287be688285ce554
  | 6, 4 => 0x416c11b9415190ee411f8cc4410b6a7f410a949240ba63d8409bbbd5408fadb14043a673400103023f953cbd3f938eb73f6540133f20c7f03eff488f3e7b08733e364bd83de7e5c53ddb6b3e3dc712553dc678ca3db7e86c3d7d9c223cd38be73cc7d2323cb2c1233cae0d323c9aa7863c8036833c6c74c43c53c1973c4d9e303c2592713c1274c13bf730a23bf3312f3bc9dfaf3b3aabe03b089e913ad9006b3aac548f3aa8c1453a9ef1d33a5fe96c3a4b1fc43a4ab65d3a1ef38538a5d97238255afc37e1029e37db675537c394e5377e2a2a37649b733754f07b36edd87836d460e836c13ff0366271da3658dcd6364ab5c53631ba6935de80eb35b2d944
  | 6, 5 => 0x4c8a2a074c7c6cc84c232fda4c1ce49e4be7f86e4be366d94b317b7f4b2c5f914b20b01f4afafa494a7578f24a7121244a18beec49e5b74549ca557b498c6c3b4971156a496565f6493c5559492df2d148c6d0dc48173e9647c64727479c0d604781ebe0477c32ff4755285a47025e1246664901462256f2461c49d545e0744145dadd8a45af8d9545aa5c1f45a672244575653a455df7bf45577cde451bffde4518d183450b905944d173ca44accaa24485c14c447f4d914458af264452cf2a442eb30544004dc843fad24243895c5e4377c9f7433716da431324b3430c209b42f119c742ee3b0a42ddcb21428342c64273411b425efa2a41ad8b9841922bc1
  | 6, 6 => 0x59a5986058e8caba58bc9d6e58bb29715880cee95855d53557a2c54f57840d79576593e956cbf341569ba096562bf22c56219e0855e5fa4f55bfeba5552e60de55196f5f550cf0c554fe528d54c708d254c0e4d2542d45c0541d8d6b54193e545415e4b853b9760b53aaceac53a1c645535d295c5255b9d35211516f51dc974c51856d255149c1fc510f0b8750ff33ff50eeff2b50a98f0350a68bee509e4d0d50943e1a5083cfab505bc1f350519fd7501ec6e3501e3dc04fd7a6e24f8881de4f1e18f24f1612234eb5d5494e8955164e53fb844e2d2ca64e1dbad74e0187814dfd754b4dfa499f4d722c314d311ae64d23b8064d139e1d4ca061444c935d11
  | 6, 7 => 0x652c2970652a7a356520c13f64ece8b164cc59b364c2ed96643795e664179c1b63fb4e5163c749ec63bfbf1a6319097a6309369962d73ce4629ae1fa625ebdb0625c88d262529a1a6218a0c461b94f666138a597610c28b2609904d4608f9fc26067f013605a9adf60542d375ff890cb5f9d25ef5f60ce9a5f4d303b5ee7a9755ec3219c5ebf18e25eb4330d5e9bff2f5e79beff5e46ce055e1ff6285e1bb6e65e11495c5dfece905d8a06b25d36ddfe5cf532945ce6cb875cd4c6b05cceec8e5c864f945c85bd6f5c00ea9c5bf907495bf1b2535beab7235bc3844f5b863afe5b47ee375b1ba7c85b1379a15b02a2655a4dbc4c59d3c7c959c3248f59b93a46
  | 6, 8 => 0x707334d270224cdf7000c53e6fe680746fdb42fe6f9004696f8567f56f82c8786f42dc7a6ed0289a6ec3d5116ea08cf46e8d74806e52297d6e2a4a516e1c56186e037b1c6db48c116d7758f86d6860ec6d628fd66d12b3546d0b90e66d08ed116ca2a5e56c93660f6c7221c26c3ccc106c0f35376bda12756bd9c0906b6411c06b2f9ffb6adc6cf26ab5416c6a6ee3986a4d51a96a33c07869eda1cc69b535b6699340ba6991719a6966b56969644b9f69394d6e692dc6576910814168eb0fc868412f3a67f04cc867c955b8672daf1e67189656670f217f66efb40266decc0066d32c7166c044b366b1f88c6678112e6670683165ef6e0665be2aa965989a55
  | 6, 9 => 0x80177dbd7f65122b7f5128c67f472c5d7f2c9b2c7ef86acc7ed57ec17e9f8f4d7e9d767a7e7d0abd7e723acc7e6d995c7e662b617e192bec7de07b007d5f55a87d4edb4a7d47d9d27d2e5bb87ca70d267c892bac7c60c4837c3e95267bfa04207bee40707bd02a4c7bc127a37b65002c7b452f817b0083c579d4f15d798d77ca78b5490e7892d899786c4df8782e822d77edd3cc778056e97759a7ea77071bf876c583657667e5ba76639c537616503975e6777e75861f3e754be70174e5e83b74dad8c77441937373a6a6a9736bbd7872f509af72bcdbd87288bb70721690197214203572084f4a71e7fd9b71a8e275715109cf70b0e335709a6254708e8648
  | 6, 10 => 0x8cc722888ca1daac8c72e6f98c256eb18c0967b68bf6b7358bd8099e8bcf9d608b3ad0618b16d85c8af939408ae6b7df8a9207bc8a8f48158a57a5ff89a77d508969b3fc8959d6a4892ad4ee88962fcb8804b72687dcf84287a1c6f4878622328731514a86ca25f1868a3aee86621cca861b8a628604fb6285e4884f85d21f6485c9c09b8583238e852eb566850cd3db84fcd2a584fc2e8684f903a184f7ec6f84e2c7f88454fbe9843f7f5983d95a058393db5783629efb835ef57e82e064b082dddbb482cac99c829c9a338294022d825855b7820cbc2d8208c27f81d5b01781d246d381d167ae819dc0ee813344a58106b03080fa5ee580556de48022d571
  | 6, 11 => 0x969533509637eed3962641b29598b31495797b009571a55b9545791b9529c3b794d95c2694d494e394ae073194a621889489d82e9471fe519441a1d79408f9069407517d9393f514937a9470931b60e592bfd18b927d9ae9927c2a7d92685c76922ec7ab9220012591fc624691eed27b91deec7a91cc916f91cb7e5d91c03ffd919a8183915f56519137aa5a90d9f5e090ce4938906e309d901abf8a90156ded901546eb8fdeabfa8fdaa8628fbc35c08fb1f6188f9f6e9c8f9c27898f68a72d8f66b84c8f5c0f0f8f58c76d8f30d11b8ec736888eb68bc18eaa55178e98a40a8e87eaa18e6d70528e54d8e78e1c99008e0afc2e8d5ff8938d32009a8cd8f22b
  | 6, 12 => 0xa4c85283a44c5704a3fd9e52a3e54e40a3e224a0a3a3f96ba33cec45a301516da2f1b078a2e65570a2ada099a2901a43a1bbbc12a17eb4aca11b3459a10db367a0e4582ca0dbf67da0d0f3fea0a24387a0a015a2a04eda5b9fbc85389f946d219efdf8a29ef23c439ed9e7d99ed58c039eb490e19e8b86709db031d79da2f79a9d9d5dde9d91abeb9d389c6d9d3434959cdeebc69cdc83479c947c969c5b9c4b9c535e9d9c41643e9c3afe379bc623ec9bb14cca9b9de90f9b77d33b9b77ce079b36513e9b2629a29a1f51179a1a325f99f9965399c83e72997c3c6799780e8e9955b9fd991eab48985887a097cdf05597b8db1797492b50972ca24396fbe9f3
  | 6, 13 => 0xb2c368f7b2be119bb2552507b22d26f8b211c216b1fa7d83b1d99d81b1b7a6e2b1a38ebeb1964dd1b17eb267b160c2c0b0f2eddcafe0edcbaf7b8d8aaf39b7d1af154f5aaea76f56ae79d0bcae3caaccae30c823ae079927adeaadedadda89ffadc5c15dacebd0e8ac912a38ac863826ac759958abf94677abb2d9e4aba24bb5aaf392e9aa9a3b18aa57ba7aaa4f6f17aa35f035a9f2320ba9944043a96d8a34a9114e67a90e7f90a90c9c92a8fada08a8b682eca8500d78a825ba59a7f59617a78599eaa772905ba76ad61ea7469345a72f54e9a7148bb0a6b6b62aa695534ba685ab37a6770d54a67169c7a6530f55a615025aa610102ba5aa61c6a5a043c5
  | 6, 14 => 0xbfbb9ed0bf8d6ae0bf79fd5bbee86c44bee376b2beaea1eebe78f9a5be095de1bdd4ba7cbdc02a85bd9cb9d9bd955851bd476838bd2e7cd0bd2c4d86bcf2cd83bcdf8eb7bbe13039bba8a544bb5e874fbb5c9845bb120abbbaf8ef17baee3ac8ba6981c9b9d1d8b5b9b76950b9983bccb9334845b8f6346eb8eb2d15b8a6daaab8178ff5b80a6de3b7cbba35b776f624b7326f59b7147ec6b7062117b6df58d9b68aa876b6846347b67bb9f2b67aa703b66d0bb0b6649431b645f55cb6320a09b6257fc9b5e32490b5ca5e5bb5829af6b54349bfb524b278b510c3bbb507cf28b4fe64bab477fa61b47407d2b444f57fb4180be9b3e75040b381b7fcb34c450b
  | 6, 15 => 0xc9b3d80dc9a3990cc99bb8b7c94f74dbc945dc2ec9244a6dc9150908c8f0f353c8a39137c865b3e8c859dbcac7fcc94fc7d5e4c6c7cd9417c7a5a7fdc7434f19c7238483c71ed5a7c7014f9cc6cffc32c6b4c49dc6505fc6c63b0f4fc5ad1b94c532f554c51c4b68c4e5239fc4db66d4c4d6a88ac4ae40fcc4a57b92c49e4a61c44de86dc429b1a7c4141845c3ffd29fc3fcdfc6c3f739b4c3dfe82dc3d1650ac3abc85cc369fa90c2ff0f10c2bb455fc2a3c787c2a3910bc2792077c24df65bc2119401c1e17a6cc1bf547cc1bc8440c14ec3cfc14a30f5c123fe3dc0db47b4c0c2cc66c0c19d8ac0a93660c0a08504c076160cc06d9d16c0110528bffdcf88
  | 6, 16 => 0xd490280ed48f82e1d48cb8bed44c62dfd3fbda54d3f56efbd3ead36ed3e4e706d3c11866d3b86795d3b2d50cd39822f6d37fddefd37646c1d363f50ad30aa6e7d2ced52ad2b93977d29b3067d28e86fad1e8977ad1bccb2fd16c5377d0e660e3d0cb303ed0875dd3d07625c6d0564551d01fe8c4cfac5d69cfabe6f2cf78360bcf4d8ce2cf13c28ccee63901cec8f75dcea574d6ce6e281ace241bdfcde0d4facda7e4c5cd84fbe5cd3c19b5cd01a23eccdbf9e8ccd633e4cc648694cc16ad78cba4fcf2cb719c24cb65924bcb620f49cb23db1ccb212faccb182594cae9d791cab0afcfca65832dca4b2076ca3fc06fca298348ca064463c9ccf8d6c9b868a3
  | 6, 17 => 0xe1b3a359e1ab0b53e18017e7e0ecb93de027a612e002cfc4dfc17678df33c287dee4869cdec99144de6c470bde4cf52ede44c4bade0d4ac9ddee5ebedd2aea51dd06bf32dcfa4a2bdcd93b4bdccaf2eadc34cdb5dbc10d50db4b0150db3dd21ddb285661dad13179dad09f54dace8732dac543c9da84e95ada7f2582da4229a7da36a80ada2f4900da170696d9d0ea4cd9a5cf9cd94a4139d9363b92d9210e66d90c7c52d8dde9d4d897eadcd86d24efd7fe5076d7ac3d46d7a3fc97d756ead4d733ac9fd71ec3f2d709947fd706fccbd697600fd695cb26d64e3ef7d61f2e36d61a812ed5b54fc2d557b1f7d5408772d51d2385d5197e8fd5134ce2d4bc3665
  | 6, 18 => 0xedcdaa5dedbf44a1ed32ab06ecc80b9decba8e8cec9b777fec939c1fec6d8a93ec56fd63ebbe75c4eb76accceb485ed5eb1969baeac18e26eab66863ea780deaea70bf77ea1d59a1e97f0aeae9754260e91699cce9137b26e89d77a2e849de31e7e6705ae7e0a258e7cdeddee7c70008e7a5d679e7a1a3b0e79c3eb8e7895314e754c6e2e71bc04ce6d24bcce6c207afe63b2eade620ccffe5d8c8a3e5c8e347e5bb7c12e5969c0be57daf8fe5694dffe51ed8d9e511ee80e4dfe6a4e44b74ffe41d49e6e40ef595e40e02cde4090c8ee408519fe3e33420e3c751cde32c2912e310ad5ee2fe0ee2e2fab767e2dcbfc7e21f2ad3e20bf915e1ff3bd2e1e1d2c2
  | 6, 19 => 0xfa38eeecf9a357def997db63f97e11fef960c6b4f942045df9357504f918de84f890f5ebf869db56f8410bdcf7da0720f7bc882bf76f98abf7461a79f72c4672f68b10acf683ae71f61c6e7bf5f3a887f5c1e1c3f5a4468bf5a033c5f58cc875f52ff459f5111a8df4dc6051f4b3b052f45dedd9f427266af4254dd1f415afd8f3d41f18f38b176ef384cb10f368d454f334c28bf2fedb13f2e2e949f28814a7f27ce5fdf26c3366f22852edf2207c66f21d6244f214a7b3f20d046ff1e61535f1c48623f17f1b34f16b3fb2f168cd10f1413d9ef114c2fef107bdbdf0ddb18ef096b01cf076d565f05f021af045a71eefaa5afbef2ee558ef1d0e8bedde2a0d
  | 6, 20 => 0xff5a1041ff4bbf19ff4540caff2a58fcfedfff53fed38e5efecf16f8fe6ba0abfe15e29efddc62bdfdda58eafcf85bb0fcf732e4fcbd715dfc3430d6fc1d39a6fbb2571dfbac9c29fb4295e5fae2770afadd4420fadcc8a6facadc56faa24f5dfaa1ea08
  | 7, 0 => 0x43bae9c0434910004306bc7041ee061041bfdb9041861bc040e3d6a03e64d0003cba66803ca25e903b45731038643a5035ac230031dfa04030c2d4b03070b8802e72ec402e0ba9002d81b0102d5ecba02d4637102b4293c02abe10d028d7eca02883e7f02814b5c0272cf9a026c19b9025736bc0253a544023cc06e0233197d022465be021df19a020c5a78020bae4a0204b71401a080580185cb27017bb5350177369b016aaadc0165cd220142a01c0128956f01179dfa01142ac900f8c1d300f5797100efbb9500d9c0a700d769b500c4bf4d00c39c2e00b1157500ae0ec500ad12f300a41fd500a0a35a00946da8008aaa9c0044e0cd001f6871001a9246
  | 7, 1 => 0x910556d0910350d08f7354708f4284708ebeb6908ea636408dc0d0a08b4001008950e43088f795f0885d2af088390800881a75408816f3908697d30084c8ccc0843f17f0832bc850828d40007f656a807f5aac707e1879e0795015b076e0d53075a8e8f074b5d11074449c80733d60a071de44c0716d488070f36df06d1bb8e06bb0b0606ab1c7a06a5a764069dfb94067c1e65067323c60662bcf80658a38406541da206464200062c7ced06180863060c985006025e5705f51d7205ed202705cf995405a7f9d205904987058be94205431163051471990501823904f9e0db04f05d1c04dcd36f04c3197304b877520481ccb404593065044071c2043d4e12
  | 7, 2 => 0xcceeee50ccc914b0cab1afc0c9088400c8f2b650c7e686a0c7a51110c7847930c7447de0c69e3850c66636d0c5b3b640c325c530c2924e70c17d9380c14031d0c1139b30bf1d0510bec66400be7bbfb0bc952550bbe5b1a0bae6e060ba6f52d0b881d560b7d0c700b7b83700b5cd2f80b47048d0b39014a0b1e17670b0c7ae60b0a907a0b0574dd0af343440aecbc3b0ae8b4100ad80f810ac740010aab51a80a9a1d4d0a77cf8a0a6c7fa80a655f2d0a2b6deb0a1db0f50a0ac56a0a057bbf09e789c009e502f209de831f09cd447d09c2579e09c18f9109b559d709ae786e09ab27d409a41f4109a1db5209a0486d098c9b0c0979b9c3093d3a0d0919298c
  | 7, 3 => 0x1186dafa1180de92116a44c311675b7b114f1f1010f4dbf910f18e0910e3bc9a10d9fbf010cf79b5109c2b5e1062f88e1050b23c103832a410334e33102387df1022be4c101bb8b6101817f30fea639c0fe9d3300fe0a3c90fc941d00fbb74af0f8420790f74b3680f6cb37d0f6223ca0f5dc6490f5d74390f57214b0f223a970f11656e0f0a67c00ef476040ef2969a0eecb85a0eca37970ebef8010e9e45320e80bd940e554bf10e4d228d0e43a6a20e1cc6960e1bd4710e108ead0e03822b0e00e0d10debaf2e0de116c00de032930db8173c0d8be33f0d85dfb30d8425ef0d76bfe90d72fed60d6481e50d5c5ad20d2d4a230d2ae08d0d1c33200cd303cd
  | 7, 4 => 0x16fbaba016e6c77816e3b8f116d9d68316d8446416b6ae7416b38b1a164161761625c442162365851616300a15f8bda815ee945f159c4985159bfceb1595c2b21574a7ef156a3fbe15691a61154374e01541dff7153f1a57152170c7151b809814f4850c14d3efc114bbaaaf14b4c6a814afa4a514abf11c149b2fa71490a8d5146765ef144a1b5d14414c1c140f0ed413f56fbb13e0f19213cbdd4713c49a72139576fe138782c11372cc3f137040d3132805081322a140131eb4631315fa081310d67012fef03b12e252b012be10281290fbd712879e671271c3a6126851ed12647c661248dc571225beaa121fb3021208b9ed11f5b44011b739e311a227a2
  | 7, 5 => 0x1ab51b261aaf525d1a9e91eb1a99b3b01a98f6391a9866cb1a959ecd1a8dbaae1a87a70a1a7c3ba31a3907311a2879021a276a831a2530041a0f3cc719fe33e919f1f9ce19c7782819b9ac9d19a97a6619a76b3119a7605919a39bd4199eaec5199cc28a1997a34d1982ce6b197a020c1975ce30197202831969ea2219634af1195cd0e0193e88851924dec01920441d18efbc2718d59c6418cb713918c24ac518b7082118b283c418a897be189b6235186538db1861fc0c185b8427184e3ab7184c8f1d1832847018027f5117f2a6ed17b1f1c817a96a66179c48df17901b1b178524cf17810755177a2b39176f46e01761c568174ea8bb170cf75717004fd6
  | 7, 6 => 0x1f0148f01ef36e101ebdf8371ea79a7d1e8e92951e8bdee31e7787911e594e301e2fb25c1e2bbf831e2b9d371e1148e51e0e8b511df040261dd43b501dc8deb21db57d5e1db509e61da945201da1b8621d9b6f391d5cddfc1d4c41281d19fa711cfc844b1cda790a1cbc8feb1c9ae42c1c72ca541c6e34571c63a4d71c5313d81c48b5b41c3178cd1c316b7a1c315f761c29aea61c1ec25f1c13630f1c0f44421c0eb2901beac49a1b9e45131b8030d91b774a1f1b6806801b62f1211b4f4f561b4d2e0f1b3d8c8e1b393b941b2cf3771b2c9b571b2a1b441b184ba21b100c481b079d3d1afbc6a51afa74f51adcd8d11acd65131acca5451acb3f9f1ac7673e
  | 7, 7 => 0x22f355a622ed2a9d22eb69b322d60f2c22bb0a6622b6b12822b1cab422912db8228dfa8f226d7d8d226241c5225d68a022534010221a52f821e3414b21dde70f21bcc22f21af4b5d21ae08b721a7693821a11ebf2165b714214bfa732149abef21499644213df3fd213a9a22211b92602108538020fea00d20eb1b0a20ead85220e641af20dd868720c9b5a620c055a720bb85a520ad40922094dd932094064d208de79320788fb4206aaf2f205fb82a205720242051750b204de4ac20462c19203fb4db1ffe17481ff3dd4f1fea5fa31fcf702f1fb992581fafd28b1f98ce0e1f899b8d1f791b291f6f56521f63861d1f495a881f2e66891f1d22421f12110a
  | 7, 8 => 0x284a101a283c256027f25fc927b914cf27a0eb3027942a96277c3a4127795fbf27645e8b27628d102760feae27339c3a272d90a5271ad900270e2a5826f6ea3726ab32512699073426909b30267da3b82646a783263175e0261c8af825f4784625c85cbf25c7d51d25b89ca625a859cd25876160257206d9255eabc02545ce99252ace4f2514df142511f6d224dc62a724c0de43249ea49f248959892486aec52472d4ab2459c9cf245323af243f7ebb241da99e2417cbda240743df23ef806b23db911723da80f523b8a04d23b7c790239384cb238d25a623858f9f23652a65235f876f235b20ed23409a62233ff94e2323137a230e3e072307bf3222f7f933
  | 7, 9 => 0x2cb4b5de2ca964f42c9f40e52c9d16b22c8b57de2c859eb52c50f7382c354b052c193e112c04fb872bfcbbfd2bf6dc8c2bdf66082bd1d95e2bc881942bc2e0df2baa81232b8a005e2b87033b2b7638c02b65d1bc2b5850232b5640c62b2b8c462ae19a892ae0a1192acad5a72ac8ed172a9d5e432a9d36902a8efd1a2a8170472a7ea50f2a6126322a571a6c2a4b6d182a2f456a2a18bc2f2a0b9da829fd8fe829fc7cac29eb283829e9720629e4b49c29dde4ea29c5080629c07dd7298de6b2297358d4295d2b4b29306c5229226b2b29185f3c2910e1de290073f128fc424628e0dbc828c009ae28bbb68f289af65e287b48c82872abf12867bbc12851f6ac
  | 7, 10 => 0x3129be583128face30fba6b330da3d4630a7e56830990627308b07dd3083f10d3080456e30570fee30351bf8303124fd301ac193300af95f3003d5852ff8c49f2ff7b87a2ff301122fdfb1782f8741aa2f6e07932f5bbeb62f524f062f3e86342f3d7c732f2416f22f1a57172f0cbb1b2efc41952ee50d122ebc62962ebc435d2eb786172eb535be2eb112b42ea80e0c2e92d4392e8533da2e8395232e6cc0122e5be4ff2e5491ef2e4bc83a2e471dae2e27fb172dfbd9812de9fe032dd8b74f2dc38e182dac58022d952d502d8da54a2d8519242d7eb65f2d6b35722d6550922d5aa1e22d38bb532d2b6d742d1a45372d0af2b32d071ca02ccdb1ea2cbe2aa6
  | 7, 11 => 0x36ed612f36bd19353696e93736861bf1367f938a366308693634bb64362ff38e3622f7c53622ea7235fd5d1135ded431358ebba135701d4635598b993523d52134d68d1334d0bea734c74b6634bee40b34b4342534b3c69034a0c9e43487904f347272a9346643a8345ab6b33457be3634201ad933b5960933ae898633ad471233939f9833847d6033766556336f0f15336a91f43363817b335fc5233352c755335176c4332c539b331d4eb832ee024532ccb1fa32bc1e1b32abb9ea32830d133269cf10325478cc324d031f3237ea39321715ec3204d23731ff734f31f4f8b531ea705731cd273031819a13317059fd315ae24431583b0a313c38bc31389023
  | 7, 12 => 0x3addbae83ad7c0a73acec12c3ac8aaa13ab634183aa148663a9ab39b3a9466083a85f4823a7ddccd3a40db203a37ab113a351e7a3a22def83a1504753a102d6f39f766f739e052a239dde1c439d9d41139d1ee6039bb85c739b3bbcd3976f12739726dca3945fbd839443e613940df5d393ba65b3939be7b392bae56392671643921dad1391e741938facc9a38e503bd38d4915938c8104938bb6617389acd5a388715f0387d5445385d9844384d475f383f06d1383b18ff381ed65a37fa6f0237c4f35537b97ecf37b320a637a9ba1c379848be378256ef377a62c7377549ee3773e23b376cb6543740730d373a93583729dac7370580273701778536f3b5e3
  | 7, 13 => 0x3e3f02433e3caa643e388fa63e29d6b13e26b45e3dfe63583de139703dd8c6a23dd747233dd43aa23dcce3a03db72de63db7272e3db62f8d3da14df23d9c24e03d7fa32f3d79f21e3d79b2953d59d7fc3d4d6f4e3d3e7ae03d32c3c53d08e3e43d0245b63cff849e3cf693b93cf5d2973cf455673cea84683ccc89363cc1bad43cb924943caab1e53c9130663c86d2203c5efc853c4f9fde3c4f379f3c3916e13c015fe63c002b623c0016783bf0f3df3bdd90943bc8e6223bb957e93bafb3d33ba658743b9f909d3b9c92c13b99ce083b6a22223b6227353b5f58783b50937d3b46df5c3b230d9d3b1b36393b15cef03b112cd33b03a6be3ae14be13addfa71
  | 7, 14 => 0x428a315e428207a1427d6dca424b72b8424790db421d704742060b3c41fdf02041ead30241ea082f41dd848041d70fd741cbe2ff41c92b6a41af1de741a5379241933ce04190d43441651e0e413bce02412b7fc04128327a4112dc8440ebbff840e8965140b75d6040b3acb940a923ea409ede06409798c3408d48c04081ec1240609e854059e5bc40531edb4042f87c403f468e4038267b4026270e4024cbf3402004d03ffecb513ff940e03fd328313fcbd8653fbce55c3fbbdd2b3faddd0a3f8de9293f861ded3f6ec54c3f352b7e3f31e5fa3f0fd2ab3ef9ae323ee324f73eda31d93ec7cbd73eac5b543e96e5213e8c86833e7fe5683e7c44a53e7a323a
  | 7, 15 => 0x4709f0a947086b7547047aea46bf85b846b286c446a6aa0d46a1144d46a01c36468d83c94681b09c465ee6044656b542465321604643b87246132b6f4607785e4602c4a045edb74945bb241c45b727ed459d14b6459c001b45908d7f4567b7b8455b1a8d454ce68c45497a6245310aec452446c4451adb264501ae2b44f6d2e644f6175b44ef5c0344ed7f5544e2ab7344ba6c0f4484312e44797c2d44607815444325494442aa544438705b4437a3c3442f2d3f4407764e43e1ced543c42a2743be691143ba5cba43b050ca439d494b4396e01d43922edc438ff80c432d84b642fdb7f242fc608542e6806942d2dce442cb788142c452e942bbfc7d42939bb4
  | 7, 16 => 0x4be6b5654be677ad4bdbef4f4b9cb3c44b674c6d4b61d8f54b4bc8584b2a0f1b4b0b04444aee731c4aeabee84ad59c3c4ace5af54ac9c6be4abb86424aaf1ed44aab8a754aa64d304a8df4404a7578f24a60666b4a5e344e4a591ae44a51eaeb4a4ef38c4a459a1e4a3f687b4a37f1dc4a24def74a07067a4a01284c49f5c4d849bd4d0b49a5e85649a3425e4981c681497c03454959142e4955af424942a1ba49205e3448cecad548c74cea48b4e29c48b2dc0048af6892489d33e3488b9735487f648b4875141b4862609b4836b4d448217f2c47bc68df4792780e47877232476dc8ca4761d006475281cd475169974745b383473acf7247288018471fe94d
  | 7, 17 => 0x5044ee1d502359955014df1e4fe8e0964fdbeb534fcb43744faf28a74f9427f34f8f91004f62ccbf4f6022a84f5fcdb84f5e36244f51cbd34f51b3b54f124ac04ec8ec124ec833884ea3e18d4e9d57c04e97d02b4e6256ed4e5bb0454e5293eb4e30f31c4e1dddc84e11f74b4e1013ed4e04bd664dfa2bad4df42bd24df0cf7e4dccae254dc417684dc3e0ec4db6dd784dafd0474da1b9694d9dbc944d99cc4c4d78e7714d78b6204d540a664d41e1464d34f0af4d342abb4d1d15a34d10f8114d00499b4cc860b74cc14a1c4cb4ec5e4caf83244caf1ce14ca07d654c8304bd4c748c0b4c45d5dd4c36f2d54c1c56374c0f58644c05e5144c012b114befa883
  | 7, 18 => 0x54a6702b54a398b754993ed6548f93845469765954690b14544f6ace5447fe16543b4710542b38fe541cc958540501e053f6659253d3ffc353cbd4b653a051c2539fb70c538d4f7d537b357c536b69905341ecf05334e5fc531e5a6353026fbe52e1ffe252de3fa152c558cc52ac70c7529d110b529562f85294fadf528db542527900f952596a18523e7070522c4e01521bf6f4520b636c51f7e0ff51f7367151e9bc5151e1dbea51cb74f951bc40eb51ba8ee151b6b99151a0fc48516ed5365162ed14515f9db35152bc355144f3e751247cba5100088f50fe25d750930e115090ab1b508ace635089e00d5088682f5082696e508147b45079ff7f50649d0c
  | 7, 19 => 0x598c295a595aeaaa594eb5f85943766159281fb4592020825904eff159037717590292e258eb116f58e468a258ca553c58a5211e58a386ee587164605864c4de5860d4395856fee35820a4d657fb7fc557f2228157a8a40557a8148757a6ee19579fa98e579cc719577af230576e5c135763d4bd573178fb56ffe3f856d88f12569f90b556925d3f5691962b568f65af56821d7f5666a72a56642966564df06a564cd9c5563f68f85602355455f4cbff55f3cc3655f1417555ed917d55c62d1f55b76a2555b195bd559e676b557fdd5855711f9d5561507955512bdf5541f196554045d45532e5cf55279755551c86de550aa78c54e1d06a54d2646654cad220
  | 7, 20 => 0x5d4253b25d3f84265d364f065d301c7e5d1424495d0f280c5d0b8c435cef92425cea08355cd7c2225cd1c8dd5caea0f85ca0fa0e5c9d2ee85c78d19a5c6eff7f5c6667795c59d6065c4d3a2d5c4490c35c428e905c119a195be7b2ba5be5380a5ba815635b9f5b605b99bfbe5b8202005b81a0f85b7e9ad65b7054bf5b66fd815b250acf5b18e2905b106d935b02a94a5b027c2c5aeb2bc25adfb81d5ad962665acb8e025ac7c3ef5ab9b1d85ab70b895a9777725a7ff8f95a6e9e215a6979915a678ad15a677d7e5a3002915a0ccd275a09784259fdd49e59fcda1959f75a7959e6eba859df902159df17ab59cd8aea59b8ca2159aef88b59a627f759a2a878
  | 7, 21 => 0x613ef25f61109ef5610f31ef60fc7bf360ef173260d99f9b60acd54e60a473b360a38f91608f9fc260797010607826246066af0260658b22604642d96044be6e60408435601d656c60098afc5fd101805fcf36045fcee0395fc392f65fb623be5fa69bb05f9e22345f9c5ee75f9ad7135f99fdcc5f941f8d5f8e9bea5f8deb0a5f756e6e5f6f76855f65205d5f3ea5ae5f38e3045f34f3355f2b84b65f1c53b35f0c5a1e5ef7b1a65ef4cb1f5eef2d365ee8150d5eca51bb5ec50ac75ebb67595eb2743b5e82a44c5e7c3e1d5e712e4e5e4157175e3c9a135e358e3a5e2f63375e1df9ad5e1d1e0a5e1918f15e087c065deeb3765ddbe1af5d9994c75d8c0e70
  | 7, 22 => 0x65390ac965273dda6525ff03652528ee652443fa651d05e96504ec4c64fbbd9164f549d664ededca64c5929564bfd7aa64b49813649f4495647cb9876469f7f4645dfdf364502de7644d32dc643795e66414bb556410b2bd63fb0c0c63f42e1763e121ac63dc8b6563d1044863c926c8638e8a5f638801d363872edb63824a2c636e3136636deb846364b4b663638af4632239b46317f342630fb91f6309369962d2b0ab62c13f4d628eb2db627d162d627c413c626cf92d626ad7e6625548c16253df936240a1286235f57961f4aefb61d71c7261c75d4c61c75a8161bf121c61a2c38c6190b62a617e9a6661611ebe6158366a6154809c6153c994614a4f2c
  | 7, 23 => 0x6a1d6d566a14e4156a09750a69fd14e269f70c0f69f3b24e69e9c72f69e987a669e0932769b2c09469b2766469ac4ac4697308a86959f25f69544bb769371e0d6926a0a4691d0a7f68feff1b68f6305c68d3444d68ae46cf68ad254768a770b86895608568906bd46883bb51686e6e4d681eda5067eb8ea467e68a9767e0104067df3f5967d22a4c67c3e56d6792e2ae67740e5d6774010a676e1aff6724af5767184ca76708fa2566ee73d0669ade20668dcc14666e88426650d9cf6643982a66222d32660ffaa36604c50466009b5065f7640c65f1134265e4294a65dc17ac65d976a065a92e68659efe526588dffb657475046565a437655c985065422938
  | 7, 24 => 0x6eeb66f16ed34f626ec98f7d6e93b71c6e81fd8f6e6e20646e3e1b486e28eb3d6e28e1806e0f4e636e0e48506dd3ae4f6dd2f1fe6db0131d6da39c086d7b3dba6d751d996d6a29996d62b2fa6d5ff69b6d5aafc86d5141fa6d2730ba6cf89a946ceeeb8d6ce96deb6cc2f3ec6cbb5ed46cb9a7276cb474c66caa578a6ca843a66c8e515c6c88a1836c882f616c85368e6c7066416c62900a6c38737f6c3291cc6c28d73f6c18682d6c0e12746be60f586bdb3b496bcc73d46bbb83996b9ba2696b88c1a96b80ecab6b30c79b6b2763716b213c356b13e66e6b0bdf7f6add85e16ac7e7226ac76d056aa98aa06aa1f2d76a9d8cb56a9d43936a7c4d5b6a2702f7
  | 7, 25 => 0x733222967328086d7326db3a73257ecf73193a7172e3f7bf72e0656772cbac7672bc4a0972b05d977297e21c720e905a720d8e8f7206be3471eca52d71e5d7cb71ce09d771c324dc71c0b566719cc0697194813271947caa718f427271893d137177ca4471565c8e7154f3b2714ad3aa713f5984713f2db0711b909c7105529270e9eb5f70e9513e70d0ecdd70c2b15b70c1669b70b91f1770b34294706f9ba17033ff38702b0ab97020825b6ff6d4ec6fedb84e6fae515f6fa68c616fa66c016fa61b0d6f8fac726f8bea6a6f8565986f7913d26f76106d6f6efbf16f6ea2276f69d0e56f5ad9326f5099bd6f2bd18e6f297e866f1f82ce6efde6bd6eedc6ab
  | 7, 26 => 0x786903607850af427810250577f9102a77f331e277e6c66a77e1774d77d9a8d377832d4b778056e977475e68771823ed77170588771395447712d80d76ed16b376ec276576db15c776cb0e1a769c2df57697716c7669d88d766599e976648e65763249c3761fbe0c7615bd6775fb99ff75d1f57c75c5845375b388a275b3684275b276cb759e6f81759ba8f1757c15b8757b427b7545a4ee753db126753d9d237536136e750a618874fc2b2c74fb0b6174f6ca9674e5882e74ccfb3b74a2fa2b7481cf78746ba5107449cff3742054457400d19373cfe4ab73ca5c4673b115d773adfbcd7393905273846ad473811ae573789424736faf3b7350bd027350610b
  | 7, 27 => 0x7d2d05e77d2bd44e7d1b52f07d09723a7cf4c2e07ce3ae547cd06a537ccd752d7cca044c7cbec3257cb5f76c7cb256a97c87d8097c84e8077c84b42f7c820a7a7c7b25b37c23bad17c2029847c0c0b0b7bd41fc57bafe2927ba20e8c7b8142557b7d03097b4336137b2975f47b2576ce7b1ce39f7b04fb0d7b0214637af2846f7ac1bb6f7aa039ff7a961fa07a7d6efa7a6bd4a37a61b19d7a5ee85d7a3fcd337a340f4e7a2473d179f122c379c62ab379b406c279b24ba5797f6a02796eafdc7963b2037951c4cd794b353979428af37918dfa5790891d378ef10b178dbb97978d8909078a2755d789891cd7893bd4b789069c578890ba9787a87277873da06
  | 7, 28 => 0x81d1258a81b4f33f81abe70981a5574081a03b95817d934381256e37811bac9e810f011980c5b52e80aaa7d2809785c580949afe808eedbf808b55a98081fa9a8068a71c805b63238056386b8046089c8025060b801132df800283407ffc3b297ff3c8af7fed805c7fec67fc7fe983307fd6cadf7fd14a377fd09ba97fcaf5987fb3d6997fb0f2bf7f97811a7f95accb7f90ca977f8bcac37f57232f7f3d52187eefbb447ee109037ecb136b7eb0e9747e91b32b7e77dbba7e7017727e6926327e2afdd57e2132287e15b55b7e06703b7dfd07c27df999f07df8a3517df3c2ab7dd60d067dc5a2a37db4c0717d7980cb7d5cec3a7d5cc7cc7d4e3ecd7d378e45
  | 7, 29 => 0x8664ebe786540f028637f7ee85ffa2b885f92fff85c832f485b0e42d859de35385948eae8587d9e08586ec2f85780f65856caf4f85544cfb854f3a69853d22c18515363584fd0e3384a7d93884a395aa848ec28b84634f1d845cf89d845ba2668454fbe984429ce5843b20bd843a91f1842a394684262c2c840f788984088a7583f1de8983ee021c83de312483d6039583d30fb583baaf83838609a68385c22c836d81598365e2d4835202188350ed2a8302325082f2d80182d15cce82c7978e82c7966a82b342bc82a40f42828bf77a826247e0825932b2823a1ca0823378c782332a758228e0da822272c48217bcd0820e3c7c81fdc04581f48fca81d54070
  | 7, 30 => 0x8b9acf048b90c8548b49d7fd8b3f71e28b0ddf498b0526c08aff43c08aeff51d8a8dcebe8a5432028a3bf7188a319f478a235ed58a093cff8a042a4089ed0fb089d100fc89ccc4f089c27af889beda358989378189875e8689848d2689812b6a8977d15d896a4d968966d5fc89610c0d895da1b289538c11893ddc5589398164892fc5558918490c8917f2e088e0429088ceeab788aac8fb889ae8658867d581885993bb885353ef8830865b882fe4d788047b4d87f7e19c87f609b987eaf21387c3573f8796606f878129aa877cfac6877a40218768329387338d5d871e77d3870e1ee386dd4ba086d345e786c1a93986b2724e8698729f8681b0ff867ba6d0
  | 7, 31 => 0x9092b3a090878eba90640328905d70b69040c77e90339a7e902eed66901fce55900d2dd58ff8c4bd8feec8c28fc374748fad9f5f8f8c34fb8f74cba78f608c758f46e4898f4624df8f2a89798f0203a28ef6f1a68edf9b238edcce3e8edaacf78ecb14188ecadbb48ec0e0678ea5ca8a8e92525d8e8d6b408e856df58e6050308e5d24088e41a7ee8e3b4eeb8e1f01a08dec55848de64b528de5585f8ddb50cd8d98dec38d738df78d4163d48d1ad4d68cfaab1f8cd9f3918cc22aa28cb9abe28ca663368c91e9898c85317c8c39b7ee8c2c3ccd8c1756d78c1648998c1646748c00c5668bde98928bda10a08bd6e0738bc345098bbc819c8bbbce448bb89651
  | 7, 32 => 0x95f70f6095df9cd995d9392c95b24ecf95a31e79957d76f49572c14d954416e29516f5c6950ceaab950489d794caaeb994bd80dc94b637b794b610c194b3b8b2949f56a5946c2759944cf59e9448cecb941ca2ee93e4d48f93dfc97393da595493b4475793a4f62b939a524a93936179936b05f4932ce0989317e26e93165722930b074092e42b1c92d82bf692d7faf092cb056892c45038927a8aa19277ccb792658adc9257e6929252db5c9241a2419240b817923f3abd922a4c8b9217048f91c7b7a691968c2e9195462e919322c99192afdf9190a86e916a7c6e91553ff891439cc49128ea5f9118096b9105143c90d76ec990bc1f2890bbd74590a9dcc7
  | 7, 33 => 0x9a2e88599a1e947b9a0233e499fcc70299bf8e7299bb4e9599b78c5099971e039994e5f3998d29c7996c843c99602263994ef494993a42ea9904f0cc98fe7ecb98fde86998f4eaea98e0564898cfc64e98a48de098961743988b2fa99863d011985a58f7984df3e19836403e9834fa3298345775982ceb4198274bf39815e62597fbfdf497f28ed997ef572597cfa42f97cb7a5497c2bb1497a174c6979a17989798dcc09796b9309786fdd397487aa49747cea99736c7349725c6f2970316909701ea0696f733da96f28bd796e9205996e8ed4b96dde1ff96da8aaa96ad80459695e8a89691be4b96906870967389729657cfba9643fb8f9625db1596193021
  | 7, 34 => 0x9ed7abdf9ed682fa9ed58c039ed5739f9ed41d539ea606dc9e9514a29e8e28539e8094ff9e750f609e63c0919e5677459e5230439e4c5e279e333b0f9e1b2b1d9e15caf89e08619e9df9cae89dc7ec099dc3fd0e9dc1fdc39d995fb89d8ffe409d845c769d5aef1e9d502d019d3677f39d2c51e19d2a1c7c9d1b1b219d0991b99cdf7b0d9cd6c0c89cc7cbb79cc332399cb06eaf9c8e39ce9c8a06e69c58e8729c3c9f569c18a2e59bf53aa99bf457299bcd63f39bbe73419babe06c9ba846259b7d86409b4e2b7a9b437fdc9b386f659b27209e9b25831e9b11eefb9ae6baa79ab83b579ab0b0bc9a9639899a78d5209a723f269a5b07d89a4ce21b9a378794
  | 7, 35 => 0xa3a5b1e3a39bb63ba38ea5d0a37ab679a377b9c1a377019ea369c737a35b8aa4a35854f4a353a2bea3437704a33d1983a33b7a59a3342665a3292f8ca32828dea3188932a3007260a2e65570a2d57237a2bce295a29c44ada26f773ea23f3623a1d6e96aa1be13d7a1a6336ea1a383cea193223ca18aee01a181d8fda17be0bba14e0546a12bd01da10ad281a0fb35bca0fb284ea0ba0d73a08c63d1a087ad58a0800c94a07d9344a0791c28a078ffeba06070bda04bfc46a0494e39a0425836a02cfc65a02465faa001d576a0004d009f814a4e9f7c18969f774fc09f7390d39f5f5ee89f5cacfb9f4d7df09f2269149f20d8789ef9d1619ef23c439edbb6c1
  | 7, 36 => 0xa774d01ea7610cbca735391fa72266a2a7045a05a6ed440ba6dff239a6dfec6aa6b1c964a6ab782ea6ab4e93a69b3c7ba699eb9ba678a189a670b501a65b7820a64af90aa636c8d4a61dbbc5a6099794a605bee4a5eac8c0a5d91130a5d01e12a5c4a36da5a40c6fa5946c5ca577a744a55a8e35a5406b4fa52425ffa51151eca4ff1265a4f6a5b8a4e73d4ca4d83195a4d67f95a4c9c69ba4bdf210a4b66944a4ad6629a4a79210a4931fa6a47edaa3a47c058ca479ea19a46448e6a45e5e51a4497de4a444af26a4390691a429b105a416a37da415d1b7a40f88a4a40d109ba4077c7aa3ed6193a3e3e16ca3d68f06a3cd363fa3bd6644a3aca6b3a3a7f6f7
  | 7, 37 => 0xac67ebf0ac4e05e3ac42d2c5ac3e15b9ac32370fac236dc9ac11010aac090402abcdda4aabb9369eabb03100ab73818eab7121ecab710601ab3a8c8cab38ee70ab2e5c94ab220d79aae8e0e1aae1afd5aad0809aaabb2d1caab8da90aab1712faa98a20eaa86e1d1aa34642caa1e9006aa1a357baa14397aaa0fb4b0a9f04727a9ed9174a9ea820ba9d4e243a9bd5656a9b1b1d8a9a6db18a9a31762a9664a9fa91cac24a91c7d0aa90c2c10a903e65aa8f2d313a8d35597a8bc5aaca8afc233a89c9ee0a89264e7a88d1a37a8723a75a856acc2a83453eba7dbe306a7da7e2ea7d80043a7d0f710a7bea0e6a7af61eba7ad4999a7955f28a78c2139a78334f9
  | 7, 38 => 0xb1ab36b5b16f96a1b1665f02b15a3e27b1418643b121d001b11c0c30b1198946b10611ebb1038972b1007491b0f96e68b0dbd112b0bc8d3cb0b876d1b090e761b082bebcb0781e86b072692eb0380906b036baabb035523cb0347324b02df9aeaff810b7afe88e58afb134b8aface793af8711efaf7473daaef68793aede08a6aedb2019aeca9763aea34dd8ae929545ae5f7f97ae5a88d2ae556299ae38b0eaae23d15bae1a471fae1243edadf9d97dadf7eaeaaded6854addfb48eadd728a2adc5be76adb0e000ada76787ad81ab2ead54d23dad4c8562ad2e737dad04700facfe5589acd38e56acbdedd1aca9c41fac982b46ac8d7fadac8679b8ac72c2c6
  | 7, 39 => 0xb5dfd923b5d7770ab5a9fbe2b59f6a6eb58d36cab576ce45b56b7935b562652db55eac2db5518d4eb549a748b548296ab54336f1b5231c49b5189f96b508f8ebb4ff54d8b4fa7555b4c9829cb4c15fcbb4a304a0b4a05b6cb47c4173b46ebc3db463be1eb45d8f95b44b97a0b40f1b8eb4080780b402af0cb3fbf2cdb3f635d4b3d0dacbb3c9f28db3b3a5f6b3a11f75b38779d6b37372f9b3613ae5b34ea724b32cdf0eb31cb9ccb2f024d0b2dedc73b2ca3377b2c1254fb2a1b714b27fe1f7b27caea1b27a1f8ab2553031b248e63cb2434c9fb2425dd6b23f72d9b23f3350b22ffbcdb22d23c7b2261a1ab211c216b2107dc8b1eed1ecb1e21623b1bf0f7a
  | 7, 40 => 0xba6c81d5ba55f119ba4c41cbba46c285ba269edbba2074f1ba2021abba16d276ba0654e9ba0192a8b9f6140ab9ef58b8b9edfb63b9eaaab4b9d54e0bb9b75459b9b1e844b9a112eeb9645d03b95b88d2b953f672b93efce8b933d3ddb93153f5b9307575b92b8342b915878eb8ffe046b8fa71a1b8f1fb70b8cc834db8bf67a7b8a560e0b89ae7abb89ab1cfb8914088b8913e5fb889aae2b87e425eb87a735fb841facab825c942b81aa9c6b7fffb06b7fa464eb7e8f329b7a5259ab7817d38b7724515b757b192b7078f21b6eaae33b6e8cd53b6bf1dadb6b2824bb6a98743b6a4def2b673ff51b637e060b636d5d8b6135168b5f0e7a4b5ece4f8b5ea183c
  | 7, 41 => 0xbe7edff3be7c1aa0be6b6911be681f3bbe44f690be1b2ffdbe17ca27be135a23be02f7dabdf5ef6abddb71dabdbad392bdafbde1bd8a01b1bd80dd21bd5e3df5bd5d6ba3bd54e80bbd440303bd40faf0bd3ed9a9bd39449fbd302a97bd29a806bd0b1536bd09f73cbd03aab6bd027d30bcc59efebcbc1958bcb359f3bcaf334fbc935aa4bc8076ecbc719643bc6daa7bbc570e35bc4e2737bc442b1abc39716dbc375c8abc32fae8bc246f19bc020913bbaef544bba4700ebb9b2778bb96df71bb92ffdfbb8a942dbb72b8a1bb70ef82bb6183f2bb51fbf5bb2ca999baeb8ab7bad24202bac84e5abab81c7eba971dbeba963dfbba88c375ba788521ba6deac5
  | 7, 42 => 0xc376483fc358c25cc33365dcc312cc0cc3053673c2fc9e6dc2e4fa1dc2d9a7aec2d632a9c2733229c255c9c4c23fa358c23e4c57c227f392c222cb24c22223e0c2202a69c216d3fec204c978c1e16c9ac1c5e680c1a0e0e3c19ebdf2c1965639c19443b8c180f680c17debc3c15d770ac15d69b7c13aeb88c124079dc10bfabcc0fea85cc0d61b42c0d543d1c0b20827c0a42101c09e7c9dc039d04ac038351bc023fd59c01fc59dc018e0d8c003104bbff96350bfe95bc9bfaeaed7bfae3aa0bfa8576fbf96e709bf8c6583bf666772bf48aac9bf2d4721bf247a5abed74ce8becf7566bec85db1bec1720abebb4593bea4f430be9e00c0be9cf1babe917527
  | 7, 43 => 0xc84b4898c83978e0c839636ac7eb5875c7e8af94c7d58360c7d25d98c7c4a00ac7bf4985c7be79dec7b25522c79ce800c7683d68c76384a8c74d217cc73aaaa7c72f3661c72d905cc72931e9c720e6cbc6fba77cc6efeaa0c6c3d7e5c6c1fcf5c6c1715cc6a6c1e6c6924f56c6773314c6680c5ec663f336c64a7ae6c62e748cc61f93eec61896e8c61539abc6123fecc60d3c60c600f533c5fbf0b1c5f81a96c5a131b2c59322f3c573872cc5722a56c567e2f5c56088afc5485881c5451627c52bf4e3c51c52f1c507f400c4e997e3c4da5fd9c4da37fbc4a19727c49eb2fac4624078c4441e8ac40713f4c402f046c3e7cb06c3cba139c3c017b5c38dfffe
  | 7, 44 => 0xcd58f3a7cd579cfdcd52b9ddcd3a605acd2bef0ecd20ae0acd185292cd00edb8ccd3553accb4ef6eccb2a447cca4d208cc8be1b3cc833a01cc5e7429cc5b6b4bcc4c6966cc33dccecc1fbd53cbe4509bcbde156bcbc422b2cba75d9acb9df8b3cb9d55c1cb889e2ccb86856fcb7f47d3cb72a5c0cb57ddfacb526b92cb43a7bfcb10e7f7cada2309cac74a1fcab05f13caa15cabca88cfa9ca6f3cb9ca6f0effca6be033ca653588ca63e826ca624ed1ca59675bca3cec25ca36f72eca26d134c9fa2a70c9e8f972c9be702fc9657a82c94b6f71c94b3507c9463b43c93b38c4c92cff4ec92bc8afc927a71fc8d6ae13c8ab97f9c8757159c86d5366c86ad1b1
  | 7, 45 => 0xd1fc1d95d1fa8119d1b7a653d1763c27d1693c48d1651eced154f218d14f60e3d146c79dd12a175dd125fd31d1210f47d113c0cfd1139bb3d0df9956d0d67f60d0cdcabbd0b9ccfad0aa3c19d0971625d076ca1bd0611855d040a866d00ae15bd008f837cffdc9aacfdcd521cfc73533cfb9db81cfa3d3e2cf986dedcf8d470dcf5cf82dcf55d13bcf497608cf25d197cf0c19becf043061ceff9811cefa6ab5cef5f65dceefe553ceadde0acea4c281ce85bc01ce7f4720ce7a4fa7ce3a87b3ce356fd7ce1c6275ce0742e7ce063f50cdf68f36cdebb5cccdea3041cde59355cdbd9ad1cdbd775ccdadfc3acdaaddabcd9e00d8cd8c5bcacd824cb9cd81d748
  | 7, 46 => 0xd5bfe599d5b94604d5a6de4ad569f46ed560f8b9d55361d8d55170bdd5467200d5414821d53f4972d53e0a71d53dd31cd531e277d52e9831d5192179d502f0fbd4f6957ed4ea0417d4e84cc1d4dfde1ed4dfaad5d4dae212d4cbcd11d4b75833d4a96b8cd498697dd484ff45d47a76e7d43823e3d42d2164d4258fd1d41d1eaad40c907bd400608dd3f30a0ad3e049e2d3c9ec50d3c896b3d3b455d9d3b28509d3af9360d35e29d3d3523659d3219e75d2f78d71d2e37a68d2de2c9fd2d1d9a1d2ced52ad2b9b3ddd2adaa96d28c2cbad279f976d27593f5d2676a31d25f6f7cd255a075d2491cbdd248e641d24009e5d23ff323d226baa8d22167e9d21ab676
  | 7, 47 => 0xd958dbead945be9bd9441935d94260c2d926efc7d917a616d8f64ec9d8dcb922d8cb8ae6d8b9aed2d8b2a7d6d8a8512ad8a20fb0d8967328d873e047d871323ad85e8ec0d85a93b3d80cdc4ad7fedda8d7fc9dc4d7f75df7d7e3fe0cd7b3785ad7acf62bd7a86b9ed7a026acd79f52c8d79e31a5d793f5c4d77a1e38d7791a19d76ed25dd760c81ad757c536d74f2b28d74646c5d743b827d73ba557d73ad6e8d73279e8d73058a1d726f30fd720f6f2d7166e94d6fb7634d6f4f1a8d6e307f5d6ccd28fd6c9e4bed6c141add68405e5d683c65cd6648e60d64f8305d647bc50d6476738d6369f92d6024d00d601f5cfd5db65ebd5d8fcd0d5d05dd2d5c79e67
  | 7, 48 => 0xdd6993dfdd558afcdd387e0cdd3076e3dd1a19d6dd131c61dd0a4d36dd077a8add07576ddd000f29dce7b89cdcce3deedcaa2acbdc88c915dc7bc5e7dc5f0bb5dc54f145dc519506dc3c6363dc2c01e4dbc61044dba8d152dba4c7f9dba43849db92a115db7d7db0db689cc1db2dadbddb28d332db07b11cdacf3283dab76137daad9165da905ee0da80fdb6da65a26bda659518da64b752da4ea314da3a94f5da2b003bda2073abda17dba5da0dd384da0d5cceda05e62fd9fecd6bd9ecc73fd9eb06c0d9e8f72dd9d8c495d9d5c2f1d9d0ea4cd9cdc0a5d9c4a74ed9bccae0d9bab31dd99da9d1d97db492d975f183d9712fc0d9636244d95d32a2d959898f
  | 7, 49 => 0xe190677fe15143f9e1430925e13c2f14e139a4f0e125d89ee11ec074e10febf8e10c4b35e0f7a935e0ef112fe0d910e1e09f07a3e095058ae074b2a9e06ded2be06c5c5de06c2d80e0660ae5e030bf19e02ac97de0274b70e0252178e0233c2ce006b017e0009cf6dfd7371cdfccf343df9cb41fdf88909edf8210aedf6f46a1df608cb9df5f058edf575d0fdf567410df563455df421012df3896d7df28e2c6dee4e56ededdbf48de9a9075de69b789de4ab6c1de4ab3f3de49910ede48d3c8de3de148ddfe2288ddfbe353ddecdfbcddea9e3eddd8a08cddd893a2ddd45057ddbf3ea0ddaab8eadd876e61dd839e8cdd838ff4dd834da7dd7bb30add743f75
  | 7, 50 => 0xe5d8c8a3e5addb97e5a40a24e594b457e58cd68ae570c6cbe56f571be5663a31e55b1fe4e53526b7e4ffbc24e4deafdfe4d82c03e4cba201e49c7d86e49264a9e4795ccee4560231e44b74ffe44ae653e3f4d8f3e3dde64ae3cdc539e3c8cc15e3c55cade3abe3a5e3a842e2e3a1bae8e3908971e39049e8e37cfa93e3754ea3e3743037e37224fce36c1588e365c8e7e35dbccbe3587f8ee352fb71e351ffa6e3408f93e310747ae30a2e91e304881ee2ffd89fe2fbe6bee2d3b84ae2cfaeeae2be887be2b4d9d9e2affc1de2a41a2ee29d60d1e29814c1e28c34dde25fc309e254b33ae24cb581e217d2a8e2113cd2e20fcd78e203f820e1ee4aaae1b31a93
  | 7, 51 => 0xea46d963ea11b4fce9f75775e9ec327ae9dac17ae9c5e798e9771bd0e9680846e96793c2e9475033e92c7b0ce92bee69e91ef2e5e9137b26e8feffc1e8fd16b5e8ecd4bce8d7d9e8e8d293d0e8ceb325e8c15cd3e8b8a9b8e89c39d4e89a8c78e8891219e85b1eaae83eff56e8341716e832b51ee805f7eae7e7ebb8e7d4cb94e7aae1b6e78b4037e7752a62e76fb3e7e7653356e75ccf32e7477251e743de85e73a5ec4e7319600e70d12dfe7083e71e706130ce6e5f581e6e37b06e6d98107e6d00d6ee6acfeeee6ab3c5de69eb9bbe674f5c5e669b62ee65fc628e6572871e64ac108e6321db9e62afd97e62a6f4be602a5fde5eb8390e5e573efe5db8dea
  | 7, 52 => 0xef02a94feec5a5f9eebaa48ceea87b32eea0a1f4ee95eba4ee8e22fcee732456ee6b6440ee25ce58ee1cf646edcd4c1bedcd3ec8edb91fe0ed9d3a1aed8e5ed8ed83200ded72b936ed716ec6ed3204bfed207164ed191539ed0a1608ecf84eb2ecd3c51fecb7bec1eca5b675eca50c85ec9f298eec748963ec6d350cec693861ec67248cec617588ec54dfacec51f2e9ec475a7bec388732ec300be1ec2feb81ec00b598ebf20c9aebc97b93eb4c0947eb2d3a73eb258a25eb24901ceb1b9dc5eb128e3feb0ebcaaeb0e0c4deb0dd5d1eaf2672bead2f755eab5bcb4eaa691aaeaa60978ea977200ea901380ea8e45c6ea8b0819ea80316dea7a46d8ea5c8ed3
  | 7, 53 => 0xf3fe71c1f3b35803f3aa7fb8f3a18b39f38e966ef387b482f379ffa3f3548d9af3499f4df345ed46f335982df31ad4f3f2e50a90f2c5aca6f2b4704ff2a2f1a6f29b9c7af28eb6d8f28214fdf277ae06f2658af6f244a56af2143535f1f2d34ff1e1ff67f1bcef0ef1974ce9f191ebe5f16602b1f1553918f140d8d8f13e303af133e81df131e351f1223340f11c57ebf0f73753f0db58ddf0d45e45f0aa3d25f07b00b0f0786fdaf00c5c2bf00af416efef0c8fefecba55efe5197aefd579e7efca7bc8efbc7fa9efbadd25efb6a2d1ef9e19edef9c7106ef897ed9ef841811ef749003ef6d3816ef6cb9c1ef6c4695ef59390def42efb5ef2c4ba9ef088437
  | 7, 54 => 0xf7ca1f84f7ad9c3cf790dc89f78e2c79f7897856f77cf910f771d6faf752ef7bf7489badf7405eb0f7280d74f721c467f71c5d18f715ba8ef6f8f982f6df16f7f6d86ce0f6cb9ebcf6accfe8f67f0c59f663edcbf658d84bf64a927bf649b3bbf6441ffef64313fef632c59df62b7671f6183583f5df8decf5c1e1c3f5c179bcf5bb007cf5b6cca0f5a7d3daf5a42cfff598b56cf593cb4cf5792c5ef55a1bb9f5517bc6f5463eaef5435171f5379427f537094af50cc7bcf5081cf4f5057f26f4ef4994f4e01d13f4d38af1f4d2c25ff4ca2576f48f7cadf48973a9f479d1bef479c2e1f47045eaf46954d9f4412351f43dbec8f4249bfdf40950dbf40563c6
  | 7, 55 => 0xfc76d98afc6bbd17fc661f1afc64c065fc4fe27efc4c8365fc4a8ea8fc48ceaafc22ac5bfc140678fc0951a0fc076408fbea22b5fbb4febefb9e52a6fb899544fb81e55cfb77e7ccfb770cf4fb74ebadfb700c94fb66b237fb400940fb34881dfb346c80fb2ae354faf35239facae7cafa73bcc6fa593347fa3bd091fa2c11a7fa2b653afa270ff5fa14bb24fa0dcea7fa00c6cdf9ecc352f9e4ca92f9c30914f9b10c63f9b0fb72f9ae877af9945c23f98e17f8f9892df6f98005c9f96331a9f95f234af95cb043f9586b22f9357504f90de721f90c7bc3f90987e2f9069e58f88f22baf886cc74f880938cf83ebdf0f81bd96cf8125a04f7f98a9ff7e27ad1
  | 7, 56 => 0xfffd76fbffea91a6ffd3e6f0ffd28b01ff994f51ff5a82e1ff586824ff5115eaff3f047eff2cda2aff2c297fff2b1764fee87b12fee5c5a4fed7c78cfec9aafbfebd19f9fe925bddfe86355efe84e19ffe620a05fe5cf675fe57af89fe4777effe4335b8fe392d9cfe17943afddc695afdd6aca8fdbfcb4ffda8e920fd8c2e70fd84f366fd704670fd5d6f50fd5bd256fd402c5cfd120c0efd0dde38fd046c4dfd02ae43fcfe41defcf60716fcdb0634fcda3283fcbd7447fcb40f06fca8f492fca7b63bfc8f0305fc8e155d
  | 8, 0 => 0xb65a85a0b2a6ba20b2993850b172fa80a82176e0a6ce5cb0a64cf170a643ae40a3be3dd0a08a04309ebdb2b092b8f9c0927e32608f86c7308d6a123089539ba08950e43087a92bd084ac7d9082ff145079868f00793278c07710613075fa7be068f62ed066a8eaf064642000617e63905e9753405bdf1830577d0a305495f9e053728e705139941050a336704bf360b049046450454a631043f37c40413f7c6033977490277b60a0277a19402545a12023b2f120189e0420158bbbb014df15e011295f0010c547600ebb82900de250d00d58d0700cd92f600c1da4c00b084d1008213cc00731478006abfe4004058890037ac000018dd2c00173af10012b064
  | 8, 1 => 0x1722cc2d16a6462f16358f381621da38159c4985158ab62a158359ff1580106114f566e314b9c6cf149f3611149a30471462bca9145f7d2214556bda143328651419cbc6140be64413b047101386f6e31385e28b132c00b9131c22af1310d67013104e3e12db873b127c0d1912619c3b1211f22111d94f2711d1d88811d01b4311a2a76411675b7b11137f02109e5bdc107e852410409b26102387df0fee6a6f0fbb5b380e92f28b0e73140f0e4fb8b50e3bbc5e0e1f197c0e01e1400ddb0b910d9f6b7d0d5cb0470d3be56b0d35e6c70d2c34290cffca580cfa1c960ce3a1940cceeee50cc041780c5fb4c20c5049be0c482b100bd7b74b0bd00dad0ba1486e
  | 8, 2 => 0x21e7683221d7fc3b21cbe98421a6b3d3216ebe182163d27c2147529c211dff0c20e1de62208ecb16207c9eca203da2e62017e1021f8c092d1f4f14e61eb12ddc1eae64c41e8d7e0b1e35f3271e32c8bd1e083b981e0782221dfe10121dfa53131dcbe20e1d90ce5d1d7eef7d1d2354dc1d1995c11d068fc41cf90fc21cf87dfd1cd92ebb1cd1a3d41c8006ca1c7609331c59441b1c25709f1bc10fb61bbb5a841b5c3c411b3864871b2f53181b28d11a1adf64641a68275a1a5d18151a0191af19f3583919f04e9219678fbd19617c19195342a318d5444418a750cd1884d9661866b64a1822065417ded4c91792595d176cee151757bc72174287f917419b01
  | 8, 3 => 0x2e402b722d7eb65f2cfe8baa2ce5cc8a2ca5f3622c91b97a2c89ff622c6534b12b8df1b82b7672112b4031802b3a2f9d2b00ede02aedf6af2a9d5e432a60d84a299086d829860cfb2971b804295570fc292a725a28ed15c028aa56f7284791a42813a7c1280a416127c86ce02773853727500a6a2740825c270e153b26919852266dffa526090c9525f302ce25b927b025998c78257c50d4252a7312251dd74624e2373224cf052b2478b27c247396662471a8ce2440c928242c3cd824188f442410105423cfd49523c969c6237910ba237879ae235b4fbf2342f58f231d76192300b10122fca62922eca22922e9eb6b22ae0416228e34cd2239d3432209d19c
  | 8, 4 => 0x3b871b053b7d958c3b66303d3b38d1943b3434c13acec12c3ab3211d3a944df23a50f01e3a38b3513a2fa8e23a1bee393a05752039f6b43839c9d50c3960505639126c7e3906702438e726bc388dcca53878c85f386f5ad5384527ab3827ee0d37d8cd5637b3d72f3797dc023751041d367185c23504ed1c34d0a83334ce7dfc34a00cf7347c531833fc92fb33fa85f133f2621c33bda9ef338d7836334f4752322c9c64321f9e9d3211652731e3fe89319a664031836e52317a79d331695f9d31608b22315e6d0d314651d031068c8b30dc582130c4797b30270e302fe0b9ca2fc44b4a2f9ab8592f626d3d2f24a9ea2ee6632b2e9f1a022e76dd162e61ab73
  | 8, 5 => 0x46d85e8846332378462e98eb462b12df45f771e2452200974510a4ff44f6d2e644e8257944a9d8474493f36c448907254396e01d4368387f431eface42e35aba42a55cae4291af4942868dda4279d604420de09a41b954a3418ae39e416b837c410fe8db410dc2ff40f323c340e51be540cc40d240c863e540c5c8ed40b0974a408cc3d14070ae34405819524003b0793fc26b603f2c22293f1d96c23f16798a3ef082153ed8eb393ed789053e9dade73e86fd5f3e3f48e83e3944cd3d70ba303d1b38973cb865853cab3b713c8c6c9d3c7b23013c369c323c34df3a3c184fef3c1289173bfdefc83bfafc1e3bdf20f43bd8e72a3bb6621b3b9177683b8ce606
  | 8, 6 => 0x55753779555a86205539458554fda57154d6727354d0b2f8549ad25f549420bb546ba13c543b020354314da953f6f41853e07d8653cb4be353bb540453adf2bc5351cf4e533f63ac533331dd531e003a52df7c0652cf2707528dd2c451f39fd2519ed554517b26a4516c8299514654295122e7135111f170509dfff5502359954f82f0914f82b7604f655e0c4ef289aa4ee2bc574d5ee8f14cd27fc54c58b0ad4c45d5dd4b11b40a4aad6eae4a8961ff4a76d9e44a4f86e149e94c6949af714b496bcee64968e4d349555fd048bed9b248b8297248b221a548a138c248939e9148938a1b48685c0e47e94ede4798003a478767084747e3be472e7e7747283cfd
  | 8, 7 => 0x626bced96264b51e624a97686231f3bb62024a2361d1a33761c86f056190b62a6188b8df617824c86131a82e610512206097cf70607c86716079009c601d7a36601d656c5fd269615fb9fdae5fab27c35fa4d81e5f7d64a05edbf8195dfabd505d918e7d5d88d69c5ce442d45c611eb75c547b085c31bbaa5bfde45e5b945d275aff28a95ab747e55ab618ce5aa291025a583a115a376bf659da9ec359c56d2059c5270a59c099e659b785a359a1cb1259868d98595b672e59122a2e58c343a458bb51985894d29f587d84c258140682580f5fc257f537ae57edc10f57e926fa577513cf5760eeba5704611556ba446356661e475633740755c4acfe55a30019
  | 8, 8 => 0x6e0f76f86e0c18906dd1fc7e6db70c7b6d6bf2f16d5c6ae36d29fdc26d257f696d24b0d56cad80d96cacef1a6c89e82c6c2e5f6b6c078e116bd1d05a6b98395b6b8e49d56b6efd486b67fcb86b122f7b6aeaedb26ae3be766ac4f2876a8f7eed6a8dd1136a8d91556a81586f6a31722969edbb7d6998abfb691c4c0168c0b16068a3ec486808822967daac3967c29c5a678dbf05677f119867624c80670c5de266c6fe0366a25c4a65a7f1b4656c8a7c6560d87f65266fab64b99d7b648737326462b50a644bc5616419f899640412ce63edbcfd63d9eb8963b6c334638bafba6373ede5636ca9f06332ef67630997f96303779762af83a562a76eed626d93cf
  | 8, 9 => 0x7b493b557af43a037ae6790d7ad3bdb17aa6ecf27a9692c77a467e0479d919fc79c9e27979c4b23d79b972a6797593ea79544009793ff9c279061ea478fa598e78f424d378c9fc6c78bca7017859d3ef784884eb783b872477ffe71077cd118577b7dfe2779f56d97796625a777c8f86777a559477623a57773e5d8b76c3ecaf7608015a75e033d17545a4ee751961a774ec57d07492c59d744c5cc7743f0c2773cc1dbb739f111e736fb84072b0652f72a9ad4172903af6725e3fe371fa139a71925a98718778207179741c715c1a077119ad5870f5dbfb70f3e5f970e0aa58708e54b0705ab8816fd80d906f4948976f2c5a3f6f1918b96f08fe476ef8ac43
  | 8, 10 => 0x8701046c86fb144f86e8295986e1b17486aff2b3865afeb9864bd7ce862ad06985f0f54b85544cfb85480ab08514c833850c6a9c84a2e5e6848ab93c84677c8a844c6c59842705518410cc4583f8944c83e2842f83a7478f839a5b0b8339980b82abde0182a0e46782703ded81a8ce8d819c95a78193b2e781893f64817e227c816f34b7811e8cb680f77de880f3754e80dde07080d3927180cf09a48077f7d0805b32b880576852801132df7f99ef7f7f2258ab7efbdaf17e5b863b7e584fb77e2ce4147dfe730f7dec1d2a7dbb70a57dac4b4b7d86cba47d7f986b7d5127667d10b4f17ccece6f7ca5bef37c05a95d7b901c807b8c35067b8a58867b55b462
  | 8, 11 => 0x963df31595d46e5f95d4333995a31e79956aae8394c3cbe194882bcd9478573a942b14ac9425c85f93c2b97093b962639322a3da9309a8f892e66b139275bb0c9257562592168f8a9201b64591be907d916943e19161bb3c915b0a6b91341b4490a9c777905522e1903509b78ffb37228fc696028f84cd5a8f63c2f08efd6b548ed411f98e8444958e5b58088da4a0398da34f8f8ca1daac8c7af5e38c1f5b428c085e7d8c02962a8bdcf9e08b0ee9708b0ddf498ae75af38a83d4e18a319f478a05908d893ac78f893a5f558912d88688e3b4d688d0f3c888ad97d088abe5ba888972e98873cb3188553b9e884897f58829c9218810e076876698928706f82d
  | 8, 12 => 0xa05d76a8a0120929a002903a9fffde659ff6874a9fe10f919fb5a3069fa6f5999f9478ea9f8a30819f7dda0a9f68a8679f3a0d589f2313169f19213d9eff3b5c9edd81299e75c76d9e3c3a429e27089f9e1dad089e15caf89d90fc569d666ff29d5b89a39d43c23b9d40370f9d34bf6a9cfae44c9cd4a2cb9c4f5c8e9c2d8d1f9be095859bbee8a09b99ca9f9b9120009b8041769b4e3c859b4242899b13d1849ae4f72e9a2d69a299fc660d99f9873899c0a15499b818a89995af2599673e20995c7e07994f1a64994468d6993fb8ef99158ad698d9eac298d8ebcf9870660c983eef029838f0c69810b0c7980277519793c34c975135ef96a5c51296799329
  | 8, 13 => 0xad4d1b5dad121dfeacc73d63acc67250ac08488cac06c499abe0c65eaba741d7aba5264aab887303ab5c56b6ab4651e4ab3ba194ab2a3094aab81ef7aaa63c4eaa527612aa2d017ca97efeaaa92eeb01a914ec98a9100cf8a9015c32a8ec3f60a8cb6c2ca8667fefa856acc2a7fff191a7ed4b39a7cfcdd5a7a4a166a7412e11a70358c4a6b9760fa6aacc1fa69993e6a62f3f7da5def07ca569f1a2a55cca38a51d3453a50e5701a4f191e9a4c9dc0ca46e416ba4517c53a36c5929a315ebbba2f89961a2a63d0ca268a012a22a26a8a227ae5ca219cce5a2197813a21581d9a1f99f92a1eb070ea1b579ffa1b2aec7a1943298a0d3306ca0bf54d2a07d9344
  | 8, 14 => 0xbbe79520bb7ddf0abb477f8abb354a2ebb2a57afbacfcfa2bac8c868bac7849dbaabe707b9fcf4a5b9e80642b99334c9b990c0b4b96f5902b942eb94b90bd2f0b8e4649cb8c595c8b8472d5db82db93ab7965830b73595dfb735207ab71feed7b711c482b68033b8b6032389b5f3f617b5d464eeb5bfb504b5b50a7ab5b1ac12b565311eb54842c6b5303672b4cd6360b4a3fcb4b482eac9b47e50d6b476c6dbb4412539b42017b7b3efe003b3ede505b340995cb2c8d7a1b2be76c8b1eed1ecb1e21623b183e53fb06ec013b035bc26b02493b6afae15abaf83ab41af74ec45af49d023af2bedffaf1db489af1d0939aee2f3eead7f7afbad7f5a9bad6752f9
  | 8, 15 => 0xc5855fe7c549bfd3c517c378c4abe8d1c4963d96c48acafcc4776ec2c3f62800c3d7592cc3a2b42bc3645ed2c328bebec31187b3c30fa715c2dc83ecc2c75249c2bf3a08c2bcb9dbc29e5fdac29c82b9c2795133c26c78aac26484bcc1f11431c1b73913c151f6aec149ce2ac0efa638c0e63171c0d480dec0a08504c089b454c03029d0c02b4a30c01a211ebff50283bfe9b94bbfe5cb00bfd55b2dbf90143abf670918bf48148cbf2edc2ebf100d5abed9bcd6bea81983be833bb1be0d633fbde8fa0cbdd4b347bd87fe90bd4c5e7cbd392e7ebd2c63efbd0f9ed7bcf0c3dbbce2d9c6bcd3fec3bc98ec52bc873f25bc6a7a0dbc38718bbc281fe3bc23e9e1
  | 8, 16 => 0xd3c4eec4d3a829acd3a2db53d3833d98d3607d44d2781cf6d24594e7d2244704d1e2c1d5d1ab700dd186c1d0d17670d6d175a1a3d1706509d128a8add1269f72d10c1cedd106e3a6d103437ad0c31960d0b224b7d019a6b1d004750ecfdf21a2cf881a55cf7084efcf6427dacf56b016cf511c5ecf043061ceecdc4fcec360adcea57d58ce6ba23ace62e738ce2cc8fdce234b17cd20ae0acc8d94e3cc464840cb926da4caa1a423c9fd13e2c9ca4098c99bcf93c9657a82c95bff45c8e7d80ac8b6410cc8988117c888a0d0c85ea5f9c85a2fcbc7dbda26c7cc73b7c78b1d3ec740c7c0c7104ba2c7027fbac6c56eabc6b6a2edc6800fbec62c4289c5c03c17
  | 8, 17 => 0xe0bec56ce0afc56be0930053e084ee8ce0152f3adfdc89dbdfb3be4fdf79e331de41bbd0de2c994ede072aebddb3ec0eddab8c32dcd90103dcce02e4dcb44a84dc957bb0dc887696dc78aa70dc724c46dc59db9cdc480f84dc1deabcdbf056e6dbcb7fabdbb64e08db34783ddb2b6a15db21a509db163872daad9165da943fc1da41b0e6d9fce9a7d9dea1f7d9cab7a8d9a671bad93e8c61d91cca71d905b277d8b9f75fd84e36bed840fac4d8327811d81296aad80fe8b4d7da7904d7a911f4d7a0ffbbd7852c68d76a8646d6641e43d6622fb0d65cc860d64eeca0d61f7effd5efb305d53dd31cd537e7d6d4c45b94d477408fd4208965d405a20ed3ca01fa
  | 8, 18 => 0xeb83b444eb391cdaeb1b118eeac06f9aea9e2ce3ea6ea30aea4bb160ea3d7e83ea0b25a9e9e891b9e97ecfd2e9763f82e908c163e8da460fe8ac9d5be89cf02be8696b27e7d16286e7cae9a3e7b2ef8fe79cd046e732a277e70ad7efe6e7c04ee6e16d9be6ca4e6ce6be2f5ae6a5cd87e68af3d9e68949dbe66e16dbe65118bbe63c48d1e5f1c72ae5ccaf69e599c291e57c90a2e53efb9de4dc7b0ce4bda4a7e491aff4e45822c9e4435d46e439958fe3f4d8f3e3e85e36e396119de355cf7de348632de3016284e2ec0fa1e2d24b33e2b1074be2a2ceeee24bfa0be1f58345e1bce15be1a00835e1818708e17e6240e16a250ce1531603e10b600ce0c0605d
  | 8, 19 => 0xf6cffd84f680fb72f6708416f6434438f63adbedf5f6a090f5c3386df5c1e1c3f5bcfea3f56b327ef55cf908f547d686f53d9a00f51ce90df4bf6639f4babccef49da91ff410ce99f40d7125f3e98c99f3e69ccbf3d45af6f3adec85f39b6382f39b4322f398bae2f38e5f5bf3833b80f34cd559f34467cff32f362cf32e0685f2e325eaf269c5e7f266e45ef1fcaee5f1c10ed1f191ebe5f1578a1bf146191bf12580fbf08585f2f0559d3bf04a7ac4ef10c195eefcef24eee6c193eece37fceeb4bfaceeb3483feea9ec6cee85c37eee1bda18edb29d47ed71a877ed28ea7aecfa7975ec723957ec6d350cec5cb156ec53250eebf55d91ebd223c1ebc412ae
  | 8, 20 => 0xfffe3a8affccff60ffb82d63ff8bf32eff8b4189ff823013ff29201cff10122aff069d00fe6c91c6fe62c681fe49a1c1fe0b99fffdf1af4ffda2f005fd9a9d90fd79f870fd5efd7cfd510901fd02ae43fcf578c6fcd759f5fc6aa553fc4a8ea8fc375eecfc37445ffc1f0c10fbd1983afb974956face7c7bfabfe53bfab4de0bfa660d3ffa64f7c5fa379c3af9f8dd78f976364bf949de1cf90c7bc3f8bd02b2f85f301af8154f0df802b2b3f7cf02a4f7b9b46cf79cef54f789038af76ff88d
  | 9, 0 => 0xf9034649f8a07337f7c0f4dcf5c1e1c3e6e8fb92e49264a9e2f622ede0009cf6ddcf75e4d5e99f61c8e7d80ac1fff3ebc1d182e6b8bf67a7b81f6c9eb1a50c55af6b4932a85a4709a1649e5497b38d5d979e5bba95c6afa98aab6e5f807e4b48805f7c747c18378277cfa2d2694f60ab672e5f966151ff5460f664b360d99f9b4faac72242e322013cdf8b9a3a4393ed388dcca529120b7428166d1d2675dec51c0587e806716fb106379493
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xa220240b454008229880902d1081208a420240b48404816984090400000005a0a1040b4c204822884090400101105
  | 5, 0 => 0xa290040b9110080aa02090280000006a0a1040b91100800008008462440203c40824044110080ea020902c14412030020a2118810480a8a8010400000002a408240b90104808822010254041205000000020000001aa042902d0508205a808240a8120080f1220100540c8205000000074c32080d0a4210000000005002002098c1048080086884540412050020220b4141081698409041044020200000010004044170a8010251081208a808240a00404414000000280081108c488040000420414000000152041205
  | 6, 0 => 0xc020a408c932080c0000003b04c0203c020a4080000001f102090000000006000000119132080ea2201028000000100082209951008080000001620412020000000a0000000502401028008010500190206000000100000000e2041202c690040400000010000000062440203c4082408000000171840902214842000020a21188104804000000300000008c40824038810480c000000300000007a408240a0000000b102090100041105a808240a0000001c0080882e4041202000000059132080c0000003000000070000001000000010008288400000007c21024060000001c0000000800c8103c408240600000003102090000105108
  | 6, 1 => 0xe000000180082884630812020000000f891008100000003d20412050000000200000010000000380081108c8990406002144000000000e55082020000000a00000018008608280000008c68804040042041400a2881514c0205001902060000001c000000300000008000000040000001c0080882e3081202000000040000000c000000200000006a608240a4110080b18209016304120000000006000000140000003e4440200002122098c10480c0000000800000060000000c0000001b2040901601452020000000b08200817184090180000007000000058c10480c0000000800000070000000000000004004088463041202
  | 6, 2 => 0xc608240400000020000000180000006c4082406000000231840901d40812050028a20590204808000000380000002a298040a00000008000000010440205000000100000001c0000004630412020000000a0000001c0000000800000060000000c00414420004208462041202a808240a000000230a40100000000040021020a000000180000001634802020000000d844048000000003800000020021a2110510480c000000320480202c488040800000018008408280000005c8082404000000180000003000000070000000e00414420008208000000006a610240b88304813008290180105108000000118830480c000000300105108
  | 6, 3 => 0x20000001c000000280000002c290040950210815024010100105108c61024078c10480e0a20901800000060000000c000000218260101d44402050000000e00000020008688400000006a808240a8521080c0000003000811080000000e00000018000000353041205c020a408000000140000003514c020500190210000000140000000800000070020a2100000000f20409000000000000000002000000148220100d40c820500000009881048080080082800000070021a2108120080f1060902520412050000000c0051440800000008000000700000000000000040000001640812020020a2080000000b084090180000008
  | 6, 4 => 0x20220b8c1048131a20101800000040000000e000000080000003000000060000000c8120080c0000002800000060000000200320423122010180000008c6082408852108128a4010280000008caa10404000000140000003800000082088040a005144080000003001051030000000400210420000000400000006000000094c1048150240102000000020000000a00000018000000300000008c21824080000001800828840000000700000006000000180000000800000060000000e0000001b0a4010261480204a808240a004144200040882104402030000000a0041440f202090080000007000000100000001c000000380000005
  | 6, 5 => 0xe000000180000003d4081205c80824020000001b0840902000000060000000d881048040000003e2440204000822060000001e922010280000003c61024060000000800000010000000300000010000000190a42102800000080000000f80514808004088400081108c40824080000000c0000003800000060000000c00204420000000400000001c48804080000001c00000008000000200000000000000040086884000000020000000c0000001a9020902d30412050000000400000020000000464081202000000118c104807008290180000005c4082408000000231060901e10c12030000000b8c10480c0020882a0480204
  | 6, 6 => 0xc020a407881048071820900801051030000000c000000180000003e30412020020a21000000014000000400000001c020a40800000004000000420480204c2102406000000040000003e2041204c608240780414810000000200000006c290040800414420000000380145102000000060000001f008290200000007c610240800414410000000380000005a488040a41100800000000280145102001082108120080f0a40102000c81030020a2100000001f102090180000007caa10405901048008220102000000050000000c00000014000000362041201c48804080000001c0000003800000060000000200000020000000080000006
  | 6, 7 => 0xc408240800000018000000300000001000000020000002000000038000000600000006000000180000003800000030000001000000014008288420480205001902060000001c0000001e0105203c8990406000000088220101800000060000000d804148100000003000401000000000c000000180082881d10812050000000e000000080000002800000070000000c00000008000000380000006000000060000001f0084902601052040000000e000000180000001000000060000000c0000001b00a290100000002c48804078c1048020a2090180105108ca804404000000180000003644402000000000c00000014000000121484204
  | 6, 8 => 0xc808240400000018000000400000006409004078c20480c0082884000000060000000600000018000000080000005000000118041480ea22010290440205a298040a0000001d02401018000000500000010000000231820902000000070028a2048120080c0064081a04802030000000c000000200000001904402054290840a0000000800000040000000600000002000000180000003e30812020000000c0000001a1860102800000060000000400000003086090190440203409004080000001a982090280000001c6102408411008100000003b04c020400000002004144200000003000000060020a2100000001f102090080000006
  | 6, 9 => 0xc028a4040000000c0000004634402030000000e00210422a020902800000010000000c0032040c000000180000001c8082401954208088220102000000010000000d8c104808000000080105108c888040800000018000000280108105c498040400000004008488263041203a488040a000000200000002d4041205000000040000001e8a40102d24402052088040200000018822010080000001c028a404000000180000001000000050000000200204420000000300145102a610240a000000080000003620c12032088040148104814822010280000006a408240a0000001c0000003000000020028a2040000001c004208000000006
  | 6, 10 => 0x20000000c0040884000000080000000d4d100814822010180000006c60824018d20080b1820900904402030010220a000000040000004001051080000000d8910080f222010110440205c80824000000001b1a2010200040100ca8044040031040000000035304120564180407901048080000000800000060020a21000414420000000380000001a408240a0000001c000000364041202c408240400000018008288400084108caa084040000001b2020900800000060000000f901048071820901d40412050000000c000000140000003640412020020a210000000180040884000000070000000188104808000000300105104
  | 6, 11 => 0x4090040a0000002318209020010510800000010000000180000003a0480203c6082400004144200000002000000060000001000000008000000000000007a808240a812008100000002d3440205a290040ac531080f086090200000003000000040000001c000000300000006c61024078c1048080000002800000060000000d44204814008688400000003c608240800414420000000262041203c408240600000010000000280000007000000058c1048040086082d3041205000000118910080c0000000800000030000000c0000001f18209010000000600000010000000080082884000000060008020000404414000000300000007
  | 6, 12 => 0xe000000140000003644c8203a808240a0000001b122010061081204000000060000001e90209028000000600000010004144200000001a0480202000000114c1048140082884000000070000000e000000172020901000000050020a210000000140000001000000050000000e000000190a421018010510820880404005144080000003e20412022088040b8c10480c000000080000006ca98840400400414000000400000008000000020000000c000000262041203000000020000001c000000080000001a298040a41100814000000300000001641804070510480c000000380145102000000118c10480c008288180000001
  | 6, 13 => 0xa0000001c000000463081203000000100000000f0082901e30812030020a20600000004008288260145202a408240a0000001c000000400000007c2182400002044231060901800000050000001185200810000000163480204c48804060000001b1820901000411030000000b8041480c00828840014510220880406004244100000004000000050000000e00000010000000280000006a610240b9010480800000038010510800000009501048140000003000000080000000c00000014000000400000006208804095020481400000000014510220880408001044140084082e10812030020a2118c204810000000300000008
  | 6, 14 => 0x400000018008288463081204a810240ac1300810000000100100105208804020041440c00000035308120500000004002104200000000800000020000000c004144230860901800000054090040600000014000000300105108c4082409853008010a42101514c0205a408240a00204414000000380000006c4082402005144080000003000000072088040a000000080000000d34802050000000b9010480400000046304120420880407491008140000000e2041204429084018c10480b0840900001051030000000d4c104814000000400000002c020a408000000140000003000000060000000e00414420000000100000007
  | 6, 15 => 0xa00000008000000361480204c8082402000000080000003000000020000001000000021024010180000003c2900408000000180000001000000020000000c000000180040884000000070000000a000000171220100000000068299040745300814822010163041204208804000000001b00a290100000008c29004098051480b1020901801051080020a21000000018000000320480204c4082404000000040000004001051030020a207501048140000003800000010000000d88304812828410280000007000000048120080a8a40102904402010000000e00000020008288400000003a298040b9110080d024010200000002
  | 6, 16 => 0xc000000180000002000000070000000a0000002000000018000000600000008004144200000003000000070028a2040000000a8a401028010510800000000000000040086082800000070000000e00000014000000080000008c408240000000019024010264041202000000100020440d0a42102d3041205c6102408c13008100000003000000060000000c005144080000003e01452020000000c000000100000003800000070028a204812008171020901000000060000000c00000018000000141441203c80824048120080c000000380000007000000060040441400000030000000600000002000000171220101620c1203
  | 6, 17 => 0x409004068120081400000022048020242908406004144229220102800000000000000c0041440c0000000e30412010000000c000000180000003e3041202001082104110080f0082901800000070000000400420402a040902800000070000000c00000018000000300000007000000060000001c000000400000005c028a404000000200082884000000070000000d8810480c0000002e30412010000000c000000188220100c14c82032088040a00104410000000363480204c8082402000000140000003000000060000000c0000001b00a290161480204c60824020000001c0000003630412040000000400204420002088280000005
  | 6, 18 => 0xd8810480c0086884000000060000000c000000180064081801001050000000e0000000400a2881000000060000000c0000000c0000001c14c82030000000c005144080000004610812040021020a0000001800000030000000600000007901048040082882000000030000000c0000001c00000000000000600000010812008000000003000000020000000c00000020000000000000002a690040a411008140000003e3440200c4082407452008140000004000000080000000e81200808008288264041201c60824020000001800000030000000240900408000000100020881c20802050000000200000008000000380000008
  | 6, 19 => 0xc0000001f1840900000000060000000e00000020000000300000006a688040a8120080c000000300105108208804040000001c000000080081105c610240400000008000000400000006000000000041440c8220102630812040000000c0000001b102090080000006000000114c20481400000028000000520880404000000180000003e3081202c020a408411008080082884601452020000000c000000171020901000000030020a2118c20480c00000036304120300000010000000040000004000000010000000d45200816a020902e30412010000000e0000001ea020902e20c1203c899040790204809826010180105108
  | 6, 20 => 0x514802050000000b9010480a0a20901c1441203409004040000000d826010180000006a608240b804148100000000e20412040000000c000000140000000a04802050000000b481048140000003000000080000000200000018000000300000001
  | 7, 0 => 0x20a20785008800006008080000008001082000021040c00620814210020200000011814208040001080e204120100000011950088080005082800000080001c2020000001c000000400000007c60824020000001c0000003640412010000001000000020000308161081200c400c4020000002000208820010510400188207901048040000001800000066410a40400000007080110080000003000000060000001400000038010010500200204000000140060082104402000000000e000000200042881800c8103050044000041041400000018480a200c808240388008807184010100000008001022081a4008031801100e3041200
  | 7, 1 => 0x900440400048414000000351500202409004010c4208028a01101640062000000000c000000200000003e04062000000000d902048031020101630412000d21040000000014000308180002103ca8044040030040800030808000000482882406000000200084080000000030500c4000030040c1403100038022000901c400002144140000003000000080020a208002144131820900e244020200000004000000000000001640062020008220b900088040000004000000080000000c1a42080800000028000000600000006004144100040081800000070000000b080188040040082000c81030000001000000018000000280000006
  | 7, 2 => 0xe000000140000002e4440202001882040000001c0000003800000040000000d9010480000a2881000c01030000000c000000200000001104402010000000c0041440f1a401000004010000190206000000180000003800811030020a2080000001c00000020010410184100402000000080000004630412000000000d881008000000002869002010018020000028414008008280041103c29004090c30080b00a290165402202000000000000001b1a40100000c010400000011881048040042881800811030000000e0000001c004008280000008c4082400000000200000003801091040000000e0043041400000040000e105
  | 7, 3 => 0xc020a40800000020000308080000003001882020000002000640818690c201000000100000001e8a6410131040202c408240000000010004208400012100c8102400003204110820100800000020000000e0000001834401000000e1010000000d8520080318429016304120100000010003004100000004000811040008220600000000004008263041201000000080600880400640818000000700082208004204172a6210100000006001882020001841000600800000000820880402411008008220101e000620000000005911008050a421018000000886180403891008100020881800000050d1004040e0188001c0310062440200
  | 7, 4 => 0xc8080404004204000082881c21002020010a2080021441000000042048020200000000000000180020882000000010000000600000013084090000105103000802061a1048040000000800000060000000c00000018000000380000002000000020000001b20401000000a10000000010000000140000004614c020000000000001044080000001904402010000001000000008000000300000007c810040400000018000000180000002c21024000002841400000008008510300000010c41008000064081800000060000000c000000080000002e40412010020a210000000140000001e40802020008220800200414000000300002101
  | 7, 5 => 0xe00000023202090100104100c020a40991100803100110100000007000000100000001c0000004000000020001420a0000001000000040008410400180208000000200000003414c4203000000080000001e8a601010000000600000011901008000000002001001028420040190104804000000420480204c80824018c10480000010800000000300000010000000040000003000000000000000c0030040c00000038000000700000007450188080082082800061010008220a001044080060082000c81030000000c00424410000000462440201c8082402000000220880100868c0202c098840400000020000000061402200
  | 7, 6 => 0x1000400414000000290440200c8102400000000180001080868c02010000000b902048000082081068c8202000000061a430800006408180145102c2a18404812008000007080e14c0201c488040600008414000000400085104000000018c200808000000300000003c210240400200408000000400000008c400c4040000002000608818000e1030000000a0000001c0003081800000080021020a001004100000004000000000000000f8c20480000000000000000600000010000000200005081801001010020a21000000010000000300000002002002020000000400000038000000500100206000000230a6410100000005
  | 7, 7 => 0x84100405842048000000004640c420200102204000000200001081800000000000001000000020000000400000004421004040000001d024010000000006001022098041480f1842100320c02010000000e000000218860101640062010000000200000010344210090440200c81804040021441400a288100000007841004020000000c000000400000004002122081a3208000000003e0508200000000100000000c0000003000811030010220b854308000062082a10802010008020b4510480b2001101000000080000000a000000040000003800811020000000f88104804000308064080201000000080000001c0000002e3084202
  | 7, 8 => 0xc810a40000000018822010100105103000000108521080000000016150c2010008020a000000180000003e54842020000000e000084080000003e3041201c090840000410408000000100000008c60824038c1048000000001000000050018020400204400822010080108105c010a4019031080322621018000e1030000000d805148080003080000000070000000e8521080c000308041100200000802098c104807206410164040201842004020041041720601008480a2000020a211814108090240100000000080000000984204810000000400041103000000039110080c0000001001081000000000d8c100804000000400040105
  | 7, 9 => 0x42090840080000000040000000000000011881048000000004000401010d20840400000018000000463006202c6102408000000200000002e408120009004403881048010a42100000021050d1804018d1008040000000644c4204000000000000001000000018010510300000008000000200000004001041020001c2020000001c00600820000210200208200001044100000002000c81030901c4000000000b1020900800000010000000800000010008008280000008c2a10405954208090a42102000000070021820a00414420000000180006103c60824060020440c0c01101000000030000000a00000020000000380000007
  | 7, 10 => 0xc80824020000001b12201000010c1010020a20600320408000000000041102000000100000001c0001082e3081200c6080400000000200000000800000000000000c1a100804000000080000007000042081a104808004088200002102000000100000001c006008110440204000000000000000e1860100c3100202000000101a410800000000280000000c600c400000000200001081904402000018020a00000020000000306884200000042000051440800000040000610200108206000084080000004000000000000000c000000100003080800061020000000a004004140000004000061050000000a00320400000000400000005
  | 7, 11 => 0xc60824000020040c0000002801051080000c20a000000171840900000000086410a405814308080020882b20c02020000001000000000000000280006104000000020a008808000000363080202c4880406000284100000003001041050000c201082148080000003104402020020820b8420480c0005080000000060000000e0000000b1840902000000030000000f90104808000000321484202000000040000001c0000004000000060021020400100410000000200000008c09084040002840c0000003800000000000001000000020000000304806201c40824020000001400000038000a1050020a2110c400800000000200041103
  | 7, 12 => 0x7004405082008080000003000000050000000e000084100003081000000070000000c001044100000001210802020000000e0020040c0000002800000040000000a00000017202090000000004000000100003840000010810000000600004203891008100001081800c81030000420a0000001c004288180105108c0a18402004144221062100800000060000000b8041480c000000180000000000000100000840800010829044020100000006000000108220102000061040000000c0000001c00828846244020000000006000000080000002e2040201000000100a0088000005081001451020000000e00000010000108280000006
  | 7, 13 => 0x100000001c0000001e2440204c40824038c10480400000038000a103000000000000001c000000382806200c4082404000084150a421000000210200102204c82008001c01100601052040001c2040000001f0a64101000c8105a28804041a100800008288180002104000000040000001800860800008410400218200002004080000003800000050000001000048400000000286880201c40824080e02880a18801008000a1040000000b0c3008000000001001451020000000c0000840b122010000105103000000080000000800000018010c1050010820b8c2048001403101000000080021820a00000014000000432080202
  | 7, 14 => 0x600000004006008080000008000000020000002000000010000e1040d1904020001840b00031010000000440900400000000210240101800000076418040600000020000000400006101001002080e0188080000003800061040000000e000000200020081800000080018020a000000031003100800000060000000e0030040f1020900000000010000000f8c104808000000380000004c0a08404000000200001082000021040000000c0001840400000030000a102000000100001841588201009044020300100209853208040082082e40412010000000c000184080001080214842000000420a0032040d082010080000007
  | 7, 15 => 0x100000000c000000300000005c6082401041008080000002800841050019020a0020040c3462100e204120000000008000184100040882800401040000000e0000001b10209008010510400182208120088098860100d14022020000000d90300804000000400081104000000118542080400a288100006100001902060032040c008408280000004a299040400000023000310000104101c8180402001044140000003000000020021020400000004000000203806200c80824020020040c000508280000007000000100000001c002088200000008a2a1040400000020000000380104102ca80440400000020000000310440200
  | 7, 16 => 0xc40044001201880b10209010000000600082203450288080064081e3041202000000100000001c0040081214842000000000c0002840000000008010c1020000000b8c10480c00000008000000800180206004204000000002000801040000000c0004840a8a011010280220100000010000000080000002420852000001c20b902048000007081000411040d180402002044150a42100410402000000000a0000840c000000380000001c09884000030041400000040000a105c020a4098c00880b20421008008010500000006000000050240100000000010000c20a00000013182090200108102000802060000001b180310080000003
  | 7, 17 => 0x70044020000000c000000300000007000000040000001c0000003e30812000000000600214414000000300000007000000000000001c0060080800000050001420600000020002008280000008000000040000001c000508100000007c60804038c210804000000300006101c80824000000001c000000180002103c40824080000001f0840900624402000000000d902048000000003e2006200c09904041a4208040000003800000020001420a0000001c34641008000000203004403840088000062882000000010000000c0051440800000030004110500000010000000208220100e14c8200000000020010440c000000464041200
  | 7, 18 => 0x20a2080000002000800808000000700000002003104140064082e30812000000c2060020440c822010080080105c29004040000000800620828000000600000002003104000000001068c42000001c20a0000001b1020900e1500202000000040000001b20209016444020162180400411008000000003800000000008020590300800000000100000007000000078810480800000040000000800000010003104100060082000000030008020a0000001800428805140e20200000010004144100000002640022000001420a00000010000000380041103000000000032040e8a03101000000050500c402000084140040081e3041204
  | 7, 19 => 0x400000018000000310440200000000020000001000a28816308020100000010000000180000004000c0104000000100000000b206410100000005000000040000001800000030480a202000042060000001f2020900801051080000000c000000200020881e20412000008220600038414000000300000007002102058520080000820828380620100100206000000000001081000000060500c402002104140060882000841030000000f454208080001081624402010000000c000000070a8010000080104000000000000001a8a421016204120100190204002144080000000801451020008220600000023102090162440202
  | 7, 20 => 0x100030040400000030000000300100207800188040040082c20412010000000e0a008804006408180006102000000100004840400000038000e1030002420a0e0188040040081000000070000000a0043040800050810000000600024204000000200000001e1402202000000060000001b2064100800021050000c2081a4008040000000e30062010000420b891008000000003630412000001420a0000001c006408280080104090144000000002000000030000000800000010000000180000002018022000000001000000000000000100105104c890840600000022186010080000008001882060030040c006008180000008
  | 7, 21 => 0x1000000020000000300000003000000080000000c34209000480e20000000010000000200000002801001000010220b880188030a801008380a2010000000a0000002000000036040620200080206000000208220102000021020000420a00000010000000000006103c60824040000001a0880101640412010000000c002004080000004000000010000000a000000100000001c2080201c2a10404000084140084082800000060010a206000484080000004000411040000000c000084090840100800801040000000e0001840c000000200000003c28044000000000400408820480e2020000000600000014008288200000001
  | 7, 22 => 0xa0000001b0003100800c01030000420a000000080000001800000060000000d8142080b102090000000006c80824018d20080b1820900e20412000000000c000284171020901801051030000c2020000001a0020100634802000000000c0a008807084090000000008c61004059001880400000010000e1010000000e000000140000003104402010500c4021a420807202090080000008c48804000000001c00000045140a202001002000000001b2040900630842020000000e0043040000000030000e10200024200000000180000003800000060010a20a0000002000860808000a105c69004041a320809024010180006104
  | 7, 23 => 0x6003004040042082b20c02020000001000000011904010083802201090044020031040c0086081000021050000000c0000001e8a4290100000004c40824040020440c0064082e04c42020000c202002004100060082000000060000000e0000000c000000464081200c6900400003204131020101000000030000000c0000001c0000003800000086410a401814308000007082e40412000000000e00000020000000400041103c400c4040000001c0000003000c8105000000038c200802188410000006102c298040400018414000508180040101c4080402000000140060081800000070000001000008414000000180006105
  | 7, 24 => 0x42098c214808006088180000006002182040040040800640820000000600000001452008088220100d150c20200080206000000203484100c3108201caa10405450488082405100800000070000000c0e02880000000026310820100000008000000231020900800851030000000c852108003440101001041020021820a0000000c0000003800000070000000b8c10480400000010000000484100400003104100020082e2440202c28144040000001c00030828000000642100400000000200000002800851050000001000000020000000400000001001082040030040c0084082e20412000018820a1a200806188410102806201
  | 7, 25 => 0x78d10080000000028000000600004202000000158860101000000070020a2080010040400000038000000500188200000000200001082e444020200108208004144100000004640802020000000c0000001800828826304120000000004005144080000004000000070019020a000000200007081e1081200c400c401800188040001080800000000000000a000000218860100e40c02010700c40212018804000000300000003000000100000000c14011010000a1050020020b902008040000003610812000021020a000000180000003e304120100000010003004108220100000411040020a2060000000c000000380000007
  | 7, 26 => 0x20880404003204100003080000000050000000a0002841702841010690c20000000011901048010840101000000060000000a0041440c0040082848022000000000d84420804000000400000008000000020000001c00000041044020200182208000000040000004000000010000c20a000000201c011010000e105000802080000001c0000002800000060000000800008400348610164440204000000101a4008080082881e20412000000001000028410000000280108100c888040190100806108010080000007000000060020440c0040081800000080000000f854208050a42102000000000000000c12038804004288280000006
  | 7, 27 => 0xc4082400852108100000003869082020000000800300408008008280002103c4880400411008072064100a10402010000c20041100803026410080084103c608240000000020000000180000002822004040000002000030810000a1030000000f881048040000004000c51030001c2064110080000828820000e104c80824000000000d024010100000006000000040031041320209000000000800100204000000230a401006300220000000008001004032020900800000080000c20200300400000108280000008000000060000000800820808008010320880402000000200000003000000060000001000000020000000320480200
  | 7, 28 => 0xc8082402000000180000004000000000000000a8521080000000018000000700082206004004060a64101800c01030000000c00400414008208000000007caa10404000000231a20102000c41030000000c000000182405100800000050000000e000084040082884000000060000000c004204080080081000000070000001000000010000000400006105000000098810480f2a01101000000050000000d854008040000004000851030000000c0000002208801000000000600000010c8200809024010000000007000000100000000f02421010000e1050018020a0000002300429016400620203004400000000180c0110004806200
  | 7, 29 => 0xc61024078c1048040003080801001000000000e0000001c0000003800000030d1084040000001c000000380041102000000000000001c346010000000005a2804404004144128a62101000841050d10040400214410004208280081103c6082401881048040020081800000070018a2078c200804000308100000007c40824078420480f102090080000007c40824038c20480c0040081000000010000000e00000000006408061508201c290040200400408000908280080105000142061a30080800000040010c10500000009080088040000003640852000000000e000084080009082800000070008220800320410000000200000002
  | 7, 30 => 0xa000000180000000000000060000000a00000020000000463081200c2804402004144130a6010080000007000000020000001b182010000000001002082000000001b2064100210402000d208402000000000001080640802020020a206000000180003081800411030000000e003004140000003000c010240900400000000220880100e2041200c608240000000014000000380000004c4a08404000000203442100640412010020a2060001840b202090064041201000000080010440d0a4210000000005000000098c10080b1820900000000010000000e0000002000000040000a1050000000f90210807204090000000007
  | 7, 31 => 0x70144000000001b1a40100e1508200000000118c1048040000000000000080000000c000000180000003000000070000000e00320408000000400000007000822060000001800000040000a1050000000e0002841302031008000000800000008002044161884100e30412010008220a0000002000000044200e2010000000ec83008061080101620412000000000e000000200000004000021010010a20a0010040712201020000000700102206001004140000003800000080000000000000018000000300000005001802060000000f10209000000000600014209951008080086080801051030000000995008808000000280000007
  | 7, 32 => 0x10000000100042882c30c02000000000a0000001c3464101000c0103c2a184040000000b1820900e30412000000001000000018000000300000002001902100000000c3420101000000080000000c00000020000000400041105000000039021080000800810000000500082200000000080000004430c0202c028a405842048000060082800851040028a204000000190240101000000070010220a00000010822010080145102050044020000001c00000018000000820880402000184171a4010262440200a2a004041a42080400860806010520400000010004204080064081d14c02020000000381320808000000380000001
  | 7, 33 => 0x9004400003104080082882000411020000000c0000000800010818000000240900408000000200000001800c41050d2004038810480400000038004110400000004812008000000002800000050010020600000000140310080041101000000040020040c0082881800000010000000d9521080b1020900e150c201000000058d100804004008100041101000000040001840c0020881800000070008220b891008000000003e14c02000000000e000000200000003800000080000000d8d1008080000003000000080d0804000000001800208810010c1010000001000000020000000300000007c280440400048407202090000000003
  | 7, 34 => 0xa00400414000000280000008000000080000001c0000003e400620100000002000000048220100000411040000000e004144103484100000000060000000b804208040000002800c0103c8082402004204140000001e0504201c8102400000000200000001640c4201c28144000032040c0040082800411000020a20800000018000000310440201000802000032040c0042081800000010000c202000000080000004000c810286210400000000131840900000000080000000ec8300800000000080145102c40824038c1048071020900624402010019020a000084040080082800000050008020ac820080b004290100000007
  | 7, 35 => 0x800008414000000380000007000000020000001f0a6410161081204c600c405954108080064081e40412020000000588008808004288200105103001802020000001c00000040000000800000010000000180000002800000010000c2039001880618801000000000800000010003004080001081800000060d2104020000000c0040882801051080000c202000000100000002848062000020820a000384000000003848062000000000c0000001c000308100040102000000118c2148000086080e04c42020000000a0000001c0000002e44c820320880400000000130003100800000070028a20400000010000000280000002
  | 7, 36 => 0x208804020000001c0000001000000030018020a002044100000003800000060000000c00000023084090000000004000142000000840c0000003869002000020020a0010040e188010100081104c29904000000002320209000000000600000006000000010a42100214842030000000200000018000000300000008c68804018c20480b1003101000000060000420a000000200000003801051030018820a0000002000000040000000700000006000000200000004000000080001c20800000018000000080000008820804038400880b1020100e34402030000000e000000000000000000000060000000c00000023202090080000001
  | 7, 37 => 0x409004060010440f206010000000001050044040020440f184090231040201c4082400411008080000003800841080000000b8c2048000000004000000020000000d9132080c004088180002102c80824018d200804346210100105104c608240200000020006408100104101000000020010440c00000038000000700004200c430080b202090020480203001882099030080800000016040a202862004020041440c0020882800000070001c2001a2008068a4090100040102a2882405900088080000002000000050000001000104410000000000040102000000100000001c000000300002105c21024000000001d024010262006200
  | 7, 38 => 0x10004304070a4010081802202000000060000001f102010000000003000242020000001882201008000000100014204000000030a601009044020284100404003004070a80100800061000000001190104804000000280040100000000118c2048080040081104402000000000e004244100000003800000072088040990018800000000400000006001902081a4208000000004000000080000000e000000200001081000061050020a20600000020000000400000007c8100403842048000000002800c41010d188400000000000000003e04842010000000600414420000000000000008000802040000001188601000000a103
  | 7, 39 => 0xd10040000414423122010000108100c488040600000018240510080000006c298040200000020006008280080103000000100000002310209016304120100108200002144100064082000411020001c2061a2108040000001001051030000000e000000180000000414842030000c20a1a4308080001082818022000000000400018408006208280000008c8082403852008080084082800c810520880400000000200000004620412010020a206002104172020100c21002010500c404000000200000003800000070020a2118810480590401010380220200004208000000140000003800000080000000c000000180000001868c0201
  | 7, 40 => 0x200202003104040020882001051080000000e0000001f1220101000000070000420a000000200005082800021050000000c0000000c0001081068c82010000000b8041480d9060100e150c201c819040580018808000000380108102208804000000001d8820100000000050000000d850088040000003800000040000000e00104410000000280081108001082040e01880b18209008000610400108209953108080082882000000030d082404000000231820900605042020028a204002004100000003e40c02010001c204000000203440100e30412000000000f8c1008040000000800401050000000c00000000000108100000007
  | 7, 41 => 0xf90310807204090100002104002182020000001c000000180041102000000100000000c0009080800c8104c2102404003004140000003e2041203c6100404001044140000003e040620100000010000084040000003e4081200000042078c10480400000040000210500000011891008000000000800021040000000e4110080720209008000000700190206000000000001081000811030000c205881048100001082e4041202000000060010440c0060081000c8102c40824000041440c00800810000a10400100206000000200003080d1504202c8100400000084171842100801451020000000c003004100000004000c5104
  | 7, 42 => 0x841004041a1008040000004000000080001420600028414000000300084105421004040000840000000040000000800014204000000080000003800c01040000000e00000014000000180105103001902014500880800840810000610400000010000000180007082320852000000000c0020040c000000200105104001082040000001b1a40101000000080000000000414410000308280000002002102040001840b10031008000e105c6100401910088100000003e4040200000000080000000e1080100000021020020a2060000001c0000001000000040000000c004144130286101420852020000001190104800006208180000008
  | 7, 43 => 0x1c204000000200084082d14062020000000e0001840c0000000630842000d20840200000018000000263006201000000100000841400860828380a2000000000a000000200003081e304120400082208000000183464100000061030300440200000018000000300040101c2a184000041441000a2881000000070000c2060000001c00000044208020000000010000000200000001104402010021020a0000001b1020900a10802000000000c000284080082884620412040000000c8521080c000108180040102c09904040000000f20209000380a202000142080000001c0000003801051080000000e8120080000010820000a103
  | 7, 44 => 0xa2990404000000028a8410100000001000000000000000c0009080000811050020a20708018804000000380000007030044020000001c000000462041203c8082403881048080000004000801030000000d842048030840901e0085200c480440590310800000000400080105c6082401852008080003081801051030000000e00048414000000380000004000000020000000c000708200000008c21024080021440f0a801014310020100000010004204000000002640412020000000e000000200003082800000080001c2060020442318209008000000800000010000184100082884630412020d1004000030040c000508000000003
  | 7, 45 => 0x10001004140001081e3041200c8082402000000200000002000801020000000a00000014004008200000008002182058c0088080082882048022000021020a0032040c000908100000005050044020000001c000000000000003000000020000001800000008000e104c40824000041041400a2881001081050901440591100804000000400108105c0988402000000200000001630812000000000a003204080000003800000060010820a000000200007080048022020010a2099032080800640815140220284180402000000200001080000811040018a20600200400000308000000006001002094520080800200820010c100
  | 7, 46 => 0x20000001800840828480e2020000000c000000230284100800000080010220a00420414000000380000006c48804060040040400620808010c1020000001000000018006008280000001c020a40600000020348210061508202c600c40000414420240310162041202c608240200000020000000400000008000000054502880b1003100800000070000000f8c1048080001080801001050000000c0000001c0000003610022010001420985008808006208180000006000000000000000400070818000a1040000000f853208040000003001051040000000a0000000c002088200081104c400440200008408000108164006200
  | 7, 47 => 0xf8041480e0880100800061010000000a00048409886010080000007001802078d2008080060082000401050000000a00000020008288180006102c89084080000001c0000001e4084202000000080000001c0000003630412000028a20400104414000108290440200000042080000001400000030000000086200400001044100040082801081050d200404411008000001082800c91030000000f902048088220101848062000000000d8c10480800000038004110300000010003004081403100b2080201070044038c1048031820900e3081200002102000000001c0000002800401040000001041100804000000180000001
  | 7, 48 => 0x218204000000180042081000000080002420b8d100804822010000000008000000080004840800840828380620100180202000000000005081000000050028a204000000210a42100000801030000000c000000000000003800000050000000e00028413024210080000001000000040000001800a28816040a200000000100000001f2020900000851030018220600000020000000400000006000042040002840c000508280000003a281c4040e028804000308080000003c2900404000000110240100000000060020a2080000001c3462100800801020000000e00000004006408120480200000000100021441310209008000a102
  | 7, 49 => 0xa00104407102090080000006c6102400000000200000002e40c8202420804040021440c00428828000000700000010000000000000001630062010018020a0000001c0c01100800851020020a2110c4208080005081000021030000c2020000000c000000100040101208804020002840000208818008010400000006000000200000001800000010000000a00000020000000280105104001802060000001c0042882000000080008220200204410000000280084105c6082402000000232a82101000000030000c20a004204140084081000000000010020b9020480312601010010c105c000c4020a008800822010000000008
  | 7, 50 => 0x40000003800000060000000d4520080b220110180000005000822054543080800000018000000300080207450488080000000800000040020a2080031040000000040000000700000006004204141403100000000010020820390320801082010004802201641004000e0088000001081000000040000000c0000001c0000001001051030000001000000020004288100108105002002059010480000840828688420100000010000000100000003000c81020000420b901048000000004640852020000000f8c10480c0000003000000080010a209041008040082881800c8105000000100040040400000040000a103
  | 7, 51 => 0xc2a10400000000180082882048062010700c400000000180005081000000070001420a0000001c0001082e24402010000000c00000020000000200105103c80824000020040f028210062041202c888040000028414000000180002105001802000000000400600810010c1050001c20600000018006208110440200c2a104040000002000030818010c1050000000000000020000308000080105c28044040031041502401000010c1050d0824020000002000000030000000600000011853208080000003800121050000000d881048000042880000000080000000e000384080000003000000030000001000000018000108280100101
  | 7, 52 => 0x20020a000384140000000e15002010000000b853008080000002e30812030000000c0000841400000038000000800182208000000180064081e40842000000000d800188000000004001051040020a2060041440c0001080a14842000000000e0000840c1c05100800000040d2184040000001000000046308020100000010000184000040881e2440200c4880406001044040c01101000061050000000b8c2048000020081e1081203000000100000000c000108200105108000000100000001c0000001e4041201c81084058041480c0000003001051080000000a000000030003100000121050000000e00000020000000400000006
  | 7, 53 => 0xc000000101c051008480a2010000000a0000001c0000001000061010000000d901048020880101431082020000000e0000002034841010000000364180404000000000040082000000002088040600000017102090000105108421004021a1008040084082800000060000000f08100804008008000000007ca880405853008000000003000000030010820a004244100003081800000080000000b881048061042900000000070000000c000000171820900000000060000000f902048000020882048062010d2184038520080718209000000e1020001c20a002004140020881a14842008208040181420808000000180105103
  | 7, 54 => 0xcaa10404004144100020882000000080010a20600000018000000400000006002182020002840b0a01100801051032088040385028803204290100012101000000044110080c8220100800c010200000008000000180000003800000000020a208852108080000004604c82000000001000000020000000063041200002182050c4208000000003800c11030000000e0051440800000046048420200024204000000080003080b20c02000000000c8521080c00000018000000600000000000000180000004001001020021820a0000002000000038000000100000010000184140000004000000070018820400000020000000400000008
  | 7, 55 => 0xc40824000000001c0000000800c8105000000118d100808000000380000006000000118810480000000038000a10500000005854008000000003000000070000c209901048000000003000000080010020a000000200000003620412010021820a0000001c008288400012105000000100021040c0000000000000052088040400000004346010163085200000000000000000b1262101000000080000000a0000001c240710080000005c80824038c20480000000030000000400190210000000180005081e20412000008220200000018000000400002103001902078c104810000000380000007000000100041440f180310063041201
  | 7, 56 => 0x1c00000030000a1050000c208003004140000003000000010000c206000000000000001640802020000000d8d10080000a2881000000030000000e002044121001100800000040000c206000084090240101000061050000c2060030440c0000004000851020018820b8c10480c00000038690020200000007881048000020881a1484204c000c400004004080001082e244020000000000000000231a401008000000700000010000000210a42100000c8103c290040000000000000000362440202
  | 8, 0 => 0x80032040400200818000e10000000006003104000080080001041000000000c0041040000620818000000800218200001004040060080800c410100000010000000000020880000851000000c2060000001000200800000000700000010000000180000000001081010000000800000020004208080000008000000080003840000050800000000200100200000000100000003000000060000000400204400000708100000008000000080000002000050800000210300080202000000040000004000000030000000a0000000c0007082000061010000c2080000000c0060080000000080000000800400404000000100041101
  | 8, 1 => 0x822020043040400010808000a100000000080000000c00000018010010100100208000000100020082000061010000000e000000000040080000c41010000000600000020000908000000008000000100000001c000000400000008000000020010440c000000400000004000802000051440800050808000a1040000000e0000000c00000030010c1010000000a00410400008288200100100000802080010440400620818000210100180202001004000060080000801020021820400400404000000180012102002082020032040c0003080800000040000c200000184000042081800021030000001000008404000000180000008
  | 8, 2 => 0x100000001c000000400006100000822000000001c0000004001001010000000e0000001c000000180000006000000080000000c00010800000610300000008000000100040080800021000000000e000000200000001000000030000000800048404000108000002100000000080000840c00428800000210400000010000000200003080800c8100000000060002840000000030000000400004200000084000000004000c41000000000c00000010000000400108101000000100000000c000000380084101000000100000001000428820008110000004206002044000007080800411010020020200400400000000400041103
  | 8, 3 => 0x18020200000010000308080000004000000060000001c0020880800000060018820800028404002008100000008002102000000000c000000200084100000000080003840000820808000a1000001c200000000200000002000000050000000800210410004008180000007000000040000001400840800000000500108200000000140000004000811000000c2000000840400620818008010300000006003204040007081800c410200014202000000180020080000c81030000000600300404000000380000008001082060000840000030820000a10000014206002144000040082000401010019020000018404006208080000008
  | 8, 4 => 0x10000000000000001800841010000000a00000020000000080000008000000100002840000000030000a10300000010000000200000001800121010000000600320408000000400000004000000080041440c00010818000000600200200000184000000001800061000000c20200000018000000100000003001882080000000c0001080800c01030000000800410400000000200000008001082040020040400000040010c10100080202000384040009080800021000008020000400408000108100002100001802000000000c0001080800c010000000010000184000007080000000040000000800018400002088080041100
  | 8, 5 => 0x42000000000800208808000000800000010000184040000003000061000000c20000300400000000080000004000000100001840000400800010c100000142060000002000000040001210000180204004004040000002000000080010a200000000140042881800000050000c20400200410008208080104100000000080000002000600820000e1010000000e00200400002088000006104002182000041040400010808000210000024200000000200000003800841000021020000420400000108180002101001082000020040c000000180000007001002020000000c000000180000008002102020000000c000708180000008
  | 8, 6 => 0x20000002000400800000000300100200000000180086080000121000000420200100400000908000080101000042020000840000860808010510300024202001004000000001800c81000001c2000000000c00000028000210100080202000000200000002000000080000000e000000200000001800000030000000e001044100000002800c0101000822000000001c000000400000008000000100000001c00600800000000800208202004204000000004000841000000c2000000002000000010000000600188202000000180060081800000080001c202001044080000004000811000000000200000020002008080000001
  | 8, 7 => 0x2182020020440000000008010c100000242020000001000090800000000800000010000084000082080000000000010a206000084000000004000000080000001000038400006008180041103000000040000002000010808000e1010000000c0040040400640808008110000014208000000200003080800000050000001000410408000308080000008000000080000000400050808000a100000000100002840c006208000000008000000060000002000000018004110100000010001044100000002001051030010220800000014000000400000008001802020031041000000020010c1010000000400018404006208000100101
  | 8, 8 => 0xe00100400000108100006100000000040000001400840800000000600190204000000140020880800841000021020000000008000000180002101001082000000001c00840810010410100000010000000100000004000c4101000000080000002000050800000000400108202000384040060080000c010000000006001004000003080000061000000c200000184000003081800000040000c2000040040000000018004010200000006000184040003080000021000000000e00000010000000100000003000000100032040000200820000a10100000010000000000000000800411000000420800400400000000400080100
  | 8, 9 => 0x42000000001c000508200040101000000100000001000050800000e10200000008000000180020880000000030000000a003104040062080000000050000c2040000001400800800010010000108202000000200086080800000080010a200000384040009080800000010020020200008404000308200000006001882040000002000010800000000200004208001044040001080000c8104000142040000000c000000400000005000042040000001c0042082000c41030000001000000000000000400040101001802020000002000010820000a1000001c2000000000c000308080000005000000100000001c0000004000c0100
  | 8, 10 => 0xa0000001000030808010410100000010002104000000001801001010020020000000020004008000002103002182000004840000000038000000300100200000284040086080000000080000000600048400000000180006104001002020001840c0000002000000080001420000018400000000280000008000000040030040000840800000e1040000000a0000002000000008008110000102206002104000000004000c0101001902020041040400840810000000700004202000084100064082000841020000000c0000000800000018000000800000008000000100000002000841040000c2000000001c000000380000006
  | 8, 11 => 0x218204000484080000002000000050000000800200410000000200040101002102000001840400840808000000700108202000000200062082000c0100000802000000840400050820008510200190202000284000000004000061000000000e0041441000000000010410000082200000000200020880000000050018820200104404000308080000004000000020000000c002008000040100002082000010040c00000038000a1030000000a000284080000004000000080001c208005144080000004000c4103000000020000002000000040000000800004206002144000000003000000030018020200008404000000380006103
  | 8, 12 => 0x2003204100003080000811030000001000000020000308000006100000042000001840c0000001800c01000000000a0000840000400800000000600000008003204000003080800061000001c20200000014006008080000003000142060020040000000000004110100082200000000200003080800000060018820000400404000000400000001000000060000000400000040000000800188200000000100001080800000040000000400008400000000280105104000042000000000c006208080002103001002000043040000428820001210000000006002144000005080800000080000000600000020008408000080102
  | 8, 13 => 0x80031040800420808000e1040000000e00000018004008080040103002182020010040400620820010810000024202000384000003080800841000000000a000000200000004000c0101001902060002840000428818000000300200200000000040000004000061010000c20200400400000000400040103001902000002841000000038000000800000008000184000000004000000070001420000420400006408180000008001082000021040c0000002000000060000000e0000000000640800000a103000142060001840400000040010410000004200000000200001080800000070000000000410404000000300105103
  | 8, 14 => 0x1000000020000000380000002000142000000002000030818000a1000000000400400408000508080000004002082000030040800050818000000300004206000084040000002000061020020a20600300404000000400081100000000100001840400000040000610100080200000000140000003800c41000000000a00000020000108000002100000000020000000c0001081800000080000000600320400000000400002101001902020010440400000020000210000000006004204040000001800021010018020000310400008208080000007002082000000002000000040000e1000000c20000008408000000280000004
  | 8, 15 => 0x10020200000010008208080085104000000080000000c000000400084103000000100000000800400800010c1000000420000214400002008080040100000242000010040c000108080000004001882020000001000010800000000800190200000000140001080800401010000000c000384000000001800c0104000000100002840000428818000e101000000060000001000208800000000800218200000184100003081800061010008220000018400000000400000005000000100002841000000040010c100000822020020040000400818010c100000242000000000c0080080000121000001c206000284000082882000c4101
  | 8, 16 => 0x1882000000000c002088000040100000242020000000000050800010410000014200000000200000001800411010000000800000018008208000081102000000080010440800000040000000800000006000084040001080000c8100000000080001840c00800808000000500082208000000200000004000000080001c20200038400006208000002101000000100000000c00200808000000000000006000000200000003800000030018020800000020000308000000003000000060000002000030808000a1000000c2080020440000000040000000200200202004104080042880000000080000000800000014008408080000003
  | 8, 17 => 0x4004000060081800000040000c2020000000800000040000a10000000010000000200000002800c0101000000060000000c002008100080103000000100000000c0000001800061010021820200000014006208080012101002102020042040000000018008410100000008002104000000004000401010000c2020031040000000040000210100082200000000200042880000000070010a20000000020004088200002101000000060000001400000040000e10300102200000000200000004000061010000000600000020000308000100101000000000000002000000040010c1000000c2020031040000000040010c101
  | 8, 18 => 0xa000284000003082000c01000000000e0002840000000018000a100000042040000001c000308000000004000000080000001400000018000a10100102206000084040000001800000030000c20600000010000308000100100000000100000841000840800010c100000000100001840c00208808008510000024200004104000000002800000030021020200008400004208080000005001902000001840400010800000e1010000000600100410006408000104102000802000000000800000020000000000000010000084040000003800c810100000010000000100000004000c81030000000200000020008008000002100
  | 8, 19 => 0xc20000000014000108100000000000000000020040800640810000000000210204000000200000004000000080000000600210408000000300002104000000080010040c00640820008010100108206002004000000001800021010000000a0043040000600800000000400000006000484040009080000c41010000001000400400000000280000008002182020000002000090808000e100000042080000840000030810000e1000000000e0030041000000018000000400000004003004000007080800000080000c2020000002000030800004010100080208000000100000004000c01040000001000000010004208000000000
  | 8, 20 => 0x200300404000000400006100001802020000001800000038000210000014200000000040064080000061010000000a001044000000003800801010018820000430404000000400000008000242020000001000050810000610000210200002104100000004000c0103001082000000001000000008000a104000042020000001000010820000000500100200000000100001080001041010019020000104400000000100000005000822000010440c008008080006104
  | 9, 0 => 0x10000000000000000000000200000000000000060000000400000008000000300000002000000100000002000000000000000400000004000000000000001000000020000000000000008000000000000006000000040000001800000010000000200000000000000000000000000000060000000400000000000000000000004000000100000000000000000000000200000004000000080000000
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
  | 3 => 5
  | 4 => 52
  | 5 => 332
  | 6 => 637
  | 7 => 666
  | 8 => 341
  | 9 => 22
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 12
  | 5 => 52
  | 6 => 1305
  | 7 => 3635
  | 8 => 1328
  | 9 => 43
  | _ => 0
def facts : List SliceFact := [(Restriction5.dom, Restriction5.roots, Restriction5.goal, 9), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 9), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 9), (Restriction24.dom, Restriction24.roots, Restriction24.goal, 8), (Restriction25.dom, Restriction25.roots, Restriction25.goal, 8), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 7), (Restriction27.dom, Restriction27.roots, Restriction27.goal, 6), (Restriction28.dom, Restriction28.roots, Restriction28.goal, 6), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 427, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction25.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction27.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction28.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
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
private theorem tagChecked_420 : ∀ i, 420 ≤ i → i < 427 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 7 420 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 427 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36)) (range_split (range_split tagChecked_48 tagChecked_60) (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)))) (range_split (range_split (range_split tagChecked_108 tagChecked_120) (range_split tagChecked_132 tagChecked_144)) (range_split (range_split tagChecked_156 tagChecked_168) (range_split tagChecked_180 (range_split tagChecked_192 tagChecked_204))))) (range_split (range_split (range_split (range_split tagChecked_216 tagChecked_228) (range_split tagChecked_240 tagChecked_252)) (range_split (range_split tagChecked_264 tagChecked_276) (range_split tagChecked_288 (range_split tagChecked_300 tagChecked_312)))) (range_split (range_split (range_split tagChecked_324 tagChecked_336) (range_split tagChecked_348 tagChecked_360)) (range_split (range_split tagChecked_372 tagChecked_384) (range_split tagChecked_396 (range_split tagChecked_408 tagChecked_420))))))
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 52 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 4 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 52 → dat.check 4 i = true := (range_split (range_split z4_0 z4_12) (range_split z4_24 (range_split z4_36 z4_48)))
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
private theorem z5_324 : ∀ i, 324 ≤ i → i < 332 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 8 324 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 332 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split (range_split z5_36 z5_48) (range_split z5_60 z5_72))) (range_split (range_split z5_84 (range_split z5_96 z5_108)) (range_split (range_split z5_120 z5_132) (range_split z5_144 z5_156)))) (range_split (range_split (range_split z5_168 (range_split z5_180 z5_192)) (range_split (range_split z5_204 z5_216) (range_split z5_228 z5_240))) (range_split (range_split z5_252 (range_split z5_264 z5_276)) (range_split (range_split z5_288 z5_300) (range_split z5_312 z5_324)))))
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
private theorem z6_636 : ∀ i, 636 ≤ i → i < 637 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 636 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 637 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split z6_36 (range_split z6_48 z6_60))) (range_split (range_split z6_72 (range_split z6_84 z6_96)) (range_split (range_split z6_108 z6_120) (range_split z6_132 z6_144)))) (range_split (range_split (range_split z6_156 (range_split z6_168 z6_180)) (range_split (range_split z6_192 z6_204) (range_split z6_216 z6_228))) (range_split (range_split z6_240 (range_split z6_252 z6_264)) (range_split (range_split z6_276 z6_288) (range_split z6_300 z6_312))))) (range_split (range_split (range_split (range_split z6_324 (range_split z6_336 z6_348)) (range_split z6_360 (range_split z6_372 z6_384))) (range_split (range_split z6_396 (range_split z6_408 z6_420)) (range_split (range_split z6_432 z6_444) (range_split z6_456 z6_468)))) (range_split (range_split (range_split z6_480 (range_split z6_492 z6_504)) (range_split (range_split z6_516 z6_528) (range_split z6_540 z6_552))) (range_split (range_split z6_564 (range_split z6_576 z6_588)) (range_split (range_split z6_600 z6_612) (range_split z6_624 z6_636))))))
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
private theorem z7_660 : ∀ i, 660 ≤ i → i < 666 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 6 660 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 666 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split (range_split z7_36 z7_48) (range_split z7_60 z7_72))) (range_split (range_split z7_84 (range_split z7_96 z7_108)) (range_split (range_split z7_120 z7_132) (range_split z7_144 z7_156)))) (range_split (range_split (range_split z7_168 (range_split z7_180 z7_192)) (range_split (range_split z7_204 z7_216) (range_split z7_228 z7_240))) (range_split (range_split z7_252 (range_split z7_264 z7_276)) (range_split (range_split z7_288 z7_300) (range_split z7_312 z7_324))))) (range_split (range_split (range_split (range_split z7_336 (range_split z7_348 z7_360)) (range_split (range_split z7_372 z7_384) (range_split z7_396 z7_408))) (range_split (range_split z7_420 (range_split z7_432 z7_444)) (range_split (range_split z7_456 z7_468) (range_split z7_480 z7_492)))) (range_split (range_split (range_split z7_504 (range_split z7_516 z7_528)) (range_split (range_split z7_540 z7_552) (range_split z7_564 z7_576))) (range_split (range_split z7_588 (range_split z7_600 z7_612)) (range_split (range_split z7_624 z7_636) (range_split z7_648 z7_660))))))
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
private theorem z8_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 341 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 5 336 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 341 → dat.check 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_12 z8_24)) (range_split (range_split z8_36 z8_48) (range_split z8_60 z8_72))) (range_split (range_split z8_84 (range_split z8_96 z8_108)) (range_split (range_split z8_120 z8_132) (range_split z8_144 z8_156)))) (range_split (range_split (range_split z8_168 (range_split z8_180 z8_192)) (range_split (range_split z8_204 z8_216) (range_split z8_228 z8_240))) (range_split (range_split (range_split z8_252 z8_264) (range_split z8_276 z8_288)) (range_split (range_split z8_300 z8_312) (range_split z8_324 z8_336)))))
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
def target (x : Fin 7 → Bool) : Bool := (311915118278491325084862582759606487176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [11, 8]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [14, 0]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114487

theorem PEqualNP.Outside.L_meta_114487 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 311915118278491325084862582759606487176 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 311915118278491325084862582759606487176 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 311915118278491325084862582759606487176 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (311915118278491325084862582759606487176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114487.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [11, 8]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [14, 0]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [15, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
