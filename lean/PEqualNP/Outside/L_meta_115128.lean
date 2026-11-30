import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115128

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
def dom : Nat := 0xa000a000a000a0000000000000000
def goal : Nat := 0xa0008000800000000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (67, 83), (67, 99), (81, 83), (81, 113), (97, 99), (97, 113), (65, 83), (65, 99), (65, 113), (67, 115), (81, 115), (97, 115),
  (65, 115)]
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
def dom : Nat := 0xa000a000a000a000a000a000a000a
def goal : Nat := 0xa000800080000000a000000080000
def roots : List Nat := [272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(51923760879062861592267927574282240, 35, 99)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xaa00aa0000000000aa00aa
def goal : Nat := 0xa800800000000000880080
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf000f000f000f000f000f000f000f0, 4), (0xff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction2
namespace Restriction3
def dom : Nat := 0xaa00aa00aa00aa0000000000000000
def goal : Nat := 0xaa008800a800800000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(830780174065005785476286841188515840, 67, 71)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction3
namespace Restriction4
def dom : Nat := 0xaa00aa00aa00aa
def goal : Nat := 0xaa008000880080
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (3, 7), (3, 19), (5, 7), (17, 19), (17, 49), (21, 23), (21, 53), (33, 49), (35, 39), (35, 51), (37, 39), (37, 53),
  (1, 7), (1, 19), (1, 23), (1, 39), (1, 49), (1, 51), (1, 53), (3, 55), (5, 55), (17, 55), (21, 55), (33, 55),
  (35, 55), (37, 55), (1, 55)]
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
def dom : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def goal : Nat := 0xaa008800a8008000aa008000880080
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (3, 7), (3, 19), (5, 7), (17, 19), (17, 49), (21, 23), (21, 53), (21, 85), (33, 49), (35, 39), (35, 51), (35, 99),
  (37, 39), (37, 53), (67, 71), (67, 83), (67, 99), (69, 71), (69, 85), (81, 83), (81, 85), (81, 113), (97, 99), (97, 113),
  (101, 103), (101, 117), (1, 7), (1, 19), (1, 23), (1, 39), (1, 49), (1, 51), (1, 53), (1, 71), (1, 83), (1, 85),
  (1, 99), (1, 103), (1, 113), (1, 117), (3, 119), (5, 119), (17, 119), (21, 119), (33, 119), (35, 119), (37, 119), (67, 119),
  (69, 119), (81, 119), (97, 119), (101, 119), (1, 119)]
def dictW : Nat → Nat
  | 0 => 0x8800000088000000880000008800002200000022000000220000002200000a0000000a0000000a0000000a00000000aa00aa0000000000aa00aa000000002200220000000000220022000000000a000a00000000000a000a000000000000aa00000000000000aa0000000000000000aa00aa00aa00aa
  | 1 => 0x8800800088008000880080008800808800000088000000880000008800002200aa002200aa002200aa002200aa2200220022002200220022002200222200000022000000220000002200000a000a000a000a000a000a000a000a0200020002000200020002000200020000aa000000aa000000aa000000aa
  | 2 => 0xa000a000a000a000a000a000a000a0a0008000a0008000a0008000a000808800aa008800aa008800aa008800aa880088008800880088008800880088880088008800880000000000000000880088008800800088008800880080880088008800000088008800880000880088008000800088008800800080
  | 3 => 0xa800a800a800a800a800a800a800a8a800a800a800a800a000a000a000a0a800a800a800a80000000000000000a800a000a800a000a800a000a800a0a8000000a8000000a8000000a80000a200a200a200a200a200a200a200a2a000aa00a000aa00a000aa00a000aaa000a200a000a200a000a200a000a2
  | 4 => 0xaa008800aa00880000000000000000aa00880000000000aa008800000000aa002200aa002200aa002200aa0022aa000000aa000000aa000000aa0000aa000000aa00000000000000000000aa000000a8000000aa000000a80000aa000000a0000000aa000000a00000aa00000088000000aa000000880000
  | 5 => 0xaa00aa0000000000aa00aa00000000aa00a800aa00a800aa00a800aa00a8aa00a000aa00a000aa00a000aa00a0aa00a000aa00a000a000a000a000a0aa00a000a800a000aa00a000a800a0aa008800aa008800aa008800aa0088aa008800aa008800aa000000aa0000aa008800aa00880088008800880088
  | 6 => 0xaa00aa00a000a00000000000000000aa00aa0088008800aa00aa00880088aa00aa0088008800aa00aa00000000aa00aa0088008000aa00aa00880080aa00aa0088000000aa00aa00880000aa00aa0022002200aa00aa00220022aa00aa000000aa00aa00aa000000aaaa00aa0000002200aa00aa00000022
  | 7 => 0xaa00aa00aa00aa0000000000000000aa00aa00aa00a000aa00aa00aa00a0aa00aa00aa008800aa00aa00aa0088aa00aa00aa000000aa00aa00aa0000aa00aa00aa000000aa00aa00000000aa00aa00aa00000000000000000000aa00aa00a800a800aa00aa00a800a8aa00aa00a000a000aa00aa00a000a0
  | 8 => 0xaa00aa00aa00aa0088000000880000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x9877ffe1f007e4a17fff0e7006e307fff80f800f07ffffc003fff
  | 1 => 0x50800000e701f54bffff18c412963fff9839e0738ffffc3fc0ff
  | 2 => 0x10600001c007c5ad7fff3e73c6ec29fff9f00231df3ffffc7ff07
  | 3 => 0x3ffffffffffffff5efffffe31fc
  | 4 => 0x40000000e000008000000038000400000001c000200000000e00
  | 5 => 0x4a5000183187200200000000383be7ffff8ffe0e0a1000001ce03
  | 6 => 0x400000000707d7bfffff8c7f3bf7ffff8fffcfd5affffc631e4
  | 7 => 0x4f5800183ff73a728000c1fc39130000060f800094a00030630e4
  | 8 => 0x10000001c00000020000000038001000000001c00000000000000
  | 9 => 0x14000001ce00000800000003803ebdfffffc63f820c00003800f8
  | 10 => 0x4a500018318720ab40000e73bec51800007381f02a1000039ce03
  | 11 => 0x6380001e01f802fbc000cfffbfd69c00067c61f8b4a00033e30e4
  | 12 => 0x6380001e01f807dfbfffff8fff3be7ffff8ffe0fd72ffffc63f04
  | 13 => 0x6800001e3000033c4000f07fc0d9e0000783fe00c700003c03f00
  | 14 => 0x7380001fc1f803800000fe00001bf600078fffced7a0003c63fe4
  | 15 => 0x7c00001ffe0003df8000ff8fff1dfa0007f3fff6e7c0003f83ff8
  | 16 => 0xf800003ffc000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x4000a004000001020220028000040804800a00001fc00377f
  | 1 => 0x1912a1ad028000000000000000020008210000000e1c1ec0af
  | 2 => 0x64a15a10e800015323a6346800080814002200003225435a05
  | 3 => 0xfff935e856b17fffc12602210a8001f6cfeef7aa000c942b421d0
  | 4 => 0xfff9b00a5e4007ffcdaf52f78bfffe6972933c55fff32b5435e25
  | 5 => 0xfffd59b8b3972fffeacdc59cb97ffe6d7a97bc5ffff36bd4bde2f
  | 6 => 0xfffc6cd0e52757fffadded9cfd7fff766eaef5cbfffab371672e5
  | 7 => 0xfffdfdfafff77fffefcdd7feb97fff7c06bf9101fffafbf1ef6ef
  | 8 => 0xfffe6015e40407fff376af297ebfff93a5684be1fffc5daa8a57a
  | 9 => 0xfffff01ffe4407fffc78f84fd43fff9bb5794bf5fffcddabca5fa
  | 10 => 0xffff7ffdf7bfffffffffffffffffffffb7ffdbf5ffffebfffdeaf
  | 11 => 0xffff8f1f09fa87ffffffffffffffffdfff7deffffffef37bef2e5
  | 12 => 0xffffafdf4dfbd7fffe78fd4ff43fffe7cfc6feabffff1e3e13f50
  | 13 => 0xffffd01fba4407fffdfffaffdfffffefc7d7fea1ffff7ffebff7f
  | 14 => 0xffffef1fedfe87ffff00ff62203fffffffffffffffffbf7f77ff5
  | 15 => 0xfffff01ffe4407ffffffffffffffffffffffffffffffdfbfdbffa
  | 16 => 0x1ffffe9bffccaa
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x5e90e8f480cd51747480b9447ecd51c47e98b0e480bd51c4
  | 4, 0 => 0x7ebd5171eabd3a42c5157aa4e5c72bf5ea8e0e55eb521d28afd7a42e495fb0485ca2bf66a8b8e57ebd51c28afd3242c515faa4c5c72a74c90b9457ecd21c28afda242e515fb35490babf5eb5094580bd5171cafd7aa2e395baf5a90a2bf7880b9457ebd5202eafd7a22e51602f4870a2bf6c90b9056ed921728afd7a438515fb6485c8abf5e90f8f574d921728b019a42e515faf4860a2bf6690b945
  | 4, 1 => 0xfd7ab48515faf545872bf5eb4d945
  | 5, 0 => 0x7ebd2172835802f485c60057ebd2172815803f5e5050857ebd21a2e519faf5490b1467ec57a42e51803f5e90b8c57ebd4242e51803f5ea8b8e57ecd7a42e519faf4870b94600bd21d2e5157aa4e90b94600bd3a42e515faf5290b9467ebd2a42e519faf485ca08600fd7a43851403f5e9060a50090b9408015faf486cb9467ebd217283d9fbd5e90b94600fd79718215faf4870a0e67ebd217281d9faf5490b8e600fd9a42e51403f485050455e90f9d2e519faf485ca096
  | 5, 1 => 0x7ef1b242e519fb85eb521467ebd21728099fb65ea921767ecd21728399faf5490b9467ee1b242e51803a5e90b94500fd21718115fbe5e90b94600bd21414015faf4884b9467ebd7242e519faf4864b94680bd21728399faf485ca0b67ebd6aa2e519faf485ca0e67ebd21e2e51802f2e50400570dd7a42e519faf5890b94600fd79728215faf485ca1067ebd2202e519e3a5e90b9467ee57a42e519faf485ca1167ebd21728199fb55e90b9467ebd217280d9faf485ca946
  | 5, 2 => 0x1faf485ca0c67ebd51728399fb25e90b9467eed7a42e519faa4c90b9467ebd217280580375e90b94500fcb9410115faf5a90f946
  | 6, 0 => 0x1faf485ca0c600bd21728015faf488cb9467ebd5242e51803f5e90b94500fd7a428295faf485ca0e67ef17a42e51803f5e5ca0857ebd21f2e519fb85e90b9467ed97a42e51803f5e90b8c57ebd6a42e519faf485ca08600fd21728115faf485ca136
  | 7, 0 => 0x3f5e90b945
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xf8e7ba37cd38522a8b0b4f5b2d136a0816c27bfe00daf71f
  | 4, 0 => 0xf4339325f3aa1d93ebce5721e6f44618e5259451ddf5fd1ec95fb118beac8dbcbe7a61deb83da76c95bd0c2390e398fd897b0448824b6d1573c6e3d372a236db712550d96e0739296cd7ee9e6984993a5f1edfd454cf6b895298acb84a46647447e6e30d4669c3f244f2a6433ecb6ecd3c040a8c33d6d2df1ea13d971c2529e312c71efd08cda8f408616597
  | 5, 0 => 0xe3b28740e399a050df9100bbdb603efcdb4bd8f6d1d7681ecd95a394cd02edabbf25767fb71214b3b6325d93b2e6560fb090250baf2a4a1caf13660dae9ec214acb9199da4adaca79fd84ded9c5d1bd69c5960a9928af802913279da903ec54f8fd531478fcfff6b87982af57f22f1eb7c57fa6a791d74cf78c58d977452a8376de6e25b6d54837f6b020d0e6a76fc29699721b66662a5dd623bc2156229e18361375f575f1edfd45d365b815cf4237c598654c850ae8568509a56924d77b31742db7b813c671a3f3c040a8c3b6e63d239e9704031dcbe922c8312eb25c94a3b219922150eee7deb0b8f7a2e0a53803908616597080350930702f3a8000a2a58
  | 5, 1 => 0xfc983cc7f98d3b18f7f76493f757f638f503f55ff0ac81c7efa93295ee2e0ed6e466111c
  | 6, 0 => 0xfc983cc7dceddb44d78053d3d1d7681ed1c33948ab07bb97a4adaca794904b08913279da7f3fd8287e73675c75ba6b6a6229e18357d98b2c3c671a3f2ebece4424356b93
  | 7, 0 => 0xd1c33948
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xfe789d67fe277b86f793d799f4efc689ef1ba343ec92b6edde0f8f2fdc28f2aed519758ad3630d08d1c33948cd02edabc20b31eec08fc439bf7118fab9d875d9a8c46610a55b88dc9e5955d196b665a49616ef76943fd72e91a4fe78872241d8801227af74dcf799664e77076025a44b5a9b49f7598654c8582e0fbb509a5692413028863c3654633475dfa1335c64ca2d50746c2c9dfe8d2b67e4bc248be1c6205a112d1a90d4531825604b113c217a08fb8e6008c19fd202e00799
  | 5, 0 => 0xb3ca59f5b23a4a5db1fd29aeb0d5a74eab07bb97a56c8773a43cdd5395b0dbdb94c1150b94904b0892e51f7d91d786af8db7e1158d9449318896becb873e8ff78393c42e82ed569f7f3fd8287e73675c7c30623a79ef52b475ba6b6a74a8de8f7124e462708759b26fe1838d6e4672fa6a0100b566f58557664e77076555c9fb643f71096256e1595d1633025b382f5e5b19f7725ac9b59d57d98b2c53a5d1f04d565a0a4b690b3149c4bc73498e6f4543c2e3453ca4792b3695f9a43324cf0b305a940f301f371f2ebece442a78f241251a5cca24356b9323b6e28f169c6a3c139757590f6a7b1f0d6f09910b5d48520a92c0670604615a05fe560201d4340d
  | 5, 1 => 0xfd8ac067fc6b6877f97777a8f4efc689f3490a09f2998385f2842173f1361fd3ee142d34ea85d1c5e7c4b54ee6f84482e6f3608fe38b08e6e35e1c70e1838af9e0fcfae7dceddb44dc28f2aedc1c7ab8d87f5be5d78053d3d5ad92a6d40b9a64d20f08f2d1c33948d04efd2fcbf7d487c6eaa3d0ba321983b84765c0b627310f
  | 6, 0 => 0xf3490a09e0fcfae7d87f5be5cbf7d487b1fd29aea56c87738393c42e7c30623a708759b26256e1595b382f5e43c2e345169c6a3c01d4340d
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x100003000000000100002000010000300002c0100000030000000003c01000000000003000010000000003000010000200003000020000300001000000000000000000030000100003c81000000300000000030000000002c810000001c410100003c810100003000020000200003c810100003
  | 5, 0 => 0x2000030000200001000000000000001000010000100001000010000100000c51020000300000000010000100000000000000100001000010000200002000000000300000000020000300000000000000000001000030000000003000020000000002000000000000001000010000100003000020000300000000010000100000000010000200000000020000300000000020000200000000030000200000
  | 5, 1 => 0x2000030000100002000010000200002000020000100000000000000000002000030000300001000020000200000000000000200000c51020000000000000010000000003000010000200002
  | 6, 0 => 0x200001000000000000002000000000100002000000000100000000010000200002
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
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 65, 7, 120, widthAt, 20, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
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
end Restriction5
namespace Restriction6
def dom : Nat := 0xf000f000f000f0000000000000000
def goal : Nat := 0xa0008000800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(51923760879062861592267927574282240, 82, 83)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0xff00000000000000000000
def goal : Nat := 0xe800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa, 15), (0xcccc0000cccc0000cccc0000cccc, 14), (0xf000f000f000f000f000f000f000f0, 4), (0xff00ff0000000000ff00ff00, 24)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction7
namespace Restriction8
def dom : Nat := 0xff000000ff00000000000000000000
def goal : Nat := 0xea000000e800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(1324035698926381045275276563951124480, 81, 113)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xaa00aa0000000000000000
def goal : Nat := 0xa800800000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4), (0xff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction9
namespace Restriction10
def dom : Nat := 0xff00ff0000000000000000
def goal : Nat := 0xe800c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(205520525280979490323824640, 82, 83)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xff00ff00ff00ff0000000000000000
def goal : Nat := 0xea00c800e800c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (66, 70), (67, 71), (67, 83), (67, 99), (68, 70), (69, 71), (69, 85), (81, 83), (81, 85), (81, 113), (82, 83), (82, 86),
  (84, 85), (84, 86), (97, 99), (97, 113), (98, 99), (98, 102), (100, 102), (101, 103), (101, 117), (112, 113), (114, 115), (114, 118),
  (116, 117), (116, 118), (64, 70), (64, 71), (64, 83), (64, 85), (64, 86), (64, 99), (64, 102), (64, 103), (64, 113), (64, 115),
  (64, 117), (64, 118), (66, 119), (67, 119), (68, 119), (69, 119), (81, 119), (82, 119), (84, 119), (97, 119), (98, 119), (100, 119),
  (101, 119), (112, 119), (114, 119), (116, 119), (64, 119)]
def dictW : Nat → Nat
  | 0 => 0xff00ff000000000000000000000000ff000000ff00000000000000000000f000f000f000f00000000000000000cc00cc00cc00cc0000000000000000aa00aa00aa00aa0000000000000000330033003300330000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x4c980018e1838112300030c303c24d00003187ddbb73fff3cf3f0
  | 1 => 0x1fc00007ff8000e1c0003e03f80
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffff9b7cf1cb9ffffaf7b3db2fffffbd72f3afdc0001421309340
  | 1 => 0x3fffff07ff8411ffffc73f0bfc4
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 5, 0 => 0xb1a21858c85
  | 6, 0 => 0x58d15
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 5, 0 => 0xb8118edb70c79696
  | 6, 0 => 0x18463395
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x18463395
  | 5, 0 => 0xebef81c0e907a044e7317389d68c272cca93e213c110b2c4bf02a054b7d43003b1be7ef096ff26288a45dd92811f588380a3f7637fd197f56eec53f16ab865e0691ebb1966beafac5436e9fc4e00ba8e4aa60e6a4964682c41b8606c40d154021e034e201ce0c4e41b24025b1846339517cd1eb216da2bad110d3c5905c61df7
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x904c31c8a672415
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
  | 4 => 1
  | 5 => 32
  | _ => 0
def facts : List SliceFact := [(Restriction3.dom, Restriction3.roots, Restriction3.goal, 5), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 5), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 5), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 6, 3, 120, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 6 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 6 → dat.tagsOK i = true := tagChecked_0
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
end Restriction11
namespace Restriction12
def dom : Nat := 0xf000f000f000f000f000f000f000f
def goal : Nat := 0xa000800080000000a000000080000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(51923760879062861595082720291717130, 18, 19)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xff00000000000000ff0000
def goal : Nat := 0xe800000000000000c80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa, 15), (0xcccc0000cccc0000cccc0000cccc, 14), (0xf000f000f000f000f000f000f000f0, 4), (0xff00ff0000000000ff00ff00, 24)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction13
namespace Restriction14
def dom : Nat := 0xff000000ff000000ff000000ff0000
def goal : Nat := 0xea000000e8000000ea000000c80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1324035698926381045347052683012341760, 17, 49)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction13.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xff00ff0000000000ff00ff
def goal : Nat := 0xe800c00000000000c800c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(205520525280979490334965930, 18, 19)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xff00ff000000000000000000000000
def goal : Nat := 0xea00c8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (97, 99), (97, 113), (98, 99), (98, 102), (100, 102), (101, 103), (101, 117), (112, 113), (114, 115), (114, 118), (116, 117), (116, 118),
  (96, 99), (96, 102), (96, 103), (96, 113), (96, 115), (96, 117), (96, 118), (97, 119), (98, 119), (100, 119), (101, 119), (112, 119),
  (114, 119), (116, 119), (96, 119)]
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
def dom : Nat := 0xff00ff0000000000ff00ff00000000
def goal : Nat := 0xea00c80000000000ea00c000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1324055902107822182681362917658460160, 35, 99)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xff00ff00ff00ff
def goal : Nat := 0xea00c000c800c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(47851476196393130, 18, 19)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal : Nat := 0xea00c800e800c000ea00c000c800c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (2, 6), (3, 7), (3, 19), (4, 6), (5, 7), (17, 19), (17, 49), (18, 19), (18, 22), (20, 22), (21, 23), (21, 53),
  (21, 85), (33, 49), (34, 38), (35, 39), (35, 51), (35, 99), (36, 38), (37, 39), (37, 53), (48, 49), (50, 51), (50, 54),
  (52, 53), (52, 54), (66, 70), (67, 71), (67, 83), (67, 99), (68, 70), (69, 71), (69, 85), (81, 83), (81, 85), (81, 113),
  (82, 83), (82, 86), (84, 85), (84, 86), (97, 99), (97, 113), (98, 99), (98, 102), (100, 102), (101, 103), (101, 117), (112, 113),
  (114, 115), (114, 118), (116, 117), (116, 118), (0, 6), (0, 7), (0, 19), (0, 22), (0, 23), (0, 38), (0, 39), (0, 49),
  (0, 51), (0, 53), (0, 54), (0, 70), (0, 71), (0, 83), (0, 85), (0, 86), (0, 99), (0, 102), (0, 103), (0, 113),
  (0, 115), (0, 117), (0, 118), (2, 119), (3, 119), (4, 119), (5, 119), (17, 119), (18, 119), (20, 119), (21, 119), (33, 119),
  (34, 119), (35, 119), (36, 119), (37, 119), (48, 119), (50, 119), (52, 119), (66, 119), (67, 119), (68, 119), (69, 119), (81, 119),
  (82, 119), (84, 119), (97, 119), (98, 119), (100, 119), (101, 119), (112, 119), (114, 119), (116, 119), (0, 119)]
def dictW : Nat → Nat
  | 0 => 0x3300330033003300330033000000003300330000000000330033000000000f000f00ff00ff00ff00ff000000000f000f000f000f000f000f000000000f000f0000000000ff00ff000000000f000f00000000000f000f000000000000ff00ff00ff00ff00ff0000000000000000ff00ff00ff00ff
  | 1 => 0xff00ff0000000000ff00ff00000000ff00ff000000000000000000000000ff00cc0000000000ff00cc00000000ff00000000000000ff000000000000f000f00000000000f000f000000000cc00cc0000000000cc00cc000000003f003f00000000003f003f000000003300ff00000000003300ff
  | 2 => 0xff000000ff00ff00ff00ff00ff0000ff000000ff000000ff000000ff0000cc000000cc00cc00cc00cc00cc0000330033003300000033003300330000330000003300ff00ff00ff00ff00003300000033003300330033003300000f000f000f0000000f000f000f00000f0000000f000f000f000f000f
  | 3 => 0x30003000f000f00030003000f000f0300030003000300ff00ff00ff00ff03000300030003003300330033003303000300030003000f000f000f000f0300030003000300030003000300030300000003000000030000000300000000ff003300ff000000ff003300ff0000ff000f00ff000000ff000f00ff
  | 4 => 0xf000c000f000c000f000c000f000c0f0000000f0000000f0000000f00000c000c000c000c000c000c000c000c0c0000000c0000000c0000000c00000300ff000300ff000300ff000300ff03003300030033000300330003003303000f0003000f0003000f0003000f030003003300330003000300330033
  | 5 => 0x3300000033000000ff000000ff00003300000033000000330000003300003000300030003000300030003000300f000f000f000f000f000f000f000f0f000f000f000f00000000000000000f000f000f0000000f000f000f00000f000f000c000c000f000f000c000c0f000f00000000000f000f00000000
  | 6 => 0x330033003300ff00330033003300ff3300330033003300ff00ff00ff00ff330033003300330033003300330033330033003300330000000000000000330033003300000033003300330000330033003000300033003300300030330033000000000033003300000000330030003300300033003000330030
  | 7 => 0x550077005500770055007700550077550055005500ff00550055005500ff3300ff003300ff003300ff003300ff3300ff003300ff00000000000000003300ff00000000003300ff000000003300cc003300cc003300cc003300cc33003f0033003f0033003f0033003f330033003f003f00330033003f003f
  | 8 => 0xaa000000a8000000aa000000a80000aa00000088000000aa000000880000a800a800a800a800a800a800a800a8a800a800a800a80000000000000000a000a000a0000000a000a000a00000a0008000a0008000a0008000a00080880088008800880088008800880088880088008800000088008800880000
  | 9 => 0xaa00a800aa00a800aa000000aa0000aa00a800a800a800aa00a800a800a8aa008800aa008800aa008800aa0088aa008800aa008800aa000000aa0000aa008800aa00880000000000000000aa008800a8008800aa008800a80088aa00880000000000aa008800000000aa000000aa000000aa000000aa0000
  | 10 => 0xaa00aa00a000a000aa00aa00000000aa00aa00a000a00000000000000000aa00aa0088008800aa00aa00880088aa00aa0088008000aa00aa00880080aa00aa0088000000aa00aa00880000aa00aa0088000000aa00aa00000000aa00aa0000000000aa00aa00000000aa00a800aa00a800aa00a800aa00a8
  | 11 => 0xaa00aa00aa00a000aa000000aa0000aa00aa00aa000000aa00aa00aa0000aa00aa00aa000000aa00aa00000000aa00aa00aa000000aa000000880000aa00aa00aa00000000000000000000aa00aa00a800a800aa00aa00a800a8aa00aa00a800a80000000000000000aa00aa00a800a000aa000000880000
  | 12 => 0xc000cc00c000cc00c000cc00c000ccc000c000c000c000ff00ff00ff00ffc000c000c000c000c000c000c000c0c0000000c0000000c0000000c00000aa00aa00aa00aa00aa00aa00aa00aaaa00aa00aa00aa00aa000000880000aa00aa00aa00aa0088000000880000aa00aa00aa00aa0000000000000000
  | 13 => 0xcc000000cc000000ff00ff00ff00ffcc000000cc000000cc000000cc0000cc000000cc00000000000000000000cc000000c0000000cc000000c00000cc00000000000000cc000000000000c800c800c800c000c800c800c800c0c300c300c300c300c300c300c300c3c000ff00c000ff00c000ff00c000ff
  | 14 => 0xcc00cc00c000c000c000c000c000c0cc00cc00c0000000cc00cc00c00000cc00cc0033003300cc00cc00330033cc00cc000000cc00cc00cc000000cccc00cc0000000000cc00cc00000000cc00c000cc00c000cc00c000cc00c0cc00c000cc00c000c000c000c000c0cc00c000c000c000cc00c000c000c0
  | 15 => 0xcc00cc00ff00cc00cc00cc00ff00cccc00cc00cf00cf00cc00cc00cf00cfcc00cc00cc00cc00cc00cc00cc00cccc00cc00cc00cc0000000000000000cc00cc00cc000000cc00cc00cc0000cc00cc00cc000000cc00cc00000000cc00cc00c000c000cc00cc00c000c0cc00cc00c000c000cc00cc00000000
  | 16 => 0xea00c000ea00c000ea00c000ea00c0e000e000e000c000e000e000e000c0cf00cf00cf00cf00cc00cc00cc00cccf00cc00cf00cc00cf00cc00cf00cccc00ff00cc00ff00cc00ff00cc00ffcc00ff00cc00ff000000ff000000ffcc00ff000000ff00cc00ff000000ffcc00cc00ff00ff00cc00cc00cc00cc
  | 17 => 0xee00ee00ee00cc00ee00ee00ee00ccee00ee00ee00cc0000000000000000ee00cc00ee00cc00ee00cc00ee00ccee00cc00cc00cc00ee00cc00cc00ccee00aa00ee00aa00cc000000cc0000ee00aa00cc000000ee00aa00cc0000ea00ea00ea00c000ea00ea00ea00c0ea00ea00e000e000c000c000c000c0
  | 18 => 0xf000f000c000c000f000f000c000c0f000f000c0000000f000f000c00000f000f0000f000f00f000f0000f000ff000f00000000000ff00ff00ff00fff000f00000000000f000f000000000f000c000f000c000f000c000f000c0f000c000f000c000c000c000c000c0f0000000f0000000f0000000f00000
  | 19 => 0xf000f000ff00ff00f000f000f000f0f000f000ff00f000f000f000ff00f0f000f000fc00fc00f000f000fc00fcf000f000f300f300f000f000f300f3f000f000f000f000f000f000f000f0f000f000f000f000c000c000c000c0f000f000f000f00000000000000000f000f000f000c000c000c000c000c0
  | 20 => 0xf300f000f300f000f300f000f300f0f3003300f3003300f3003300f30033f3000000f3000000f3000000f30000f000ff00f000ff00f000ff00f000fff000ff00f000ff000000ff000000fff000ff00f000ff0000000000000000f000ff000000ff00f000ff000000fff000f300f000f300f300f300f300f3
  | 21 => 0xfa00f800fa00f80000000000000000fa00f80000000000fa00f800000000f300ff00f300ff00f300ff00f300fff300f300f300f300f300f300f300f3f300f300f300f300f000f000f000f0f300f300f300f30033003300330033f300f300f000f000f300f300f000f0f300f30033003300f300f300330033
  | 22 => 0xfc000000fc000000cc000000cc0000fc000000f0000000fc000000f00000fc000000cc000000fc000000cc0000fa00fa00fa00f000fa00fa00fa00f0fa00fa00fa00f00000000000000000fa00fa00f000f000aa00aa00000000fa00fa00a000a000f000f000000000fa00f800fa00f800fa00f800fa00f8
  | 23 => 0xfc00f000fc00f000cc000000cc0000fc00f000cc000000fc00f000cc0000fc00cc00fc00cc00fc00cc00fc00ccfc00cc00fc00cc00f0000000f00000fc00cc00fc00cc0000000000000000fc00cc00f0000000fc00cc00f00000fc000000fc000000fc000000fc0000fc000000fc000000f0000000f00000
  | 24 => 0xfc00fc00f000f000fc00fc00f000f0fc00fc00f000f000cc00cc00000000fc00fc00f000f00000000000000000fc00fc00cc00cc00fc00fc00cc00ccfc00fc00cc00cc00f000f000000000fc00fc0000000000fc00fc00000000fc00f000fc00f000fc00f000fc00f0fc00f000fc00f000f000f000f000f0
  | 25 => 0xff00000000000000ff000000000000fc00ff00fc00ff00fc00ff00fc00fffc00fc00fc00fc00fc00fc00fc00fcfc00fc00fc00fc00f000f000f000f0fc00fc00fc00fc00cc00cc00cc00ccfc00fc00fc00fc0000000000000000fc00fc00fc00f000fc00fc00fc00f0fc00fc00fc000000fc00fc00fc0000
  | 26 => 0xff000000f0000000ff000000000000ff000000f0000000f0000000f00000ff000000cc000000ff000000cc0000ff000000cc000000ff000000000000ff000000cc000000cc000000cc0000ff000000c0000000ff000000c00000ff00000033000000ff000000330000ff00000000000000ff00ff00ff00ff
  | 27 => 0xff0055005500ff00ff0055005500ffff003300ff003300ff003300ff0033ff003300ff00330033003300330033ff00330033003300ff003300330033ff000000ff000000ff000000ff0000ff000000ff00000000000000000000ff000000fc000000ff000000fc0000ff000000f0000000ff000000f00000
  | 28 => 0xff00cc00cc00cc00ff000000000000ff00cc00c000c000ff00cc00c000c0ff00cc0000000000ff00cc00000000ff00cc0000000000ff000000000000ff00c000ff00c000ff00c000ff00c0ff00c000ff00c000c000c000c000c0ff00c000c000c000ff00c000c000c0ff00aa00a000a000ff000000000000
  | 29 => 0xff00cc00ff00cc00ff000000ff0000ff00cc00ff00cc00cc00cc00cc00ccff00cc00ff00cc0000000000000000ff00cc00ff000000cc00cc00000000ff00cc00fc00cc00ff00cc00fc00ccff00cc00f000c000ff00cc00f000c0ff00cc00f000c000ff00cc00000000ff00cc00cc00cc00ff00cc00cc00cc
  | 30 => 0xff00f000ff00f000f000f000f000f0ff00f000ff00f00000000000000000ff00f000ff000000f000f000000000ff00f000fc00f000ff00f000fc00f0ff00f000f000f000ff00f000f000f0ff00f000f000f000ff000000000000ff00f000cc00c000ff00f000cc00c0ff00cc00ff00cc00ff00cc00ff00cc
  | 31 => 0xff00fc00ff00fc0000000000000000ff00fc00ff00cc00f000f000000000ff00fc00fc00fc00ff00fc00fc00fcff00fc00fc00fc00ff000000000000ff00fc00f000f000ff00cc00000000ff00fc0000000000ff00fc00000000ff00fc0000000000ff000000000000ff00f000ff00f000ff00f000ff00f0
  | 32 => 0xff00ff000000ff000000ff000000ffff00ff0000000000ff00ff00000000ff00ff000000000000000000000000ff00fc00ff00fc00ff00fc00ff00fcff00fc00ff00fc00ff000000ff0000ff00fc00ff00fc00fc00fc00fc00fcff00fc00ff00fc00f000f000f000f0ff00fc00ff00fc00cc00cc00cc00cc
  | 33 => 0xff00ff00c0000000ff00ff00c00000ff00ff00aa008800ff00ff00aa0088ff00ff00aa00880000000000000000ff00ff0055007700ff00ff00550077ff00ff0033003300ff00ff00330033ff00ff003300330033003300330033ff00ff003300330000000000000000ff00ff000000ff00ff00ff000000ff
  | 34 => 0xff00ff00cc00c000ff00ff00cc00c0ff00ff00cc000000ff00ff00cc0000ff00ff00cc000000ff00ff00000000ff00ff00cc000000cc000000cc0000ff00ff00cc00000000000000000000ff00ff00c000c000ff00ff00c000c0ff00ff00c000c000c000c000c000c0ff00ff00c000c00000000000000000
  | 35 => 0xff00ff00f000f00000000000000000ff00ff00f0000000ff00ff00f00000ff00ff00f0000000f0000000f00000ff00ff00f000000000000000000000ff00ff00cc00cc00ff00ff00cc00ccff00ff00cc00cc00ff00ff00000000ff00ff00cc00cc00cc00cc00cc00ccff00ff00cc00cc0000000000000000
  | 36 => 0xff00ff00fc00fc00f000f000f000f0ff00ff00fc00fc00cc00cc00cc00ccff00ff00fc00fc0000000000000000ff00ff00fc00f000ff000000cc0000ff00ff00fc00f000cc000000cc0000ff00ff00f000f000ff00ff00f000f0ff00ff00f000f000ff00ff00000000ff00ff00f000f000f000f000f000f0
  | 37 => 0xff00ff00ff00c000c000c000c000c0ff00ff00ff000000ff00ff00ff0000ff00ff00ff000000ff00ff00000000ff00ff00ff000000ff000000cc0000ff00ff00ff00000000000000000000ff00ff00fc00fc00ff00ff00fc00fcff00ff00fc00fc00ff00ff00000000ff00ff00fc00fc00fc00fc00fc00fc
  | 38 => 0xff00ff00ff00ff00550055005500ffff00ff00ff00ff000f0000000f0000ff00ff00ff00ff0003000300030003ff00ff00ff00ff0000000000000000ff00ff00ff00f000ff000000ff0000ff00ff00ff00f000f000f000f000f0ff00ff00ff00cc00ff00ff00000000ff00ff00ff00cc00cc00cc00cc00cc
  | 39 => 0xff00ff00ff00ff00ff000000cc0000ff00ff00ff00ff00f000f000f000f0ff00ff00ff00ff00cc00cc00cc00ccff00ff00ff00ff00cc00c000cc00c0ff00ff00ff00ff00cc000000cc0000ff00ff00ff00ff00c000c000c000c0ff00ff00ff00ff00aa00aa00aa0000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x806601fffffffc000f8f0007ffe0198019ffffff0003e3c0001e7801ffffffffffc00007fffffffe0007fffffffff0000003ffffff
  | 1 => 0x80b973b9fffffc0033f0cf0f9e202e006e7fffff000cfc0001e788067fffffffffc000f8fffffffe019b399ffffff0003e3ce3e1e7
  | 2 => 0x98019800000000307000078600118011800000000303c00018780fe01fffffffc003fff0007ffe02f806fffffff000cffc001e7f
  | 3 => 0x80fe01fffffffc003fff0007ffc03f8000000000000fffc00000000e601e6000000003f8f0007f9c0380078000000000fe00001fe0
  | 4 => 0x8d19fffffffffc1cc070ffffffe3465cee7fffff07301c33c3e7883660e67fffffc03cf8f00f879e0c1b399ffffff00f003ce3e1e7
  | 5 => 0x8f1ffffffffffc1fc07fffffffe3c78f87ffffff07f01fc1fe01f02068c4600000003000f30f061e36e0cee7fffff073cfc01c3e78
  | 6 => 0x91204221fffffc20c380080818040810080000000800e002000608fbe3fbffffffc1ff3ff07ff9fe3df8f9fffffff07f3ffc1fe1ff
  | 7 => 0x91664267fffffc20cf8f080879e4487fffffffff0830e03ffffff912173b9fffffc20c380cf0f9e24483399ffffff0830e00e3e1e7
  | 8 => 0x9f3e7e3ffffffc3fc3ff0ff81fe74e1c8e7fffff0f30fc03c207893264e27fffffc23c38f08f819e46e10ee7fffff083cfc0203e78
  | 9 => 0x3266cc66000000e30f8f38f079cc1830180000003803e00e001e022468c46000000c30c0f30f061c81020100000003003000c00180
  | 10 => 0x33660000000000e3cf8f0000000cd8339800000038f3e00e3e1e03346ce46000000e3cc0f38f861ccc0338000000038f0000e3e000
  | 11 => 0x50a1c1e0000003203380f807f814285068000000c80ce03201e604c9931980000031c3070c707862cd9b399ffffff38f3e3ce3e1e7
  | 12 => 0x5da173a00000033cf380cf0f9817665ce6000000cf3c1c33c3e185d0172000000033cc000cf0800172e5c6e000000cf0cfc33c1e78
  | 13 => 0xddbf73bfffffff3cf3ffcf0f9ff76e7fffffffffcf3cfc3ffffffddb973b9ffffff3cf3f0cf0f9e176e0000000000cf3cfc0000000
  | 14 => 0x5f017e000000033fc000cff80014a9d369800000c8cce3f23de67dfbf7fbfffffff3ff3ffcfff9ff77fdcffffffffcf3ffff3c3fff
  | 15 => 0xffdbf6dbfffffffffc71ff18e67db7f537fffffff9cf1ffe4439fdfbf7fbfffffff3ff3ffcfff9fd7ef8000000000cffcffc000000
  | 16 => 0x8002100000000180000060700000000400000000000000001c000004080400000000000e00e001800002000000000000000038000
  | 17 => 0x1000000000000000007000000000000000000000000000000814291400000018006e06e7058205000000000006001b8000000
  | 18 => 0x24000000000000038e000000000102410000000000038039c060000080000000000000000e000000800480000000000e00001c60
  | 19 => 0x83401200000001803ee00071802050a4500000006001b81b9c160024092400000000038e00e719800900480000000000e38001c60
  | 20 => 0x9002a0000000018c00006e80002400a8000000006300001ba00009002a0000000018c00006e800020d0a4d0000000600fb81b9c76
  | 21 => 0x9102a0000000018c06006e80002440000000000063018000000009042a0400000018c00e06e80182400a8000000006300001ba000
  | 22 => 0x920000000000018c38000000002450ac500000006301b81bbc160914000000000018c06e000000024400000000000630180000000
  | 23 => 0x930012000000018c3e000071802480ac80000000630e001bbc6009202a0000000018c38006e800024800000000000630e00000000
  | 24 => 0x9342b3400000018c3ee06ef1d824d00000000000630fb80000000934000000000018c3ee000000024d00000000000630fb8000000
  | 25 => 0x2060c0600000003000f00f001e0007fffffffff0000003ffffff00000000000000000000000000000000000000000000000000000
  | 26 => 0x20008000000000c0000030000000000200000000000000003800091204221fffffc20c38008081823c78f87ffffff07f01fc1fe01f
  | 27 => 0xa041fffffffffcc00c00ffffffc81020100000003003000c0018020400000000000c00c00000000080020000000003000000c00000
  | 28 => 0x22008c00000000c3000030f000081020100000003003000c0018020400000000000c00c00000000080020000000003000000c00000
  | 29 => 0x22000000000000c300000000000880230000000030c0000c3c000a2b88db9fffffcc333f030f79e0881a30180000030c003cc3c007
  | 30 => 0x22408c40000000c30c0030f0600890230000000030c3000c3c00022008c00000000c3000030f0000880230000000030c0000c3c000
  | 31 => 0x22e68de6000000c33f8f30f7f9e899a319ffffff30c3e3cc3c1e722468c46000000c30c0f30f061c891800000000030c303c000000
  | 32 => 0xaf5ebe5ffffffcdfcc7f37f867ebd78f87ffffff37f31fc1fe01faf1ebe1ffffffcdfc07f37f807c8bfa31180000030cfffcc3c187
  | 33 => 0x200120000000000380000718020008400000000600000181c0033668c46000000e3cf8f30f061cc99b31980000038c3e3ce3c1e7
  | 34 => 0x29748040000000d8cfee3000600a502a900000003633000dba18009202b2000000018c38006ef18024400000000000630180000000
  | 35 => 0x2b66af66000000dbcf8f36ff79cad9800000000036f3e3c00000022668d66000000c30f8f30f779c891a31180000030c303cc3c187
  | 36 => 0x4c0130000000031c0000c7000010204060000000c00c003001e004080000000000300300000000010204060000000c00c003001e00
  | 37 => 0x4c0130000000031c0000c7000013004c00000000c7000031c0000cc673067ffffff1c0f8fc70079f3007fffffffffc700003ffffff
  | 38 => 0x4c9931980000031c3070c7078613260000000000c70c1c00000004c9800000000031c307000000013200000000000c70c000000000
  | 39 => 0x4cff31980000031c3fffc70786133e4c7e000000c70ffc31c1ff84cdf31de0000031c3c7fc707e7f32e4c6e7fffffc70cfc31c1e78
  | 40 => 0xcf9e3e1fffffff1ff07f07f807d3e78000000000c7fc1fc000000cf1f3e1fffffff1fc07fc7f807f3665cee7fffffc73c1c33c3e78
  | 41 => 0x5cb971b80000033c33f0cf079e376e5cee7fffffcf3cfc33c3e7850a141a0000003203380c8079833e7cfe7ffffffc7fc1ff1ffe1f
  | 42 => 0x5db931980000033cf3f0c70786376e5cee7fffffcf3cfc33c3e785d9973980000033cf070cf0f86376e5cee7fffffcf3cfc33c3e78
  | 43 => 0x4cbc00000000031c33fe00000013004e00000000c7000031f8000dfbf7fbfffffff3ff3ffcfff9ff76e5cee7fffffcf3cfc33c3e78
  | 44 => 0x4db800000000031cf3f000000013660a80000000c73c1c01ba0004d1130000000031cc060c70000132f4e6f000000c70cffb1f9e7e
  | 45 => 0x60c08040000003c03c0030006018206060000000f00c003c01e0060418040000003c00c00f00060136e4eee000000c73cfc31fbe78
  | 46 => 0x62c60000000003c33c0f00000018a06360000000f0cc003c3de0060c181c0000003c03c00f007e018304060000000f00f003001e00
  | 47 => 0x6cd88040000003dc3c703000601b106c10000000f703003dc018062c78dc6000003c33c0ff0f7e1d8b1c060000000f0cf03f001e00
  | 48 => 0x6e473000000003df0c0fc700001b806f00000000f7c0003dfc0006cd9b1d8000003dc3c70f707e61b364c66000000f70f1c31c1e18
  | 49 => 0x6e99bd98000003df3070f7f7861ba62300000000f7cc1c0c3c0006e980000000003df30700000001b91ef11800000f7c303fdfc187
  | 50 => 0x6ede8c46000003df3c7f30f061dbb78000000000f7cf1fc0000006ed9bdd8000003df3c70f7f7e61bb06f70000000f7cf003dfdf80
  | 51 => 0x7001c000000003e00000f800003bf7eff7fffffff7ff1ffdfff9f6edfbdde000003df3c7ff7f7e7dbb7cc66000000f7cf1ff1c1e18
  | 52 => 0x70408040000003e00c003000601c007000000000f800003e0000070a1c1a0000003e03380f807983c007ffffffffff800003ffffff
  | 53 => 0x7081c000000003e03000f800001c204060000000f80c003001e007041c040000003e00c00f800601c107000000000f803003e00000
  | 54 => 0x70e1c1e0000003e03f80f807f81c380000000000f80fe0000000070c1c1c0000003e03c00f807e01c207060000000f80c003e01e00
  | 55 => 0xf6dfd4dfffffffe73c7ff910e7ff7e7cfe7fffffff3ffc3fc3ff8fdf973b9fffffffcfff0cf0f9e3f6e7cee7fffffff3cfc3fc3e78
  | 56 => 0x70e1c1e0000003e03f80f807f81c380000000000f80fe000000007001c000000003e00000f800001e447000000000fe30183e00000
  | 57 => 0x7247c000000003e30c0ff800001c807300000000f8c0003e3c0007201cc00000003e30000f8f0001c807000000000f8c0003e00000
  | 58 => 0x72c7cdc6000003e33c0ff8f7e1dca07360000000f8cc003e3de007281cc00000003e33000f8f0001c91f311800000f8c303fe3c187
  | 59 => 0x72e7c1e0000003e33f8ff807f81cb9a311800000f8cfe3cc3c18772e60000000003e33f8f0000001cb82300000000f8cfe00c3c000
  | 60 => 0x7c99f198000003fc3070ff07861f267000000000ff0c1c3e000007c41f040000003fc0c00ff00601cb9f379800000f8cfe3fe3dfe7
  | 61 => 0x7cf93198000003fc3ff0c707861f3e0000000000ff0ffc00000007ce13000000003fc3f80c700001f367c76000000ff0f1c3fc1f98
  | 62 => 0x7e99cc00000003ff3070f8f0001f807f00000000ffc0003ffc0007e01c000000003ff0000f800001f3e7c7e000000ff0ffc3fc1ff8
  | 63 => 0x7efe0000000003ff3fff0000001fb9cc00000000ffcfe3f1c00007edffdde000003ff3c7ffff7e7dfb7f000000000ffcf1ffe00000
  | 64 => 0x7effc1e0000003ff3ffff807f81fbfef77800000ffcffffdfdf9f7eff3198000003ff3fffc707861fbfa311800000ffcfffcc3c187
  | 65 => 0xff1e3e1fffffffffc07f07f807dfc07f80000000fff0003ffe0007f000000000003ffc0000000001fbfff7f800000ffcffffffdfff
  | 66 => 0xffb9ffb9fffffffff3f0ffff9e3fee5cee7ffffffffcfc33c3e787fb80000000003fff3f00000003fc7ff87fffffffff01ffffe01f
  | 67 => 0x7f01fe00000003ffc000fff8001fc97fc9000000fff0e3bfffc667f240000000003ffc38e0000003ff6ffb6ffffffffff1c7ffe399
  | 68 => 0x7f400000000003ffcc000000001fc07f80000000fff0003ffe0007f000000000003ffc0000000001fc00000000000fff0000000000
  | 69 => 0x7f41fe40000003ffcc00fff8601fd07f90000000fff3003ffe1807f41fe00000003ffcc00fff8001fd02010000000fff3000c00180
  | 70 => 0x7f47fe46000003ffcc0ffff861dfd1ff80000000fff303fffe0007f468c46000003ffcc0f30f061dfd18000000000fff303c000000
  | 71 => 0x7f980000000003fff0700000001fe07fe0000000fffc003fffe007f810180000003fff000c007801fe00000000000fffc000000000
  | 72 => 0x7fd88040000003fffc703000601fe67fe6000000fffc1c3fffe187f99fe00000003fff070fff8001fe64c66000000fffc1c31c1e18
  | 73 => 0x7fdf3198000003fffc7fc707861ff7a311800000ffff1fcc3c1877fde0000000003fffc7f0000001ff67010000000ffff1c3e00180
  | 74 => 0x7fe00000000003ffff800000001ff7fff7800000ffff1ffffff9f7fdffe00000003fffc7ffff8001ff7ef77800000ffff1ffdfdf9f
  | 75 => 0x7fe00000000003ffff800000001ff87ff8000000ffffe03ffffe07fe1fe00000003ffff80fff8001ff87010000000ffffe03e00180
  | 76 => 0x7ff9c1e0000003fffff0f807f81ffe4c66000000fffffc31c1e187fe7fe00000003ffff8ffff8001ff9a311800000ffffe3cc3c187
  | 77 => 0xffffd4dffffffffffffff910e7dfffb018000000ffffffce001e0fffe4221ffffffffffff0808181fff8000000000ffffffc000000
  | 78 => 0x7ffe8040000003ffffff3000601fffa010000000ffffffcc001807ffe0000000003ffffff0000001fff8ac8000000ffffffc1bbc60
  | 79 => 0x1ffff010000000fffffffe001807fff3198000003ffffffc707861fffa311800000ffffffcc3c187
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x807c0004840001efc000000000200400012100000a400000000007ffc000033ff7bffc00000000007ff0000003fdefff
  | 1 => 0x10a000011404c0e1000000000004000000450000100000000000009ffc000484ff7bffc000000000218400012106120e4
  | 2 => 0x3606c0039730005c6c000000000b81f000b2dc0007bf000000000180100015c40004290000000000580300045cc00101b
  | 3 => 0x3e07c003df70005efc000000000f800000f7dc0010000000000003e07c003df70005efc000000000e01c000f7100017a4
  | 4 => 0x1ffc000000ff7bffc000000000028000000013028400000000004801001448c0080290000000001018400500206320e4
  | 5 => 0x1c7ffc0f403bfffbffc000000007186303d00ec0ec01b000000001c75fc0f403bb3f1efc00000000040000004500001000
  | 6 => 0x200200208200080810000000000800800820800202040000000001d618c0f517b03b406c000000007386703d12fc0ec0bf
  | 7 => 0x208210208684080839000000000807ff0820803fdefff00000000200a002082004c0a100000000008018408208006120e4
  | 8 => 0x3c638c2fc23b0bb816c000000008008008208002020400000000024020021c208088810000000000840800824d00203040
  | 9 => 0x64861061c68c18c839000000001821841821a106120e40000000044841041448c10c0290000000010210410012104100a4
  | 10 => 0x64800061c68c008000000000001921841871a306320e40000000064861061c68c18c839000000001901801870820632040
  | 11 => 0xa11e71309340fc4ff9000000002842804c24d0130384000000000810801101140440600000000001921841871a306320e4
  | 12 => 0xa10a013093404c0e10000000002842804c24d0130384000000000a00a013082004c0a10000000002842804c24d01303840
  | 13 => 0xa16a0d3093734c0e16c00000002847ff4c24d03fdffff00000000a10a013093404c0e10000000002840004c24d00001000
  | 14 => 0xbc0b813fc2084fba10000000002f5ae34ff4ded3ef85b00000000a50a0131d3484c8e10000000002862844c25f113038e4
  | 15 => 0x10a30a6862811a110c240000000429c2ba18a0ce84431b00000000bd6b8d3fd37b4fbe16c00000002f58004ff4dec021000
  | 16 => 0xfffffffe9109411811404627003fffffffa452524604589189c12fffffffe54c5584944ae12e12dbfffffff95215412512304b84a4
  | 17 => 0xfffffffee18e517097c45c4f393fffffffb823945c21a11712ce4fffffffed5cd595955ee56e72dbfffffffb5700056557b8021000
  | 18 => 0xfffffffef5c00179d7ee0084003fffffffbd73d65e75fb97bbcf6fffffffef40f0179c2085eea103fffffffb863945c25f11713ce4
  | 19 => 0xfffffffef5ce5179d7ee5ccf393fffffffbd73d65e75fb97bbcf6fffffffef5cf5979d7ee5eef3dbfffffffbd73945e75fb9733ce4
  | 20 => 0xfffffffef48f5179c68c5eeb393fffffffbd23c05e71a317ba840fffffffef40f0179c2085eea103fffffffbd73d65e75fb97bbcf6
  | 21 => 0xfffffffef54f0179d36a5eee103fffffffbd50005e74da8021000fffffffef4cf5979c6ae5eeb3dbfffffffbd33d65e71ab97bacf6
  | 22 => 0xfffffffef5800179d7cc0084003fffffffbd73d65e75fb97bbcf6fffffffef5c00179d7ee0084003fffffffbd73945e75fb9733ce4
  | 23 => 0xfffffffef5ce5179d7ee5ccf393fffffffbd63d45e75f317bbce4fffffffef58f0179d7cc5eee103fffffffbd63945e75f31733ce4
  | 24 => 0xfffffffef5cf5979d7ee5eef3dbfffffffbd73945e75fb9733ce4fffffffef5c45179d7ee10c5293fffffffbd70005e75fb8021000
  | 25 => 0xffffffff1e71ee8f683ba3b1c6ffffffffc69fffa38a0cffdefffffffffff1a71ee8e2833a331c6ffffffffc08418a00a002800700
  | 26 => 0xffffffff401402c00000b040003fffffffd7bd7fb3db2fecfc7bfffffffff3a73eeaeaa33ab39d6ffffffffc79c7ba3da0ee8ec71b
  | 27 => 0xffffffff429ffec02c84ff7bffffffffffd0a51cb00b212c107a4ffffffff428002c02c840000003fffffffd08518b00a002c10700
  | 28 => 0xffffffff5c1582cf4008b3f0003fffffffd6bd7fb38b2decdc7bfffffffff5af1eece2cb7a331c6ffffffffd69d7bb38a0cecdc71b
  | 29 => 0xffffffff5e71eecf683ba3b1c6ffffffffd78578b3da022cfc700ffffffff5d1582cf5148b3f4003fffffffd71d63b3d00eecfc01b
  | 30 => 0xffffffff5e95f2cf6c8cb3f1e93fffffffd7a560b3db232cfc000ffffffff5e75eecf683bb3f1c6ffffffffd79d60b3da0eecfc000
  | 31 => 0xffffffff5ff5fecf7dffb3f5efffffffffd7bd7fb3db2fecfc7bfffffffff5ef5fecf6cbfb3f1efffffffffd7b800b3db2fc020000
  | 32 => 0xffffffff5ef5fecf6cbfb3f1efffffffffd7b863b3db2fc0ec01bffffffff5c758ecf403bb3f006ffffffffd7fd7fb3df7fecfd7bf
  | 33 => 0xfffffffffbfffffebff7ff7fffffffffffe6de7be78e5cf9cdf1bffffffff7ef5feefeebfb3f1efffffffffdfbdffbbfbafeefe7ff
  | 34 => 0xfffffffff7d473f9ffeeb0c5e93ffffffffda7dcfe7ba33fbafe4ffffffffffffffffffffffffffffffffffffdc7bfffedee8ed71b
  | 35 => 0xfffffffffffffffffffffffffffffffffffff800ffffffc021000ffffffffffffffffffffffffffffffffffffbffffffbaffffefff
  | 36 => 0xffffffff9819839e0000e732003fffffffe6de7be78e5cf9cdf1bffffffff9b71ef9e3973a335c6ffffffffe0c618e40e503901f00
  | 37 => 0xffffffff9a79ef9e2833e733c6ffffffffe68678e78a0039ccf00ffffffff9899939e0484e732293fffffffe607ffe780003fdefff
  | 38 => 0xffffffff9b79ef9e3973e737c6ffffffffe6dc7be78e5ce8cd71bffffffff9b60039e39730004003fffffffe6dc7be78e5ce8cd71b
  | 39 => 0xffffffff9bf9ef9e3df7e737c6ffffffffe6fe7fe78f7df9cdfbfffffffff9bf9ff9e3df7e737efffffffffe6de7be78e5cf9cdf1b
  | 40 => 0xffffffff9f618f9f797b03b406ffffffffe7d800e7de5ec021000ffffffff9c798f9f403be7b206ffffffffe6defbe78e5cfbcff5b
  | 41 => 0xffffffffbb7befbebb73ef3fd6ffffffffe8c698ec2ed03b03f40ffffffffa31a63b0bb40ec0fd03fffffffe7de7be7de5ef9edf1b
  | 42 => 0xffffffffbb79efbebb73e737c6ffffffffeeda80efaedcd303840ffffffffbb7befbebb73ef3fd6ffffffffee46e0efa4d03bcf840
  | 43 => 0xffffffffffe003ffffff0084003fffffffff07e0fff0823ffe840ffffffffbf7befbffb7befbfd6ffffffffeedefbefaedcfbcff5b
  | 44 => 0xffffffffffe003ffffff0084003fffffffffdbc0fffeded7bb840fffffffffd5983ffd36ae7b6003ffffffffffffffffffffffffff
  | 45 => 0xffffffffc39473d03dc4b045e93ffffffff0c718f40e503d11f00ffffffffc29c73d02c84f443e93ffffffffffffffffffffffffff
  | 46 => 0xffffffffdfe003df7dff0084003ffffffff7c778f7de523dfdf00ffffffffc39c73d03dc4f447e93ffffffff0e618f40f713901f00
  | 47 => 0xffffffffdbf473de3df7b045e93ffffffff6a77cf78b213ddcfa4ffffffffdffdffdf7dfff7f7effffffffff7fe18f7df7ff921f00
  | 48 => 0xffffffffdef983df6cbfe7b2003ffffffff70760f7d0023dfc800ffffffffdbfdffde3df7f777effffffffff6fe7bf78f7df9cdf1b
  | 49 => 0xffffffffdf7defdf797bf7f7c6fffffffff7dd60f7de5eecfd000ffffffffdf6003df797b0084003ffffffff7bf7ff7db2ffdfcfbf
  | 50 => 0xffffffffdff5ffdf7dffb3f5effffffffff7f800f7df7fc021000ffffffffdffdffdf7dfff7f7effffffffff7e77cf7df733dfdfa4
  | 51 => 0xffffffffe01e03f08200fc4a103ffffffff7ff7ff7df7ffdfdfbfffffffffdffdffdf7dfff7f7effffffffff7fe7bf7df7ff9edf1b
  | 52 => 0xffffffffe29473f0ae84b041e93ffffffff88798fc2a803f12f40ffffffffe11e03f09340fc4e103ffffffff807fffc20803fdefff
  | 53 => 0xffffffffe31e03f0bb40fc4e103ffffffff8c618fc2ed03901f00ffffffffe29e73f0ae84fc4bf93ffffffff8a780fc2ba13f12840
  | 54 => 0xffffffffe39e73f0bfc4fc4ff93ffffffff8e000fc2ff10001000ffffffffe39e73f0bfc4fc4ff93ffffffff8c798fc2ed03f13f40
  | 55 => 0xffffffffea7eaff6aa33fd5ad6fffffffff8e79cfc2ff13f13fe4ffffffffe38a03f0bfc44c0e103ffffffff84780fc24d03f13840
  | 56 => 0xfffffffffbfffffebff7ff7ffffffffffffefc7bffaffde8cd71bfffffffffa7feffeaa33ff7bd6fffffffffd5780fe74dabf33840
  | 57 => 0xfffffffffefe03ffeebffcca103fffffffff9ffbfffa8efffef5bfffffffffc1f83ffc208fffa103fffffffff0780fff0823f32840
  | 58 => 0xffffffffffffffffffffffffffffffffffffdffbfffedefffff5bffffffffff7f83fffb7bfffe103fffffffffbffffffbaffffefff
  | 59 => 0xfffffffffffe73fffffffccff93ffffffffffd7fffffffecfd7bfffffffffffe003ffffff0084003fffffffffe560fffff32cfd000
  | 60 => 0xfffffffffb7feffebb73ff7fd6fffffffffedf80ffaedcff13840fffffffffafffffeaeb7ff7bfffffffffffffffffffffffffffff
  | 61 => 0xfffffffffbf9effebff7e737c6fffffffffef800ffaffdc001000fffffffffb9983febfc4e736003ffffffffeffffffaffdffdffff
  | 62 => 0xffffffffff7f83fffb7bfffe103fffffffff07e0fff0823ffe840fffffffffc1e03ffc208fcca103ffffffffeffffffaffdffdffff
  | 63 => 0xffffffffffe003ffffff0084003ffffffffffe60fffffff9ed800ffffffffffffffffffffffffffffffffffffff80ffffffff33840
  | 64 => 0xfffffffffffe73fffffffccff93fffffffffff7ffffffffdfdfbffffffffffff9efffffffe7b7c6fffffffffffd7fffffffecfd7bf
  | 65 => 0xfffffffffc618fffc23b03b006ffffffffff07e0fff0823ffe840fffffffffc0003ffc2080080003ffffffffffffffffffffffffff
  | 66 => 0xfffffffffd1f83ffd348fffe103fffffffff4280fff4d21323840fffffffffd0003ffd3480084003fffffffff1fe3fff08efffe85b
  | 67 => 0xfffffffffe1fe3ffea08fffbd03fffffffff77f6fff5fbbfffcf6fffffffffdc003ffd7ee0084003fffffffff8fe9fffa867ffeb49
  | 68 => 0xfffffffffe8003ffee8c0080003fffffffff9ffbfffa8efffef5bfffffffffe71efffea3ba3b1c6ffffffffff9800fffa8ec020000
  | 69 => 0xfffffffffeffffffeebffffbffffffffffffa7fcfffba33ffefe4fffffffffe9f83ffee8cfffa103fffffffffa51cfffba32c307a4
  | 70 => 0xfffffffffeffffffeebffffbffffffffffffbfe0fffbaffffe840fffffffffef5ffffeebfb3f1efffffffffffb800fffbafc020000
  | 71 => 0xffffffffff6003fffb7b0084003fffffffffc7f8fffed23ffff40ffffffffff1863fffb48e487c03fffffffffc000fffed20021000
  | 72 => 0xfffffffffff473ffffffb0c5e93fffffffffdffbfffedefffff5bffffffffff7f83fffb7bfffe103fffffffffde7bfffedef9edf1b
  | 73 => 0xfffffffffff9efffffffe7b7c6fffffffffffd7fffffffecfd7bfffffffffffe003ffffff0084003fffffffffff9cffffffff33fe4
  | 74 => 0xffffffffff8003ffffcc0084003ffffffffffffffffffffffffffffffffffffff83fffffffffe103fffffffffff7ffffffffdfdfbf
  | 75 => 0xfffffffffff1efffffffa3b5c6ffffffffffe7fcfffff33ffffe4ffffffffff9f83ffffccfffe103fffffffffe79cfffff33f33fe4
  | 76 => 0xfffffffffffe73fffffffccff93ffffffffffe7bfffffff9edf1bffffffffffff83fffffffffe103ffffffffffd7fffffffecfd7bf
  | 77 => 0xfffffffffff0afffffffa194c6fffffffffff984ffffffc6330e4ffffffffffe203ffffff088c103ffffffffff800ffffffc021000
  | 78 => 0xfffffffffff5ffffffffb3f5effffffffffffd1cffffffec317a4fffffffffff1efffffffa3b5c6fffffffffffbd4ffffffd7bbce4
  | 79 => 0x3fffffffffff9cffffffff33fe4fffffffffff9efffffffe7b7c6fffffffffffd7fffffffecfd7bf
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x9d26d1a534833290e4147826d165348321cfa444662c8fa484912c4fa4847826d1461483220fa4848fc190e4146aa6cfa5c48b26d1a6146521cfa5148321cfa5646da6cfa5847026cfa4844d9f4b64648fa1cfa514
  | 4, 0 => 0x82a6cfa57242c7d367d2b92160c7d3292088acf6526cfa5e583334ca48222b6d367d2d94d62cdb65194c6b3467b34ca5e58da6cfa5b242c95367d28921668e55c994c6b348336cca4e58ba6cfa60242c59e09b4598d6129b3e94490b3467a6d1e4059eb3d327d2f2a6cfa51240f163f063292082b344d9f4a44855da6cfa51242c19b6ca32969668cf431f4bcb346db08ca5a54d9f49649242a89367d289215aa9b3e980bcb3a8b26cfa4d59cb3d367d2f2b55367d2f16d669065c9949ab1f8321cfa635
  | 4, 1 => 0x8da6cf660242ce9e09b4518d668df4d9f4bcb1b6db14ca6359a26cf255242cd1aa923998d60cca329208ab3a4d9f4a64859a39d367d2f2b6d367d2b1556689b3e95090b2b4d9f4c64656aa6cfa632dacd1d4933718d5b6cc591f4c6b0665194904158fa6cfa55242c89b6b13e98d60cdb441f4c6acf4d9f4ac4858da6cfa56242cea2c9b4698d6689b3e9788caee4d9f0a24859a385367d2f2cd1f4b93298d5b69b3e96caab344d9f4a24756da6cfa6129ac6db6993b98d5b6ca329448ab066521cfa635
  | 4, 2 => 0x9a4197265282cd19ec83298d5947d3294490acd65194a24859a419b665252cad367d2a92159eb34d9f4bcb063e994ac4857826cdc6029ac7dd0db3298d668cf5a1f486a9b3e9f0ae4859a3c5207331acb9aa9b3e989670cf4d9f4b6b3483304ca4d59bb3d367d2f2b6d3679301556389b3e94490b3467a6cd45e565a6cf851242cf19e9b3e17960c9b3e9808eacf4da38fa5e59a33d347d2f2bc1366e309455b69b3e980a8b2c6aa6cfa6358da6cf260242cd20c9b35121598993e94490b1f3e994a2485
  | 4, 3 => 0x27cd54d9f4bcb22499f4ac4859236d367d31acd19e9b449f55c0db4d9f4c6b164d9f4c248583365946531ac19367d2c91d65c9b3e9808cb346cb08ca635
  | 5, 0 => 0x84c19367d31921a0cdb59a6cfa5e68326cfa63240f19dcdb4d9f0c65169a36d5c9b3e935a57066da60fa6369a431b69b3e935a69066dad0fa4369a33d368f3e979a0cbb4d9f4c64869d459e09b3718da3ecf4d9f4c64869a46db6923998da691b6db1cca6368fc6d367d31921a3f066da6cfa5f69a3c1366e318ed9f4db6526cfa6369a459367d37135a692b6aa6cfa6369a485b69b3e935a69066da80fa6369a3a5b69b3e98da69067a240fa6367cb6d949b3e98da0adb4d9f4c65768fb6d367d3195da0ca24d9f4c64868336cfa6531911a68fa6db34ca6369a459e09b3598da0cdb66994c6446
  | 5, 1 => 0x9a419e0c13298da47066da6cfa6369d43db69b3e98da3ee86da6cfa6369a46d367931921a0adb6ba6cfa636833f9b69b3e98da3edb6ba6cfa6369a455e09b3718da4b064d9f4c648697355367d31981a0cdb65194c64168fb6d367d31955a7b3467a6cfa5e68fb6d9e7d3298da36ed6da6ce66368fc6db67d3298da691b71a6ce66369a46d367b31921a690678304c863682b69aa9b3e98da69066da6d184d69046db6993e98da0cdb4c9f4ee6369a419b6c83298da7d2e6aa6cfa6369a449b69b3e9359b6cf4d9f4c65668336d447d3298da68ea6da4cfa6368db6d367d31959a690660a6cfa4d6
  | 5, 2 => 0x9a439b69b3e925800cf4d9f4bc5b59a3a1b69b3c98da691b6da6cee636833b5aa9b3e98da0cee4d9f0c64869a36d367931955a0cc54d9f4c64869a485b6ac3e98da0cf04d9b8c63c68e36d9e9b3e98da0cd96526cfa63692c19b67d3298da4b066db34ca6369a419367d3191da2cf04d9b8c6606004d19e9b3e8f9668d96126cfa6368fc19e09b3718da69065ca6cfa5069a46df0903998da0cdb65194c64569a419b27d3298da74db4d9f4c65369a419b2cd3298da68cf6426cfa636833fdb6cd3298da69066da6d127d69a36d367d31951a0ced6db34ca6369a419b69b3e929a69066aa48fa636
  | 5, 3 => 0x9a36d849b3e969a0cdb6aa6cfa6269a419b67d32969a69066db34ca5a6004d19e7d2f0b16429b3e9f0c64869a33d367d2f001a68cf4d9f4bc4069a3c1366e3194da68db4d9f4bc536004d1b69b3a98d669066da6d1e4068db6d367931981a0cdb629f4ca6369a419366e318e9a5ccf6526cfa6368fb6daa9b3e98d801346da54fa6359a419729b3e9359b6cc4c9f4c6516913b5b6933e98da36db6526ce66368fb6cfa6531945a68cf5a26cfa5e69a43de09b3718da2cdb4d9f4c63c696c15367d31921a36db4d9ecc66069a419b6863e979a692e67b34ca63683365367d31981a690675a6cdc636
  | 5, 4 => 0x6da6cfa7c3195da3f063e994c64869a395729b3e98da69166db34ca6369a419b69b3e939a41064c9f4c64869a3c5b69b3998da69064d9b8ca4d695c6d367d31921a0cf06526cdc6368336d5e9b3e935a0cdb6526cfa5e69a36daa9b3c98da75167826cfa6369a36d368c26925a0c9b3e9b89a4b68e36d367d31945a0ced6da44fa6368fc19b69b3e935a69227436cca6369a41a08b93298da69066db34ca5e686c19b69b3e9359b6cb4d9f0c65169a419e0b93298da68cf4d9f4bc4369a4b9367d31919a0cdb6526cfa5a69a4b9c29b3e98da0cfc6da6cfa636004d1aa9b3e9796690678a40fa636
  | 5, 5 => 0x9a419d49b3718da68fa5ca6cfa6368e419367d31921a0adb4d9f4c65d69a419b6cd3498d9b69b3e934964968332d367c31921a691b6da6ce64d69a419367d26899a690675b6cca636833b9b6913e18da69227824cdc6366db28fa6531945a0cf04d9b8c66166db35946531945a74f04d9b8c6516893b5b69b3e98da0cdb6526cfa50695b6d367d31955a68d54d9f4c65e68336cfa6531959a0cdb6526ce463695c19b6cd3298da692e73a6cfa6369dc5db69b3e98da69066db34ca5068b36d949b3e98da68cf66a6cfa5e68db6d367d2f16da68f06aa6ce663683331327d319218012b6aa6cfa635
  | 5, 6 => 0x90c7d367d319219b6bb4d9f4c65169a4a9b6c23298da69226da4cfa4d69a399b69b3e98d9b6a24d9f4c651683328fa6531921a68cf4d9f4bc35683335946531921a75064d9f4dc4d68336d949b3e93da69067eb6cca6369a485e09b3718da69066aa6cfa4d69a33d367d2f16da69064d9f4b44766da6cfa631e0eda44db499f4c65669e4d19e9b3e979a0cdb4d9f4b45968336d949b3e935a69174d9f4c64869a26cfa6e26925a68cf4d9f4ca5e68fc19b6ac3e98da68fb6da6cfa6369a419b6cd32935a451f499f4c648684b6d9e9b3e98da2cdb4d9f4c66168dc19b6ca3298da68cf4da64fa5e6
  | 5, 7 => 0x9a33d367d2f0f9a0cdb651b8ca6368336d94ac3e98da69154d9f4c64868db6d367d3196da0cdb652e4ca6369a419b6c93298da4adb4d9f4c6516004d19e9b2f0d5669066da6cd45e697c19b69b3e98da69066dac0fa42696c81b69b3e98da68d94d9f4c65168bb6d367d31981a713467a6cfa5e68336d368e3e979800cf4d9f4bc00572b6d949b3e98da68cf4d9f4bc2c684b6d367d31945a12db4d9f4c63166da6cfa63288f1a3f066d994c641695419b6ca3298da68e56db34ca6368db6d8a9b3e98da74db4d9f4c63b69d459367d31921a69127826cdc6369a36d367d31949a43054d9f4c6486
  | 5, 8 => 0x268cf4d9f4f85e6
  | 6, 0 => 0x9a419b69b3e9786af34833e1207d3e18de69066da6cfa7431bcd20cdb66a6cfa4d79a489b6d8499f4c6f349136db4933e98de69066dadd367d31bcd20d006da6cfa6379147e0cdb3e994c6f348336d367d2f16de0cdb67b29367d31b8025ccf4d9f4c60069a459b69b3e994c6f1b8336d949b3e98dc01066526cfa630b34d225056da6cfa6379a419b6d74d9f4c6f348d36d367d3998de69066db04fa6531b80269067c240c63569a459b69b481f4c6f349733d367d318b1e3f066da6cfa630b380236db4d9ccc60069a419b69c4d9f4c6f34833c9b69b3e98de69066db05207d31bcd236db4d9ccc62c79a419b6cf66994c6f34833adb69b3e98de69226db55367d31bcd22adb4d9f4dc637
  | 6, 1 => 0x9a419b6b84d9f4c6f349733d367d3e18de43066da6cfa7c31bcd20ce16da6cfa6378336d367d3718c78f348336d469b3e98dc01346da48fa6307b4d245066da6cfa4d79b419b69b3e98c4cf3493419b69b3e98de0cdb65a6cfa7c31bcd236db4d9f0e66379a419b69e4d9f4c6f348dbc1b69b3998de69066da7d367d31bcd20cf04d9f4c62679a46e0cf04d9b8c6f348336d367d3181de0cdb4d9f4c63d1e3802571b6da6cfa636833e1b6ca4d9f4c6f2b8336d367d3298de69328336d367d31b80268e56d9f4c62c6004d25ccf4d98c6ad34833e1207d3998dc01066db34ca630034d20cdb6726cfa6378fc19b69b3e9b8c6f0676b6d36933e98de69067826cdc631abcd22cdb6d26cfa637
  | 6, 2 => 0x9a41a08db66994c6f348dc61b69b3998dc01349124cfa630b34d20cf04d9b8c62c79a419b69b3e9b0c6f348336d367d2f0b1c01346da6cfa630434d20cfd6da6cfa6379a419b6a74d9f4c6f348336d9a7c3298de69067836d9a6531bcd23b066da6cfa637984ae0cdb4d9f4c6e008336d98993e98d801066db2936631ab4d2411b6da6cfa6379a419b69b3e98c28f348336d367d3b98de69066da6d047d31b8023edb4d9f4c60f60047e0cdb3e994c6c009a36d267d31809a69166da6d2c7d31bcd20cdb5fa6cfa6379a4520cdb4d9f4c6f348b36d367d318d5e691f6db3d367d31bcd23f1b6da6cfa6379a489b6933e98c6af34833c1829b3718de69086da6cfa7331b80241066da64fa636
  | 6, 3 => 0x9a419e6db3e994c6e009a419b69b2f0d5a692a8336d9a6531b801dadb4d9f4c60f69a419b69b3e9949af34833c5b69b3e98dc009b3e98c2c0f0034d20cdb4d9f4c61c7004d1c69b3e98c1ed348336d367d318e1e0d057736d367d31bc19b6ca4d9f4e66379a419e6db481f4c6f068236d949b3e98de69066da6cf26e31bcd22cdb60a6cfa6379a419b8db4d9f4c6f3487b6d367d3718de0cf06db29367d31bcd20ce86da6cca63795c19b69b3e98c6af348336d549b3e98de69166db3d367d31bcee0cdb4d9f4e463700419e09b3718c00d3485b6d9e9b3e98de69066db69227d31b80269164d9f4c616600419b69b3e97800d348336d9a733298dc01348326cfa6831b4d20cdb4da64fa4d7
  | 6, 4 => 0x9a489b6933e9e4c6f34833c136733718dc011c8336d367d31b4d20cdb4d9f4e06379a419b6cd3298c2cf06773b5b69b3e98de691b6da6ce66e31bc19b6cd651f4ca6379d419e09b3e9b8c6e008336d969b3e18da69067826cf86e31bcd20ce76da6cfa6379a419b69b3e9f0bcf348b36d367d3d98de69066da6cfa5e1f3802689b318d42c0f69a419e0d54d9f4c6f2a8336d949b3e98dc01166da6cfa630034d20cdb4d9f4f46379a395b6cd4d9f4c6f358336d367d3186de69066da48fa6307bcd20cdb4ea6cfa63700489b6933e98c00d348b36d367d318b1e692a6db09367d31b8020cdb4da50fa6369d419b69b3e98c7af298336d949b3e98de692a8336cfa6531bcd236db4d9ccc6167
  | 6, 5 => 0x4ae0cdb4d98c6ac009a45db69b3e98da0ced6da6cfa6307bcd20cdb4da3cfa5e79a419c69b3e98c1ef066db29729b3e98de69166da6cfa7c31bcd20cf86c26cfa6379a419b6c94d9f4c6e006da6cc63507801801066da6cfa4d25b4d244db499f4f86379a419b6ab4d9f4c6f34913c1b6933e98de69066da6cfa4d1fb80269066da6cfa3f69a449b6da4d9f4c6f348336d9a6e3298de69066db35587d31bcd20cdb4d9f49a3579a4a20cdb4d9f4c6f3490b6d367d318d5c01228fb6d267d31b4d20cdb5c9f4ca6378336d949b3e98c2cf34833c1366e3698de69066db35726531b80268f8481f4c60f69a485b69b3e9e0c6e009a459b69b318d5a57066da6cfa6316380269226da4cc6356
  | 6, 6 => 0x9047e0cdb4d9f4c6f346db55367d3998dc010676b6cfa631634d20cdb4d9f49a2c700418fa631605800d34833c1366e318f5e68e56da6cfa6531b80269064d9f4dc4d69a419b69b3e98c30e009a36d9a653183da69126da6cfa631abc9a3f066da6cfa6379a42db69b3e98c62f347d36d9a9b3e98de69066da6cfa63093cd20cdb4d9cce4637004d20cdb3e98c4ed3483415b6923e98de69228336d587d31bcd22cdb4d9f4da6379a419d4db4d9f4c6f348336d367c3918de68e56da6d327d31bcd20cdb4d9f4c63779a419b6d44d9f4c6f34833c136933718de0cdb6526cfa6e31bcd237066da6cfa4d79a459b69b3e9ccc6f3490b6d9e9b3e98dc011f8336cfa6316300269214d9f4c6166
  | 6, 7 => 0x9a419b69b3e98c66f348b36d367d318f5e691b6da6d2e7331b80269066da6c9a3569a41a0ae34d9f4c6f348336d36803e98de691e6db3d367d31b80269216da6cc63569a419b6ac481f4c6e009a36d367d31825a69308336d367d31b8026906318d4581669a419b6bc4d9f4c6f348336d367d3418de0d036db29367d31bcce3f066da6cfa6379a489b6933e98c2cf348336d36813e98de69126db3d367d31bcd20cdb56264fa637004d2249b3e98c2cc006db29367d3183d801066db28fa6531b4d20cdb4d9f4c63979a459b69b499f4c6e008336d367d26801a69067c240fa6307bcd236db63a6cfa63700419b6cd65194c6c009a36d367d318358013a833c1366e31b0020cdb4d9f4cc636
  | 6, 8 => 0x9a419dcdb4d9b8c6e008336cc63516001a69066da6cfa7326bcd20cdb5aa6cfa6379a419b6cd61194c6e009a36d367331819a69066db34ca6307bcd242db4d9f4e66379a459e09b3e9b8c6f348336d367d31855e69066da6cfa7c26bcd20cf56da6cfa6378fc19b6cd4d9f4c6e009a419b69b3e8f9a69066da6cfa630d3cd1cadb4d9f4c635700449b69b3e98c00d3490bc1b69b3e98dc01347826cdc6307b0020cdb4d9f4c61369a4460cdb4d9f4c6e009a36d367d2f03da69066db21367d31bcd20cdb4d9f4c6217004ea2cdb4d9f4c6c0090c15b69b3e98da69066da6cfa6314bcd20cdb4d9f4c6107004863edb4d9f4c6d349136d267d3718de69066da6cfa7831bcd20cdb5d26cfa637
  | 6, 9 => 0x9a449b69b3e9ccc6f348336d36933e935e0d056db2d367d31bcd1cadb4d9f4c62c79a419b09b3e9b8c6e009a455b69b3e98da69066daa1367d31bc19fedb66a6cfa6379a419b6c64d9f4c6f066da91449b3e98de69066da85367d31bcd224db4d9f4f86379a449e0db4d9f4c6e009a36d367d26925801066da6cfa5e2db002692e6aa6cfa6369a419b69b3e98c64f3485419b69b3e98de451f6db3d367d31bc19dadb66a6cfa6379a419e0c14d9f4c6f066db29849b3e98de690682be1207d31b802692e679f4c62c69a419b69b421f4c6e008336d367d31879a0cdb6526cfa6307bcd20cdb69a6cfa637004d224db4d98c6ad348936d367d3c98dc01348db6ce663163002690b6da6cc6316
  | 6, 10 => 0x9a46db69b3e9e4c6f3483415b6cd3298de691f8336cfa6531bcd20ce86da6cdc63797419b6ca4d9f4c6f31833b5b69b3e98de69066da6cfa630ebcd20cdb66a6cf26379a419b6c34d9f4c6f3a8336d367d3598de37056da6d327d31bcd20cf84d9f4c62e700419b6a24d9f4c6d258336d9a9b3e98de450676b6d367d31b8020cdb6826cfa6369a41a02db4d9f4c6e008336d947d318b1a69066da6cfa6308bcd20cdb5a26cfa5e700419b69b3e98c02d34833c1366e3183de75168336d367d31b80256db4d9f4c60f69a46db69b3e9ecc6f3490b6d367d31859c00e56da6cfa630034b60cdb4d9f4f86379a4ba0cdb66994c6f34833659a9b3e98de690882b6d367d31bcd2571b6da6cfa637
  | 6, 11 => 0x4260cdb4d9f4c6d349733d9a9b3e98de69066da6cfa630fbcd20cec6da6cfa63700419b69b3e98c78d208336db49b3e98de69066da6cfa4d24bc6e0adb6d26cfa6379a46db6d54d9ccc6f348db6d9a9b3998de69126da6cfa630b3cd20cdb661f4ca6379a395b69b3e9f0c6e009a419e06e318b1a3f066db61367d31bcd20ccf5ca6cfa6379a419b69b3e98c54e009a419b67d2f0b1801066daed367d31b4d20cf76da40fa6370047db6cf4d9f4c6d348336d367d2f101c011f8db6d367d31b4d241066d9f4ca637004d22cf04d9b8c6d348336d587d318b5e69066db01367d31bcd242db4d9f4dc637004d1cadb4d98c6ad346db3d367d3c98de69066da6cfa63183cd20cdb4d9f4c6247
  | 6, 12 => 0x47e0c9b3e98c2cd348336d7c9b3e98de6916833c1366e31b8024b066da6cfa6369a419b69b3f1f4c6f3a8336d367d3218de69066db45367d31bcd20cdd6da6cfa6379a419b69b3e98c32f348dc19b6923e98dc01348db6d367b31b4d20cdb5826cfa4d700419449b3e98c2cc009a459b67d318b1a3f066da6cfa631abc19dcdb4d9f4f8637004d20cd94d9f4c6d348336d367b3298dc00009a33d367d2f2cd20d057826cdc6379a449b69b3e9b8c6e009a36d367d2683da0cdb6d331367d31bcd20cf85ca6cfa6379a419b69b3e97886f348336d247d318d5e69067736d227d31bc19b6bd5da6cfa6379a419b6a64d9f4c6f0676b6d367d3298dc01343e98c581607b419b6cc6526cfa637
  | 6, 13 => 0x9a46db69b481ccc6f34833c1729b3e98dc01066da48fa6300348a0cdb6526cfa63700419b69b3e98c0ad34833d1b69b3e98de692d6db3d367d31bc19dadb4d9f4c63579a4b99e9b4c9f4c6f348336d367f3e98dc01066da6cfa6f31b4d20ce34d9f4c63579a489b6cf3e994c6f3295c19b69b3e98de69066da6cfa4d25bcd20cde4d9f4c62e79a45a0adb4d9f4c6f349146db67d3298de7d066db55367d31bcd225106da6cfa6379a49e0cdb4d9f4c6f098336d367d318d5e69078336d367d31bcd20cdb4d9f4c62279a46db69b4c9ccc6e0095c19b67d318b1a69067826cdc6b31bcd20cdb52a6cfa6379a48a3edb499f4c6e009a46db69b3c98d800db3e98c580f0034d20cdb66a6cfa5a7
  | 6, 14 => 0x9a36d367d318f476f066db29367d3186de69064d9f4dc63173cd242db6ba6cfa6379a419b69b3e98c4ef3482b6daa9b3e98dc01348336d24631ab4d236db6d26ce66379a459b69b3e9acc6f348336d367d3398de69066daa4fa631abcd20cdb521f4ca6378336d96ca4d9f4c6f349733d367d3298de69066da6d0a7d31bcd20cdb4d9f49a0f79a41a04db4d9f4c6f348336d9a653186de370676b6d367d31bcd2370671a6cfa637004d1b69b3e98c06d34913a1b69b3e98de6906822e5367d31bcd20cdb6b26cfa6379a46db69b39994c6f34833c19a9b3718de69067136d367d31bcd20cdb4d9f4ec6379a449b6d24d9f4c6f348336d9a9b3e979e3f067c36d367d31b80268db318d4580f6
  | 6, 15 => 0x4d20cdb4d9f4b4d348db6d3673318d5e69066da6cfa4d213cd20cdb66a6ce46378fc19e0db4d9f4c6f34833c1366e3218de691b833e1207d31bcd20cdb6926cfa6379a419b6d83e994c6f348336d247d3998de75166da6cfa6e31b80269066d9f49a2c69a419b6c73e994c6f348336db4cd3298dc010671a6cfa63003419b6c762a6cfa6379a419b69b3e98c46f348336d947d3298de69166db55367d31bcd22cdb66a6cfa6379a419b6923e9f0c6f0676b6d367d318b1e69066db35946531bcd1b69b3e9b8c63b70047e0cdb4d98c6ad1f8336d367d3c98de69067c240fa631ab8020cee6da6cf863600419b6c54d9f4c6d3491419e09b3718de69176da6cfa7231bcd22d136da6cfa637
  | 6, 16 => 0x9a419b69b3e98c5ee009a419b6653186d801067c240fa630034d20ce34d9f4f8637004d236db4d9f4bcd348336d827d3218de69066da6cfa7c263cd21d066da6cfa4d79a419e09b37194c6f348336d9a65318d5e69066da6cfa652f3cd20d056da6cfa4d79d419b6c14d9f4c6e009a419e09b318f5801348da6ce6630b34d20cdb4d9f4c62079a419b69b3e9c4c6f348336d6c9b3e98de69066aa6d207d31b8020ced6da6cc63560041936631a85800c009a419c69b318d5a69066da6cfa630238025b056da6cfa63695c19b6cd4d9f4c6f349733d367d318d5c01098336d36631ab41a02ed6da6cfa6379a419e09b4c9b8c6f348336d9a9b3e941e69066da6d327d2f3cd20cdb56a6cfa637
  | 6, 17 => 0x2691b7c36d367331bcd237066db34ca637004d20ccd3298c2cd066db29367d318d5c01216da6cfa7c31b4d22cdb4da64fa637833b5b69b3e9ccc6f348336d7a9b3718de690671a6cfa7331bcd1c8db4d9f4f8637004d20cdb5498c6ad348336db29b3e98de69066d355367d31bcd22cdb4d9f4c8637
  | 7, 0 => 0x268db4d98c6a0f6004d23f066da6cfa6379a41a0adb4da40fa6389a419b69b3e9ccdc638004d25d1b6da6cfa6379a419b69b3e98c6a348004d20cdb6d1f4c62c79a419b69b3e98c6a0f80000257066da6cfa6369a419b69b3e9f0dc638004d20cdb4d9f4c62679a4ba0cdb4d9f4ca63800001b69b3e98c1e006004d211064d9f4c6167004d1b69b3e98c580f7004d1f0db4d9f4c60f79a419b69b3e9ccc6168004d20cdb4d9b8c63579a419b6ac4d9f4c63589a4ba0cdb4da64fa6380000269166da6cfa6369a419b69b3e9f0c6168004d20ce86da6cfa637004d1b69b3e98c1e0e70000269226da4cfa6369a419b6da4d9f4c60f89a419b69b499f4f86389a48a3f066da6cfa6389a419e0db4da4cfa638004d236db4d9f4c60f700002689b3e98c2c0f600419b69b3e9b8c6007
  | 7, 1 => 0x4d20cdb679f4c62c700419b6da4d9f4f863700419b69b3e98c1e007004d237066d9f4c62c70000269063e98c58166004d20cdb5626cc63579a419eedb6d26cfa638004d20ced6da6cfa6379a419b69b3e98c580f89a419b6cd4d9f4c61b89a4ba0cdb4d9f4c63589a419f0db4d9f4c60f8004d20cdb4d9f4c60679a419b69b499f4dc638004d20cdb6626cfa637004d20cf76da6cfa637004d20cdb3e98c6a2c7004d22d066da6cfa637004d1b69b3e9f0c60f7004d217066da6cfa637004d1e0db4d9f4c60f79a419dedb4d9f4f8638004d241066da6cfa6379a46a0cdb4d9f4f8638004d237056da6cfa6379a46e0cdb4da5cfa63800419b69b4c9f4f86379a419b69b499f4c61689a48a0cdb66a6cfa638004d20c9b3e98c2c0f79a419b69b3e9b8da6389a41a0adb4d9f4ca638
  | 7, 2 => 0x9a41a0adb4d9f4c62c80000269066d98c6a2c6004d20cdb65a6cfa637004d20cdb4d9f4c62b79a48a0cdb6c26cfa6389a41a0af86da6cfa6389a48a0cdb6d26cfa638004d20cdb3e98c58257004d244db67a6cfa637004d2451b6da6cfa637004ba0cdb4d9f4c60070000269126da6cfa6369a419b69b3e9f0c60f89a419e0db4d9f4c60f89a4ba0cdb4d9f4c62c8000020cdb3e98c58006004d1b69b3e98c2c0f7004d1b69b3e98c1e0c7004d20d054d9f4c61679a42e0cdb4d9f4c6358004d1b69b3e98c1e0a79a419b6da66a6cfa638004d20cf86d9f4c62c7004d20cdb4d98c6a347004d20cdb4d98c6a0f7004ea0cdb4d9f4dc6379a419b6cd6526cfa638004d20cdb6aa6cfa6379a419b69b3e9b8c63d89a41a0adb4d9f4c63580000269066da6cfa4d60000269216da6cfa636
  | 7, 3 => 0x419b6cd4d9f4c6007004d20cdb5ea6cfa637004d20cdb4d9f4c6177004d245064d9f4c61679a41a0af06da6cfa6389a419f0db66a6cfa638004d225066da6cfa637004d20cdb6c26cfa637004d20cdb63a6cfa637004d217066da6cc63579a419b6da4d9f4ca6380000268e56da6cfa636004d20cdb6526cfa637004d20cdb4d9f4c60279a419b69b3e98c2c0f89a419b6da4da40fa6389a48a0cdb4d9f4c6358004d20d056da6cc63579a4ba0cdb4d9f4f8638004d20cdb3e9ccc62c79a419b6cf66a6cfa6389a46e0cdb6aa6cfa6389a46e0cdb66a6cfa638004d20ccd4d9f4c6167004d20cdb3e9f0c62c7004d20cf06d9f4c62c7004d20cdb5226cfa637004d20cdb4d9f4c61b7004d25d066da6cc6357004d243066da6cfa6379a419b6cd4d9f4c6358004d1b69b3e9b8c60f7
  | 7, 4 => 0x4d20cda4d9f4c6167004d20cdb60a6cfa637004d245066da6cc63579a48a0cdb4d9f4f26389a419b6cd4d9f4e66389a41a08db66a6cfa6389a41a0adb4d9f4c61689a419b6cf4d9f4ca6389a419b6cd4d9f4f86389a419e0db66a6cfa638004d20cdb3e9b8c62c79a46e0cdb4d9f4ca638004d20c9b3e994c61679a419b6da4d9f4c63589a419b6cf4da40fa6389a46e0cdb4da40fa638004d20c9b481f4c61670048a0cdb4d9f4c6007004d22cdb4d9f4dc6379a419b69b3e994c6358004d20cdb66a6cc63579a419b6cf4da64fa638004d20ca44d9f4c61679a46e0cdb4da64fa638004d20c9b4c9f4c61679a48a0cf86da6cfa638004d20cdb3e98c581679a419b69b481f4c63589a419b6cc4d9f4f8638004d23d066da6cfa6379a419b69b3e9b8c60f89a419b69b4c9f4c6358
  | 7, 5 => 0x9a419b69b4c9f4e6638004d20cdb4d9f4f26379a419b69b3e9b8d6638004d20cdb4d994c63570000269066da48fa6369a419b6cd4d9f4c61689a419e0db4da64fa6389a419b6cf4d9f4c6358004d20cdb4da40c63570041a0adb4da64fa637004d20cdb4d9f4c62579a46e0cdb4d9f4c6358004d20c9b3e98c6a1679a45a0cdb4d9f4dc638004d25cdb4d9f4c60f79a419b6da4d9f4c62c8004d20cdb4d9f4f6637004d20cf66da6cfa637004d20cdb4da64c63570000268db3e98c580f600419b69b3e994c6007004d257066da6cfa6379a4aa0cdb66a6cfa63800419b69b481f4c60079a41a0adb4d9f4dc6389a48a0cdb4d9f4f86389a48a0cf06da6cfa638004d20cdb6226cfa6370048a3f066da6cfa637004d20cdb4d9f4c60e79a419b6da67a6cfa6389a46e0cdb6d26cfa638
  | 7, 6 => 0x20ced6da6cfa6360046e0cdb4d9f4c6007000020c9b3e98c2c00600002690671a6cfa636004d1b69b3e98c1e0b79a419b6da4d9f4e66389a419b6cf4d9f4c62c8004d20cdb4d9f4da637004d20cdb3e98c580f7004d20cdb4d9f4c62e79a46e0cdb4d9f4c62c8004d20c9b3e98c581679a46e0cf86da6cfa638004d236db4d9f4e66370041a0adb6d26cfa63700419b69b3e98c6a0079a419b69b3e9ccca6389a48a0cdb4d9f4c61689a419b6cd4d9f4dc6389a419b69b3e98c6a2c89a419b69b481f4e66389a419b69b3e98c6a2d89a419b69b3e9f0ca6389a419e0db4d9f4ca6389a419f0db4d9f4c6358004d20cdb6d26cc6357000023f066da6cfa636004d20cdb4da0cfa6379a419b6cd5ca6cfa6389a419b69b481f4f8638004d20ccf4d9f4c6167004d237064d9f4c6167
  | 7, 7 => 0x4d20c9b3e9f0c61679a46e0cf06da6cfa638004d244db4d9f4c60f7004d245066d9f4ca637004d25d066d9f4c62c7004d20cdb3e98c582679a419b6da4da4cfa638004d20c9b419f4c61679a419b69b4c9f4dc6389a419b69b3e9ccc6358004d20cdb3e98c5828700419b69b3e98c58007004d20cdb4d9f4c60c79a419b69b3e994c616800419b6cd6526cfa63700419f0db4d9f4c60079a419b69b3e9b8c8638004d20cdb67a6cc63579a419b69b3e9f0c6358004d20cdb4d9f4c60a79a419e0db4d9f4c6358004d237066da6cc63570000269064d98c6a166004d20cdb4d9f4c6367004d1b6cd4d9f4c60f7004d20cdb669f4ca6379a419b69b4c9f4c6168004d231066da6cfa637004d255066da6cfa6379a48a0cdb4d9f4dc638004d20cf36da6cfa63700419b6cf4d9f4c6007
  | 7, 8 => 0x9a419b6cd6126cfa63800419e0db4d9f4c60079a419f0db4d9f4e66389a419b6cd4d9f4c60f89a46e31066da6cfa63800002692e67a6cfa6369a419b69b3e9f0c62c89a419e0db4d9f4c62c89a419b69b499f4c6358004d1b69b4c9f4c60f79a419f0db4d9f4f86389a419b6da4d9f4dc6389a419bcdb4d9f4c6358004d20cf04d9f4dc63700002691b6da6ce6636004d20d056d9f4c62c7000020cdb4d98c6a0069a4b60cdb6d26cfa6389a419b69b3e9b8ca638004d20cdb4d98c6a2c7004d20cdb4d98c6a2d79a419b69b3e98c6a318004d20c9b3e9ccc6167004d20cf86da6cc63579a419b69b481f4dc638004d20cdb5ca6cfa637004d20cdb4d9f4c63d7004d25b066da6cfa6379a419b6cf4d9f4f86380000269067c240fa6369a419b69b3e98c6a2e89a46e0cdb4d9f4f8638
  | 7, 9 => 0x4d20cdb5626cfa6379a419b69b3e9f0e66389a419b69b3e98c58168004d211066da6cfa6379a419e0db4d9f4e6638004d20cdb4d98c6a3179a419b6cf4d9f4dc63800419b69b499f4c60079a46e0cdb4d9f4dc6389a4ba0cdb66a6cfa638004d20c9b3e9b8c6167004d20cee6da6cfa6379a419e0db4d9f4f8638004d20cdb4d98c6a2e7004d20cdb4d9f4e4637004d20cdb669f4c62c7004d20cdb4d9ccc6357000020cdb6526cfa636004d1b6da4d9f4c60f79a419b69b3e9b8c6358004d20cdb4d9f0c6357004d20cf06da6cc63579a46e0cdb4d9f4c6168004d1b69b3e994c60f70000269066db34ca636004d20c9b499f4c6167004d233066da6cfa63700419b69b3e9ccc6007004d1b69b481f4c60f7004d235066da6cfa6379a419b69b3e98c6a1689a419b69b3e9ccc62c8
  | 7, 10 => 0x4d20cdb4d98c6a167004d20cdb4d9f4c6347004d20cdb3e98c582b79a419b69b3e994c60f89a419b69b3e9b8c62c8004d20cdb4da4cc63579a419b69b481f4c60f8004d20cde6da6cc63570000269067826cdc6369a41a0adb66a6cfa638004d1b69b3e98c6a0f70000269066da6cfa5e6004d245066d9f4c62c700419b69b3e98c2c0079a419b6c14d9f4dc6389a419dcdb6d26cfa6389a419b69b4c9f4c60f8
  | 8, 0 => 0x4d20cdb4d9f4c60f7004d1b69b3e98c1ed348336d367d3718de69066da6cfa630b3cd20cdb4da4cfa6379a419b69b3e9ccc6f348336d367d3e18de69067836d367d31b80269066da6cc635600419b69b3e98c00d348336d367d318b1e69067c36d367d31bcd20cdb67a6cfa6379a46e0cdb4d9f4c6e009a419367d31859a69066da6cfa631abcd20cdb6d26cfa6379a419b69b3e994c6f348336d36903e98de69066da6d327d31bcd245066da6cfa6379a419b6cd4d9f4c6f3483415b69b3e98de692e8336d367d31b80269066d9f4c62c6
  | 9, 0 => 0x269066da6cfa636
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xecb5e19adbf571d6c37e2414b71091a9a960649e9d6a62569d0de2b69a1c2a2c975d96a7971e75c66209de9b521284e84d336f7644650c932f6cfbcf2834ca8f0d7aa9b9
  | 4, 0 => 0x94ee96dc8ffb15478d18c5b887a5be7b85fe766c84447718791534db78271ed17663f923733d6eaa73101a5c726ec9ef6de273926cce1ec16b5f97386606f13f65f9b5865f6994f05c1b5cc659e708d858aca56a54f7112c5483763b5428e0305411d8a551b3da95509729c049d1ac9047391eda46dc53a846a028424686c41b432b22f441bf1b0c41221112401c20e73fdf3db7381319d73802e54337ccabae36066080353b9f1e30d33e3c2e4622012c14bfd02bbf53a623ebaa6d22f0bb7b22bd5240223bee1f216f16101e2feb981c1986ae18b60c511773533f1345afe810f05f070ee4e1c00ab922fe0a912ee307b3f96e05f8d76102d2e43c01eee8ec
  | 4, 1 => 0xfefc16e1fe45ec13f84c5b7bf6179136f16c2e69ed7b1bd2e81cb655e606449be2eed49de2ac59ece18ba129df35b27bdc240451dae130f6d8f5cf19d8d1f686d8c36fbad744eedfd59b8a18d43f43a8d3b1cc40cac31fbac0ad152bc0626d95c0404449befe8b37ba3f2dbab885acc6b6a8edd7b63c3c67b3d16929b12bd2d7aecdef83ad32d622aa63326da963172fa59750b6a28ce7a19df4e3869b4d013f993ddffc978c2922
  | 5, 0 => 0x30a6d2072df9e7182dd456892dd3936c2d6cdfc62ced6e962bf8afcf2b8166ae2a8f3e1029afde51289c7da0280623d927f8e820275fdd86269fb6cb2634ef9f2565535d2557e75b2466931c23114cbb222fbb5721f4f332200853df1f08ece11e5c0dbc1cdf71831cd20dc71be63b721b5655701b0bc1d21aabd8041892dafb185fe9a017e9cafb16b02d52162812ca15fd053f1498287513e31caf12d8278112a71430108dc5e11078f7b00ea2824e0e6796a00db3fa030d681ee00c791c0d0b7ce3b30b6a8f970b3ec0c10882421507fdae3d07dfe8fb07af71650772ac2106d71c5d052a558e03be4da6035920f3032143ac031b1a5e0236521a01de7051
  | 5, 1 => 0x6cd9ffac6b785b5e6b3dba3769fae6dc6975e977678523e06616713865ba87d8651386586461c583622c4ce9621716bc5ff416205fd257b45e7520ed5dff7b895d0aa90f5ccb5e935c6734005b3d12965aef368f5a277e71598b5bbc58c9260358c18b765863cea95786ddc756edc9765699ae8055b00650552e6618526f1de950fadb5e4ed935494dd854524b7edeee49c5578a489d1f6347fda90647d5233747587dd446c0d69f45bc7b8041b1061941ad12ce406a3f733e45ebc33ddcb9aa3c534c573c40a9b03b5c61ce3b1ff0ed3b1493993b1467753aa4643b3a26516b396190e038ca023f37d4c1d0353dec77350f4cf632ab6600328a1edd31f7fe8b
  | 5, 2 => 0xabd96ed7ab482a59ab1d2d0aab027ad6a8bfe102a84d1286a845a85ca7c3ada4a751733ca7187136a4b18f499fe898539e2336eb9dd756629ce063909c5049c09b434fc29b42562b9ad129209a311f3e9944217998e3874d94de5aa3944753c592fc7e5092f2e0f2919735079160fb72901bf6e98f48d4ec8db21f2f8d65c5018cc252548c0068558a678e008947bfce87da71c586a368d785950bf0857e441f80405fe07ff43cfd7f93319f7f427c287d0f69f57c3975b37b63ef317ae9730e78a82071780574c477f1be0f77d6ca4377d3899a76f306ef7613422175d09bc3747b2b0c744f77027266d0dd724a5c1571f5334771d622af6f7a714d6e609c9e
  | 5, 3 => 0xff205e17fc204a2afbe468d5fa7e94c3f805931af7b3da17f7472d14f73ad1b8f5f7a8cff56297a8f450f14ff2c672a0f2411910f0322325ee13f26aec8eeff5ec593163eaf9f424ea89f33ee7b4d947e5eadd07e51d6994e43b20b9e36e48aae322e257e23a7e05e13a0e3fe08faec6e0684e63e03cb186e02f1e32dfed271ade811f32de18b948ddb285eedc7df494d8329afbd0e4145ad0984384d040a867cf557029ceae93cacd232272cccddf7fcb6851fccb54158fc9f5b25dc9642f7fc142aa63c0451eadbf47573ebd00112cbc89993ebb8cbc10ba42a012b74e6ed9b74c8da6b4a95549b43a2405b3016589b2ff3816af7a4e6cae46b620ad13b0d3
  | 5, 4 => 0xffa4c77a
  | 6, 0 => 0x1d8830c01d88221c1d602fb51d0b21101c8133901c32db2a1c23b1961b8944aa1a99928e1a60766719d72c9d19b02504196f114f196bf474191dc49418f9ba0c18e1d8d618af8d3c17a7a7631788e48914c275f814601dce142ecf6913e3bbce13db037113412cd2117bc80f11641bd6111cbebf10ffb06d1018c47d100c12c30f6703a80f6325c60ddcf1d10dce73c90db70bb00d56a31d0baa29670ac720410a09ea1c091c0d9e0915695208dd4ec608c982f907db05e407a2f0ad0726886106ea775706e4f8a906672ef805b6071b05aa016e059833e905883a8c050551ae04e0e6ff0472d4070347ad6d01c036d100c5f41900acc0fa00a22faa004f9b01
  | 6, 1 => 0x35352cfd351e04103467bce233f10a9533bbe73033489363333844f83329195e3314025132afe7e93296a6de325417aa3215ab72318a3e9c31217fa5301d9bd22ff751f02e81e8672e31e00e2de744212d52575c2caacd6d2bbf344e2b9272ca2ad2103a2aad82f92a6ce1522a4cbba92a204f652a04a2712a039cb92981292a293ac963290c4d1b27974c03278cf55d26e5e2ba26db3488266fcb2126622f432632047426269b6525e26ad5257737fe255ac62724faa3d824c8f1f324aadf2524334caf23ab782723549ec1234bbe382348ecfe233a982a2292451322659d6f21c82bc521bbbc872107840b1fcd209d1f064ce11e7aa3c81e3ea2611debed80
  | 6, 2 => 0x530957c452d540b9528391c151cd6f7151a6897d514829db511fdb9a511a973950db7cd8505e463e4ede16874e6a6bf44e38090b4e263b644e0a8a2b4df65b554daabc504d6524b54d2943604cae20be4b500c7f4a86068a4a49ea324a3b87fd4a2015bb490b72cf48f8b4a248d0ae8f48c65b344772bcef44c6883c44bd4d494497aab0435aea9c4265b1b342460feb41d0a08241cfeb5340eeae5440e6f46a4056da9a3f8e2d053f7ce3903f5d418e3ecb22bb3e46cdac3e46b9583e35f9a33cfc5c5f3cb7321b3c7508443c4387803bcecdc93b04e19d3ab638c23a30d3d939bf989e392fed673746d5b23744786036f4abc6369aec2135aa903d355a2a21
  | 6, 3 => 0x73c68a197384d8bd72a9e76772652126720e7cc271a390b770e0c78a703d06f26ff7353c6f9114c86f590ea46e9992d76ca23edd6c80c1c76acd8c096ac8652e6a1471116964c022695ddddb68dbf8c167eb653667e3996767e0c82d67aadcce679c0a3b67676c7b676335bb674849c7669df4d2662239e5660ddb02660041b765b7ef49650931dd6454a3c96422519e639bde2c61e1e0b361bc413060d3a41360626cb25f94242e5f5a66145d89ecea5ccbb4775caf6a225c63e47d5c4a34ec5bc466605b1e2c075ae414415aae6ad95a1711e8586c2de05781832a574c7acb5742bbe755f9123155b499ee5577351754fde2a654897e5153af576c531705ac
  | 6, 4 => 0x929c8c33928e6e72923f2fd79222ab9e920cbb2f91c7196c916f488e9169119490d46b2f8ff03dd68f08573a8ebe85278e7a54978e37438b8dff908a8d5dcbef8cd1d2e48caccea48cac04158c3fb5c48a3b21cb880f94ce87cb290087594419870e258586f9061b8676209386130ce38511667c84ebc3e3838147018282b4df8240aa7080c1df727ff046dd7feb32c77fc01f957e801a517e26ab5a7dc82ca97ce707917c4e23cf7c123fd17c0856a37b9a69677b79a7987b0bd4ab7aae7abe7a13b1d179a5f50d78ea6c5978b83a677845f0887838ab8477f05d8077d1b23d77b0d30c7735abc3769a9bda765990e175c9a3db75a8f5447590f48374436e49
  | 6, 5 => 0xafa86e49af445614af253861aef936cdadf8b1fbada82b20acc9cab7ac52dadfab6f1fd0ab6c58fcaa688a44aa51def2aa1299d1a94e058da92ad52ba8f30414a8acd108a89c44b8a7d64a8aa7264b20a5eb06f7a4e0e319a4b0a389a343289aa29e07f9a27e0b4aa1564cfea128aeeda0657b26a038c7759f3f4d449f0251c59efe64079e8e9e9f9e656a129d7c26129d25d6ca9d018cc59c3b77289b9f2a4d9b801ee59b6682149ad58d0f9aa390189aa1a59c99fe8f3799fa86a599dbb681995f03449847329b98033ee797ef814497811314977cf38596435a389623ff3895f8175d95942aba9567c67b94f9e66294d6619192f5e0a492c89e8f92a5619d
  | 6, 6 => 0xce3a4ad8ce0f7ad0ce0b5577cded1577cdc24644cc5aa2e6cc2334fecb1f62b9caf70b75caae2ba8caa53b9aca425a75ca373d66ca3086ecc9fa939bc9e47720c987ded4c8fcd9f8c7f55f4cc7e435ffc7aa7221c78e477bc733e5d4c71fe73ac71f0e5dc687986cc653b701c5aa5b26c5666746c4b5646fc3dc86e6c38f36a0c30b157ec27ddac9c1308f25c0f862fabec7dd99bea3d0b6bdd71fc7bd582293bc43750abc1b1e13bbaf17c5bb9e3a97bb187df0baf0fd97ba7a165cba2ea3a4b9efb467b886510ab85acf35b7e4e6cab5fd0e77b57fc89ab4b6e178b4a010bab375d243b35209bab2cd13b0b28505bcb248564ab22d292bb1b43a4bb15e80d0
  | 6, 7 => 0xea890a63ea4c05f1ea439e3bea2861d8e99a04dfe99105a3e8c81b0ce8bd5c33e6b60e7ce6942fd9e63954a1e5e361cee5e0933ce512d28ee4fba632e4dec4a1e43d5722e2fd4541e2ded666e2dc0f92e2b628cde2939399e1ba71e6e13d40a4e03116c4e00b742bdfff06b3dfe5a40cdf1da7e0def3e869ded5af45de177ac0dc63b477dc45a02fdb95b40eda1fde08da035630d9932e0bd9090a22d89c5c2dd7f6af0bd7ea8c7ad6c5d128d56e0eb5d56b031ed531c97bd44d07d3d4124fc6d409b42bd3f62af6d3e87712d30b6eced25ccaa6d16b1a07d167d95ed165185bd159cc63d1391788d0fe4da7d0db6659d0c7226ed08756b3d02a9ac9ceda3b91
  | 6, 8 => 0xfffc8a5eff8b90abff537b74ff11f18bfecda889fe8ec4f3fe6188d8fe5903d6fd848094fd6c6615fc7cd190fc6cd975fc2cc418fb33fdadfb18b138faeffeb9fab85270f9a67988f99d90d5f8d1a9acf7b28acaf7a00e35f7268aeff6c27c52f674ca1af47a430bf38d6edbf3595f1ef2dd0513f2823990f25a5708f233d489f1cab2c3f0d66321f01d9d84eff95addef48e950eecf6270ee72aa67ee240309ed4547e3ed2dc624ecebcce9ec8730b6ec3a0c14ebf73ac0
  | 7, 0 => 0x326f31e231ce71463153f3d03134ce7430fcb93d2ffee08d2fc74c452e56069b2e0ed8f32d8a7aba2d4a5e4a2c4b2c802c33a1c42bb96f22299d2f1e29911cd7286bba1b28686a81276c3ffa2756b92c27280f6a25c7448c228e78c6219978c921392885205d6eda205123762024eaef1f31f0021f2ba7351ecbcfc01e1061ca1dbf214f1db0ba3e1af0e03f191b478d1780eb77171bfb1f16bc1057169aa813156c7e2a153d408114711765145824bc12c16ca4122002900f7c51c70db8a5540d86c35a0b9021d60a47e0250a1d66b609d5e35509a8bc4e093ca41508ad6822072073af04eafe4f047ae5d20471b75c0436b54200d135400099200900926d2b
  | 7, 1 => 0x6b1017d36a1981d969f17e6466a29c19662289db660750836607140e66015ea8652be36864f392c6649495b962c8a18c6248956d6245e84061a8cc436175142e5e119cf75cb99bc05cae7d5d5bade03a5a5a43dd5922a743591fe06f58e7cb3857cfd92e578ba89e54b95ee154844e7d53015eb25132b4845056cc164eaac94a4e76cc384e22ba834da9b16c4ceab1094cc25bc64cb31fc54c61f33349a4ab8c49828d9248482a244803aa0747748ce245fec72645ba969644be8f2a432505d84316451742151ba63f939a7a3f3c925e3f1ec3cb3ea722523e1c3e883cd2fb873c51a87b3bce37f33b4ec1aa3873b9b837a23da437029b5834c8478c32a02d58
  | 7, 2 => 0x9f4ba7969ce1fda89c1413f29bfb3fe59b6c30889b64f0469b296ffa9939f0d298dbbe5a98b926b09889914a97ff8d6497c7782d96f0ec16961c062694fb002793dbb0fe91caa17c91c081df913d61f790fd8b3a9088fb3e8dfc0ca68dde09af8da543bb8d75bc0a8d318b7a89c820fb89553a4887f5e714878a470e864fe3a08617ce6985b27f2483c89d5f83a2fac68398f23582cf19278210bf888047b7447fbaeb297f76ba997f0e627e7f0d53d67ed53e9f7d86cf477d2835b97bedd24b7bb5bd1478cae8b4785e64ea76443f7d760dcc7e760cf93e7530373574d295d0749a809973c221647379de4b7324bdf270e727636d89fdbd6d3d50766c098177
  | 7, 3 => 0xc72b9740c71f7be7c6e344d3c6e07399c67f9f5ac58c31a7c3671cfbc3043f16c2ac29dac2789f2ac23af32ac163f5a8c15d9a98c15263adc0324496bfa04935bf516294bef0f13abe9a981ebe6742bdbe56678ebdb68dccbd7e7895bbcdfc46b92873f2b925a2b8b717a5a7b610e703b4f5e069b4b4455ab4807d29b3f33c8fb3398987b2b8d921b280c3eab25c8143b15b44c9b0c8f566b0ae21b2b0434e2bafcfe923af8a5787af73be44af3ba90dadb011d1acaf2c57aa367480a9efc4c8a986659ca91fc127a6f97479a6aaa9eba666e411a5ab9400a5a85e90a5642e00a4e6fd78a33dcfafa2943d2aa28d66c2a28d0466a288dd05a1caeff4a0908c86
  | 7, 4 => 0xf26206f3f1dcbe3df1b8ce1bf1a92a3cf1988dadf10f22b8efdc9935efd0127ceea235c7ee6ab155ee6a2090ee012873edba86a1ed273121eb6b3533e98c0d26e82f9f92e72c1859e6587723e5d9216ee4519886e40d67f6e30db194df15e759dedca320dda7c5e1dd40e3b7dd31eae7dbf665ceda4f8084da449d3bd9ecd00ad9546f59d90fb34bd8292397d7bafb1ed6bfd48ed63e29d7d60ec8fed5ca986ed516c6bfd4db2953d44b1c8bd42977aad427e480d27beae3d2662cbfd037dc68cfa6c530cf029a9fcce6e7e0cc61aa53cb629468cb582250cb099e4cca9dfde0c9c76655c986d829c919bc0fc8cc6b31c89e0fe5c8192d81c77030b9c763ac77
  | 7, 5 => 0xfffb9da3ff3621edfe05cb4bfda86e85fd4d524efacdc727fa88ecfaf9dee4e8f832eb4bf822ee63f80820e7f7812a76f746de07f4fde8f8f43b00b9f43757e1f36db07f
  | 8, 0 => 0xfeb4cee1e02247b5cdf3483cc25ec409bd30ed8daa92c5f8a6b4beeca6708e5c9d07a0419209eb968ec4d0b98d012446815417a08019b4327fe19efb77509fd965a0f6155e5e664b5b3ee4c05423a845462bc3c53870f2e41f1cc226156485181085e0e9
  | 9, 0 => 0x5f6ac6a7
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xf2f2760de903483ce8367e20e5928739e4073bb2df94d1e9df1dde54ddf33143c70cb0c1be5e2f69bdd43492bd838c61b85acf35afa8e119ae80225aae39e780a40291729e527ec99e2b41069b4b28d599083bd7922f29a48d65c5018b72ee3c7ea051c079905afe74c22b366fe29ad66b069883678427a75ccb52ac5360e4045146df4e47f6aff53cda84fb2f34d22e29c5a5bc2658257021688f2717379db11585c9c10a4c2f1a0086cd09
  | 5, 0 => 0x2597541025742fbe24faa3d824418718243e5c412438197a2436b1e42348ecfe232d823a22fb88e6220619a321c8bafb21bf56f82142b74d20cb79211fc871031f2635a01debed801dd48d511da0a5101cfb0cfe1c7df0811b67926219cc6de6199c9f7a18c347f71788e489169b42ce16401993161ff51e15aad84215aa4c6f15762050156d1738156c7e2a1560169e14955e0f145bb9fd108532150f8c44230f10c62f0df55c380d7085b70c92fceb0c846c020c44f2000b5be6460b52b3390b42a4040b376fec0adaf8770a678c3c0a6127b509f5e28f09d5e35509a66a2f095c6e8d0930e3310915525407dedaf2072073af062b442302a6e6f7002331d3
  | 5, 1 => 0x485de0f147da14b2478c158447748ce246da54af466b43e7464d9cb145eb59c7457e91e2453bca3f44ce578e4482181243db1c4b435f83724265b1b340c5b20840b6b9d840a0ace2404f18164045908440411c763f8e2d053dd9eadb3da76e6a3cc8afca3c4265273b6b5be739f74f1839c89cb33990a3d93957b51a38fc713138aae01337b99dd6369635e4353231bc34c8478c34168b0833e9fa2132a02d58329de01c31e1cd703196903d30d1a6e830124b372ea6434f2d994b2e2d05cb1d2cf625c12c259dea2af2ea872a75cb46299c9f6e29835a41296c29ad294723ce28a9353d288afa5e27cdfe0f2759fb102705264d262cd7e625f0c3b925e337f3
  | 5, 2 => 0x696bb5e768e9363168cc304f685e38c667e0c82d66acb80366a9083b64f7f3826416ee4763880c5062c8a18c62956e5662550c2c622caca361e7d25361e3ad8161df2eb5613d8a3d60ad1d0a5f6ac6a75e9670f25d4c35035d19aeff5cc79df15bd8ea4f5bd4898e5b99a52e5b891ca2592f0d8e58f0b5f858ad137a5859936957c92d42564e13f055d215d9542e5c3e53d35d2752f7325052d540b952c2a440529bc4505259f63d517329df5160fb4f50fbfb9f4fea8e684fe992964fda7f334f2267254ea7bb0d4db7962d4d7220d64cff59d84cb792d74caeabd14c8979b04c2282774c1f19154b81fd754b33a7544ae179754acb4cb04a72e51248ee7746
  | 5, 3 => 0x8a9e03658a8afa678a454eaf890be35b88f8bc2d88b56011889a2d43880731a687ba0228870c47a9867b9aeb866ef038850c87d784ad056684645191842171c583a93de58375f6c382ffd1a982888b9581b618bb80970741805d62037fb7d8487f82585d7d572e4f7d3f3b807c3ee9b07bd6b35a7b5803797abfd5477aa7626379507c1c78a2a45478796fc7784f878a77fb88de77a7ec06773c321076671f2f763aa79a75207be874fb636674a0db2a7438666073d512e273be7af973a36542739b19d17329adc772b4bf0f72844a2f726f4b487257e97470391a1a6fc5c2816f971d9b6ea197396dae39b66d6bbc756d041abe6cf03bc36cc615f16a3a65d8
  | 5, 4 => 0xb0f930a0b0a9ea87afa86e49af067735aef37172aec3f0e0ae80225aae14b28cadf8b1fbad1f5baeacb40567ac2cce1eab2d84e5a9399627a8689992a7d64a8aa75e4acfa5f2180fa5eb06f7a5c6fb55a4b0a389a3393532a2943d2aa247dbe2a20f44e3a19c77a1a14954faa11d10eea0d6e131a0bc89cda07b1d0fa07236099ff263dd9f2aca979ef1e93e9d645b4a9b6c30889b197e4b9aa1a59c995788e99899729e985d186d97c07d0d9608a84a9601008295411f7894eeefe594bc77fe949ca0629484509e943d342a93d8fda6929bbdeb923846ae91f8ec7f91c7196c91963d2891565a5790295ed8900be08e8ee1c5618ec3c0d38d5dcbef8aaba4b4
  | 5, 5 => 0xce90fdebce8e48c0ce0f6ed5cdef5648cd45b65ecd3ccf58cd2b2497cd08da7bcab69127ca3a09c3ca338db1c83b0e8fc8192d81c6b56e61c6337769c55d3640c53595ddc4b5646fc441ff48c3d12368c3b44072c31a6187c307e6dbc1c72dc7c0f862fac0ea3123c042dcd9bffa8b78bff966d2bfdc7659bf5c0238bedff7f6bec3f4fbbcf56084bcc97f42bc97110abbaf17c5bad282c9ba655109b9efb467b98faf6eb963da74b89095a7b862e557b79591deb7816308b71ae22db65fa270b6226dd0b5ba5c28b54f7c99b5469593b4907f5fb3aea046b3aa0acbb354dd2cb3398987b2a5769bb25c8143b2530e91b221cbc5b1f7965bb1c4d4a8b18f3bad
  | 5, 6 => 0xf9fe8816f96588fbf8aecd20f8696768f832eb4bf8300a89f7ea5b97f7812a76f6eebee2f6da900cf6b70be1f67e53aff66ccad9f525f1e8f41561a8f37466abf29f216df283bedaf2663849f14d49d3f1215431f0642d15f0522e18ef71a7f4ef2a1c4cedabcd71ebc4d856eb513891eb3bbf81ea60e807e857580ae7dc6972e72c1859e5834494e3d7b46be27471addfe5a40cdfaaf898dfa68112df8af0b1df1da7e0dedca320de9f71dade95a70bdcb9eba1dc084762db7d6414d9347b91d918c7bcd8587dabd8093875d737ea09d6b0143dd65fcc4dd63e29d7d37abf23d2662cbfd1fd15ead1ca123ed0fefa42d0697353cfe2ea0fcf0f2d79cecd0cac
  | 5, 7 => 0xfff17751ffd2a337ffa20923ff8b3db3ff669f8afdebde06fd9ed4ccfd764465fcab9bdafbdc317a
  | 6, 0 => 0x9f3e21609e2703809d5e3550960417d0956e48b09400e21093ca41508c8af6e08be59a1087eccf1085ebdeb084ecff70849039e0837233c081c3149080e7f7107f3b88e076a234c075c5e6e0731772d06c5022e066d1af60627336605e933ee05b92387059e183a059978ff0558338a054d73b6053030150517a1b10494b77004924e750486c0d3044b7db304417b5a0423abdf0410ccb003d06ccf03c8e8dc03b8c11e03a50ce90331beb802ebe09802a629ba028e2cc8026aa97b024160120215afdc0215832f0212a9c6020680f601fa359601de01a601c759440170a2070145c5bf01410ca1014010590098791b006a9519005a64100059aeb4004e431c
  | 6, 1 => 0x12edefd712c02fb412b43d64129d9028127753c411b7ee4211994b7b1185993211409c43111fd8e81116a10d10fd373410d3116710cc444a10c26b5e10c085fc1091ef421088146f1087c25e1085e0e9108532151084438f102f377f1022a8291010cb8c100533720f9b59c60f8a4a3d0f7ace290f71be880f4a2edf0f33c3480f2f3a7d0ec6a6060e8e1a100e7d54c40e7a6aa20e6a0d470e375b1a0e3588ba0e0cfbb80dfd41f10ddc964c0d940be70d61e99c0cca7f4a0caf42810c9a7efa0c7300bf0c175d540beda4ae0ba659950b4bb8810b44e2190ae28ff80ad9a8f20aaf142e0a88a8ce0a6190130a255fc80a0f53f809fe4f1e09fb954809f4b21d
  | 6, 2 => 0x1be06b651ba2ad981b3505a71acdf23d1ac3f4c31aae81521a3effd71a39a5391a234d5c1a2166da1a1c3c4419d22e3519ab205819a7a02f196dd684196a7b6f19612a76194cac6d1923043b18fac98218c347f718bfdfe918a6c154189f65121893686c188f71a5186db5af18529b0a1841d2de1841231518301801182417d217f802ca1756019416d84ec316ae5c121686226b16837cbc1657471f163e4c2a16399dd2162d86e915be22b015aad842156c7e2a1566a7ae1564851815507ea5153fb854151f11de14f7e19814f5490314cec43c14a89f90148faea31486c79d1476a2b51475b92c14711765139d169b13835275135924fa133c3f47131fa2b5
  | 6, 3 => 0x25fea07125e5429325d563b32547ef50251788152506d2ac24f06f86249422cb2485779d2485270124543ec6244397312436b1e4237b0869233498c522fc2c5222f58c1422f2c79e228e78c6228d88a2227a9d0b226e32c02243bbff223e97d821fe8a2921df35e421dd1e0f21c20b1c21ada3f121618f942139288521295cca20f130d520e502d820936831207ab91f203285612031121a1fe1801d1f4b22c51f1cc2261ef186041ed04a6b1ec8625a1ec7a27e1e1e3de21de652ae1dc4480b1db0ba3e1dad5bc01d7f41bf1d7cbea61d7ba2741d6e87171d4c72751d483b361d3e562d1d37f8801d2c9c0a1cee236b1c5b66361c5906331c10f6621bf104de
  | 6, 4 => 0x2e76109e2e755a092e744b712e56069b2e4ceb412e35cd592e358a002df462b52dc399342d8b925d2d7fdb4c2d6ab4b52d349dfc2d09532d2cca0bf82cc147142c7c13a82c33a1c42c2d9c1b2c1fdeaa2be5d32f2bc7acef2bb54b362b795d7c2b53e0592b2cd4912b0bdd442ac5fc452ac4eb5d2a84d0e02a537f5f2a1515ef29f2712329e69b57299d2f1e29911cd729731f8b29152f0f28e9bfed28a475b1288ad1ed2885b79d28686a8127f1468127eb98fa27d1c934279eeeab278fb9e927889cee27590ef62756b92c27279144271ebe142719d9932707615226fc937c26cdb11926cd892c26c7257a269dfd292688be95264af2a8264aadc3261f8b38
  | 6, 5 => 0x3870f2e4385f2c27385e40873855cb473820af59381874b237bb77ae37ae4a35376c40f43755cf233752671536dddcad36cda17536aae23936a1af16365c971a361b6bb5360d35de35e3567e35da8bcc35d21c3a35b9e827357890ab354018c1353c1e27353a108034b6d14e3492c31a34470ea33434552c33c963fd33c842fb33c196a933b1990a33ae33ed33ac5e1233a25c6433156bdc32b9b41d32a02d58324c0f27323e538031d1376631ce5dbc31b315d831a906bd3193ccfc3183e688317dce0331555c633141f68630db103230a3c3bb309c65a53045a3fb2ff770ee2fdf2f222fad4b8d2f97eef02f7b71ee2f4642762f3d6ec42f1a62af2ed4aa52
  | 6, 6 => 0x428829b6427bfdae41e0f1f841de4564419242a941867e6a416b3b104161877b412a995d411630ba40e6021440bf73a340bd12d0408de36e403f495740368f904018d2c5401424253fe1d7bc3fb214a43f7f12d33f63411d3efcc7673ef8bba43ebec6a83e86f22b3e5cefcf3dcc18733dc9f8383db1abb43d02986e3cf72e1c3cf6ab4c3cd391f43cd1d77b3c7748463c464f733c3f330f3c2d6e803c14e00e3c010e433bfbf0ce3bf677693bf617143bdc37763bc550ed3bb4cf953bb3e5253b63c44e3b1da8163afe76fa3ad3e3493a9b82c8398cb561398221fe394107c33925683c38d65cc638cf3a8538c6f3b638ac9cd2389d8daa3873b9b83873080e
  | 6, 7 => 0x4b06d52e4ad980634ac909384abcb1d14ab386234a84cac04a41dc6449e01d0c49b05b2b49a14b7b499e077149899eaa4989928149828d924932c9e54927d28b48fb5c1d48dec35848c24aa0486bd596486847fe47fcb41047edde0847a37a5b47941e77478d123e47748ce2475ddc2246e05d3246a0d0ed46682c86462e99f4462bc3c545f85f0e45eb59c745e754d445ccf44945afc6d545913dea4543382845308455451b45c14502524d44f23f3f44e880ef44e200b844c6ab6c44b31a7e447e876c4468428a442b2e7a4410328844035a5e43d41e5b43d0ebd843cba0584370f3ee4348aafb4306fbdb4302dbc942dcb19842a929c7429a9b1f4291118e
  | 6, 8 => 0x546b82e954645469543e19005423a845542362455422b08a54199c0d540fe86253f328fc53904648534f1ae3529fad155288fa1e524d3dc85243bdf2520e99c651f9e5aa51f696ed51d050ac5181da5d517329df5165eef95154f214514f98b45132b48450e7873750dbab0a50c8e0ff5084e8c9504fdf2d5034921a5003441f4fe393b04fe229644fdfb5634fbf2eda4f446b3e4ef93ead4ecb394c4e7e7db44e677faa4e6114eb4e3721704e2f7f654e1fe3704e0df91a4e0903814dfd376c4dc8dd8f4da9b16c4da7e4cb4d9b32f44d17f7464d07e1354cf0f8214ceab1094ccadc874c5dac994c5620604c3d87944c01ae2b4baeece84b81ffdc4b5af420
  | 6, 9 => 0x5dc6cc895db663855d9927ea5d654a9d5d37b1c75d0759545cb6766f5cab8d715c9c4c495c8aa0f95c8422fe5c7245df5c62717c5c24c53d5c21683f5b891ca25b72c0155b3ee4c05b2d32c35b19824a5b0221205aef224e5a75bdbc5a7527d85a6542aa5a60a5935a3a24f459b236e959a5f46e59a38616598987525976521059653455595f841d59140ae658d0e78458bd5a1b58bd2a4658b06d7c588dfb9b588d2fab5827fd505819b0d15802eea957597ae257500578572f69ed570cadf756b8a3ca56b198855693923456548fdd563126aa5626551e561436be5547515c553f1fe0553544b35532ba6a550a2d5054b95ee154a66bb45491bd7154844e7d
  | 6, 10 => 0x66ef26fa66dd4deb66d1d1e866ce38b866ad255a668638c766574eb06609ac0b6607140e66015ea865fbdd7f65bd6f5465a0f615659341d06542f8c1653f5247652be368651f179164e9ca3664c589da64c23d4064c0c16c64bdaf51649875596490b05f645fbe6964586dc0640b1ce2640557f663f7b5b463e8fbba63779b856368c55b6357df32631d4d516312530062db8d2362ce227062c8a18c628788c562761082625ea52b6248956d624638a96245e840621f254a61fa376a6109506a60f52b8a60947d7b604da5486038a5cd60368af7601823465fdf9ddc5fd38b955f6ac6a75eaad93f5e9cbfa55e6e29ec5e5e664b5e1f94f35df81cad5dcfbba7
  | 6, 11 => 0x6ed12d1f6eb628766eabd80f6ea20d076e75ec5f6e63d1d86e548da66e1599a56df029ba6dd606676dba9c946da4de706d89fdbd6d5507a36d388e1a6cd488036cc9e0b76c9cdaf46c8fbe986c5675fc6c449c1d6c4282f26c152b7c6bf5f5406bee8d616bdf78626bde781a6ba25da46b44346b6b2e99896b1212fa6a4cf4fc6a498c746a4174146a3aa5d86a1981d96a08e94f69ebdf8469b529956996fea1693a8d00693347f8691751ec691065ff6900637c68fed0fa68dc715e6882ad356864a5d2685ca35468563fb46851993668237a6d6810e00467ed9d4467b949706789c1bf67569a19674b7140673f27fb6737f99c671269486709aa7e66f05a0c
  | 6, 12 => 0x78daf1a678cd65d278b60cdb78b2a29d787f95687874600478607b8c785e64ea7827286577f8615877ea540d77cc052d77befb8f77a9933d779460ce77509fd9771245be76d72ab476ce96f476a8adcf7678144e765d5ee1762d622f7628731d75d4cf84758e3235758336cc754599ec750aea8175050ac674725cc5744b82ca74495e0c73db1cf67397b3537332a51072eb850672e13d0772b4bf0f72a52822728d5eac727f768c725451787243c02f721b7da97210a6b171f41f6c71b6b7c971a8d636717cdb887167c7e57105a9cf70c0eea570ac851b709e9f937073d877706697a27021a37b6fd7ef066fa6641c6f3e9c336f331f2f6f166be86ed59a40
  | 6, 13 => 0x832d1fc782e80c1382bc6e6582bbecf082a84d36826c93d8822d2da6819a739d815b28b8815417a080aadc96806e512c80434e97803866ce8021cec28019b432801007457fe19efb7fc708237ece22b47ebc581d7e8f17c47e60d0a07e57e99a7e2530427e23f9817e1396867e0177c77df47a767d9acd247d98ed4a7d87b2ab7d69f9b07d43af987d2892bc7d0afd187cf725d67cabe7597c3484f67c1d8b447c03f4817bde78517bce0f417ba0bf107ba01fed7b9a5cb67b8040947b78e7fb7b6ef4d77b5344217b114afd7afa21887a251b427a1ba3ce7a1b54d179ea259d799520f6798095a279677496794afe647923d0517923648678eab7d478ddbb29
  | 6, 14 => 0x8c0839db8b8a52048b71a0a78b62ad808b45f41d8b1c5ac08afbcd9f8ac6bd3b8a6d73148a50dc508a41dd8b8a3542cc8a17a32e8a11438589fb04a689f0a3dc89d6d4e189c820fb89a6a86789553a48893fda2489327827892f881f8910618189089ecd8901837d88dcf37e885801d8883b616f87f5e7148795d45b87752342871f05078705cf4586dbe33a86d0ecae86bae9a886a9e6e4868b9b6286769ca68668359585d227e885b332b985b27f24859ef1f2854a629e852ec9a384ff839784df590484dd868a84b4c11184b1f28584718c7b8465294183fcc45c83f9cbda83f4ffbf83ec202a83b8ba7c83778f178360c4c5833f79e0833e07ad832f8cad
  | 6, 15 => 0x944b89c39431adfe9407b43f93dfc50b93dc5cfd93dbb0fe93db646193abeeb993719cfc934d99939340c8f892a1468f9270914f9260b8be9254aa759248982e920d92109209eb9691caa17c91b2bf159147463b911fe5d8910d086990fae12390f7169990dffacf90bd5b0690aa9f2a9088fb3e9088b7739066543e905eff2b9027a3ab90251226900e34838ff394748fd6ff238fbe74ef8f9f48428f9d27748f776f5d8f44e2db8ec4d0b98ec421e58e50f2988e38827f8e239bf48dc5bace8db1b7b78da0b8a48d9c155b8d5bd6b88d5766af8d0124468cf7b1dd8ce7dbed8ccfa48f8cc08e1b8c9b23be8c9845238c823f3d8c5942008c3fe15a8c25efb1
  | 6, 16 => 0x9d07a0419ce1fda89c9af6a09c7fdbc99c4982cc9c43cd669c333a8b9c2add509c0ff07d9bea72dd9bd7d1ba9b6e52269b6c30889b5b7d0e9b57a8af9b3a37349acf5b789ac9300e9aa9d3c59a85ec9d9a7cde699a74d39e9a5fd02c9a2a0c3699fd68c9998b04e3991d7e61990b3b9799086a94988b042b9889914a988856fe9803ec3797f4524a97d9e56497d0da6c97c425b997bc44ee977560a0974d1ec897404ea197327acb971ba116970d81f296ef70de96deb1a096cb32b096466876963e4ec29604773195c832ef957872d2956b454a9549058e951c5f299513301394eb1d1b94e935a094e7ba5c94d5074d94c844da94a8b73994881128945c2b07
  | 6, 17 => 0xa61aebbaa5ee8d4ea56f5ec3a558b231a53ccc79a53ab3c8a528ab86a5149506a485b34aa4816d1ca47b55c6a45ef58da44bcee7a4443e99a3f1aaefa3dc30aaa3cd55dda3cc6c7ba3c3e4a3a38d9e18a363c99aa350c921a33993a8a2b5cadba2acda98a2943d2aa28d66c2a27ea12ba27df676a275a1b4a25f2560a258b891a2381750a1faae23a1d35e24a1a53ba9a1a25ff6a18ecef3a189d13ba187dccea179f72da12f68f3a12b350fa11f59bea105d34aa0fbe366a0c9c683a0a8245fa0a3db5aa086f875a05bf097a033ed22a03029bda01720eca00b0ea59f92043e9f5b4bcd9f4191fe9f2f07dc9e685b439e58e30a9df80d2d9d7fc2e39d0e31d3
  | 6, 18 => 0xaf0da7a0aefb2f18aeec1dc2aeea39d4aeda2a9faed99a6faed47554aeb773e4ae72c107ae65addfae5f40b5ae5e83bbae0cb97aadf0a0ddad8d3e4dad7ae8e7ad09337aacd75fb8acbd9d77acb09593ac640383ac1f182cabf0531babdc812fab9090dfab76618daaef4617aa92c5f8aa5c1868aa4be21da9e0341aa9ce6941a9c8eceaa9bdab8fa9bd5f9da989b9eea980c533a97edee6a9524a6da9510991a91feb8fa90d3ddaa8f79998a8ca6c98a8b0bc87a88d8bd2a88b5181a88b0010a85a81bda82d3d8da7f26b25a7d96bc8a7c0ed73a73c5bbea71562e1a712723da6e3e52fa6de13d8a6cd9fa8a6b4beeca6708e5ca663374da64be29ba642fb95
  | 6, 19 => 0xb7918558b7549643b73769f2b73325f5b71a5f2fb6ef3496b6eeccefb6da35dab6799b33b6612cc3b65239e3b621e391b610e703b601f12fb5a22c60b583631bb56d3a13b50a83bab4fa204eb4f5e069b4dc15b2b4b68664b4a8a722b4807d29b47a24dfb406b37cb3d0a1c3b39e7292b372491eb36d83f2b35800e1b354dd2cb35315c3b3398987b2c9cb0fb2bf9d28b27a3ccbb27344fcb25cc500b25c8143b2551414b23a08e9b1f962f2b1c75f4db1b933dbb158738fb15020e7b134f2cab103bbc4b0ffa57bb0fe6604b059a098b04a0191b0434e2bb02f382cb02c0839b00f9189b0082437afdad96eafafc916af974f46af8a5787af1322dbaf0ec0b0
  | 6, 20 => 0xc0a11e8fc094d723c08ec872c0556be7c03d0d8dc0324496c00cdb2ec00b6247c00a8fb9bfcfa1c6bf9fe391bf97a906bf8a621abf844bf1bf2caf9cbf26b3f7bef0b32cbe6742bdbe3855d2be0665babdcd2a77bdad3900bd822ec7bd70da38bd558181bd54d28ebd3bc9d4bd343156bd30ed8dbd107cd3bcf73a13bcb4fc6ebca0916dbc7a96debc77da36bc420b4ebc0731acbbf4ede2bbe308dcbb5970efbb3796d7bb2fc7abbb1262f5bb10095dbaaaaa19ba8c07b5ba5e9ddaba30a77fba2aa04aba261190b9ea2fdbb9d7a02eb9a18ad1b97747d9b96fb8f5b9632883b9523c35b949094cb8fdd300b8ef6befb8d9c2a6b8ca4f85b892b0b1b82ce4aa
  | 6, 21 => 0xc919bc0fc910ed71c90dab18c8ebf4eec8cc6b31c8b7b008c89f47abc888da02c87cb90ec87b933fc8759488c80d103ac7ffc044c7e390bdc7dcf741c77e1e0bc7725375c7402865c71e2b3fc6f0c3f4c6ed90abc6e6695bc6e07399c6cb69fcc6c44bdec6a9ca12c6871593c5f0e525c5d1f2a7c5bc9eeec59da03ec57073bac52e5c2ac4f537e7c4eb8291c4dbe0cfc4cfce88c4bd66f5c47d8e23c424b883c404d131c3b3c361c3a71c32c384561ac35df60bc3432ab5c328202dc325c268c2ba8086c2b52801c2956addc2738d0ec25ec409c249989bc215e980c1fe97fcc1f5b0f6c1ef5241c1a98091c1975d02c15d9a98c107d6dbc0def06bc0caadf5
  | 6, 22 => 0xd1c2192cd1ae9f46d1a96bd5d1512321d0ad41d9d0a1d3b9d040b75ad03abd78d032d56dcfdaf0fdcfb219afcf830e3dcf72de6bcf4faba2cf3ac934cf36a2d0cf05b58acefb956eced56768cecc0008cebe8f65ceb8d9ffce6fd4f8ce5e6140ce4f5cefce487f44cdf3483ccde9804bcde35ebfcddedf09cdc81070cd906c30cd8cc49ccd82a2facd2e34ffcd0e889cccb20f80cc8b657fcc76d485cc4b61b4cc3b6aeecc395602cc306efccba89a7ecba16494cb906ebbcb801ce3cb663c9bcb639d1ecb1d5eaacb0010c4cafd6397cae8d190cac63a9acac58dc3caa67c67ca4c068aca1e1fbcc9e710e1c9babe47c99684d8c994b84cc986d829c919d477
  | 6, 23 => 0xda917d01da4f8084da419ef1d97df80bd952b4c8d8f34b57d8d6abe8d8cfd580d8babbfed846fb57d8274980d8046363d7b0c568d758094ed74e4fe9d737ff69d6faab41d6ed5661d6e6d84ed6d5653cd6601fe7d6417914d6386497d608da5ad5d9c5c8d58df25dd545072bd522da80d51e79a9d4e6c70bd4d06c25d4b4d13ed445d23cd429a277d420db04d3b26b69d3b061dbd386d703d37be5ccd372fec6d369d9c8d364070cd34c9a33d331f8a8d32dd09cd3246c66d3208426d312b69ad2f9d334d2d3ab29d2d1cdf4d2d0fd30d2c7e8b3d2a8f9bbd262f83cd254ae97d236f418d23620ced21247f0d1fff39ad1ee473cd1ea3592d1e76458d1cdafdd
  | 6, 24 => 0xe522a88ae51b2d07e4dce4a2e4c13f43e4a157fee4988b65e490046ae47d1557e47cb4c3e41f4751e3bb479ae3894d60e386dbd5e347eb9be3117d26e30c3a57e3003672e2b33e93e29fa0f0e283e98fe271f83de2681b2be249afd5e22edd3ee1e9b9b0e1e2e826e1b68b55e1b322e4e19fee5ee18c2203e135d44fe12a5816e115e041e0cfe726e0afbee4e09b5568e078e33ee05bcf5be0269fece02247b5e007c143dffce7f1dff2dee2dfda6fc4df7d9aabdf275e4fdf1b3501de85bd11de7d4c47de745c46de422794ddeee2ceddd4cdbddd9de8ffdd44baa9dd40e3b7dd2ab1e0dcc056b4dc745945dbe4f9f7dbb37c45db7a563adad8bb26daca24b7
  | 6, 25 => 0xee3930d1ee18a062ee012873edf4a3e9edbc8eb2edbc3c7bedb3a7aceda2b989ed6247c7ed4be1f3ecd8aebdecba4f37ec99589cec880c5aec716635ec60ca7aec5355c1ec473c37ebea3445ebca3d8bebb69aabeb6b3533eb4753f3eb384f27eadde8e0eace31adeac2ebe7eac205fdeabdc061ea9bb0dbea8a31dcea7c373dea442206ea027e7ae9e9f361e9de356fe97bf845e9616c34e8e8631de8c332a8e8c184d1e8c15b84e89ef001e899ebc9e89707bae831ccabe82962bae7d28f2ce7b8478ae7a35ecbe73483bbe72c1859e6be951ce685bce9e61fb7fde61bd37ae5ccc645e5c92b29e5c4ce3fe594b20de578f087e55a1d9be555d47ee52b8f90
  | 6, 26 => 0xf674b354f6635eb9f60de925f5e92cbbf5c9b895f595b496f5808e36f578bc36f5405dd6f537d1e5f5302ee5f50591def504e5f4f4f881eaf4dee84bf4d9a651f4a9b17bf49d12b6f46bae97f41561a8f4070964f3d4b77bf3c0e753f3868a27f35645aff355488ff3239c7ff31eb32af2cd5020f2a92d47f27f9c52f273d1ecf26206f3f25228d7f2106b04f20cb59ff1a92a3cf0f57f68f0ef51d2f0e620eff0bb8d73f0ad626bf0a862c5f0a0b944f096e073f08d6993f051ee9ef0412672f00480b6eff81092eff3d7daefe34f74efc3002eefb11e59ef9f0ca9ef6d6efbef681176ef2f0757eeec6c3beeea0c24eedeecb6ee69fa7bee5deb24ee3ead91
  | 6, 27 => 0xff0ed9effeb4cee1fe95cf39fe6db27ffe691ab9fe602deafe5d4741fe5b9c3ffe07533dfdb759e4fd8910ecfd87471efd8499f1fd6e4b53fd36fcd0fd22e257fca8602dfca27e7bfc9fc070fc96d96afc932c55fc39dbcffc2d7b48fbeca050fbbaada0fba7d79bfb90c630fb8e6fbafb8bcbfbfb0f980cfaff7861faee0720fad7f443faa720b4fa8381ccfa821cd3fa790856fa3f513cfa39c195f9f4dd4ef9ebf031f9d2a088f96248f8f95571faf9407695f93f6854f932576ef92c0e14f9210ed3f8e31202f88fa724f8471a21f843728df8412c41f824677ff81f56ecf7c4bff3f7b1ea35f7a00956f788756df785d283f7693314f73eaf15f72e42c7
  | 6, 28 => 0xffc946e7ffc0b19cffae814fff6b7f2fff5c2acdff506ec3ff419003ff3621edff1f7354
  | 7, 0 => 0xf79808d0f6c3a430f2809b30ec6a6060ec0e75a0dc04ce20dba45aa0d43cb780d2668aa0ce765870cbf5c530c5d62d40c59ff020c1af4bb0c1a084e0c0cae920bcef59d0b5f33b60b2cb61c0b11dad20aba7c280a96528f09ebe90409d77966099306b009648bbe0943839808fa86c30858ecde07f7450407f3b88e07f0ee9107f038b907acbe01076a07fd0700d435067385250627336605e4045605ddbf4405d41a5405bf1b9805a156ea05816424053ec287050d44d50435b6fa038c00f10361f8c90347d0610317f48b030756ed02af0b020287daae020b98ae01fb517f01df4a48011260a5010f8f6b00dfa7c600c42e3b004e431c0013dc50000f5159
  | 7, 1 => 0x2285403e22738bf32237d867209e1fda2029e78a1fc871031fa4e7d11f63bc6c1f36060e1e83c1f71e82a7911e6d1d321e55cfed1d0a65ff1c92c9511c510d211bc85abb1bc272e41bb2003b1b9ab4861b5865e31b2050ac1abbfa5f1a880f761a77c8e11a4ffa3f1a3effd71a39a5391a3398511a082f9219ab20581997d449190192d218bb4ee5188502f017c34f07177268f21733b9f316a65f05160dc35215ef298415b9cd3d15759cad150ffda614f90ff113d5a3c413a426121361df9c135c9818134a414f1317762a12ee235e128f518a1242dbc91205e37711e7bfb111befb1d113b518d1138a331111fd8e81114a27d10d5967a10d35d1d10caaa36
  | 7, 2 => 0x3577f0eb34f73d9f344510fd3437b8513359cbfc331414d23284c9e132553a063175f9d93163d25a30f3f78230e7459e30d562f530b1a70a30a3c3bb30913d522f2f77e12f0fb9a32ed7799a2dd556352d9d40fe2d8b925d2d29d4822d02a5002cf856d02cca0bf82c88b8052c7846da2c35fbde2bf496e92bc0ca5f2bbfb3dd2b4e54972b4a47062b25f50e2b163f602aca8a412a5b0de42a03826a29e06df429332bfd28d55e7e28d40d98286a90e2283fd5f727ccf670276f7f8a276c775427590ef6273fef4e26e10fae26b20315263fd3d126094a2f25e868e425b2fadb2552f194250c41dc24bc51ed247ae7942410e65423b75375239af3ae22c83e26
  | 7, 3 => 0x4682b9af467f08ac46682c8646581d5145eb962245d177a945b506214572a850452c3010451f63694501213c44e9c6c6440b115343cb2177431f98df42fae2b742a674fd4262930a41ffe1de41fb151141f3709d41e5357141b6523141af400d41ad203a415e775a41231a304106131f40efd4a040dee9a04079e2fa402d0a47400cdb163fcbafb13f5d7aed3f45211c3e7276573e0f21373de86e9b3d3e8bfb3cf989ba3cf8568d3c8072bc3c22f6323b52f4cc3ae4a5633abcc6493ab327b13ab010593a435ad639f9711e3925683c391c2118384651f23835c4ab3775fb8537649288374dd61136aac39336549e083621cdfe361372a335db5d6c35869658
  | 7, 4 => 0x5a6069975a59d7b35a3284645a285a01599f61e6598987525976521059610bd45938f7b2586f9f3e584e67fb583bca4957cd1c95579f48d15764afe5566151aa55c7665d555f30e454a66bb4549d279e547060ef542c305f53e551aa53d56cd553d4f1a65389c4cb531747e952e5ca3751e95f5151bbe71551a52ec1513d563a50c8e0ff509051f84ff7c65e4fc648ac4fbc80a34f74e3564f442e364f2756064ef93ead4ecca5854ecc21a94de811954d91cff94d184bce4ce28f4f4c9cff184bc0a8a64ba6f3d64ac3424449dcce3249d56f6f490acd014906e55e48d9c30c48ab0c314862337248594c6c483c40a6480c39824785192c4767e5aa46c84fa7
  | 7, 5 => 0x6c5e47376c152b7c6bd803c56b5e10a06b0c2e706aec8f906ae7b5f06a9186f86a7ed70a6a44c1776a429d656a3b87646a397b02695e1bd66931f9ed6880402b687f724e68658df26861a380683c0f9b681514be67cfd8ef67cafcf6676c4a38671bdcb566f8247566dab1506666ba6b6626e94465f3e46d65ed9ff265975c14655ad6d3654aee546527e13264fab3b2640557f663708ba762b7c7f0622b6cc9616827ac6115403e60b0e80d60a7a2d2608c8469602dc43e5ff5af075ff0fe865fd667dc5fbbf9705f9eb8475f7ef57d5f6ac6a75ed321805e179be15db14af75d9d75ba5d1b92f05ccd1f4d5c86f28a5c7af5c75c6a4ccd5b8c10e65b10304e
  | 7, 6 => 0x7f4e7f3b7efc6ecc7e3d27e27e1c006f7d95d51c7d92037b7d8e97e97d1bb04d7ce2e90c7c6e32837c44bb1b7c2efdb07bfc24da7bf4042b7bce0f417baeea3f7b60f9667b5809de7a90a2f979807664793d5c407927e8a178ddbb2978b391ae7858827a784c57d977ffcc1f77f8615877df432a77509fd976a12aa076a0b4bd75db7b8c7585cdd7755bce507554947d7513c13574b9951074a1181e746902e7744d44ef73f1b810732aabfe7277d8d67251c20d7249b60d723bc71d71c2108e719a1385715c2b427049deb27027add2701a660c6fac217b6fa0548c6ed8e0c56eb361a26ea488466e4c07cf6db9dd326d93646e6d5d22ee6d1534526c8d7e1e
  | 7, 7 => 0x9189c6ed9181537e9153c316911c6c2390dffacf90dc3d3990bd5b06907efa5f8fbec97b8fb0faaa8ededa8e8ec4d0b98e21d0778de109b28ddde9b88dc5bace8db8705d8dabce9e8d5f78d48d45e8ce8bf4c3ea8b56e81a8aa6d6048a98eed28a6617038a3fca268a379b3f89278f0d8900523988f96bf888dcf37e88d5425f88409fa987d43d7d87d093228791829087063c3b86ce270486c8cef886c2cd3486a8268686914f8286910f0586849e6886443c5985eea8ef855f637f84699369846000ac8448eade842a454883ed06ad837db257834c34a582be969a823cc95381ba05e481a258ef81888832815b28b8812409ad808555678058f1cb7f8aef3a
  | 7, 8 => 0xa6a3ead4a684bd32a67418c8a51fff7ea4baa298a4b3079aa3f4284aa3f1fb89a3f1eaaba35c530ba30305caa272d415a244ac75a2443090a2391e7ea225a358a203052ba1faae23a1edc8f4a1d35e24a1286e3ba109cd22a0ddbb9ba0d1b7eba04725b29fd443349f5b4bcd9f1a29e49d44fd999cf2df369cd6bf0e9be364d39bd5481d9bb6dd879b6da08a9b5c468e9b5b7d0e9b3c22d89b3521da9b00b9af9af7f2489ae4ee1799f3809299ad228999232a259840b8c998401b0497c18a2997af466597132baa96bb231a9674e2f79671ca56963ccdc0963719ca95b158c2954834e994a0d50993edac4f933753b492dfcc1b91f2d29b91995158918f042d
  | 7, 9 => 0xb621e391b60e8d80b55fd7eab530d216b5126fffb4ae8d52b38fbc57b374abb4b372491eb362cf06b3335c35b2fa0486b2557165b23a4846b202330fb1f601aab1e9cf2bb1dcf8f2b1b85179b17f4e01b15020e7b0fe6604b0faea4ab0fac074b0a336c9b08559c7b053e2b9b013daaaafee9ba7afd2e05cafb4e9a9aeedc5a0aeea753faee3cfccaee33f1caec3f0e0ae57e206ae540cdeae075848adf13d36ade98fc5adb79084ada146f5ad930e97ad7ae8e7ad77fc9aad5d1665aceaee5aaca6bdcaac7070e4ac33fcd9abce4415abc4929aab8e4414aaf43c2daaeccd1ba9e96f46a9ce6941a9c8eceaa97133eda8f89e2fa7760135a767f36aa7117d14
  | 7, 10 => 0xc715e1a2c6f62b07c6e766b0c6dd25bac5073f77c42a7faac42750dac41d7596c3f66017c3ed102ac3439304c328b696c320271bc30c9b1bc2824bafc27aac28c278381ac25ec409c1975d02c0edf4bdc0e564cdc099257dc08376bec0805020c03a04e1c03657c1c003b6a2bf9a95f0bf60ff1bbf21b85abefe290dbe66ca60be4182ecbe32e222bdf7b931bd0fedb1bcdb239cbccbbd21bc7b1465bc5b2e58bc45cd56bc420b4ebc248d31bbd25562bbba814ebbaf0ca5bbabfa2ebb35a850ba75ebffba5b73d7b9eecdbab9cc8797b98b1d6ab9050ba6b8950d81b81626c5b7ad5c43b796865eb6eab507b6e627f5b6797d99b65c22f0b630556ab6240db9
  | 7, 11 => 0xd5a4cdf4d59601d6d5168097d4eeaa1cd4dfd045d4d85819d4b694e5d4a9aba1d4a60466d427e1ded406ebfbd3afa495d39b0855d38c1c52d358475dd34a0effd2df4e28d2516228d2217040d1e376f5d16a70a4d0a91387d070fe50d026ebc3cfedcbf5cfb0bfbbcf92bd57cf283455cf01eeb5ce9f92a3ce58716ccd63749ccd48f8b4cd45b65ecd3ccf58ccd86429cc7c16f1cc2595c3cba89a7ecb82dee8cb663c9bcb41b383cac1bbf8ca51628bca43f311ca0ea79eca072e69c9fae766c9cd49b2c95b9e0dc94b4c12c8cccafbc8ba02ccc894f377c894b5c4c860f06dc859df55c84c5a54c7e6b23ac7e39b5cc7dfff2ec7dca3c0c7a4d7dcc760a74c
  | 7, 12 => 0xe831ccabe7d35c61e78e47e1e77d4a81e70ecfbee6dee180e655ae2ae62c94e7e5ed91c4e5bab70ae581188be575cbffe44e7701e4481502e3a59349e399c6a3e34edcf9e2994aebe2904745e271f83de2407445e23832aee1d61a30e1af7b77e16a7576e155e3d7e11dcea0e0e84365e0d534b6e09a1f09e0081b30dfac3b60df54300edf1a3e86dec8deedde7d4c47de2b59a5de21067ddddfdb18dd90839bdcf72daadcf0f637dcc150a9dcb8e100dcb35a0cdcb2fd1adbf39494dbe55a57dabd025fd9f0fb56d964000ad953e3dbd8d55300d8b9f2ced8912270d88ccf7ed83196d8d777e782d75f4a89d7300657d669ce22d6290d8ad608da5ad5b43b0f
  | 7, 13 => 0xf7441e41f727c21cf70eda7ff6ffedb1f67d9671f67d767af5b89f9df5ad4004f5789524f5172195f4d9a651f4d0b103f47f581df3e765c8f3dcbe27f3cd45f5f3a4a8f0f3735c4bf345dcc1f33c32cdf2dbf1d9f2a8ca61f27c080ff20aeee2f1dc962bf19234fff160642af0f8b3ebf0f4bb29f0d50714f0ceb49ff099f0f5f05925f1f001005eeffe6eb8eff521a8ef67d5b5ef6259f6ef5181a1ef262051ef23a525ef1ec283eeea0c24eee6ad4ceee3612ceee12d9bee920389ee8381ecee4346e7ee3d53ebed96ff96ed3219cfecccac8aec8af79feb9c12beeb13a9ceeac74b2cea857ff2ea40827eea0b92f7e9d8664be8dfbcbde8d925d9e8d12f89
  | 7, 14 => 0xffc0d509ffae814fff67bbe2ff5848aaff30d232feb4cee1fe4f7a70fe43cfe6fe2ee711fe291f3cfdc9df0afd5885c5fc258236fc063297fb89b4d6fb89a5dbfb458446fb22254dfae01504fac166edfa3f513cfa3c7423fa03052af9dee246f99d17fcf930c7dbf926f137f8e31202f8ccc18ff8ab14fdf8a132c7f7d59f9bf7c0388bf78d4670f77c4c10
  | 8, 0 => 0xfaa97858f9d921ebd32dd09cce6fd4f8c82241fec0a6f64cbc4208acb43fbc91affa25fca81ddd7095ad3565918b5abb805adf9775c5f56c66574eb05f6ac6a753f22a933f7ed6b3213647e60d2668aa0a9f670c
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x14d42080ea060102000c0106a6a10406003004100060083000c01060018020c003004180060083000c0106a81804080000000c0060082001091010018020c0000000c0000000800c0104a8180409513208061060102000000050018020c003004110240100000c51030018020c0030041800600832148420184180408003004100060083544c42018490840200300418006008353508203849804020030041a9a40100000c0104
  | 5, 0 => 0x86a1840200000014000000352441200002082040000000800000010010c102002082040041040800860810000000582a08402004204129a2090000000001a61024000000001800828818000000100000007513108040000000800000060000000c0000000c0000002800000030000000b092108040000001a14842010018a2060030041000000018010810400210208000000080000001000000060000000a00000008006008200000001000000060000001800000030010c102002182040031440d8a621008000000300218204000000180000002800000010000000c00410408006288180000005000000040000000ea26210080000006
  | 5, 1 => 0x62988402003004118a6210080000002a021a4020031440c00000008000000100000002003244000000001800000050000000600000014000000280000005001802090d43080400600835448420182a084020000001a9a429000000000582a0840200000018008288180100103000000040031440c006008180104102002182040041040a9a84101d20c5201000000060000000ea064900000000020018020c000000180042880800000030000000a00000016806290080000006001802080031440c004088000108104002122020000001800000018000000500000006004104080040880000000050018020800300410006008200105103
  | 5, 2 => 0x20a2060000000c0086081000000030020820400000012a240100000c51030000000a000000180000001b14c420164982400003004120a82100d010d201649904020000001a8a861000000000000000005513108040000003000c51034290840200000016a06290080000004a89884020041040800000028000000400000006002044000082881801081040000000a00000004000000280000003a6a08403512108040000000801081040000000c0041040800000028010410200000006004104080000001800000060000000a852108050a42100800c5101a69084030541080400648800000000500218209403248000000001800c0104
  | 5, 3 => 0xa000000100086881800000060000000a8521080400000028000000400000006000000040060082000000060000000c000000040000002d00c5201000000060000000800000018000000600208204812008000000003535082030020820509210804000000341504201002082040000001400000030010910100180206852108061242100800000010018a2075131080400000008010010300218204000000061284100d3484201a89884020000001800000028010c10200000006003004100000002000c51030018a2074d42080c00000030010d103a8102400000000080000002d40c02040000000a00424404008488080000006
  | 5, 4 => 0x84a104020000000c0000002800c0106a818a402000000040084880800000050000000c0000000c000000100000005a6908403403148040000002800000060000000a004204100084082000c51030000000b4d2008000000002800000060020a20600000014006008200000006a2900401403148040084880801091010000000d4031480400000030000000500000004004244040000003544c42010000000a0000000800000018000000100000006004244040000003000000060021220285210806906290080000001649904000031440d8a6210080000005409004000040040c00000028000000100208204c1300800000000280000005
  | 5, 5 => 0xd403148069062900800000050000000200000006a062900800000010000000a00000006a2621008000000100000004000000169a40100214842014090040000000016a064900514802000000000a004304080000003000000010000000ac932080400820810000000600000004000000198a62100800000040018020c00300412a264100d00c52010000000a0041040800000020000000500208204000000058a6210080000003a810240150204800008488080085101000000060000000ea242100d4484201409004000031440c0000002800000020000000600000004000000100000006a818a4020031440c000000280109101
  | 5, 6 => 0x200207404348040000002800000050000000600000018008608100000003a610240000300412a0649000010c1020018a20740314804000000100000006a29904000041440c0062881d44842010000000c0041040a80869008010c10200000004003244000000003504c82000020a206000000040000003544842010000000c000000140082081001081040000000c002044000086081000000050000000c0000000800628818010c1020000000a000000180000001800851010000000a004244040084082000000010000000400324400000000180000005000000080000000aa064900544c4201002102080031440e1a8610080000002
  | 5, 7 => 0x2128410080000001a89884035132080680869008000000500000002000000140000003544c4201
  | 6, 0 => 0xa8192400000000169a4010000000000000142034d1008000000002534842004090040000000009926410000000002070144000021040400820815408120000000006000184040000001d2440200a6a00400000000140000001048022000000000a0000000e80629005048420000000004000000180000001800000040000000ac1300800000000180000000a21024000000000c0084880d4081200000000080000001000000010000000200000004000000080000002000000010000000800000018000000200000003a081440000000008240110043104200a688040140018802906290000000003a298040000430408000000000000004
  | 6, 1 => 0x8621040000000008008488080000006000000060003840400848808000000200000006000000080003080904402000018a20285210802a26210080000003a6a00400000000000084880800000020000000550314804000000100000002a8102400000000100082880800000040000000ac83148000000001d2440200a418a4020000000902401000000000300000004000000118a609000010d10184a104020000000c00000010000e1010000000b403248000000002800000040000000400000008000000100000002a818a40141028800000308080006101000000060000000c0000001800000060000000a00000010000000280000003
  | 6, 2 => 0x80000000c000000200000000a81924000000000400000018000000200000006000000100000001800000020000000400038404008608100000003000000055010480102401005408020000000006004244040000001800000020000000950314800008208080000000a400440000000014000000280000005000000060000001400000030000a1010020820400000014000000280000006000000040000000c00000030000000300000006c1300800000000180000003a6882400411008000000003001041010000000b41320800000000080000001000000080000000c000000153480200000000080000001800000020380a200
  | 6, 3 => 0x20000001000000000480e20000000007413108010a42100000000030b200400000000119260900505082000000000541320800000000300000002609804000000001800000020000000600000008002144040042880800c51010021020000000014822010000000003a010a40000000008000000200006101a29004000000000c000000280000002a2a104014d20080000000018000000200000002002144040000001540c120000000006003104068062900000000030000000d4d1048000000002520c1200629884015010480000620808000000400000009453208000000000a14842000018a206004344061242100d4081200
  | 6, 4 => 0xc812008000000001000000030000000a0000000800000010000000200192200000000128a8010000000001000000000000001800000018000e1010700c40000000014000000280000001000000060000001a808690080000006000000080000000c0084080d34802000000000c0000001502401005200e2000020a202000000140042880800c91010000000a0000001aa020900514022000001420200000004000000280000005a68144000000000c000000190440200a6880400000000080000002d3504200a001c4000000000c0000003000c510100000002c932080000648808000000400000004000384040000001d3484201
  | 6, 5 => 0x4000000142401100000c4101a018a4000000000ea020900000061010018a2060000000c0084880a04802000000c203442048000000001d40c92000000000b454308000000001d10812000000000945320802a0011000000000200000006000000080000001000000040000000c0000000c0042880d0006200000000084110080000010800000000682a08402c93208001c051000000000200000007481048002c401000000000200000005453008000000001535082000000000400000018004288080000002000000040000000c1c01100304c0200a8082400000000198a201000001210100000008c1300802806490000081100
  | 6, 6 => 0xc00828808000000500000004000000020a82100800000040000000c0000001502401000000000200000005483148000007080800c510142908402000000142c8410000000002000000094d100800008488080000006000000020000000c0000001d040a2000000000c00320402a062900000000050000000c0000000a8a05100000c1100a400440000028400000000100000006a80824014d1008029a4010000000003649904020031040680629009044020000000000c13008000000001d348020000000006004244040000001314c420000000004000000180000002d34402000500c40000028406906090000000002
  | 6, 7 => 0xc00000012900110000000006a400c40000048404000000300000006000000040000000c00000010000000400000002000000100000002d20c52010000000c000000190240100000000060010a2020000000982601000000000620880401503248000000001000000000000c2020000000c000000100000006000000054143080000000008000000600000004000000080005080c350c201000000080000000800000028010410200000008120388000000001800000040000000000000010000000280000004a8082400000000100000000000000060000c2020000000a9a8010000000003a610240000300410000000100000003
  | 6, 8 => 0x208202411008000000002800000010000000d402148000000001800c8101a818a400000000080000002a14842010000000a000000140000000000000060000000600000008000000080000002000000020000000c00000008000000600000004000000080062881800000020000000a0000001a9a2090000000001a8082400000000181c01100514c8200a818a4000000001000000020000000500024201512108040000002800000030000000800048404000000100012101a818a4000000000aa040900524402000000000a81200800000000100000002a48804000000000c0064880000000000000000750324800000000300000001
  | 6, 9 => 0x2000000169a01100000061010000000740314800000000300000005a401c400000000140000003000000030000000400038404000000180000004a8082400000000080000002514022000000000c00214404000000100000003a69004014d028800000000300000004a001c401413108000000000800000010000420000000010000000000000004000000060a008800000000100000005000000020000000c0084081d1480200a68804014c204800004208080000006a0a104000000000e0880100000000000010a202000000080000000000c01040000000600000018000000120480200000000060000000c000000205841200
  | 6, 10 => 0x42908402000000080000002000c5101a6900401404348040000000800000030000000548314802a064900000000040000000200000004000000280109101000000080000000aa24010052041200000000014d4108000086880d40812000000000d503148002c401005350820000000008c53108000000000000000020000000c8521080014031000010010000000006002044000000001a14842000b1824000000000c0000003000000060000000ac51008000000001000000010000000c004304100000001800c9100000000054d2108068a8010051508200000000014d2008000000001800000030000000400000014000000353440200
  | 6, 11 => 0x34830480000000010000000000000002000000180000001800121010000000c000000050240100304c020000000004000184040000002b04c02000018a206000000080009080800000020000000c0000000c0000002314c42010000000d4d21080000000025050c2000000000a000000040062881800000050000000a00430410000000180000002000000020000001aa062900800000030000000c0000000c000908080000001000000060000000c00000028000000400000005094208040000001800000020000000b08400802a001100000c4101002122020020040000000000280620062988402000000040084080800c0100
  | 6, 12 => 0xa898840200000006a0209000000e101a0a184000000000c0000001d3480200000000040000000c00000018000000300212202000000180000002800021000000000a000000040000001000000030000000cc1300800000000280000002649904034d400800000000104806200000000040000000c0000001000000020000000c0000000aa2401000010c1040000000c0000001800000020010d101a6900400000000180000001540c920000000003512008028264100000000050000000ac932080000000028000000600000008c932080000000018000000320880400000184058a62100000000050010a20200000010000000300000002
  | 6, 13 => 0xa800c400000000080007080800000020021220350104800000000154041200000000060000000c00000020000000403004400c93048020a8210080000004000000080000000c008688080000005000142000000001400050808000a1010000c203503248000000001000000060000000ac1300800000000280000001000000080000000a90031000000000300000008000000040000001800000050000000000048404000000180000004000000060000001288409000480e2000000000c000000140000000800000050021820200000010822010000000006a688040150204800240310010440200a610240000000000008288080000003
  | 6, 14 => 0xc81200800000000280000002a2a18400000000168a05100058412000000000a0020040000000028000000300000006411008000009080c30c12000000000c00000008000000080000005a0a1040000000014000000280000003822004000000000c00000010000000500000008000000100005080d35042000b200400c51008000000001514c8200a018a40340214800000908083802200a818a400003244040064880d1480200a6804400000000180000002d350820000000008000000080000002800000030021a2020600880000000034350c2010000000741410802984090000000004000000080000000c000000100000002
  | 6, 15 => 0x8c1300800000000200000003002122020000000c0084081800000064090040000314404000000120480200a4880401501048028a80100515082000000000000000004000000180000005000000094d200800000000200000005000000000000000800000010000000300000006000000040000001000000030000000a0000000a9a0110051081200409004000000000c000000300000002a6a084000000000800000010000000200188202000000080000002800000020b0824014500880082201000000000000000002000000080000000d340a20062880400000000080000001a14842010000000641100800000000180000001
  | 6, 16 => 0x42014031480290031000000e100a68804014831480000000018010c10200210208000000001c0510000000004000000040000000e9a821000000000200000000c93048000000000c210020000000004000000180000001000000030000000a000000180000001000000030000000d501048000000001058c5200000000040000000c006288080000000000000060000000c000000180000006000000040000000ea062900540812000000000200000014000000280000001000000060000000c000000280000003002122034d2008000062080d14022000b1824014c2048000000003000061010000000150104800000000180000005
  | 6, 17 => 0x4c5310804000000280000003a021a40200000008000000353480200a89004010c304802826410000000004a68804014d200800000000300006101a018a4034d2108001c0310000000005002082020000000c00820810000000300000001503148000000001800000020000000a000000098a62100520c5201000000020000000800000018000000200000006c531080000000018010c102a69004000000000a90609000000000200208204000000040000002104402000018a20600000012824210005908200a890040000000018000000300000001000000020031440400000028010c1020000000000000014004088000000003
  | 6, 18 => 0x600000014008688080000002000000040000001400000030000000500000004000000040000000001091010000000a000000100086082000000030020a202000484040000001000000030000000c00000010000000284806200a010a400000000140000000000000040000000800028404000000080000003000000060000001000000030000000100212202000000040000001000000040000000a00000012a02090000000006a8908402000484068062900801051030000000685210800000000300000003a8102400000000040000001540c5200a4880400000000180000002000000010000000600000014004288080085101
  | 6, 19 => 0xa8988402000000100000003000c01040000000a0002840692201000180220000000005414108019264100000000020000000c00420406a003100000000030010a2034d20080000000008000000584a104020000001400000028000000400000006004244058a6210000000000000000080000000e984090000000002208804000000000c0000002b24c1200609804000000000e9a821000000000262988400c83148000000001d1081200000000060000000800000010000000100000000c530480000000010000000500000002000000180000000d3440200000000080000000aa064900520062000000000b48008800000000180000000
  | 6, 20 => 0x74d410800000000200000001000000015010480000000028000000100000008000000169840900540c520000000005481048000000002000000012088040000000010000000200000001a2a184000000000400000035140a200000000060000000c2c2090000000002000000040000000400000030010d101429084000000001a1860900000000030000000b452008000000001800000010000000a000384040007080000000020000000c0001840400050808480a200a010a400003144069a82100000000050000000c00000008000000180000000a000c4014d2108041c01100000000060000000800000014000000180000004
  | 6, 21 => 0xb100400003204040000002b14c42000000000b4910080000000030010c10200000008000000080000002d40852000000000c000000100000001000000020b1824000021440400000018000000160980400000000080000001540c92000018820200018404000000100000002000000060000000c000000100000006050044000000000c000000051500200a2a1040000000000008408200000005000000060031440e9a401000010c1020700c400000000140000003000000020000000a0000001a9a0110000000003000000060000001400000030000000100000002000000080000002800000030000000800000004000000100000003
  | 6, 22 => 0x192201442048000000002000000030021820200000004000000180000002000000060031440c0000000800000050020a2020000000800070808008110064990402004204100000002d0006200a6880401483148000000000800000020000000600000000000000180000004a29804014d410800000000100000003a210240000000014000000253504200a0908400000000100000002534802000500c400002104040042080800000030018a206c53048029840900000000030000000c81200802a020900058c52000000000a000000099264100000000020000000d40324800000000180000003000000060000001a9020900000c8101
  | 6, 23 => 0x60000001400000028000000582a0840200048406a0629005040a200000142028120080000000020000000600000000000000180062880800000030000000a003004100000001800000060000000d4d21080000000010000000200000006000000180000002000000030000000c000000040000003540c520000000007502048000062880d20c120000000006000000100000000800000010019220241100800000000100000002000000034031480000828808000000100000006000000080000002d048420000000004164208000000002000000060010a2020000001000000018000000400218204000000140000001540c5201
  | 6, 24 => 0xc2020031440c0082081320c520009014400000000040000000d244020000000005442048000000001000000026298240000000015926410000000003002082054d1008000000003500c520100000006000000080042880800000020018a2034d100800000000100006101000000080000000c0000002b14c4201a69004000000000c0000000800c41010021820800000018000000100000004000000080000000c000000100000006000000014d4108000000001000000050000000685210800000000280000000a6a084000000001800000028000000486a184034d200800000000180000006a808240000430400000000200000004
  | 6, 25 => 0x6002144040062880801051010001c202004204100007080800000030000000c0000000c00000032048020064990400000000129a8210000006101a818240000000008000000100000000002182020000000c0000002d3441200a6900400000000080000002000000030000000d452008000000000001051010001c2020000000e9a4010000000006a81024000600880282821000480a2000000000cc1300802922010000000005a81024000000001000000030000000300000004000000158a62100540412000000000b50200800008208100000006a4004400852108040000001000000040000000550204800000308080006101
  | 6, 26 => 0xa8082401501048000000000d40c92000018a202000000140086880800000050000000c41100802a2421008000000600190202000000128a8610000000002000000080000001a9a82100000000020000000600000018140110000000006609804000000000ea06290000006101a89884034d100802826210000000002a2804400000000182c80100540c5200000000060000001000000028000000600000003500388000000000800000040000000a0000001000000025108120000212203450288000000001d340a2000b0824000000000c1401100000000052088040000430404000000080000004a0a1040145200800000000100000002
  | 6, 27 => 0xa6a10400000000100000002d010d201000000060000000e9a4010021484200a61024000000000c0000003000000060b18a40000000016984090031440200000000060042440400050808000a101a0192400000000100000002d408120000000002c531080000000018588020000000005491008000000002505042000000000600000010000000354085200000000060000000d0a42100038062000020820200414404000000180000001a8192400000000080000001000000000000000a00000010000000100000003a21024000000000c004208080000005002122020000001800000020000000500024202004204128a01100324c8200
  | 6, 28 => 0x52041200000000000000000aa06290005880200a818a400000000180000003314c4201
  | 7, 0 => 0x400400400004088000000002000000040000000800000010000000400000002001044000000002000000060000000400314400004208080006101002082020000001000000008000a1000000c2000000000c006488000000000000802000000000c0000000800c81010000000800314400000000180000001000000000000000c00600800000000200108200000000080000002000000040000000200008400000908080000003000000040001840000400800010010000182200002044000000003000000020001c2020002840400000020000000200000002000384000000001001081000019220200000010004008000108100
  | 7, 1 => 0x42000000001000648800000000400080200000000040007080000000040001420000100400004008000108101000000080000000c00640800010d101000000000032040000000008000000300182200000284000000001000c110000000002000284000000001800000020018a20200310400000000100104101000000060000000c0020880000000010001420200028400004008000000002002082000000000400628808000e1000000000600000004008608000000000000000020030040000000018000a100000042000003840000000020000000400004200000384000000001800000040000000000420400000000200006101
  | 7, 2 => 0x200000010000000100000001000000080000000800000008008010000000004000384040000002000000030001c2000003840000000010010810000000006004304040000001801051010001c20200000010000000100000003000822000000001000640800001210000000004000000040000002000c9100001822000000001000000020000a10000100200000000000003080000000010000c200000384000000001000000030010a2000000000800428800000000300000004000000100003080000000030018a2000000000400620800000000400000002000184040000001000000010018220000000010000000180080100
  | 7, 3 => 0x6000000000000001000000020000000400300400000000080000002000000060000000800600800000000100000008000000080000001800000030000c20000000008000000100000002002002000030440000620808008110000000006000484040080080000000040000000400204400000000100000006002182000000001000428808000000300080200000000000000002000121000001c2000031040400050808000000400108200000000080064880800c510000000006000000040003080000000020000420000008400000000180002100000000040000000c0040080000c91000001c20200000014000000180000003
  | 7, 4 => 0x6000000040000001001081000000c200000000040000000800000020000c200003104000082080800000010000000600310400000108000000005001802000000001000000018000000300000002003144040009080800121000000000400000010000000100040100002002000000000400000018010c10000000004000184000000001000841000000000400000010000708000012101000000080000000c00208800000000300000000004244040000002800000020000000200324400000308080000004000000060000000400000028000e10000208200000000040000000800021000000000200324400000000200006100
  | 7, 5 => 0x180200000000100001080000000060000000600420404000000180041100000000020000001000000020000000600000008000000080040080001001000000000400310400004008000000003000000080000001000000010000e100000000040000000c00000028000000100000004003244000000001000801000000c2000021040400840800000000200000008000000080000001800c810100190200000184000000001800000040000000800304400000508000012101000000000000000c000000280081100000000000000840000000028000000400014200000000080005080000c5100000000080000000c000708000000001
  | 7, 6 => 0x4003104000003080800c91000000000400000000000000100002100000000080031440000000010000000200000002004304000000001800c41010001c200000000040007080000000000000c20000200400000000180000004000000060031440000000010000000300000008000084000000001800000030019020000000008000000180000002000000040010040000608800000a1000000000200000010000000200000004000000000000001000648800000a10100108200000184040000001000000060001c2020043040000000008000610000082200000000100000001000121010000000600018400004288000000001
  | 7, 7 => 0x6002104000000002000000040000000400000010000000100040100000000060000000800000028000000200000002000000080009080800000020000000400008400004208000041100000000040003840000600800000000200208200000084000001080000000050008220000000008000000100000002002182020043040000000010000a1000020a202000384040000000800000010000000800048400008408000081100002082000000001000000010010d10100000002000284040000001800000030000000400018400000000200000003000000040000000c004288000000004000822000000001400000008000a101
  | 7, 8 => 0x20000000c0000001800061000000000200000008000308080084100000000040021440000628800000a10000000006003204000000001800021000000000800000008000708000000003000822000030440000400800000a10000000004000000100000000800c010000188200000000100082080001081000000000400000014000000080109101000000060040040000000000000000400102200000000040007080000851010001c2000000840000000008010810000190200000184040062880000c1100000000080002840000000010000a10100082200001004000064880800000030000000200038400000000080002100
  | 7, 9 => 0x40000000000000008010910100000002000000100000000800c8100000000080000840000200800001210000000000003044000005080000000020000000400400400006208000104101000000040000000800820800000000300192200000000100000002000841000000420000324400000000100000002000000060000000400628800000000100000006004204000040080000000020000000800000008000000080002100000000060000000c00628808000000100000006000484040042880800000020000c200000000000003080000000010001c2000000000c0000001800021000020820000214404008488080040100
  | 7, 10 => 0x80200000000080000001800000010000c2000004840000000008010810100108200000000080042880000000010021a20200000010000000280080100002102000000000c0000001800c01000000c2000000000c00428808000e10000000004000384000001080000841010000000600214400000000180000004000142020000000c0001080000000010020820000204400000000180000002000000020000000c0000001000000030000c2000000000800050800004010000210200004304000000002800000040021820000000008000000200084100000000060000001000620808000a1000000000c0030440000840800000a100
  | 7, 11 => 0xa00000008000000200000004001882020000000800050800000e1000000000200008400000000180041100000000020031040000000008000210000082200000184000042080800c8100000000080030440000050800000000600000008000000100000002800021000019020200000010008408000000002000000020000000400000008000000100000008000084000000001800c0100000000060000001000000010010c100000000040000000c000000200041100000000020000000c000708080000005000000080000000c00050800000000300000006000484000000000800000020000420000008400008008000081100
  | 7, 12 => 0x80000000800000010000000100024202000484000003080800851010008220000008400004288000000004001002000000000c002088000006100000142000004840000000018000000300000008000000040042880000000020018a2000041440400000018010c100000000080031440000010800000000000000004000000100007080000000030019020000000008000000200085100002002000030440000000020000a10000180200002044000000001000000040002420000000010000000080000001002002000002840000408800000610100000006000184000000001800000030000000800000010000000180085100
  | 7, 13 => 0x200200000000000000000000811000010820000038400004288000084100001922000000001000000018000000400014200004244040000002800000020001c2020000001000000020000e1000018a200000384000000000800000020000420000000004006288000000004000000000000000c00000018000610000218202000284040000002000000030020020000410400006208000000004001022000041440400000020000e1010010020000048400008208000000002000000080000000c0001080000000040000000800000008000308000006101000000040000000c0000001000c81000010a200000000080000001800c1100
  | 7, 14 => 0x800000010000000400208200000000040000002000000030000c2020000000800000018000000200200200000000140064880801001000000000600204400006008000000002000242000000000c0020880000000020000420000100400000000080000006000000080010040000000010000a1000000000a00000008000000300006100
  | 8, 0 => 0x40000000800000000000000200000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000080000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def NN : Nat → Nat
  | 3 => 17
  | 4 => 106
  | 5 => 257
  | 6 => 558
  | 7 => 337
  | 8 => 25
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 43
  | 5 => 458
  | 6 => 1801
  | 7 => 931
  | 8 => 21
  | _ => 0
def facts : List SliceFact := [(Restriction5.dom, Restriction5.roots, Restriction5.goal, 8), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 7), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 6), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 6), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 6), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 5), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 319, 9, 120, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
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
private theorem tagChecked_312 : ∀ i, 312 ≤ i → i < 319 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 7 312 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 319 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split tagChecked_36 (range_split tagChecked_48 tagChecked_60))) (range_split (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)) (range_split (range_split tagChecked_108 tagChecked_120) (range_split tagChecked_132 tagChecked_144)))) (range_split (range_split (range_split tagChecked_156 (range_split tagChecked_168 tagChecked_180)) (range_split (range_split tagChecked_192 tagChecked_204) (range_split tagChecked_216 tagChecked_228))) (range_split (range_split tagChecked_240 (range_split tagChecked_252 tagChecked_264)) (range_split (range_split tagChecked_276 tagChecked_288) (range_split tagChecked_300 tagChecked_312)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 17 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 5 12 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 17 → dat.check 3 i = true := (range_split z3_0 z3_12)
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 106 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 10 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 106 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36)) (range_split (range_split z4_48 z4_60) (range_split z4_72 (range_split z4_84 z4_96))))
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
private theorem z5_252 : ∀ i, 252 ≤ i → i < 257 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 5 252 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 257 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 (range_split z5_36 z5_48))) (range_split (range_split z5_60 (range_split z5_72 z5_84)) (range_split z5_96 (range_split z5_108 z5_120)))) (range_split (range_split (range_split z5_132 z5_144) (range_split z5_156 (range_split z5_168 z5_180))) (range_split (range_split z5_192 (range_split z5_204 z5_216)) (range_split z5_228 (range_split z5_240 z5_252)))))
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
private theorem z6_552 : ∀ i, 552 ≤ i → i < 558 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 6 552 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 558 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48))) (range_split (range_split z6_60 (range_split z6_72 z6_84)) (range_split z6_96 (range_split z6_108 z6_120)))) (range_split (range_split (range_split z6_132 (range_split z6_144 z6_156)) (range_split z6_168 (range_split z6_180 z6_192))) (range_split (range_split z6_204 (range_split z6_216 z6_228)) (range_split z6_240 (range_split z6_252 z6_264))))) (range_split (range_split (range_split (range_split z6_276 (range_split z6_288 z6_300)) (range_split z6_312 (range_split z6_324 z6_336))) (range_split (range_split z6_348 (range_split z6_360 z6_372)) (range_split z6_384 (range_split z6_396 z6_408)))) (range_split (range_split (range_split z6_420 (range_split z6_432 z6_444)) (range_split z6_456 (range_split z6_468 z6_480))) (range_split (range_split z6_492 (range_split z6_504 z6_516)) (range_split z6_528 (range_split z6_540 z6_552))))))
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
private theorem z7_336 : ∀ i, 336 ≤ i → i < 337 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 1 336 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 337 → dat.check 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split (range_split z7_36 z7_48) (range_split z7_60 z7_72))) (range_split (range_split z7_84 (range_split z7_96 z7_108)) (range_split (range_split z7_120 z7_132) (range_split z7_144 z7_156)))) (range_split (range_split (range_split z7_168 (range_split z7_180 z7_192)) (range_split (range_split z7_204 z7_216) (range_split z7_228 z7_240))) (range_split (range_split (range_split z7_252 z7_264) (range_split z7_276 z7_288)) (range_split (range_split z7_300 z7_312) (range_split z7_324 z7_336)))))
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
  · intro i hi; change i < 0 at hi; omega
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
end Restriction19
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaeaeac8eae8eac0eaeaeac0eac8eac0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338958311018522360492699998064329424640, 1, 9)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (312259110480748292949118504575292730048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [16, 13]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115128

theorem PEqualNP.Outside.L_meta_115128 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312259110480748292949118504575292730048 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312259110480748292949118504575292730048 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312259110480748292949118504575292730048 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312259110480748292949118504575292730048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115128.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [16, 13]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
