import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114820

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
def dom : Nat := 0xaaaa0000aaaa0000000000000000
def goal : Nat := 0xa888000088800000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (67, 71), (67, 75), (67, 99), (69, 71), (73, 75), (77, 79), (77, 109), (97, 99), (101, 103), (101, 109), (105, 107), (105, 109),
  (65, 71), (65, 75), (65, 79), (65, 99), (65, 103), (65, 107), (65, 109), (67, 111), (69, 111), (73, 111), (77, 111), (97, 111),
  (101, 111), (105, 111), (65, 111)]
def dictW : Nat → Nat
  | 0 => 0x888800008888000000000000000088880000000000000000000000008800000088000000000000000000808000008080000000000000000022220000222200000000000000000a0a00000a0a000000000000000000aa000000aa000000000000000000000000aaaa0000000000000000
  | 1 => 0xa8a8000000000000000000000000a8a00000a8a00000000000000000a8000000a8000000000000000000a0a00000a0a00000000000000000a0a0000080800000000000000000a0a0000000000000000000000000a0800000a0800000000000000000a0000000a0000000000000000000
  | 2 => 0xaa880000aa000000000000000000aa88000000000000000000000000aa800000aa800000000000000000aa000000aa000000000000000000aa00000088000000000000000000aa00000000000000000000000000a8a80000a8a80000000000000000a8a80000a0a00000000000000000
  | 3 => 0xaaaa0000aa000000000000000000aaaa0000a0a00000000000000000aaaa000088880000000000000000aaaa000088000000000000000000aaaa000080800000000000000000aaaa000000000000000000000000aaa00000aaa00000000000000000aa880000aa880000000000000000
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
  | 3, 0 => 0xd51874a3d874ed1864d4d874d61854d35874e51874b51874d51c74fc9874f51474d5d874d65074d55874d51274d52074d52244d51674dd1874
  | 4, 0 => 0xd51874d518732ea8c3857548b0ebfd51875eea8c3aea9261d75461c4a0d51834f6a8c3aea8c38d75461c8bacd1875d51872aea8c51d41aa1c480a30e04d518702ea8c41d41a61c29ac51875
  | 5, 0 => 0xd51874
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xef8bcacfe6f8e0a6e666dc79e63bcea6e4e3541cd93457e5d7f4bb26d38e08add333f004bcc58a76b4e303358fb35944835599197d28ce3163440d8d5ed9862b2ae8e44709984ce90063d1d5
  | 4, 0 => 0xef8bcacfecd7629fe4b33557db614a20b6f44e4cb682497ab409995fa0a67b2a9b6f03ab91a2fe477810a5656ff29d5f6e67f0636d4be49f57cec9834c68e47b3cb8b2b22d7e15c9269e398316cc060811ac0b55
  | 5, 0 => 0xef8bcacf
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
end Restriction0
namespace Restriction1
def dom : Nat := 0xa0a0a0a0000000000000000
def goal : Nat := 0xa0808000000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (67, 75), (67, 83), (73, 75), (73, 89), (81, 83), (81, 89), (65, 75), (65, 83), (65, 89), (67, 91), (73, 91), (81, 91),
  (65, 91)]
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
def dom : Nat := 0xa0a0a0a0a0a0a0a0000000000000000
def goal : Nat := 0xa0808080a0808000000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(13344406542812168664670990974048010240, 67, 99)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xaaaaaaaa0000000000000000
def goal : Nat := 0xaa8888800000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f0, 28)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def goal : Nat := 0xaa88a888aa8888800000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (67, 71), (67, 75), (67, 83), (67, 99), (69, 71), (73, 75), (73, 89), (77, 79), (77, 93), (77, 109), (81, 83), (81, 89),
  (85, 87), (85, 93), (97, 99), (101, 103), (101, 109), (105, 107), (105, 109), (105, 121), (113, 115), (113, 121), (117, 119), (117, 125),
  (65, 71), (65, 75), (65, 79), (65, 83), (65, 87), (65, 89), (65, 93), (65, 99), (65, 103), (65, 107), (65, 109), (65, 115),
  (65, 119), (65, 121), (65, 125), (67, 127), (69, 127), (73, 127), (77, 127), (81, 127), (85, 127), (97, 127), (101, 127), (105, 127),
  (113, 127), (117, 127), (65, 127)]
def dictW : Nat → Nat
  | 0 => 0xa0a0a0a0a0a0a0a00000000000000000202020202020202000000000000000000aa00aa00aa00aa0000000000000000008800880088008800000000000000000022002200220022000000000000000000000000aaaaaaaa0000000000000000000000000a0a0a0a00000000000000000000000000aa00aa0000000000000000
  | 1 => 0x888888888888888800000000000000008888888888008800000000000000000088888888808080800000000000000000888088808880888000000000000000008800880088008800000000000000000022aa22aa22aa22aa00000000000000002222222222222222000000000000000022002200220022000000000000000000
  | 2 => 0xa2a2a2a2a2a2a2a20000000000000000a0aaa0aaa0aaa0aa0000000000000000a0a2a0a2a0a2a0a20000000000000000a0a0a0a0a2a2a2a20000000000000000a0a0a0a0a0a0a0a00000000000000000a0a0a0a0808080800000000000000000a080a080a080a080000000000000000088aa88aa88aa88aa0000000000000000
  | 3 => 0xaa88aa88000000000000000000000000aa22aa22aa22aa220000000000000000aa00aa00aa00aa000000000000000000aa00aa00a000a0000000000000000000aa00aa00880088000000000000000000a8a8a8a8a8a8a8a80000000000000000a8a0a8a0a8a0a8a00000000000000000a800a800a800a8000000000000000000
  | 4 => 0xaaaa8880aaaa88800000000000000000aaaa8800aaaa88000000000000000000aaaa0022aaaa00220000000000000000aaaa0000aaaa00000000000000000000aaa8aaa8aaa8aaa80000000000000000aaa0aaa0aaa0aaa00000000000000000aa88aa88aa88aa880000000000000000aa88aa88aa80aa800000000000000000
  | 5 => 0xaaaaaaaa888888880000000000000000aaaaaaaa888088800000000000000000aaaaaaaa880088000000000000000000aaaaaaaa000000000000000000000000aaaaa8a0aaaaa8a00000000000000000aaaaa0a0aaaa80800000000000000000aaaa8888aaaa88000000000000000000aaaa8888aaaa80800000000000000000
  | 6 => 0xaaaaaaaaaaaa88000000000000000000aaaaaaaaaaa0aaa00000000000000000aaaaaaaaaa00aa000000000000000000aaaaaaaaa8a8a8a80000000000000000aaaaaaaaa0a0a0a00000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xef2ffffe3f82107ffffc00fffe057fff800637c19ffff003c1f
  | 1 => 0xb55fffe7c98df6a9fffcf93183bcfffff8fe0f800800000000f
  | 2 => 0x1fffffffffffffffbffffffff808600000e03e0
  | 3 => 0x1000000001e00000000000000000000000000000000000000
  | 4 => 0x4aa000183672090000030600000200000001c0779fffff1fc1f
  | 5 => 0xffeffffffffe1df7ffffc7fe7fbebffff8ffc865f7fffc1bff0
  | 6 => 0x10000001c0000956000306ce7d2a800060d9c80040000000380
  | 7 => 0x10000001c0001ffdffffffffc04300000701f008400000e0380
  | 8 => 0x5af00019f67feb5c00033ecfc04340000701f788600000e03e0
  | 9 => 0x6300001e07800c600003c0f003bcbffff8fe083180000f03c00
  | 10 => 0x6ba0001e37f20d600003c6f0018c0000781e003180000f03c00
  | 11 => 0x7c10001ff801ef800003ff0001f000007fe0003e00000ffc000
  | 12 => 0x7ee0001ffe7e0f980003ff0f81fac0007ff9cfbf50000fff390
  | 13 => 0x3f80000fffc00
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x1fc00f7dc0000150006330000019001415
  | 1 => 0x55547498dc0008080a02100000ccca86a0e800199950d41d
  | 2 => 0xfff040c040144001f7e7f7fd740032305695a00006460ad2b40
  | 3 => 0xfff373ea5a97fffe6e194b02abffcdcaa9684cfff93174290b3
  | 4 => 0xfffaaab8b6723fff5457164a47ffeaaae2d9c8fff9b9f52d4bf
  | 5 => 0xfffeaebdb77a3fff777757de77ffeaaae2d9c8fffd575c5bbd1
  | 6 => 0xfffcc0d5e0545fff7f7f5fdeffffebabe3d9d9fffc6468723a2
  | 7 => 0xfffff01ff8411fff999abcaf8bfff3335795f17ffe644af2380
  | 8 => 0xffffffffffffffffdddfbeefcfffffffffffffffffff7fffbfb
  | 9 => 0xffff6fff57beffffe9fbe8f79bfffc3c7c1ea27fff878f83d44
  | 10 => 0xffffeffff7fefffff5f7f6ff57fffdff7d7ef77fffbfdfafddd
  | 11 => 0xfffff3fffad7fffffe5fff4aefffffc37fe1557ffff80ffc208
  | 12 => 0xfffffeffff7f7fffff9bffafabffffeffffbdffffffd5fff399
  | 13 => 0x7fffffeffffee
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x34ae13
  | 3, 0 => 0xb648594b268594d268534b278534d2b74f4b268514
  | 4, 0 => 0x2c91d68d5b287533d6c9a17535b248133d6c91d50f5b248512d6ca5d4cf5b24853397291b4cf5b2b99d3d6d9214cb5b648533d6c9a14cb5b268533d6fb2a74f591f7513d6c91d68c502c9a14d2c95d4cf5b647593d6c91d54f5b267593d6e91d4cf5
  | 5, 0 => 0xb2485d4cb6bec91d48f6b248dd4cf6b267533cb6b2475c4cf6b247533c8602c99d4cf5b2479d4cf6b248533cb6b247533cd6b2475340f6b247533c1602c9214cb5c2c91d68f6b247533c66b247533c36b247564cf6b247593cb6b248a14cf6b247574cf6b247533c06b247594cf69217dd4cf602c91d64f5b247533ca602c9132455b247533c46c6c91d4cf60244cf142502c91d2475b2489d68f6b247584cf6
  | 5, 1 => 0xcec91d4cf602474f1c25b247533ce6
  | 6, 0 => 0xb247533c56b2485d4cf602c9133c55b247533c9602c91d4c950247533c25bec91d4cf6c2c91d4cf6cac91d4cf6b247533cb6
  | 7, 0 => 0x2c91d4cf5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x9afc301b
  | 3, 0 => 0x90b93d2b8dda562c4fe2f18c3954de1f1abe0e1e0c86a479
  | 4, 0 => 0xd4987bd9c842bc8c7fd468f96e1be249663f3f0d62bb3a846201584561c6fa375fc1c5325a9d3ab050f42d5c4e9b61394e15465d4bbc7a3a4680859a3aa9aa5d344455a42e6e0dbf1a523290107b1b2e0fdc00c40d9c342f0778409c
  | 5, 0 => 0xff6260bdf79da77ee188d83ad608ff04d11f850ecdfcc24dcdd72460ca926d40b245ababae2febc2a8e629dba1f110459cb3c30e9bbcdc308a1248aa84a2a3ca7e60c0927338d0cc6e14075964692f3d63d0ca3a55cca15e53a231454e602da04cd4419f4b83fd554429919c422862ec3a49c573372f7b7a347c66621b513e6016962e910d73382c056a0ee9
  | 6, 0 => 0xfb1877f4d3b032e1a9b21cba92a35e637554f1e8565c6ad52f144a61292d9b4c083447a4046481cd
  | 7, 0 => 0xe4bd492f
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xbe8f254282e1de7564684aff34de2b06
  | 4, 0 => 0xf5aec973e4bd492fc64f7b8bbf7d2a7abca0928bb022d49bac5917d493002bc49055bdf76e6cff6865b9e6d560caf5b153adb75f4bb30a25469b05f94429919c3da04d9f2ea1b6de2db321b22297b99206322cfc
  | 5, 0 => 0xfb1877f4ecd8a5b3ea7a63bae4bd492fe28380b2e21eb639e0c3988ed6b1c817d2d9db1fd2a92a8dc8927eb8b4c775ecb2d9c369aae965819985aaaf92a35e638ac95fc582b25ef780daf0717bba846173baa16e71a548a96db28acc6533677a632fcda35fdeaea35c9113a356bcf32c566c34f35657541c562c69924fdf46104611598e42a9849d3ac05c4839555ffa3773ade036a311e93277b570320d774e30034c392ea7ef992bd8ce802824b405255be5c023b261831f7a04021d71efcd1a93ccc31a5cd8e717fb52db102b8d6c0d70be5b0a44de57072b605d04c60e58
  | 6, 0 => 0xe4bd492fce7f3c3db930c593a8bdb741a53347cc9276bdc1409f250d3bf5770f2bd8ce80125aeedb107a39020f00b6fb09f72e11021a1bcf
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x84980402812008020a60100c3440202
  | 4, 0 => 0xc51010000000081200800002008100000002000000020000000000600808000000082900400812008020840900000000010010a204000000060a40100000000020000000400000005024010043480200
  | 5, 0 => 0x14200000000000000000000000000010a200002044000000000000c51000000000000028400000108000081100001022000000000800000010000210000014200000000000000001000c110000004200002044000005080000000020000000000214400000000100000002000042000000000800000008000000100100200000000040000001000021000001c200000000000064880000000020010220000200400000000100000001000142000010440000000008000000200000000000384000000000800c11000000000200314400000000100000001
  | 6, 0 => 0x20000000000000000000000000000000000000080000001000000000000000000000000000000000000001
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
def facts : List SliceFact := [(Restriction0.dom, Restriction0.roots, Restriction0.goal, 6), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 53, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xf0f0f0f000000000f0f0f0f0, 28)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction0.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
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
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 53 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 5 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 53 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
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
end Restriction5
namespace Restriction6
def dom : Nat := 0xff000000ff000000000000000000
def goal : Nat := 0xe8000000c8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(5172014448931175958106549077934080, 77, 109)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0xffff000000000000000000000000
def goal : Nat := 0xe8c8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xff00ff0000000000ff00ff00, 24)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction6.lower
end Restriction7
namespace Restriction8
def dom : Nat := 0xffff0000ffff0000000000000000
def goal : Nat := 0xe8c80000c8c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (66, 70), (67, 71), (67, 75), (67, 99), (68, 70), (69, 71), (73, 75), (74, 75), (74, 78), (76, 78), (77, 79), (77, 109),
  (97, 99), (98, 99), (98, 102), (100, 102), (101, 103), (101, 109), (105, 107), (105, 109), (106, 107), (106, 110), (108, 109), (108, 110),
  (64, 70), (64, 71), (64, 75), (64, 78), (64, 79), (64, 99), (64, 102), (64, 103), (64, 107), (64, 109), (64, 110), (66, 111),
  (67, 111), (68, 111), (69, 111), (73, 111), (74, 111), (76, 111), (77, 111), (97, 111), (98, 111), (100, 111), (101, 111), (105, 111),
  (106, 111), (108, 111), (64, 111)]
def dictW : Nat → Nat
  | 0 => 0xfff00000fff00000000000000000f0f00000f0f00000000000000000f0000000f0000000000000000000c0c00000c0c0000000000000000030300000303000000000000000000ff0000ffff000000000000000000ff000000ff000000000000000000000000ffff0000000000000000
  | 1 => 0x3f3f00003f3f00000000000000003f3f00000000000000000000000033ff000033ff0000000000000000333300003333000000000000000033000000ff000000000000000000330000003300000000000000000030300000303000000000000000002a2a00002a2a0000000000000000
  | 2 => 0xaaaa0000aaaa0000000000000000aaaa000088000000000000000000aa88000088880000000000000000a8a80000a8a80000000000000000a8a8000088880000000000000000a8a8000000000000000000000000a8880000a8880000000000000000a8000000a8000000000000000000
  | 3 => 0xf000000000000000000000000000cfcf0000cfcf0000000000000000cccc0000cccc0000000000000000cccc000000000000000000000000cc000000cc000000000000000000cc00000000000000000000000000c0c00000c0c00000000000000000c0000000c0000000000000000000
  | 4 => 0xfccc0000fccc0000000000000000fc000000fc000000000000000000fc000000cc000000000000000000f3f30000f3f30000000000000000f0f00000f0f00000000000000000f0f0000000000000000000000000f0c00000c0c00000000000000000f0000000f0000000000000000000
  | 5 => 0xffcc0000ff000000000000000000ffcc0000cccc0000000000000000ffc00000ffc00000000000000000ff000000ff000000000000000000ff00000000000000000000000000fcfc0000fcfc0000000000000000fcfc000000000000000000000000fcf00000fcf00000000000000000
  | 6 => 0xffff0000c0c00000000000000000ffff000000000000000000000000fff00000f0f00000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x9110ffe1820811fffffc0ffffe3c3fff81f81fc07ffff000fff
  | 1 => 0xbf3fffe7fe3ff6667ffcf1c73cc0c0001e00e0111180030618f
  | 2 => 0x50f0001981f80a1a000330390133300061c7180ccd0000f1c6e
  | 3 => 0xffffffffffffefe00003ffc0037f7fffe7ff3feeee7ffcf9e70
  | 4 => 0x80200006001c10000000c00000208000006070040000000c00
  | 5 => 0x199a0001e38dc32000003c40004008000600070445000030c2e
  | 6 => 0x20200006003004000000c000000000000000000000000000000
  | 7 => 0x40000018000016667ffcf1c73c888c001830c79100000306000
  | 8 => 0x4ccc001871c6098000030e00010000006000002060000c00e00
  | 9 => 0x62e3001e0df1ec1c0003c03e018080007800c06eee7ffcf9e70
  | 10 => 0x7000001f80000ddde003cfbefdb8000079f0003676000f38fb0
  | 11 => 0x72f0001f8df80e446003f1863dc3c0007e07e03878000fc0fc0
  | 12 => 0xfe00003ffc001fc00007ff8003e66000ff8e30
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x3fc07dffc00007180f81d800001f0007f7
  | 1 => 0x3ce2be1fe000049050c3300000820a006200001241430cc
  | 2 => 0x438941f88000080128200000010025040000003245e38cc
  | 3 => 0x648bc71980000c8178e020000171a5fc1d80002004a0800
  | 4 => 0xffff76cbe79ddfffee817ce023fffddb2f9e777fffb145e0cc4
  | 5 => 0xffff76cbe79ddfffeed17cf333fffddb2f9e777fffbb65f3cee
  | 6 => 0xffffa39680f89ffff402d00003fffe6dd0e399ffffc18a00700
  | 7 => 0xffffc01d41001ffff7fed7dffffffeffdafbffffffde0b5f008
  | 8 => 0xffffdb7d79e67ffffb03af2003ffff6df5e799ffffe18ea0f00
  | 9 => 0xfffffffffffffffffc73f83f13ffff8e7f07e27fffedbebcf33
  | 10 => 0xffffe01fc1001ffffffffffffffffff07ffc047ffffdfffcff7
  | 11 => 0xffffff9ffff99fffffffffffffffffefffe7fbfffff1cfe0fc4
  | 12 => 0x1fffffeffffceffffff07ffc047ffffdbffcf33
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x194903
  | 3, 0 => 0x8dd4904b296544c6c6514a666574cac6544b195124
  | 4, 0 => 0x31b1d6545b2375b59699a37575031b19512caa96575bac8dc5d72b637575c6c85d5d71a207575c6c9d95d6c8dd5125c6c8dd556ca5d6575c658dd5d719a37545c637572d71b237485c6ca995171b236545b2375739719e36d75caca995d71b237535
  | 5, 0 => 0x31b237545c6c8dd5ca6c70b237576c6c9e37576031b2a6575c6c8dd5cf6c6c8dd5cd6c6c8dd5c46c6caa375460318d730150317571815c6c9237576c6ca237576c6c8dd5c36c6c8df7576031b173065cac8dd6576c6c8dd5c96b2b8dd7176c6eb237576c6a9a37576c6381d6d76c6c9a3757602ca637575c6caa36576c6c89d6576c6c8de7576c6c8dd5c76c6c8dd5c56c6c8dd5c26c6f8dd7176c6c8dd6176
  | 5, 1 => 0x237570405c6ca9d6576c6c8dd6976
  | 6, 0 => 0xc6caa37576c6c8dd6576031b235cc5031b1d5c65c6cae37576c6c8dd5c6602c8dd5c05c6c8dd7176c6c8e27576c6c8dd5cc6
  | 7, 0 => 0x31b237575
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x36db8150
  | 3, 0 => 0x8422e97c7ebc6b20582d69f647fce0a203b85f610343823b
  | 4, 0 => 0xe251be38b3f93e27954448ce91ff8ac48ca98f3f7cf883fd78e33612773205516ff268105aa29085508aea6744cc07583f1afb2138e110ec387b0be533f3180933de61cc2fe05256260e0b791f9e893e1dbd7fcf11a583800a0389e7
  | 5, 0 => 0xf06550e9f03ee257e0a0c33bdf46f2f0cff5a4d2cac740d9a7e9f8b19fecaee38a070cd7899b9a4481e4e6147d27ba827a5cd2857594a3877478160770b1deb56be068cf62b0bf54590135bf582570174e6286c74a2bc22a487606b34668300440ea521e40a9a6713c102fd933fb2f982f4fe8f82b61c3491f6a05521a78cc7914f70bb4102d4c6604bf8176
  | 6, 0 => 0xed34170fe66c9b7ad68e5a1dd1c62b1fc557116c65d4abd44c96d8814b1681b22c451db026e08d91
  | 7, 0 => 0x4f534f7d
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xa11d3d90947af4f66eb73f9712cdd191
  | 4, 0 => 0xede166a2b25d08f69bc064df913d93bf8de99df18c9bf7937a6d66ed72613ef26ec0cde35dd9f85e5ab4029b4f534f7d416b80903c102fd92943d15c225e4a1219c39083137f5aa910d757120caa12b209ef7198
  | 5, 0 => 0xef5008deef4249abea87d9e0e915611ed7d82a13d7bd8056d3e92562d302b87bcfba220dc4ed6352b37034f2a69bb174a61bff509c8610379b999d2498c32daa8dda5faf8b4405e489a791828665be3172bc09c06cf8a9856630cb2265d4abd4653bfdb0620a0f005ca57ee14f534f7d4c9ee74d40d0712240a434593f2df30c3b28cece3ad731a637faa591277229ae26e08d9124d9fde322f9085f1db732681c318cca1b9e51421b61bfd016571900146a1a3113d11e0d0fd5332a0fb1af210e2cfecf0c534b6d0be376a60b2ff359078b1c6f075473fb072a6175006dffd8
  | 6, 0 => 0xc3f6da1cc2a5050da390e62c8b4405e4884f4732851840cd6814fe3e4f534f7d411c9a743e8eeffa3403d03d2bf4f1371d3a7ecc0813eaa0
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x8418a402411008020062900c00c5202
  | 4, 0 => 0x10440200868804000000000882201000000000000190202003204040062880c20412000018a2040000000800000000000000186082400000000061020900104402000000000200000008000000000000002
  | 5, 0 => 0x42000000000400030800000000200004200001004000000001000000000008020000300400000000100040100001882000000000000030800000000200000004000000040000000000841000008020000028400000000080006100000000000031040000010800000000000180200000000040000000000c8100000822000000000800000010008010000004200000000040020880000000020008020000000004000000100000002000000020032040000000000000000200000000000084000005080000000000000c20000000004000000080006100
  | 6, 0 => 0x400000008000000000000000000000000000000000000000000000200000000000000000000001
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
def facts : List SliceFact := [(Restriction0.dom, Restriction0.roots, Restriction0.goal, 6), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 5), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 51, 6, 112, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xff00ff0000000000ff00ff00, 24)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction0.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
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
end Restriction8
namespace Restriction9
def dom : Nat := 0xf0f0f0f0000000000000000
def goal : Nat := 0xa0808000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(3106986764541866412542525440, 74, 75)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xff00ff000000000000000000
def goal : Nat := 0xea00c8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (73, 75), (73, 89), (74, 75), (74, 78), (76, 78), (77, 79), (77, 93), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94),
  (72, 75), (72, 78), (72, 79), (72, 89), (72, 91), (72, 93), (72, 94), (73, 95), (74, 95), (76, 95), (77, 95), (88, 95),
  (90, 95), (92, 95), (72, 95)]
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
def dom : Nat := 0xffff00000000000000000000
def goal : Nat := 0xeac800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction11
namespace Restriction12
def dom : Nat := 0xffffffff0000000000000000
def goal : Nat := 0xeac8c8c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (66, 70), (67, 71), (67, 75), (67, 83), (68, 70), (69, 71), (73, 75), (73, 89), (74, 75), (74, 78), (76, 78), (77, 79),
  (77, 93), (81, 83), (81, 89), (82, 83), (82, 86), (84, 86), (85, 87), (85, 93), (88, 89), (90, 91), (90, 94), (92, 93),
  (92, 94), (64, 70), (64, 71), (64, 75), (64, 78), (64, 79), (64, 83), (64, 86), (64, 87), (64, 89), (64, 91), (64, 93),
  (64, 94), (66, 95), (67, 95), (68, 95), (69, 95), (73, 95), (74, 95), (76, 95), (77, 95), (81, 95), (82, 95), (84, 95),
  (85, 95), (88, 95), (90, 95), (92, 95), (64, 95)]
def dictW : Nat → Nat
  | 0 => 0xff0000000000000000000000f3f3f3f30000000000000000f0f0f0f00000000000000000cccccccc0000000000000000cc00cc000000000000000000aaaaaaaa00000000000000003333333300000000000000000000ffff0000000000000000
  | 1 => 0xffff00000000000000000000ff00ff000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x202000030018004cd000031e3bb7773fff3cf9e101ffffe001fff
  | 1 => 0x7000000f800006eee7ffe79f3c133300031c3860444600061830f
  | 2 => 0x1fc00003ffc000e1e0001f01fc0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffffa1cb007a27fffbdb2f3e7b8000140130a100000003e000f77
  | 1 => 0xfffff00fc28407fffeedf7d7acfffff36f9e3c67ffff5ff67af7f
  | 2 => 0x3fffff83ffe111ffffe39f85fc4
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x986425
  | 5, 0 => 0x9852159854216985432608542059875426
  | 6, 0 => 0x985425
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0xc05d98c3
  | 5, 0 => 0xb37eb4c8accf614969e718640b28ec4a04b73a70
  | 6, 0 => 0x22cfbbc8
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x83cc850530dbac032f6c285722cfbbc8
  | 5, 0 => 0xfd6ad4e6fd52de37c5afca76aa36cac19599a29c941f56579040286e874b0ccc838f5f3b814d988f689dfa8c61a1f798618a00e94b5adc3541444c4437eb9ab12f712e282527c49a22cfbbc82182753b
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xb8
  | 5, 0 => 0x54e0116100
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
def facts : List SliceFact := [(Restriction3.dom, Restriction3.roots, Restriction3.goal, 5), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 5), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 4), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 10, 4, 96, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xff000000ff000000ff000000ff00, 8)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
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
end Restriction12
namespace Restriction13
def dom : Nat := 0xf0f0f0f0f0f0f0f0000000000000000
def goal : Nat := 0xa0808080a0808000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(13344406545919155429212857386590535680, 74, 75)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xff00ff00ff00ff000000000000000000
def goal : Nat := 0xea00e800ea00c8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338953139004072225094913792896307036160, 73, 89)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xff00ff00000000000000000000000000
def goal : Nat := 0xea00e800000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(338953138925153547590470800371487866880, 105, 121)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xffffffff000000000000000000000000
def goal : Nat := 0xeac8e8c8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(338958310939602478766428906920565800960, 101, 109)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction15.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeac8e8c8eac8c8c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (66, 70), (67, 71), (67, 75), (67, 83), (67, 99), (68, 70), (69, 71), (73, 75), (73, 89), (74, 75), (74, 78), (76, 78),
  (77, 79), (77, 93), (77, 109), (81, 83), (81, 89), (82, 83), (82, 86), (84, 86), (85, 87), (85, 93), (88, 89), (90, 91),
  (90, 94), (92, 93), (92, 94), (97, 99), (98, 99), (98, 102), (100, 102), (101, 103), (101, 109), (105, 107), (105, 109), (105, 121),
  (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 121), (114, 115), (114, 118), (116, 118), (117, 119), (117, 125), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (64, 70), (64, 71), (64, 75), (64, 78), (64, 79), (64, 83), (64, 86), (64, 87),
  (64, 89), (64, 91), (64, 93), (64, 94), (64, 99), (64, 102), (64, 103), (64, 107), (64, 109), (64, 110), (64, 115), (64, 118),
  (64, 119), (64, 121), (64, 123), (64, 125), (64, 126), (66, 127), (67, 127), (68, 127), (69, 127), (73, 127), (74, 127), (76, 127),
  (77, 127), (81, 127), (82, 127), (84, 127), (85, 127), (88, 127), (90, 127), (92, 127), (97, 127), (98, 127), (100, 127), (101, 127),
  (105, 127), (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (117, 127), (120, 127), (122, 127), (124, 127), (64, 127)]
def dictW : Nat → Nat
  | 0 => 0x30303030303030300000000000000000300030003000300000000000000000000ff00ff33ff33ff000000000000000000ff00ff0fff0fff000000000000000000ff00ff00ff00ff000000000000000000003f3f00003f3f0000000000000000000033ff000033ff000000000000000000000000ffffffff0000000000000000
  | 1 => 0xf0f0f0f0c0c0c0c00000000000000000f0c0f0c0f0c0f0c00000000000000000f000f000f000f0000000000000000000c0c0c0c0c0c0c0c00000000000000000c000c000c000c00000000000000000003ff03ff03ff03ff000000000000000003330333033303330000000000000000030f030f030f030f0000000000000000
  | 2 => 0x333333333300330000000000000000003333333330303030000000000000000033303330333033300000000000000000330033003f003f00000000000000000033003300330033000000000000000000303030303030303000000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f000f000000000000000000
  | 3 => 0x33ff33ff33ff33ff000000000000000033ff33ff00000000000000000000000033ff000033ff0000000000000000000033cc33cc33cc33cc0000000000000000333f333f333f333f0000000000000000333333333f3f3f3f00000000000000003333333333ff33ff000000000000000033333333333333330000000000000000
  | 4 => 0xaa88aa88000000000000000000000000aa888800aa8888000000000000000000aa880000aa8800000000000000000000aa00aa00aa00aa000000000000000000aa00aa00aa0088000000000000000000a8a8a8a8a8a8a8a80000000000000000a080a080a080a080000000000000000055775577557755770000000000000000
  | 5 => 0xaaaa8880aaaa88800000000000000000aaaa8800aaaa88000000000000000000aaaa8080aaaa80800000000000000000aaaa0000aaaa00000000000000000000aaa8aaa8aaa8aaa80000000000000000aa88aa88aa88aa880000000000000000aa88aa88aa8888000000000000000000aa88aa88880088000000000000000000
  | 6 => 0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa88000000000000000000aaaaaaaaaaaa80800000000000000000aaaaaaaa880088000000000000000000aaaaaaaa000000000000000000000000aaaaa8a8aaaa00000000000000000000aaaa8888aaaa88000000000000000000aaaa8888aaaa80800000000000000000
  | 7 => 0xccc0ccc0ccc0ccc00000000000000000cc00cc00cc00cc000000000000000000cc00cc00c000c0000000000000000000c3c3c3c3c3c3c3c30000000000000000c0ffc0ffc0ffc0ff0000000000000000c0ccc0ccc0ccc0cc0000000000000000c0c0c0c0c0c0c0c00000000000000000c000c000c000c0000000000000000000
  | 8 => 0xeaaaeaaaeaaaeaaa0000000000000000e0e0e0e0e0e0e0e00000000000000000e0c0e0c0e0c0e0c00000000000000000cfcccfcccfcccfcc0000000000000000ccffccffccffccff0000000000000000cccccccccccccccc0000000000000000cccccccccc00cc000000000000000000ccccccccc0c0c0c00000000000000000
  | 9 => 0xeecceecceecccccc0000000000000000eeaaeeaaeeaaeeaa0000000000000000eeaaeeaacc00cc000000000000000000eeaacc00eeaacc000000000000000000ee88ee88cc00cc000000000000000000ee88cc00ee88cc000000000000000000eaeaeaeaeaeaeaea0000000000000000eac8eac8eac8eac80000000000000000
  | 10 => 0xf0fff0ff000000000000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0c0c0c0c00000000000000000f0f0c000f0f0c0000000000000000000f0c0f0c0f0c0f0c00000000000000000f000f000f000f0000000000000000000eeeeeeeeeeeeeeee0000000000000000eecceecceecceecc0000000000000000
  | 11 => 0xfafaf8f0fafaf8f00000000000000000faf8faf8faf8faf80000000000000000f3fff3fff3fff3ff0000000000000000f3f3f3f3f3f3f3f30000000000000000f3f0f3f0f3f0f3f00000000000000000f333f333f333f3330000000000000000f300f300f300f3000000000000000000f0fff0fff0fff0ff0000000000000000
  | 12 => 0xfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcfcf0fcf00000000000000000fcfcfcfcfc00fc000000000000000000fcfcfcfc000000000000000000000000fcf0fcf0fcf0fcf00000000000000000fcccfcccfcccfccc0000000000000000fcccfccc000000000000000000000000fc00fc00fc00fc000000000000000000
  | 13 => 0xff00ff00f000f0000000000000000000ff00ff00cc00cc000000000000000000ff00cc00ff00cc000000000000000000ff00c000ff00c0000000000000000000fefefefefefefefe0000000000000000fefefcfcaaaa00000000000000000000fe00fe00fe00fe000000000000000000fcfffcfffcfffcff0000000000000000
  | 14 => 0xffccffccffccffcc0000000000000000ffccffccffcccc000000000000000000ffccffccffc0ffc00000000000000000ffccffccfcccfccc0000000000000000ffccffccf0c0f0c00000000000000000ffc0ffc0ffc0ffc00000000000000000ff33ff33ff33ff330000000000000000ff00ff00ff00ff000000000000000000
  | 15 => 0xffffc000ffffc0000000000000000000ffffaa88ffff00000000000000000000ffff5577ffff55770000000000000000ffff0000ffff00000000000000000000fffcfffcfffcfffc0000000000000000fff0fff0fff0fff00000000000000000fff0fff0fcf0fcf00000000000000000fff0fff0ccc0ccc00000000000000000
  | 16 => 0xfffffcfcffff00000000000000000000fffffcccffff00000000000000000000fffff0ffffff00000000000000000000ffffccccffffcc000000000000000000ffffccccffffc0c00000000000000000ffffccc0ffffccc00000000000000000ffffcc00ffffcc000000000000000000ffffc0c0ffffc0c00000000000000000
  | 17 => 0xffffffffc000c0000000000000000000ffffffffaa88aa880000000000000000ffffffff557755770000000000000000ffffffff333333330000000000000000ffffffff0f000f000000000000000000ffffffff030303030000000000000000ffffffff00ff00ff0000000000000000ffffffff000000000000000000000000
  | 18 => 0xffffffffff00c0000000000000000000fffffffffcfcfcfc0000000000000000fffffffff0f0f0f00000000000000000fffffffff0f0c0000000000000000000ffffffffcccccccc0000000000000000ffffffffccc0ccc00000000000000000ffffffffcc00cc000000000000000000ffffffffc0c0c0c00000000000000000
  | 19 => 0xffffffffffffcc000000000000000000ffffffffffffc0c00000000000000000ffffffffffff00000000000000000000ffffffffff00ff000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8f1e3c3ffffffe0fe03f07f00ff01fc07fffffffc003ffe001fffe02f80dfffffff80067fc003cffc000ffffffffff0000007ffffff
  | 1 => 0x91224443fffffe1061c108303002040808000000020038010006023c7dfdfffffff83f80ff3ffcffc78f7e7fffffff07f01f9ff87ff
  | 2 => 0x204080800000006006003000c013e7cf8fffffffc3fc3fe1fe07fe74e9d1cffffff87987e43cc0f049932627ffffff08f0e3847819f
  | 3 => 0x3366888c00000071e7c730c0c3e64c99198000000e30f8c7181e7cc1830300000001c01f00e003c01122444600000030c303186061f
  | 4 => 0x50a143400000019019c0c80f300993266600000031c30718e1e182cd9b333ffffff9c79f1ce3c3cf99b3606000000038f3e39c00780
  | 5 => 0x5dbb43400000019e79f9c80f300bb7666600000033cf3f38e1e18172e5cdc00000067867e33c3cf02850e1e0000000c80ce07c07f80
  | 6 => 0xdfbf7f7fffffff9ff9ffcfff3ffbb77ffffffffff3cf3f3fffffff76edfdfffffffe79e7e73ffcffeeddbbb9ffffffcf3cfce79f9e0
  | 7 => 0xdfbf7f7fffffff9ff9ffcfff3febf7c00000000033ff3fe00000017c05f0000000067f80033fc0002952a5a6000000c8cce3646799f
  | 8 => 0x2000000000000001c00000000102044500000001800600c1c178000008000000000000000038007feffedbffffffffff1ffff8e61
  | 9 => 0x2000000000000001c0000000000000000000000000000000000000000000000000000000000000001001200000000000e00007180
  | 10 => 0x83022680000000c01f0060e3bc00400490000000000380001c67800800000000000000700000000001000000000000000e00000000
  | 11 => 0x90024000000000c600006300001200480000000018c0000c600002400900000000031800018c000048012000000000630000318000
  | 12 => 0x93200000000000c61f100000001220480000000018c0600c600002400900000000031800018c000048012000000000630000318000
  | 13 => 0x93226680000000c61f1063e3bc1264480000000018c3e20c6000024c890000000003187c418c000049900000000000630f88000000
  | 14 => 0x8f1e3c3ffffffe0fe03f07f00fe0408101800000003000c018007c00000000000000000000000000000000000000000000000000000
  | 15 => 0x204080800000006006003000c0040810100000000c00c0060018008100000000000180180000000048912221ffffff0830e08418180
  | 16 => 0xaf5ebcbffffffe6fe63f37f0cfe44891118000000c30c0c618187c89120200000001861818c003001122000000000030c3030000000
  | 17 => 0x93226680000000c61f1063e3bc102044400000001800600c1c100000008000000000000000038001932646600000038c3e31c6079f
  | 18 => 0x206080800000006007c03000c0040810100000000c00c00600180024c899a00000003187c418f8ef001001240000000000e0000719e
  | 19 => 0x2264888c0000006187c630c0c3e52e54dd0000000d8cfe26c7df78a5ca0200000001b19fc4c0030014a052400000003633001b18600
  | 20 => 0x40810300000001801800c00f00081020600000003003001801e000addabbb0000001b79fdcdbfbef9132456600000030c3e3186779f
  | 21 => 0x4f9e00000000018ff83f0000000993266600000031c30718e1e181326000000000063860e000000026009800000000c700006380000
  | 22 => 0x5cb973700000019e19f8cf0f3c1bb76eee7ffffff3cf3f39e7e78142850d00000006406703203cc067cf9f9fffffffc7fc1fe3ff87f
  | 23 => 0x4d9937300000018e7838c73f0c0997266f00000031c33f18e1e7fb7efdfdfffffffe7fe7ff3ffcffeeddbbb9ffffffcf3cfce79f9e0
  | 24 => 0x6cd9b3b0000001ee1e38f70fcc0c58b1718000003c33c0de19f87d8b1000000000078678180000003060c1c0000000f00f007807e00
  | 25 => 0x6eddbbbc000001ef9e3ef7cfcfeddbb6760000003df3c7dee1f981bb760e00000007be78fbc03f00376e0000000000f7cf1f0000000
  | 26 => 0x6fffbffc000001effffff7ffffedfb84800000003dffc7c0c6000183860f00000007807f03c03fc077efdfdffffffff7ff1ffbffe7f
  | 27 => 0x70e10300000001f01fc0c00f000e1c10100000003e03f806001801c1070200000007c01803e003003800e000000000f800007c00000
  | 28 => 0x72e50300000001f19fc6c00f000e1c38780000003e03f81f01fe03f7efdfcffffffff9ffe7fcfff03870e1e0000000f80fe07c07f80
  | 29 => 0x72e5cbcc000001f19fc6f8cff3ee5cb9100000003e33f8df181801cb970f00000007c67f1be03fc03972c5c6000000f8cfe37867e1f
  | 30 => 0x7efdfbfc000001ff9ffeffcfffef9f3e7e0000003fc3ff1fe1ff81f3e6cec0000007f87fe3dc3f303e7c4040000000ff0ffc1800600
  | 31 => 0x7f01fc00000001ffe000fff0000fe43f800000003ffc381ffe0003ff7ff6dffffffffff8ffffc730bf80fe00000000fff0007ff8000
  | 32 => 0x7f45fc00000001ffe606fff0000fe83f900000003ffcc01ffe1801fd07f200000007ff9803ffc3003f80fe00000000fff0007ff8000
  | 33 => 0x7fddfc00000001fffe3efff0000ff8bf800000003fffc0dffe0001fe7ff000000007ffe0ffffc0003fa2fe40000000fff3037ff8600
  | 34 => 0x7ffec0c0000001ffffff3800f01fffc8887fffffffffffe1060603fff8f0fffffffffffffc1fc03fbfff0000000000ffffff8000000
  | 35 => 0x7ffe0000000001ffffff0000000fffc0490000003fffffe001c67bfffff6dfffffffffffffffc730ffffbbb9ffffffffffffe79f9e0
  | 36 => 0x7ffe888c000001ffffff30c0c3efffd0100000003fffffe6001801fffa0200000007fffffcc003003fff0000000000ffffff8000000
  | 37 => 0x7fffc000000001fffffff800000ffff7778000003ffffffef9f9fdfffcccc0000007ffffff1c3c303fff9800000000ffffffe380000
  | 38 => 0x7ffffc80000001fffffffff0c00fffff800000003ffffffffe0001fffff000000007ffffffffc0003fffe1e0000000fffffffc07f80
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x38e1c607a01f03d00f6000000000640100015c60010a50000000000b80180022fc00203980000000000fff0000007ffbfef
  | 1 => 0x400200104100082020000000000800400208200104040000000000e3af181e807d3fd0bd800000001c73e703d00f8df83ff
  | 2 => 0x810408200240100050800000000f1c78c2fc23e17e05ec00000001000800410400208080000000002411200870818438118
  | 3 => 0xc9244830e343105053800000001924c9061c68630e0e7000000003041820c10d006081c200000000449224105121882829c
  | 4 => 0x1420a009849a04c2c20000000002041001101140881800000000003249920c38d0c61c1ce000000006493041871a18c10394
  | 5 => 0x1420a009849a04c2c2000000000284100130934088180000000000508280261268130b08000000000a107044c24d02e16384
  | 6 => 0x14a2a4098e9a34c7c23000000002841c91309340b8f8e3000000005082f1a6126813ff0b580000000a105004c24d02616100
  | 7 => 0x17aebc69fe9bf4ffc2f600000002f5c0013fd37e001004000000005e02f027f84013fd08400000000bd75e34ff4dfa7fe17b
  | 8 => 0xfffffffdc30e28b84be05c2e709fffffffb575ad95955e6acbcb7bfffffff48a24923022c1183821000000010a2849a18a0650c0c21
  | 9 => 0xfffffffdeba000bcebf30008021fffffffbd21ed179c680bcece33fffffff7a03d02f3840179d0847ffffffee187145c25f02e17384
  | 10 => 0xfffffffdebaf6cbcebf35e7e7bdfffffffbd75ed979d7e6bcfcf7bfffffff7aebda2f3afcd79f9ce7ffffffef5d2145e75f98805294
  | 11 => 0xfffffffde98f6cbce3505e7679dfffffffbd21ed179c680bcece33fffffff7a23d92f3844179d8a57ffffffef407a05e70802f3a108
  | 12 => 0xfffffffdeba000bcebf30008021fffffffbd75e8179d7e6bcf8463fffffff7a6bda2f38d4d79d9ce7ffffffef4d7b25e71a9af3b15a
  | 13 => 0xfffffffdebaf6cbcebf35e7e7bdfffffffbd75ed179d7e6bcfce73fffffff7aebd92f3afcd79f8ad7ffffffef5d2145e75f98805294
  | 14 => 0xfffffffe3cf1f747b41fa3d38f7fffffffc79e3ee8f683f47a71effffffff8d346dd1c50728e0e31ffffffff020818a00a005001c00
  | 15 => 0xfffffffeb5d5bf67165cb383dcffffffffd0a2872c02c816007a13fffffffa1440c5805902800e007fffffff3a69dbabaa8e55d1d63
  | 16 => 0xfffffffebdf5ff67b65fb3d3dfffffffffd7bebfecf6cbf67a7bfffffffffaf7d0e59ed97ec00f4a7fffffff5ef8dbb3db2fd1c1c73
  | 17 => 0xffffffffefbf7dfcfff3fe7ffbdfffffffe6db36f9e3979cf1f18ffffffffcdb66df3c72f39e3e31ffffffff7efbffbbfbafddf9fff
  | 18 => 0xffffffffefb439fcfff3b00bd29ffffffffda3ef3f9ee81fcefe33fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 19 => 0xfffffffffffffffffffffffffffffffffffdf7efbf9ffe7fcfff7bffffffffbed0e7f3ffcec02f4a7ffffffff68fbcfe7ba07f3bf8c
  | 20 => 0xffffffff36d9b7cf1cbce78f8c7fffffffe0c3063903941c81f003fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 21 => 0xffffffff3ee001cfbcbf0008021fffffffe6db36f9e3979cf1f18ffffffffcdb46df3c72f28e2e31ffffffff9a0cd8e78a0073c3c00
  | 22 => 0xffffffff76dbb7df5dbcefafac7fffffffe8c3463b0bb41d85f403fffffffd1868c7617683b0be807fffffff9f7cfbe7de5ff3efc7b
  | 23 => 0xffffffffffdffffffffcfffffdfffffffffffffffffffffffffffffffffffdfbefdf7ff6ffbffebdffffffffbb6ddbefaede77d7d63
  | 24 => 0xffffffffb7ddbfef1efcf78fdcfffffffff7ffbffdf7dffefbfbfffffffffeff8007befbfc0020087fffffffc38e1cf40f707a07e84
  | 25 => 0xffffffffbffdffefbefff7dfdffffffffff7ffb7fdf7dffef1fbdffffffffefff0e7befbffd03f4a7fffffffdff000f7df7f8004010
  | 26 => 0xfffffffffffffffffffffffffffffffffffffde83fffffebcf8463ffffffff1c78e7e17f83f0bfc27fffffffdffefff7df7ffbefeff
  | 27 => 0xffffffffc71831f85fe0e40f801ffffffff8e2873f0bfc16017a13ffffffff1478e7e15d03f09fc27fffffffe20f18fc2a807e13d00
  | 28 => 0xfffffffffff9b7ffffffe78f8e7ffffffffefbf7ffebff9ff5ff9fffffffff1c78e7e17f83f0bfc27fffffffe38f1cfc2ff07e17f84
  | 29 => 0xffffffffffffffffffffffffffffffffffffffff3ffffffffffe73fffffffffffefffffffffebffbfffffffffffefffffffffbefeff
  | 30 => 0xfffffffffffffffffffffffffffffffffffefbf7ffebff9ff5ff9fffffffffdf76fffd7ff3de3f73fffffffffbeadfffaffe59c5ee7
  | 31 => 0xfffffffffc1ff1fff500fff7a11fffffffff77f83ffd7e7fff8463fffffffff17f4fffd433ffd694fffffffffc0fe0fff0807ffa108
  | 32 => 0xfffffffffdfff7fff75ffff7af7fffffffffbbfffffeeb9ffeffbffffffffff47fe7ffdd03ffdfc67ffffffffe6ffbfffa8e7ffbd6b
  | 33 => 0xffffffffffffc1fffffffffc231ffffffffffff83fffffffff8463fffffffffbff07fff6fffff08c7ffffffffefffcfffbaffffbf9c
  | 34 => 0xffffffffffe609ffffff1828729ffffffffffc403fffffe1050443ffffffffff871ffffffc0f603dfffffffffff000ffffff8004010
  | 35 => 0xfffffffffff031ffffffa00b821ffffffffffdedbfffffebcfcf7bffffffffffc24ffffffe862618fffffffffff500ffffffa616110
  | 36 => 0xfffffffffff5ffffffffb3dbdffffffffffffeb7fffffff6717bdfffffffffffd0e7fffffec02f4a7ffffffffff8dbffffffd1c5c73
  | 37 => 0xfffffffffffe31fffffffc2fa21fffffffffffbffffffffefbfbffffffffffffe6dfffffff9e3e39fffffffffffcd8fffffff3c7c10
  | 38 => 0xfffffffffffff9fffffffffff39ffffffffffffefffffffffff5efffffffffffff07fffffffff08c7fffffffffff1cfffffffe17f94
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x873924224564228254706a3922467393224477564d2e48881452a481564f3648881462a4564227264705f4236477564c344703932224815642294888156484815650364885650314
  | 4, 0 => 0x885642312458877564e2e577563e342c577563e332e5705642342e58856422e2a5888456503758769564237570673937325564227252457056423222588817746375775642342c5775642332e5805642352457064392c225918156503757c56422a285918156422a5706d56423659b8156503759b8156422a5877056422b58177564d375815642332a58767393724588564a422a5875642242259156422c2a5888256503758177563e3659177564c375
  | 4, 1 => 0x7c77563e36581564236235885642302457c564b422a5888156512a58177564236588815650375706a6739375998156422a57c5642342a57c64392422567564232245705642362e58856422a265888156392a5888177564759b705f4237588817756495887c60392a59156422a255887c63392a5887c60392b587703937225888156502a581564236245817656423758156422a275
  | 5, 0 => 0x9a705642372d6917f7056423768570585642376876756423724688775642372e688817067393760081705642365918177563e376887c7b603937600917c56422a587706742393769b8177563e3767c56423e2a2768f7c77563e37688835642372469b7c77563e3767c706456422b690817056423768d7c7056422a6888177564e3768177563e373369181775642376887c77553e376807056423735681705642373469b8177564237688815642372a688817756383767c676439372469177563e372c6887c7055422a6887c56422a0d6
  | 5, 1 => 0x7c7756423734688705642372f6888256423724688817c56422a6887d7056422a67c70643937226917c706739376888177563937670675642373269481705642376888156423e2a67e7c7056422a6887c70673c3768770605642376887c77603937670676439372c6887c776339376997c56423e2a688837556423768f81705642376877c7067393768877563e372e69780705642376887c563e392a68170564237366917c5642372a687706b564237688815642371368881705542376887056423731691807056423769282705642376
  | 5, 2 => 0x8a7c706739376887c7763383767056422a272569a80564237246887c6e56422a68177564237336817056423e3668670625642376887c564237146917c56423e2a600888156422a591775642372c6887c705e42216887c6056422a6887c6356422a6907c77563e376887c6056422b687705642372269181564237246907c7056422a67c77563e373469b81564237246877b7056423769a706c5642376888077563e376008770673937588817756513768870564237306887f77563e376917c56423713688807056422a68770564237076
  | 5, 3 => 0x91705642372e688845642372469b705642372e6887c7067392a68856423e2a256705642371e1d6887c563e371c6887c7067392b6
  | 6, 0 => 0x887c72564237187887c77563e3937788827056423f37700907c705637186007c7053423700600917c77563e3767c705642371f1e7887c705642392a7887c7767563e377938881705642377008881705637186887c705b56423777c7067644239377887c70564237047887c706756422a7887c70564237107887c70584239377887c706756422b78a7c7067564237791817056423e377887c7a5642371379b817056423e3778f7c7056423e377888170565242377917c70564237117888170635642377938880705642377888170565442377008880705637186887c70655642377927c7056423f377887c70534237187
  | 6, 1 => 0x887c773e37116887c70673937077917c705652423777c705857564237700887c705537186917c70635642377887c70564237087887c7056422a187888070564237037887c7b60564237700887c70422a116887c7056423b377007c725642370068b7c705642370d7887c70604239377887c70564237057887c7063423937793887c70673937788817756423e37795887c77563e37795887c7056422a7887c7056423d37700887c371811036887c70564237167988880705642377887c77563e371f7887c70564237067887c70564237177887c70676039377917c70564238377887c70675c42377008882705642376
  | 6, 2 => 0x7c7056422a006887c705c4237127007c70371811006009a80705642376907c705642370378881705642371f793887c70534237700887c705337186887c705642370b700887c56423e2a6887c7b70673937700917c705637186887c705642370f7008880564237036007c56371803006888077705642377887c77563e3711700887c56423b376887c7a524237187007c7056422a276008870564237026008870564237016888170564239377887c7062563e377887c7056422a117887c705642371577c7064605642377009181705642376887c77563e3718700887c7042370f6888170675642377009b81705642376
  | 6, 3 => 0x7c7b70645642377887c70673937037008881775642376887c705642371b788817056423718798887c564237137887c71564237137008881704237116887c77605642377887c77563e38377887c77635642377887c70564237197887c7056422a217007c70676439376007c7a5242370067c706261564237700907c564237036907c7770564237700887c7756371f6887c70564237097887c787056423770088815642370360088847056423769588817056423777c7064564237077007c77563e3700698887c70673937788807056423e377887c70665642377887f7056423e377888070564237187888470564241377
  | 6, 4 => 0x887c7042370e688837056424037700888177563e37600817056423700600887c554237036887c7067563f377887c77705542377887c775642370d78880706c5642377887c7763563e3778e887c7056422a7887c70634238377008b7c704237116917c7056423937700887c673937036008883705642376887c7770673937791887c77563e377917c70675642377887c75564240377887c7a6f5642377887c70554237037887c74705642377887c776e5642377888170564237117008070564237006907c7056423e37793887c72564237700887c725637186907c70564237187887c73705642377917c7756423e377
  | 6, 5 => 0x887c70595642377007c42371103006887c705e56422a7887c70685642377887c70635242377887c56423e37137887c7056444237793887c7a524237700887c7a5237186887c705d5642377887c79705642377887c7056423a37700917c564237036887c7056422a207887c7055423e37793887c77563e377887c70675640377887c705642370e78a7c70564237077887c70554237187887c705a564237788817056423837796887c70673937793887c7056422a700887c70562a186887c7a605642377887c705c5242377887c705642370a7887c70673e39377008770675642376917c705642371f7887c70673937187
  | 6, 6 => 0x917c77564237600887c703937076007c70673937006917c70564237187918881705642377887c705642371a700887c70564220600917c704237116
  | 7, 0 => 0x887c56423e3703795887c7056423e378007c705642393700700887c5642371803795887c70564237188887c77705642371880000887c4237110360095887c70423711700887c70564237077007c706756423700700887c7770423711700887c705642370d793887c70565242378887c7a7067564237800887c70565237187887c7056423711038887c7056423e371f88c887c705642371880095887c56423703795887c77705642378887c705642371803800887c7042371103700887c706e5642377887c7056423e393780000907c70564237696887c7067564237800887c705c563718700887c70564240377887c705642393718800917c7056423e37798887c7056423711800008881705642376
  | 7, 1 => 0x7c705642371100700887c705642371f700887c71705637187007c7056423e37007007c705642371800700007c70423711006887c7a70564237188887c706760564237800887c7a7042371170000887c7053423760000917c70564237600887c7056371813700007c5642370300600887c58564237037007c777056423700700887c70564342377887c7056423e3711895887c7a705642378887c7056423718128887c705642371811800887c7756423e37700887c70625642377887c7056423e3718800887c70423e371170000887c705542376007c70564237030070093887c70563718700887c7042371811700887c56423711037887c77705642371180000887c70673937600887c70564237137
  | 7, 2 => 0x887c7056422a60093887c7042371170000887c70371811698887c7067564237800887c706742393770088817056423e3770093887c5642370370000887c56371803693887c777056423780095887c705637187887c705652423e37800887c77705637187887c706356423e378887c7b70675642378887c705652423718891887c7056423e378008c887c70563718793887c705642370380089887c56423703700887c7056371803700887c565242370370000887c725642376007c7a70564237007887c7067564237078887c705c56423718800887c704237110c793887c7056423937800887c70563937187887c7056423e3837893887c7067564237800887c706756371870098887c705637187
  | 7, 3 => 0x98887c70423711700887c56423937037887c777056423937800887c7056423f37700887c6756423703795887c70675642378887c777067564237800887c705642413770000888070564237600007c7056371800600887c5643423703700887c705642370c700887c705c564237793887c7a70564237800887c7a705637187887c705642393703800887c706f5642377887c7056423718138887c70675642370380000887c7a5242376007c705652423700700887c7056371812793887c7056423711800887c7056371811700887c704237110d7007c70676456423770000887c77563e37693887c7056423e37800887c70563e3718700887c7058564237798887c7056423937893887c70564237188
  | 7, 4 => 0x887c706756423e37895887c70564237038887c706756423718800887c7060564237700887c7063564237700887c7067423711798887c70564237188887c7170564237188
  | 8, 0 => 0x887c70565242377007c70564237006887c7a705642377887c70564237117887c7056423e377887c7056423718700887c70423711600887c56423703695887c705642377887c77705642377887c70564237037887c70564239377887c7067564237798887c70564237793887c70564237700887c705637186
  | 9, 0 => 0x887c705642376
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xf0306d7bd530bae8b19308c1af8aabb3a363680ea0f1d7689c7e98529ab8a62095d55e3195d0f8fa85446ad33f9a2fb0385772f52d9f354c1eb77bfe077ebd4a
  | 4, 0 => 0xfcd39f6afc3cdb7cf47417fcf3d123d2e9efacd7e4f2e4dfe2f36747de6e63d0ddc44ff0dd278d5bd9e8901fd4d6ed0cd3103af5cc61a660cc53929acb36bee0bd0a5806bc14f599b48d71c2b362a433b3569258aeda012ead1b4c87aba2aad4a56b72699b2ca98c9956e7888e32b3b586b5945c85e84b8c8309648d7dece0ba77edd5aa753ca2ec73fcdf106c758abf674a5bea64e6710962f730435d5a77b65a7b90b7504e8c9e4ec7cf6349e5c29b47f6887547e2a15945f13c4f45f0db0a43edb9c837858b9032a97e8e21831d141d0bc88a1c7d5c3e157caed4156d8e6b140829c20d80b8b505960bab
  | 5, 0 => 0xa566177ea232f69e9abc202d9a99ad749829c44596d36f2b95bd217c94921cbd91c1cc189039954d8b8bdaea8975b83a8702e4977e203ef87ccbfbe57ba32a727b951c7b77b2cb8a75f1d351727d78a36d5c68e068ba33a36788554866420e34625651755d792e3359f0753e5755adc84c8230284b1d92c149d1ef944895a0eb46a88491466c9b2e45d81b24425809e3402c5fcd3f77df733c12ab5038aeff52378e803c3735880e35c0c28034ba17c133456322333e6cbd299ee2d2240cfe76213dae341704a59016ee507715fbaadc124f7b0d10212b7c0d4324420d396baa0d32f73a0c2c43eb0733ec2a071f12ef06c3eb2e0639ec6404845a6a031c691e
  | 5, 1 => 0xfe3e8192fbf09957fa499a01f77a09b5f70bddc4f335bd9cf26964d7f1c69921ef6e7790ee2212adece47e83ebe3cd5ceb5e03aae9c1a737e6ae4035e53e612ae5183b86e1d11cf3e0f04605ddac188eda51a820d9d9b31bd8a2d3b1d7c599aad4264287d2678de0d099b906cf06cfd2cdf3eb54cca4d175c03a0a9ebe172c37b44da1a5b3b30171b22e36fab15ef708b0e84d3fad9aefd1ab8ed7cda867bc3c
  | 6, 0 => 0x63049af162a8c9cd60d031696044edd05f96940b5ef37f995e6bd0465e1fff185dfc11545cdac1955a45d11959c715e1586e5b3556cb993955f9836554d60a0e54c2a3fb53da0d8953ca650d53115bcc4a5291f449eefef14866f3ad43d3e36041a43dbb416d66fc3ecbe3073dbae4ef38614c893691dc7835179f88316359142f37189a2e8098572ca7eb1d2a190973295502442801e607269d053425c1ce7f258514e6255dddfa241013c7205c41ba1f78e5241d29873f1cc64b0e1a14a57b197edae61712da7a14bab8e911dc86d210a8febb0de79f410c6bf43d0a8aef60093876ce08ae3d9007eedba107ace2c606a1116e052adfe60218572e001dbfa9
  | 6, 1 => 0xa9f22d42a9e7433ca92ed028a677196aa61dd4d6a56d3df8a2c5c88ba243a6d7a2183d3ea10d8e89a0e15dd4a056f4b29f1407989d6b24159a279f1c999eaf6a99667538974559f596d1d2179627763e944e3361935d7f8c9297d23e925067b2921fdee090160b8b8d8f6fa38d7b29258a635a1e8a15d4bf88aed27d87bf35e5875741b384fa690d845e8b92828b06438174095980ac72e27f5dc8cd7e0ffe9a7c3012557adec19f7a7b182f7a5555d0768b1e1c75ee7d337578644773cd61f073b428df71b981c070f05c8170b7625e70abd339704060a66dbfa43d6b2251fd6af55f0769481e2567d8619c6740f1ed66dec8f065db902e64c420cc634c0a5c
  | 6, 2 => 0xf839d3d8f3abf757f330d903f1bc20f8f18def1ef1442962f0cf78f2f03065a5eee29b72ee33d1baecfadc79eb366c73e9a2c195e8628ecae670abc2e61ed214e58fac81e5256ed9e423325be1a4551ae0b11bfae04c9a6fe022f78edd60083cdc123e09db2ad9ccdade6e1cda15b671d9665b0dd8ff42cad6f1b4ebd49a0465d475e0ebd3cc81c8d1bca3fecf551771cee3ffd0cd4dd87bccc2e48dcb5af341cb533895c96f31aac7f18e81c74f9a2dc5e76d13c404e646c1d9af1bc0461bb9bfb893d8bceb72a3bb0962d5b8d39af5b7d6daf4b6f193f1b5d7be42b39c8dcdb2f334c5b1e61518b0f3212aae7721bead29578bac26ca82aa8f9175aa0fa716
  | 6, 3 => 0xff741231fe333f9afdd14700fc6316dffc2a7e89fafc3186f96fa518f888e8e0
  | 7, 0 => 0x714c9c526fff59976f802e8a6943930b64773c63609d0e645f7125c95dad8de25b96f7ca5a4e816c5693d8a25277a5cc51b6e7194fcc44234f95cbd64f47d5b04ce1b05f4ba3b8a549c90f43481559b7431d4bc242947e27400c50703c3222713bd516dd39c47b3a387241dd3765cbc93555046d3333e92a2ecac6282eb6289e2d4bfb262c3ee34c2c190bca287fa47e27728ca4265e893b24a5767f23985ea5237f80f3231d885922845b3c227ab9b21eed1d761e1771bf1d9f53431d62988e1a9aee7c16b5290314b2375a12911c17108d389f0cb30aa00abc543e07ae1fd706578c45056f38e7051320710327e35d02e1c92f012f6d87010ac4f5004e9699
  | 7, 1 => 0xf05b3707f02173e5ee0058a2eae60f57e725f074e618d89ae504d531e4c8e0f5e2df9440e2697b54e256bea3e226a750e151a343deb12eeddd6364bad82f0806d5e404d7d48566dbcf338495cb211e44c8e456edc7bb4e34c75562dbc60798a8c46fc9f0c2b7656ec10f8ab3bf4c5994bdfe8f61bcbd5b30bbd7346dba8002ecb850c0dbb6a5d4edb5580abab2dbb0fcb0d88737aaea2b7ea7bfada2a671e36fa59e925fa564cb95a4796afaa450c82ca29cb92a9fc759889fad14529618fa2394a767f48fcd41c38f3fc07f8e7f77908cecbf088967da5d88a8686487f50b268720e180841bb78e8221d25380d408207a3b160979264ee277d884af7227a3f7
  | 7, 2 => 0xfeb29c66fcbfcb7bf9e645bef93803aff8012445f60c17bff4356506f18def99
  | 8, 0 => 0xf9ddd615bea7fe26b9a1e78ca2461b7a9a3d12339570bb8b91968d8c82b0664181a34e67808f4afe6abdfa625d128af2541707814e6626c914b0c4af1362fa7c
  | 9, 0 => 0xefa17d4e
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xfcf8646feb293bf9e82dfdb2e651e328e486a484de3b4fafc78db0e6c6926db0bff21fd1bc822788baad234eb0c193779ea3b057656cc3ab558a509e4d795e804979fdb448a6e7f13735880e3340a07d04940c41
  | 5, 0 => 0x52aa387b52171dea51375d5f506bd67e4ff594ad4d8c985e4ac6cf2e4a5e6a6245e6c05445d42a514591266e3fb30cd03f4273423c9811ff3c69a81c3bd516dd3b780bcd3b42fbd63731812434e0298733f9abaf325f0a9532137998316678b8316359142fafe8a02f5ea9f42f132dcf2ecac6282dfcaf732cf976e62c6060c828eacfae2877bdfb282ff7b926f11ec82688e593245c280323f25cd522bd8d03221e463d1fdc63ed1ec83f4f1e94809a1dca1bbb1d483cce14f54dc8149c42c213dbd44611b887d711a6616311a50d0d10b947ff101213690e4164ac0e061f640bc003900b7b44790992e8f606d3c52506d0d61e06578c4500d8f2c8004e9699
  | 5, 1 => 0xa09a22349fe6ab279f714e0c9ec032039c2232e49bffb47c9b52d3e09a6be78b9a14f3a89967a1cf97cc3e3a97aaea5195d72f9b95427d1993e150ee92aeea259165465290a93b078c4b24bc8b67461e8967da5d882221488808903b87fd0226870d713183e447817e071b3c7da4d8e27c6b1fed7c457cd7795d3b3f77ad365076bee9f374526e11728db4c971f6302371de13b571049063702506e16eeef4866d96b66a6d2a9b5b6bc2c5bd6a5db41f6a21164f669d85c065c7f17965253a7a634c0a5c61d05f585ff18dbc5f9e40605e41db3b5e0d88005e04e1435d53636a5b5673ab5a4e816c59361f385693d8a2568a83495603713353f0339b537a639d
  | 5, 2 => 0xfa90c30df98a2d92f5954601f0b12994f05a35b1efea8fa4efea6558efa17d4eeb87bf22eb2f753bea4dcb48e7261688e532df29e2df9440e2857fd9e1e6825ae1e47b7edfcc82d6dfaa1ccedcfac3ccdc08ed3edbce378fda4392a3da1bd3e3da102977d870f61bd6fc2ab0d5ed5dd6d59b73ecd4257027d32aa94dd2c57259cf000418cce27992ccd29664cc1f14aacb29b623cb211e44c9070351c82355bec74e05d9c6eb94abc4628f5fc345a4ebc10f8ab3bf2d90fabc7b7d49bc0343ddb9073648b850c0dbb73cebfab6ec4236b158b2afb0452eb6ae91ae65ae906d4ba7440b8fa63f28eba54d34e6a51a29afa46d336ea4644660a38a6d53a2c77231
  | 5, 3 => 0xff741231fe15d02cfde8ea96fbcae13bfb7f2aa0faa98869
  | 6, 0 => 0xe1447a00df085500d17c8240d08f77d0d02cc850cf31f980cee2efb0cbfdcba0c0931250bcc8f4f0bb3f5530b9b59750b7dd60a0b558fbd0b51dc8a0b2288200b094acd0aed0c8b0adb97b50a42268a0a00836b09b71c150980a0be0911dc9c08f9469c08f45c5708dd702008c5956e08587e9d07f97d3707d498bb07905e290743d0f80722d28406ee4d2a06d3c52506578c4505d5811b05b033bc05a0eefa059556ad0518c42f0510e6b904ea165104d2bb5304c46c69048457710458fe4c044729d30411197802dd7cdc02a14e4902787eae02497a6d01b7875001a261c20160482b0141b993012f6d87010ba58b00bb50bc00b2c00f0036eb79002e00bb
  | 6, 1 => 0x20ea595c20cc8484209442e020538ade1ff5cf371fd954e61f4ec39d1f1b426c1f1388491eb6bffc1eb0d1d31e141f1d1d9d03141d93519a1d483cce1cbe20081c89ad701c6b825d1c40ce4f1c01d9f31b69ab761b2570e41a5fc4451a55a80d1a314e501a0d1d3a19ddf2541913aa2518b0d99317a44cc117876835177492df17295bb517156a5616d1704b16b1998a16afabd61676dbe61628730615c7c1551583317e14bf4fea14b0c4af1475023e1442f297143182cf141216fc1381af711362fa7c1350105d11b887d711517a88113fdd13110970471093e50c104e4308100f7a280fe19c5c0f9a0ca10f9409200f023c480ec8c9fe0e8bbc980e50023d
  | 6, 2 => 0x34e25ef634cbdeff347ddd00347c6b083445ef7a34036f4233c8c9a0336d3def3254b0b13201f8bf3161652c30cfc63a30c785d22feeed762fcae5172f96a8772f30f8b32f112bb82f07d6352ec9d48f2eb6289e2e71b8c52df7cabc2dedb7a12d7fdc0d2c48308d2c102c872bd08cf82bbc8ed12b9ed0132b8a32892b78e6662b66d3a62b5cea9b2a64a20b2982b55c28afdc83284245792833113e28129c8a27acc3952721ad532637f8e126162249255bb80424ff98272490b5af24875444245fcfd323f25cd523a5f8c0237f80f323726b4f22b97e5f227ab9b2227990fd223637a82208dd1a21e47a5221cedc2721a987f42179806a2155521f21494829
  | 6, 3 => 0x4672783946479daa46116fa445cc6db74580d51f456e7465452ebb5244a97e584474e55e43c8864143baba6c43a897e2438eec9e433961f142ca387642984a3a42947e27428f3cb8423c1beb42138a0241eb97be41e7bb2341b09520418d29db4186bbbd4111c82940e16da840d31a553ff155ad3fad0a693f7933923f75ffd03f6888123f3ccbf03eebb24e3ed83b4e3ed514c13e52c1fa3db1acba3d728ab13d09de413c9811ff3c6c1cbf3c0c78893b51cf553b3cd09f3b2a6fdf3b28b5873afd76063aec8ae43a96e1603a202f043a0b6e9e39e8841b39cadabe38cbc7e038aead9d38a920c83893fb54388687c937ff4b3237cec69e36eb75933683f8e8
  | 6, 4 => 0x54315dc65417078153e490ef539be4a65368449b5347d82852cd213a52a3eccd529ef111528b25d4525fc9b6523fdce4523ef9dc522751d851b4f1d3512f22e350dabdd050d831255050a1e44fece78d4fbdc12e4f7147c24f4884fd4f47d5b04f47a8424e7ad9014e6626c94e597bbe4e375ff44e3206964e2dd50f4e21a80e4d0c970b4cdbcc074c9b1a314c4139ad4c385b594c2798c84c1cb2944c1bdf9b4c1932a34bc2426d4bbeb15c4bbb3c494b8a792a4b7f6e694b5fa9ce4b4f2b4d4ab9ba2c4aaa6a5c4a9ee4464a2dfab14a0e576249b2b9a649a8695c49601099493f8f51493e8e8b4803610847908d3d477db91447551e7346cfa1b446abae91
  | 6, 5 => 0x6abdfa626a8834a069a75db268440def679fe0ba664af62d660976af654d85fc65384d8e651c35c064e2e62c648ada33643ea40d64125802633ab3c2630d90c163028c1062ec55c062d837976290cac8626bf73c61a2a6f86159eb5e60e45e3e60dae5f96019361b6000264c5f7949695f4c84e45f3e88a55f1340145f01f0475ee43e085e8665645e576f0d5e42f1575e27e2515de2cf1f5d22ef5d5d128af25d0e656d5d0644675cdeb4cb5c4fb9535c457d825c09dc255bf038915b91dc1a5a7039215a5056645a4e816c59590b4a5923835858f0f87f581c944b57bde77f57b875be57228b575693d8a2562e4625554e469e55299dee5463d44f543ed670
  | 6, 6 => 0x808f4afe80524d3b803121627f0620ec7ec322287e8260917e44bb5a7e25e6c67e1d04eb7c67edec7ba320037b6b13ad7ad303997a6fad297a6dc1cc79ef832879984312795f3aea790c773678dc555c77bbbee0779cede7778ae48b7734b042763b1140760e37807601675375bcb32975101da674ee9bba74e1655974b18e9774151b5773e2451d73c899e9735546e27335b9337319108771d618de71c7a93271b824f371aeaf9271a5e90471756e7e70e5eac670adb3f070623e606fff59976fb0535e6f5d9d376f5bea4b6f4d635c6f48ffad6e11b9c16decbc216d9436b36d2cc3876ce6ec666cd363826c80aa766c0226816b88f9c06afe0f5a6acd1678
  | 6, 7 => 0x93290fee92bad39c92a8aa3992602dab9212967492128a609212112791ceb17191968d8c9183a36d9164b426913c644990a42bc6908d4d7f8fdaacbf8f6cd8948f4ebe348f4cef518f197f3d8f108d948e4723918da91a848d5ac9078d3b72178cd8480c8ca89b718c1ae9a28c00885b8bd380cb8b9b28348b660b6d8b5bbe7a8b021d668ab5a6af89bece408967da5d88123a0887f2b8d187dd544e87ca67478784f4cb876c1b1d8727ef6787208c35863be4488626bac385fd0dbf84d4a47e84c60f9584ac6c6684a9e9cc849995258414712683b022d18382fcca8351229c8327553682b06641829fa4c382512b1982497db28203586981a34e6781736998
  | 6, 8 => 0xa4a33323a4169e29a3f9d106a38ba29fa345ed5aa33f7a24a2aab4ada29c1613a2461b7aa1bcb35fa19b9c67a12267c4a0f9aeb4a0ef6bcba0a98027a09d81efa04aa1109fc524519f84d15a9f55fddd9f4791109ea3e7fb9e688ec99e38fa119e18a21c9dbf248a9d681eac9bbd51c19bb3bdb39ba8f3169ba0cef89b4118e19b03fc7c9af5618d9ae1587b9a99c0589a4396f89a3d123399afa07d99af313c99795f5898e3098098595d5e98238d41980eefb797e1eda197d77d55978fb2819785e1c5974c263e968bee5e968198249584326c9570bb8b95231b6794edc244948d5284945d9ecd93cb38fb93c648e693ae00f093901117937069ac934d9e22
  | 6, 9 => 0xb524cac6b4e5bb2eb41c0b34b3f09a7db3e34b42b3829b06b22c14a5b213c830b1da22a7b09eb758b09230a6b08573ebb056241db0452eb6b02beba9b01bb99ab0027465afea2676afdb8f1caf06b80eaec2052bae1ab203ade770e5adca4fe0adca302eadac9122ad52f7a7ad418245acdffe7eacb7cdfcaca54bd5abed4540abb4dca6ab1f221aaaea2b7eaa40d24da9eb3917a9a4ab2fa95924a1a9462481a9418f64a8b343cba86d0c6ea856e0fca84c9c83a7fa33dca7d45f06a7afbaafa797f72da73e1758a72172d4a6fd128ea6b646d8a6a1104fa6710e2ba656bedda63f28eba633c103a62969afa5ffd31ba565ea4ba54d34e6a52dddf6a4dced4d
  | 6, 10 => 0xc72cae5ac6e23ebec6c12f93c6ac33f4c69f3ab6c665b04dc62774b9c594f331c4b5904fc4803f25c464b72ac3f958cdc3beaca8c3a74885c3720590c300e752c2bc1813c28d19a2c26b978ac1ec993bc0e80a62c0cc9741c0a181b1c0885cafc05eadadc01f2acebfec9fbbbfe42830bf89a9a0bf24023cbed5b13ebec40b9fbea7fe26be951407be43083abe3e8ee0be0265bbbde3949ebd8fc4a0bd6661bfbd4ec453bd29dfcabd0684b6bcf5ee48bcbd5b30bc8ea691bc1fb084bb035af1b9d7ee09b9ca381fb9a1e78cb991651bb9906261b9132ae7b8fc2a71b8dbe971b8b91abfb8a108a6b8a09cc9b85bf7ebb828ef7bb7449e73b6a0ec8eb558821d
  | 6, 11 => 0xd84e8665d839ec06d7700a0cd73a3df7d72eb747d6e267d0d69f6d24d68c59add63a014bd6392aa2d5cafa44d59f2d56d576a15fd57017ced56afe80d497711dd483a852d44fa7bcd3b684a9d3acc00ed2f9d9a0d2b80ec2d258d315d1c0c716d1b45d21d1b055b6d18d34b0d0d2c324d0ceb8bcd057f683d0375542cfed1849cfd5e799cf9f8124cf82ca89cf3b72c2cef6e9f0ce87d789ce8081b0cda79629cda363e3cd92ad64cd89f3e5cd7b3b52cd747498cc26ad62cb4be37acab5fa20ca4f00d7ca2fed42c9fab16cc9f5d57dc9e893c2c9ba3ab6c9a1bb8cc951aa44c91e15b4c8eff8aac8912337c8748d36c8488ffcc7f5282fc7bf8f10c78e962e
  | 6, 12 => 0xeb0cc083eae60f57ead2948dea51983eea0252cde9b5abb5e981d2fde8f45a9be895a9bbe86f8abfe82c83d8e829c121e7de4535e7ba1942e781a652e774b270e754ff16e7503a85e74efb12e7489c01e73a8477e733a6e4e704ba7ee68b018de608a5dee55ba94de48f92a2e472da30e35a0d49e26cca0ce268ddb6e226a750e2140423e1a10083e19ceae0e15fe9bae151a343e0c30925e0b6c351e023dbfddfd53beedf7dc053df6773e4defab13bde6bba46de5df72ede25ad2ede2010ffdd2167b0dd161f0cdc892d53dc22729cdc092f2fdbb24489db953b2ddb56afd9db08e546daae83f2da6a61bbda1ad529d9626edfd95e584fd95820b0d94cc558
  | 6, 13 => 0xf88fbab8f861c5dff83596f8f8012445f7c9c911f72bb60af6dfd88ff6d8e801f646074bf641796ef60c0d9af5eae1c9f5b3a886f554955df4d52e30f49eeaebf4863e36f414de7bf3a8ed96f3215f58f2e0daabf27f4c14f27a20e0f22fef38f223c2edf1ffcf8ef1f8ffbcf1f1b833f1943f3cf16b5e46f150c42ef0e7c719f043ac54efd0f0e0efa17d4eef9827f5ef771ac1ef2fa8ebef29325ceea09e68ee79b509ee75466eee27446feddd6490ed7a7787ed70547fed5d6a5fed57e7d1ed309b68ed1bed07ecf598caeccbfec4ec89dcfcec7ce91cec6d0c59ec505285ec0c17f3ebf6d9e2eb8a4443eb7d653eeb7d028deb3c4f1ceb34f684eb2954e7
  | 6, 14 => 0xfffbed48ffb66d13ffb1e0e2ff68153cff3a1147fe46eb0cfdfefa18fdf217cefdb43bc6fd97ff60fd50323ffd3a85f6fcdf436afc85ddeffc30d78cfaea166bfa673c13f9ddd615f9c61bf8f989be98f9491c09f93803aff9145d9ff8cb3066
  | 7, 0 => 0x184a1797182c9dbb172c4290172b694e1634087215d2395415598f4714c5217a146dfcc813b11e11139e33f11360e4ee13513b4f134db68413187bc312b537ef124ce18511c9092c1184ce9a10b48ed6108327ba10370467100e59600fb7291e0f48b5ec0f2448680e815fdc0e5a1e2e0dbd8e220d7a0fcf0cfe4fee0cb076480c86c5d00bae98a50b9ee2930b9c72df0b0a39750b0842c60ab03b970aa731dd09fa095308b226850873f93507b90b650798f6de071b3f2106bba5ad063628ee0623217c05fcac1305c3837705aa24fd05523993046b14040395d94c035dfc2a02f47b37029f682e0292e04402888618024ee8790249f8c102082aad005907f8
  | 7, 1 => 0x30b166f72fcb9b9f2f7c8d622e7bce1e2e001c3d2d5ee5462d53435b2d5229572cfbb4a62cdafb532c9e2d262c79dc412c46bee22bfaa8ba2b862b142b2adfe32a6ff5e12a1f679829936b2c2977fb5828928e9e281bb1332800c53f27ddff6e272e52122712f5302680147a254a3a1424b8609f2400c93d23e28a7423542413234b3b7122faaea522f24b1822501e5f207de36c205aa64420526c431f2f8be31e5ffe461e2a1a901e158d5b1def17f21db9ec4b1d9a5ab91d91f5001d6ca7a11d5b74b21d0875811ca3b56d1c0daa7f1bf7bff61bf472181b56bfcb1a91d40d1a62698f19aec82719992de31984bc3319149f5c1870b8ca186691071860fdf4
  | 7, 2 => 0x47252b0c45e613864538917044cd673244af0f6d4474e55e4403015543c04f58438d8a704356d0bf42cececd42ac4bef426261c0412f39fe4111efac4062abe9403a5e0d3fbf4aca3f7a54163dab42943d5aab113d230cf93d108ec83cb2cfde3bd542c63b827a383b5c954f3b51cf553b4a914f3a70ad243a2789463a0e6a1239f87e8039f22e52397dc428382f77c737d9d8443759a16637182ba53715366e36eb759336963e3e3676b51d36526a2535a2394d358cc6983567ee8d3545524b3539a70934be64a03447ec9334314ee23411cf6b3403b20132fb7fcd32b28bdd328eee9d328d3e7e324f0dde321e7fff31ff312a315e061a3132d03430d5e2a5
  | 7, 3 => 0x59e694dd59c8ac6159150af958a27f90582cc9ec57a0f20a578dbc7c571fb2125710d6cc569f55cb56896bf256663dab56421795560baea955e81f5e55439bbe551ad82e550dad0755070ea65417cba953f5d18b53b38e7d53918ac253642a4151e8250851e49a3151dec7ec51c9d1395183555850eb116c50e86c6850d7825750a9cf3f509a5ad55050a1e44fc37eee4ecc63e14e960cb74e077e694ddf16174d7f52974d6d05b64cd0d6ee4cc3ba9f4cc214174cbcdbe84cb0d07f4c84a4cb4c3208264c30f4b44bbeb15c4b5f7e134b44314f4b3a30b44ae32a814a8fb53c4a80d81f49b52607493e8e8b4912bf6f48f600bf48bace3b48afe7be47c7b993
  | 7, 4 => 0x706f9f426fce93e96fbbfdda6fb975de6f8234b06f652dac6e58a98a6d4b91b06d43eb706c4685b86c378e476bb493446afe0f5a6aed1f366abdfa62697146236968fb5168c14faf6836628c681b311e6814ce7e67e5d5f06792044d674ee3b96712f13766becfc066bc030366171fe965ca661c65bd3af564c955b664b47ff664a4ef7b649392ed64631c6b643d7c716382d65863369d2e62c42fd26282211b62350c2562108e6a60e86c9e60e45e3e60cac17c60b90220602940725fdb54c45f76dc005f6b37ed5f07c5e15ec7515b5e5360485e41db3b5dcde3895da1bd675d253cfa5cc1b7845c5a13245c53f3345c2670d65a9eb7ce5a70db745a0d2540
  | 7, 5 => 0x87ae69b98754f34786d94c1c86a2a8e986a151df8640efde85e656ce85e5557c858d4e768584d33c84eafdf684999525849563ce8435509a8425940683e0393982573e47818ef19d811929278118fed480e6ba2880c4ff17807e21d78041276a7f84702c7e7758527e098bc87d655db77d6354e97d3ed0d57cbbc1957c9cf3557c894fcb7bbee87d7b9883d87a6f5d927a60f76d7a1c6bc579a122cf7969d0d578a0d2237875189077c27f25776947df775307f0774d54a076f1473676d86f137620acd974fa532974d5454e73c899e973a8c1e873756e2a7368aa6572ee7a6672b265a071dd253e7193ec2c717a4f6a71756e7e716573fc70f429d070e5eac6
  | 7, 6 => 0x9da562019d8792829d3838729d0800399ce004839c88fbaf9c50ee849bd2e6539b4118e19b22606b9a6ebf039a6e643a9a49eb4b9a413d8f998d69fa990b950697d9ede997571f819748326c97111c1e96949104966b7272963883fd95e3c69f9570bb8b9542fd2f9529b47695231b67951da83f94cb457c94a9de909492baf7933042ac9244c576921495bd91bf43e1914e67da8f6cd8948f1e4b378ef8fdd88ed5edec8ecce2e08e6a97778e4136dd8dee5ec38dc169008d93e2e28d24b1438cffa9288c739ecd8bdfa72e8b9d87228b9b6c9c8b9737868b5b16448acba3c58a4dfe6a8939fb018917adf688e695af88d61b7c88b0ce1d88620b21880c66dd
  | 7, 7 => 0xb1cac194b015ebc9af5378cdaf17e840aee4fa07aec82196ae78e62cada3a8e3ad7fd9f9acc3d182ac92327bac827441abe49c9bab50d171ab446848ab22ae8baaf0cb7daad909f3aa50416faa1596b1a91d1ed4a91ac863a9019348a8cf3e23a854fae3a8113b9da7f7c05aa7f55abba7d297c2a7441ef2a721d1eea6b295c8a693548da684cd8fa66e5b36a60383aaa57d62bba54a2ad5a5209103a3f9d106a31e5d6ba2e9192aa2e7c236a2461b7aa23e2a67a1d37603a0f9aeb4a0a339fca074dcc4a01f44f29ffed2bc9feeb7139fcc82039fbdec909f3b15ab9f3a29c09f1a25659ef1bae29eb06a309e9c82e29e70225d9e1b6b8e9e18a21c9dddb779
  | 7, 8 => 0xc66b520bc613a084c608f615c573a155c4e75b56c459a306c3de4053c3a6019ec3433d50c3244705c2af5a7dc24c978fc2362576c1881525c1490fb0c122220dc1029866c0f5346fc0cf4e45bfe7c69abf9487f5bf763104bf686c20bf538c6cbedaaec0be9feb04be5336d1be2fff87bde303d5bdc6ab57bd6fce9abc625ecfbc24559cbc242d2bbc2138b1bbfad706bbedf5bbbb4453b7ba309646ba08d5d6b9f7fe08b9e44ad1b9900c0bb9237e6cb9097ee3b884762cb83e0cd0b80f7b03b80714f5b7f8aaa7b7beede2b78b7eaeb7476818b6c637d3b692f57eb675f177b4e67995b49b410eb3aef31ab32eb265b2bf2806b256343db207f2a7b1f4dcca
  | 7, 9 => 0xda878644d9dbd9ebd9c64b7fd9734eaad815dc72d7d381ffd79c2750d774728cd7689ce3d6f05407d6cdc5a0d65b8509d6232f43d603929ad5d1b544d596e944d585dc22d57ffb6dd54781a0d51f57ded50839f5d49c18a4d416c17bd3afe6cdd309a9a1d2a81be4d229649bd1f5a638d1bd4238d1a59703d18277ead0756010d020d48ccf9f8124cf615ca7cf5a39c0cf3b72c2cecdede5ceb8a3b2ceae07d6ce29d727cdab8bd8cd27abd2ccf0eb90cc97886fcc3f9d05cba15ef9cab863c4ca94471fca6452c4ca249fbdca2333a5c9fa5e86c9f0b7e0c9e893c2c982a3ddc98043b6c916bd91c9120a05c86c584ec852c893c776cb1ac752ae29c704fe60
  | 7, 10 => 0xebf8754deba36d6deb7d653eeb3c4f1ceb371432eafc1580ead66b5bea44239bea2d285aea28f22dea0464cae9e81217e9cb4de3e90f23dce8df5e27e81fb2d3e738da94e71a4670e6d716c5e6a073b5e64ec42ee6479495e6454fa4e5d49e08e5935bdbe586195ee532df29e47f5872e45a5eece442cd34e3e4f89fe3ce9eb3e3b74587e32e0aebe306ffeae2fce8c6e2d8f289e2c36744e2972e6ce2142fd6e187f9dce178f8fce1750fbce11be7c2e0689f35e067f7e2e023bd50df8d7722df7d7bd3df6ed6cfdf53f479df242f62dee67c22decd38b5de946700de8be18ede7c1911de61b443dd9ecafddd4d5431dd2167b0dbf66aa1dbd0ac32dacfe942
  | 7, 11 => 0xff8f7af5ff617a14ff0b3dc5ff079b30fedbd98dfec982a4fe74ba7afe2d1fa7fddfcd75fccb11c7fc7b90e9fc30d78cfbebdd0afbdf5e7ffbc10a92fbabc812faef54a5fab3f2b8fa34be9bf99fef4ff960c8fff901bbaef8aaa4eaf877b20cf853365ef7466058f6fe521cf6d947e5f6d8e801f6b1e000f67a467ff5d7acbcf5cb2243f5869b00f4f3f8bef44aba23f3eeb661f3b68dd8f3ac76b4f34782eaf32b67d7f2e8cb0cf223c2edf2067172f19b00d9f1221791f1182d23f0345e05efa17d4eef8e932fef7c2e9bef145c0beef548d5eed02179eeb1ec26ee817b55ee4e58ebed6d77ecec78a825
  | 8, 0 => 0xf84c2d51f553222ef49f80c6efa17d4eec758739db49c097cdd983abc51de0f9bed5b13eb1be7e3fa34381328b06a4688782eb1a82c35061815f13d57aaea52f715c2b1168b2219f5c7faa3c58fa446753918ac24459b3f04107d8883e738ef73ba9babf389276063034545d2cd8dda72721ad531813c5980cefe9c9
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x520c5202a810a4035021480690829020000000662988402812008029a82101d35042030000000c0000001aa242100b14c42010000000d4901880a9a8210180000004a6a08406004144128062902d00c5205
  | 5, 0 => 0x20020800000012988290080105105000000040000000c0080082000000060000000c00000011024010053085201a480c404000000040062882000000030018a208000000180082081d44842010000000c0041040c0082882000841020000000cc531080800828820000000300000006004144100000003000000040020a208000000180000002d00c520262988404852108080000002801051050000000c0000000e806290080000006a018a4040000000c0000000a14842020018a208000000100000003314c420264990404000000040040880314c42010000000c8521080aa042900800000050020a2080000000c000000300000006
  | 5, 1 => 0x20a209483148080000003000c510400000002003104080000002800c51040018a208002104080082081d00c52010020a20b4d200800000000300105104a018a4040041040e9a4210151480200000000075021480400408800000000600102200003144129062901000000060000000d452008000000001314c42020000000c0041040c0082882000000060018a2080000000c000000200000006a4882401513108040000000d21052010020a208002104080000003204802000000000c0000000c0000003000c510400000005403148080042081214842010018a2080000000c0000001800000050020a208812008000000002800c5104
  | 5, 2 => 0xc004144140000003001051040020a20800210409024010000000000a8900400000000110a4210100084101000000040000000c0000002800000060020a20a852108080000002000000030000000400314410006288221484201a81024000000001800828828000000500000006c5310808000000300000004a6908404000000180062882d00c52050018a2080000000c0000001001051040018a208003144169a821018010010400000008004144129842900800c510500208206000000110a421010000000600208206000000140062882000c5105a8908404000000080000002000000030000000d4d200802a26210080000005
  | 5, 3 => 0x8288200000006a018a404002044000062882d4480200
  | 6, 0 => 0x108205442048018a62100d00c5201208804000000000e900110000000004a8908402000000110a421000000000400000003512108040000001d34842010000000a000000140000002800000026298840200000010000000280000003a6900400000184080062081530062014290840000000010000000280000005a010a40140314804000000300000005000000060000000c0000002d00c52020000000a00214408004088000000004429084020000000c0000002500c520120880400000184081403100324c820200000006000000042c20900204802000500c40340314806a240100000000050000000748018800000508153440200
  | 6, 1 => 0xa898840341210800008288205885201a6900400c932080698051008000000300000008852108040c0110000000003a690040000000018000000180000006a488040000000012806290100000005000000074d21080400000030000000420880401444048000000002800000030020a208000284000000003000000066499040200000010000000200000006000000060032040a9842900b14c42010010220000000014000000152440200a690040041100801926410080000003000042000a0088000000002000000050000000a0000000c0000001d20412000020a208c5310804004288100000003000000060000000e800310000000002
  | 6, 2 => 0x9014401512008028062900a1484201a6880400000000110a421008000000442908405480188028062901000061020010a2041202880288409000000000300100200c9320808000000200000003a4004400120188040000001a0480200a08144000000000aa0209000000000600000008852108069803100d00852000000000a0000000c0001080000000040000000a00324408822010000000002a620a4020000000800070815140a20000188204c5310808000000080000003a488040000000016a22010005841200a688040140018800000000180000002030044000000000e8a0110000000003001022000e028805024010052440200
  | 6, 3 => 0xc2040000001000000018000000300000007512008000000002800000030000000412018800004208154041200a8880400004144058a621008000a1020000000600000002a240100000000030000c2034d200800140110000000002a420a4020000000e9a401005210520162988402000000140000001000c8102a2990403484148000000002000000040900c40000200400000000280084102a488040000000004000000200000003000000080000001682421000000000200108202000000140000003314c4202a018a4020021440a9020900000c410100000008000000168a401005108120042908400000000180000002500c5201
  | 6, 4 => 0x409004000000000e9a201000001210000000006000284098a62100800841020000000a0000000ea2421008000000400000006000000169a40100000000060018820400000008000000180084102a68804000003840aa2421008000000409004400000000140000001000000000b10040000000012a042900d01092000b100400c9320804000000280000006a68804000000000d02401005140e201208804001200880000000020000000500000009400188000000002000c41020000000d45008800000000180000000a018a403490188080042881000000030000000c00000010000000000000004000000080000000c000000300000002
  | 6, 5 => 0x9512008029a4010000000002a4880400852108080000001000000010500c400000000140000002000000030000000c161048000000001d200620042908400000000118a62100d20412000000000d4d2008028a4010000000005000000080000000e90629008000000400000009512008000062882314c4201a4880401450088000005081214842000000000800000004000000180000003000000060000000d926410080000002a8988402000000180000001d44c42010000000600000004000000180000006a2202400812008000000001d4440200a2900401483148040000002a1484200629884040000000c0000001d0085200
  | 6, 6 => 0x8000000148220100544c4201429084000000000a9a20100000000040b082400002104080000002800c51044290840200000004000000200000006000000060000001a8880900000061024290840344204800000000180000002a8900400000000129a201000000000400000006000000140000001a0480200a420240151200800000000180000005a88804000000001800000030000000000000006000000140000002000000030000000a0e028804000000285880200a8880400411008000000001d140a200a4004401484048029a2010000000003a6900400000000182c62100d01052002088040000000014000000180000003
  | 6, 7 => 0x48521080aa04290080000004000000060000000ea220100520c5202000000060a018802a220100000c5104000000060000001682051000000000400108204000000169a421009044020000000006000000100000002511012000b08240041100800000000000000006a400c400002104058a62100d34802000000c2040000000c000000200000003a8908402000000169082900800000050000000800414410000508100000003a690840340214800000000200000003a420a4020000001014011000000000300000004812008010a4210080000002a0908400000000100042880800000040000000a00018408000000100000005
  | 6, 8 => 0x40000000c0000001800000050700c403483148040042081544c420100000007511008000000001204802000000000b501048000000002214842000000000600000016a26210080000003409004000000001280829005444020000000006120388040000002000000050018a2084110080000000018000000300000009450288028840900000000050000000800000010000000180085102a888040000000014000000190440200a400440000000000000508100000002a21024014d20080102401005344020000000006000084000000001800000010000000c00314416a2401000000000400000000060088029a4010000000005
  | 6, 9 => 0xa018a4020000000e9082900534802000000000200000000140310080000006000000060000000c2c40100214842010001c2040000001400848808000000400000008812008000000003520c52010000c2040041040c000000200000004000000088521080400620810000000300000006812008002405100d0484200000000080000000c00620809044020000000006004044010a421000000000300000009444048000000003000021000000000751200800000000200000005a020a4000000000ea24010053440200a4880401410288000000002520c52010000000400000010000000280000005a898840200000012888090000000006
  | 6, 10 => 0xa2102401444048018a6210090440200a48804000000001000628810480220000000008000000140003081000061010000000744204802a240100501092000000000400000010000000310440200a69084040000000c240110021484201a000c40000028406a24010002806200a28044000000001800000010000000300000004120288000000002520c5202a018a402c531080690829008000000000000009480088000000001058c4201000000080000000ea0209000008410220880400003144100000001d240e201000000060000001000000018000000500000008000000128205100000000064090040000000008000000200000005
  | 6, 11 => 0xa89884020000000e902090051101200000142040000000c0042081000000030000000345200800000000300081100a420a4014d2108040000002000000050018820200000016888090000000000a2900400000000169a421008000000300000004004144100000002b24c8201000142020000000c000708100000004000000080000000c000000300000004a22024000000000c0000001800000050000000800000014000000184806200000000080000000c0000002000000030018a208411008029220100048062000000000681200800000000280000004a010a400003104080000001d44842010001c204c9320804000000180000003
  | 6, 12 => 0xc0000001000620810000000000000007512008018a62100d21012000000000a8521080000000020000e1020001420544324804008288200000003000000020000000000420810000000542908402003104041401100000000030018a20544204802a22010000000004002122004110080000000008000000300000005512008000000002d0105200a280440140314805024010000006102001882040000000ea2401005100a20100108204812008029203100d34842010000000800000000004288100000003a418a4020000000c0000001000000050000c2040000000800000018000000300000002000384082c4010051402200
  | 6, 13 => 0x62988404000000140000003514802000000000600000018000000300000003a4880400000000069842900818022000000000800000006926210080000004a89884020000000c0000002000000040000000a000000101c03100d1081200000000080000000c0082882000000020000000c4110080000070812148420100000005403148080000000000000040000000a0031440a9a401000000000400000007512008028062900800000030000000344204800000000253484202000242020000000c2405100000000020000000a0000000e808490000000003a418a4034d200800000000180000005a690040000000010000000280000002
  | 6, 14 => 0xa0031040800050800008510100192204812008010a421015210520100000000000000168a05100544c42010000000751200800000000200006102000000000000000c0000002000000040000000b48104802920310080000003
  | 7, 0 => 0x6000000100042080000061010010a202000284000000002001051000001c2020020440000000020000000200014202003104080084880000000010018a20200000014000000280040100000000080001840400090800000000300100200000184000003081000c910100014200000484040000001801051000010a2020000000c0003080000811000000000800000010000908080000003000000060000000c000000180041100000242020020040000000018000a10200000008000000100000001000c910100000008000384040040080001091010000c202000284000064880800000030000420000314404000000100101100
  | 7, 1 => 0x4200000000140000002000c410200000008002004000003080000021000000c200000000100084880000000040010820400310404000908000000004000000080000001400208800000610000004200000000000009080000000000000c2020000000c0042880000801000000c2000002840400000010000a1010010a204002144000000001800000030000420000000010000000100084101000142000000000400000020000a1000000000a000000080064881000000020020220000414400000308000002100001882020000001000000018000a1000020a202004144040000000001051000000c20200204400000000200006101
  | 7, 2 => 0x4003204040003080000000040010a200000000080042880801091010000000800008400006408080000004000000080000000c000000180012101000142000010440000000018000610000004200004144040000001800000040000c20200018400006488080000004000802000021040000030800010910000202200000000100020880000c4101000000080000000c000000180084100000000080000000800030808000a100000000080000000800030800000000200000004000000100000001800811000020a2000002840400000028000000300080200000000080020880000801000020220000320408000000280002100
  | 7, 3 => 0x108202002144040042880800000040001420000214408000308080000002002122000000000c00090800000a1000000000a00204400000308000000002000000040000000c00000020010d101000042000002840400000010000000400202200000384080000001800121000010a20000214404000000200000002000000040000840000000018000000400000008003204040000001000801000008220000000004000000180085100000000080000000400000020000000300000006000000080000002000c910100108200000000140003081000000040000000400048400000000200002100000142000000000c000000180000003
  | 7, 4 => 0x1c20200018400000000200080100000000080000000c0005080001051000010a2000000000c00408800010910000000006000084000000002000c4102000000040000001000030810000610100000004000000140007080800000030000c20000028400004208000101100000000040000000c00010800000e1010000c204003104040005080800000040020a202002104000042080800000040000c202002104040005080000000050001420400414404000000200105100000000080001840400000028008110000000006000000080064081001051010000c2020000000c0000002000061010000000a00000010000000100012100
  | 7, 5 => 0x1c202004244040000001800000040021220200314404000000100080100000000080000000c004208000000005000000000000001000000028000000200000002004044000000002000021000000c202000484040003080000021000001c202000000140080880000000010018a202000184000001080000c81010010a20200000010006408080000003000802000000000800000028000000200000004002004000003080000000040000c2040000001000000020010d10100000008000000100042080800000030000420000000008000508000000003000000000000001000000028000a1020000000800104400000000200000005
  | 7, 6 => 0x802000000840000868808008510100024200002104040000001800000030000000a0001840400030808010d101000802000000000c0003080000000040010a200004344040005080800c4101000142020041440400000018000a10200004200000000100000002800000030000c2020000000c0020880000841020001c20200018404000000080084100000822000000001000428800000000200000006000000140005080800000040000000600000008000000080000004001082000001840800000018010910000190202002144080005080000000040000000600204400004008000000004000000080000000800070808000a100
  | 7, 7 => 0x108202004044000000001000000040000c200000084000020080000000030010820000000010008088000000003000000060002840000010800000e10100000006000000000009080001091010000000800210404006288080085101000000060021440400050808000a100002022000002840400000020000000200000006000084000000001000841010008220000214400000308080000003000000040000000c0040080000000030001c2040004840000000028000000200000006002144040005080000c4101000000080040440000620808000000000014202004144000000002800000040000420000008400000000180081100
  | 7, 8 => 0x802000000001400000028000000300000006000484040000001800121010001420000214400006208080000003000000040000000c000108000081100001082040010440000000018000a1000000c200000384040001080000c91010020a200000000100000001800000020000c202002044000020880000000020000000800000010000000280000004000000040042440000070810000a101001882020020040000070808000000200000008000184040000000800c51020010a2040000000800848800008010000000004000384040000000000c910100000008000000080007080800000040000420000000008000000200041100
  | 7, 9 => 0x142020000000c00050810010910000108200000000040005080000801000001c202002144000082880800000020000000600008400004288080000003000000060001840400628808000000300000000000000080005080000000000020a2000000840000030800000000400188204000384040007080800000030021a2020000000c006288080084100000000080001840000070808000e10200000008004244040000001800061020018a20200000010000708080000003002122020000001000000028000000200000008001004000000001800000040018a202000284080064081000000030000000400000008000908000002100
  | 7, 10 => 0x8220000200400000000280000004000142020041440000000018000610200000004000184040000001000811000000000800310404000108000040100000822000004840400010800000e1020001420200424400006208080085101000000040000000c0000001000c5102000000060001840400000010000e10200000004003104040000001800061000000c200000000040003081000c9101002122000001840400000020000000400000006000000080000001000000010000c20000000014000000200041100000000060021040400408800000000500000000000184040005080800000050000000800048400000000180080100
  | 7, 11 => 0x3204040000001800021000000000600320404000108000006100001882040002840000000000000e1010000000a0000001000090800000e10200000008000184000000001000851000018a20400018408000000200000000000802000010040000000020000a1010010a2000000000c00640808000000400000002000284000005081000401000000000a00000008000000180006100000000080000000800808800000000400000006000084000064881000000030008020000000000000508000041100000000060031040400420808000a1010020a2000002840400408800000e101
  | 8, 0 => 0x800000010000000000000004000000000000000000000000000000800000008000000000000000000000000000000000000010000000000000004000000100000000000000000000000800000008000000000000002000000040000000800000000000000000000008000000080000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 60
  | 9 => 52
  | _ => 0
def NN : Nat → Nat
  | 3 => 16
  | 4 => 59
  | 5 => 104
  | 6 => 200
  | 7 => 136
  | 8 => 16
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 21
  | 5 => 198
  | 6 => 920
  | 7 => 763
  | 8 => 31
  | _ => 0
def facts : List SliceFact := [(Restriction4.dom, Restriction4.roots, Restriction4.goal, 8), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 8), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 7), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 6), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 6), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 6), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 156, 8, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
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
private theorem tagChecked : ∀ i, 0 ≤ i → i < 156 → dat.tagsOK i = true := (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split tagChecked_36 (range_split tagChecked_48 tagChecked_60))) (range_split (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)) (range_split (range_split tagChecked_108 tagChecked_120) (range_split tagChecked_132 tagChecked_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 16 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 4 12 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 16 → dat.check 3 i = true := (range_split z3_0 z3_12)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 59 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 11 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 59 → dat.check 4 i = true := (range_split (range_split z4_0 z4_12) (range_split z4_24 (range_split z4_36 z4_48)))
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 104 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 8 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 104 → dat.check 5 i = true := (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 (range_split z5_84 z5_96))))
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 200 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 8 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 200 → dat.check 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 z6_36)) (range_split (range_split z6_48 z6_60) (range_split z6_72 z6_84))) (range_split (range_split (range_split z6_96 z6_108) (range_split z6_120 z6_132)) (range_split (range_split z6_144 z6_156) (range_split z6_168 (range_split z6_180 z6_192)))))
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
private theorem z7_132 : ∀ i, 132 ≤ i → i < 136 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 4 132 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 136 → dat.check 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split z7_36 (range_split z7_48 z7_60))) (range_split (range_split z7_72 (range_split z7_84 z7_96)) (range_split z7_108 (range_split z7_120 z7_132))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_12 : ∀ i, 12 ≤ i → i < 16 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 4 12 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 16 → dat.check 8 i = true := (range_split z8_0 z8_12)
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
end Restriction17
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeac8e8c8eac8c8c0eac8e8c8eac8c0c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340282366920938463444927863358058659840, 11, 75)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (312082531822700055319709961790197121216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [14, 2]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114820

theorem PEqualNP.Outside.L_meta_114820 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312082531822700055319709961790197121216 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312082531822700055319709961790197121216 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312082531822700055319709961790197121216 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312082531822700055319709961790197121216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114820.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [14, 2]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [15, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
