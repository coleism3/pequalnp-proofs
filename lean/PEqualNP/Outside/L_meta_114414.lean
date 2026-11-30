import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114414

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
def dom : Nat := 0x8888000088880000888800008888
def goal : Nat := 0x8880000080800000808000008000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (7, 15), (7, 39), (7, 71), (11, 15), (35, 39), (43, 47), (43, 107), (67, 71), (75, 79), (75, 107), (99, 103), (99, 107),
  (3, 15), (3, 39), (3, 47), (3, 71), (3, 79), (3, 103), (3, 107), (7, 111), (11, 111), (35, 111), (43, 111), (67, 111),
  (75, 111), (99, 111), (3, 111)]
def dictW : Nat → Nat
  | 0 => 0x80800000808000008080000080808080000080800000000000000000808000000000000080800000000080000000800000008000000080000808000008080000080800000808008800000088000000880000008800000000888800000000000088880000000000000000888800008888
  | 1 => 0x88800000888000000000000000008880000088000000888000008800888000000000000088800000000088000000880000008800000088008800000088000000800000008000880000008800000000000000000088000000800000008800000080008800000000000000880000000000
  | 2 => 0x88880000808000008888000000008888000080800000000000000000888800008000000088880000800088880000000000008888000000008888000000000000808000000000888800000000000000000000000088800000888000008880000088808880000088800000880000008800
  | 3 => 0x88880000888800008888000000008888000088880000880000008800888800008888000080800000808088880000888800008080000000008888000088880000800000008000888800008888000000000000000088880000880000008888000088008888000080800000888800008080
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
  | 3, 0 => 0xd55874dd1874a3d874d52074d65074d52244b51874d35874fc9874d51874e51874d51274d51674f51474d61854d4d874d51c74d5d874ed1864
  | 4, 0 => 0x1aa30e65d51883aea8c51d41aa1c49fd5187506a8c1a775461d7548b0ebaa30e25069870a028c38135461c8a0d51874d524c3aea8c3817daa30ebacd1875d628c3aea8c39575461c6baa30e15
  | 5, 0 => 0xd51874
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xd55eae4ecf7127a2cc7bad14ba9ff019ae09b99d9ee37c7686ada7ee83661dd9825ebb9b7095ecb26e81080a4c61d7a64a8242dc49516df33ae32f862a8aaa7118c0d44614e1ba5e10a3f79f
  | 4, 0 => 0xf0fcbf42eed53269ee560682eba7b55cd8bc1297cc7ab2b2cb114c73b2258378aa622d98a26452368e2baf907a40e3967095ecb26de184826acd514a66ed6e19658c3934553713e42b7bdb102aad385c196b9f48
  | 5, 0 => 0x7095ecb2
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
def dom : Nat := 0xcccc000000000000000000000000
def goal : Nat := 0xc880000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (99, 103), (99, 107), (102, 103), (102, 110), (106, 107), (106, 110), (98, 103), (98, 107), (98, 110), (99, 111), (102, 111), (106, 111),
  (98, 111)]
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
def dom : Nat := 0xcccc000000000000cccc00000000
def goal : Nat := 0xc880000000000000c08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4153774104297850691354322228215808, 43, 107)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xcccc0000cccc0000000000000000
def goal : Nat := 0xc8800000c0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xcccc0000cccc0000cccc0000cccc
def goal : Nat := 0xc8800000c0800000c0800000c000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (6, 14), (7, 15), (7, 39), (7, 71), (10, 14), (11, 15), (35, 39), (38, 39), (38, 46), (42, 46), (43, 47), (43, 107),
  (67, 71), (70, 71), (70, 78), (74, 78), (75, 79), (75, 107), (99, 103), (99, 107), (102, 103), (102, 110), (106, 107), (106, 110),
  (2, 14), (2, 15), (2, 39), (2, 46), (2, 47), (2, 71), (2, 78), (2, 79), (2, 103), (2, 107), (2, 110), (6, 111),
  (7, 111), (10, 111), (11, 111), (35, 111), (38, 111), (42, 111), (43, 111), (67, 111), (70, 111), (74, 111), (75, 111), (99, 111),
  (102, 111), (106, 111), (2, 111)]
def dictW : Nat → Nat
  | 0 => 0xcc0000cccc000000cc0000cccc00cc000000cc000000cc000000cc00cc000000cc000000000000000000c0000000c0000000c0000000c0000c0000000c0000000c0000000c00000000cccc0000cccc0000cccc00000000cccc000000000000cccc0000000000000000cccc0000cccc
  | 1 => 0xccc00000ccc00000ccc00000ccc0ccc00000ccc00000000000000000c0c0000cccc00000c0c0000cccc0c0c0000cccc00000000000000000c0c00000c0c00000c0c00000c0c0c0c00000c0c00000000000000000c0000000c0000000c0000000c000888000008880000088800000888
  | 2 => 0x88880000888800008888000088888888000088880000808000000000888800008080000080800000808088800000888000008880000088808880000088800000808000008080888000008880000000000000000088800000808000008880000080808880000000000000888000000000
  | 3 => 0xcc00000000000000000000000000c0cc0000c0cc0000c0cc0000c0ccc0c00000c0c00000c0c00000c0c0c0c00000c0c00000000000000000c0c0000000000000c0c000000000c0c0000000000000000000000000c0000000c0000000c0000000c000c000000000000000c00000000000
  | 4 => 0xccc00000cc000000ccc00000cc00ccc0000000000000ccc000000000ccc0000000000000c0c000000000cc0c0000cc0c0000cc0c0000cc0ccc000000cc000000cc000000cc00cc000000cc000000000000000000cc000000c0000000c0000000c000cc00000000000000cc0000000000
  | 5 => 0xcccc0000c0c00000c0c00000c0c0cccc0000c0000000cccc0000c000cccc000000000000cccc00000000cccc000000000000000000000000ccc00000ccc00000ccc00000ccc0ccc00000ccc00000cc000000cc00ccc00000ccc00000c0c00000c0c0ccc00000ccc00000000000000000
  | 6 => 0xcccc0000cccc0000c0000000c000cccc0000cccc0000000000000000cccc0000cc000000cc000000cc00cccc0000c0c00000cccc00000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x9110ffe1820811fffffc0ffffe3c3fff81f81fc07ffff000fff
  | 1 => 0xbf3fffe7fe3ff6667ffcf1c73ccc00001e3800111180030618f
  | 2 => 0xdddcfff9f3ce0ba000033e400133300061c7180ccd0000f1c6e
  | 3 => 0xffffffffffffefe00003ffc0037f7fffe7ff3faf80000cff000
  | 4 => 0x80200006001c10000000c00000208000006070040000000c00
  | 5 => 0x199a0001e38dc32000003c40004008000600070445000030c2e
  | 6 => 0x20200006003004000000c000000000000000000000000000000
  | 7 => 0x40000018000016667ffcf1c73c888c001830c79100000306000
  | 8 => 0x4ccc001871c6098000030e00010000006000002060000c00e00
  | 9 => 0x6cec001e71f60c1c0003c03e018080007800c06eee7ffcf9e70
  | 10 => 0x6eef001e7df7edd98003cfb8c1b88c0079f0c7b700000f3e000
  | 11 => 0x7223001f8c31ee1e0003f03f01c3c0007e07e03800000fc0000
  | 12 => 0x7f00001ffe000fe00003ffc001f330007fc7183978000fc6fc0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x3fc07dffc00007180f81d800001f0007f7
  | 1 => 0x3ce2be1fe000049050c3300000900a180400001241430cc
  | 2 => 0x400941000000080128200000010025040000003245e38cc
  | 3 => 0x648bc71980000c8178e020000171a5fc1d80002e04bf808
  | 4 => 0xffff76cbe79ddfffee817ce023fffddb2f9e777fffb145e0cc4
  | 5 => 0xffff76cbe79ddfffeed17cf333fffddb2f9e777fffbb65f3cee
  | 6 => 0xffffa39680f89ffff402d00003fffe6dd0e399ffffc18a00700
  | 7 => 0xffffc01d41001ffff7fed7dffffffeffdafbffffffde0b5f008
  | 8 => 0xffffdb7d79e67ffffb03af2003ffff6df5e799ffffe18ea0f00
  | 9 => 0xfffffbfff9fefffffc73f83f13ffff8e7f07e27fffedbebcf33
  | 10 => 0xffffffffffffffffffeffffceffffffffffffffffffe0fff808
  | 11 => 0xffffffffffffffffff7fff3fdfffff8e7f07e27ffff00fe0800
  | 12 => 0xffffff7fffe77fffff83ffe023ffffedffe799ffffffcffffcc
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x194903
  | 3, 0 => 0xa266574cad6514b686544b5951248dd4904cae6544
  | 4, 0 => 0x2fb637175b698dc5d72b637485b637573172b637555a268dd5d73b6b6575b6375b5940cad6544cadad9516d8dd5125ca67595d72b617575ca781d5d73ba37575cad8d9516d8dd5ce5cada595d72b5d6545ca58dd5d6dae86575cad8dd4d729a37545
  | 5, 0 => 0xcadadd6576cad8dd5c96cad8de7576cad8dd6176cad8df7576cadaa3757602d75718050237570405cad8dd5cd6032b637545cad9237576cadae37546cad8dd5c76b6c8dd7176cad8dd5c56032b572c65cad8dd5c26cad8dd5ca6cafb637576cad8dd5c36cada637576ca381d6d76cad89d6576cb08dd7176032b6b657502da237575cad9a37576cad8dd697602d8d72c05b6ba237576ced8dd6576cb1b637576
  | 5, 1 => 0xcadae36576cad8dd5c46cad8dd5cf6
  | 6, 0 => 0xcad8dd5c66cad8dd717602d8dd5c05cad8dd6576cad8e27576032b635cb5cad8dd5cb6cadb237576cadae37576032b5d5c65
  | 7, 0 => 0x32b637575
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x3a2259ae
  | 3, 0 => 0x92ad94677d00a41664d696fc5cb4d16241a6ba8b2a87a77f
  | 4, 0 => 0xdabeb8beca6fc1b5c65730fea794f459a5f1c5359a31f54480f4ac7e7bebb1c8747fa2ba6cd0c2686439323f577dfa4a556d344f48f8b3cf462ff2723ea022cb31c7aa31314ba27429a6fcdf159cbb1205a15f3c048ae97701615870
  | 5, 0 => 0xdf6aeb0bd6987eb4d1095924ca71c51fc3c9b83cbc61c558b979305db5cb1fe79dced09190c1902a8b1c550e8a5f1af77c0403977ae0254c745523456cee36396707f6e7669cb6bd5e7f3b335966f899570f42c0491efa5a3c67119938d0035133cf2dfc30689e0217c02e3e154a6afa14d4a06b14b5602914a59f270df23b880d25c01907eb67060717b540
  | 6, 0 => 0xcd069e10bb96f826b2591e549c41258282c5a4ba8016c95d353e23822040de5e1ccecbd702e61dff
  | 7, 0 => 0x247dac29
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xcdfbc9da62d9393a1e805ac003bdb0f0
  | 4, 0 => 0xe18d3a07c1ad8fe5ba7aa9569ca44e289b41423c76981bfd6edbde3868010af06021c4315e88e2123f9effa02e59b5722c17e102247dac29244f662d21c6cb75217758e521018e5614d4a06b0cb2dad109da3a6d
  | 5, 0 => 0xfb877801f2a8ffa7f14f0786deea9cd0de94f7d3d90b90b3cd069e10cccd2ed6c0a5ebe2a8bd85fda4e47eb9a23dc5f998cf73e990db1dad9027edad8da0682589905129861af97b7aa2ab8d7905309f73bc40106809d5c8662e996c660d42ef6278ff985e49ed0f59560c56585f312b47e6666c45601015454c510743754084416b116d3dd005683d4e34b1353e238230fa0ca42e28a30d2c6dcc492b7d0c3b28fbb9c2289093c828887f96247dac29229ff84521c943f91b034bfc16238171113708370f1513000f130bea0c6637a3080cfdb7073fe69b03a9d31002ab51c8
  | 6, 0 => 0xe3382465da4d6393abae764d9a94392d82b031d3650cceae5838d44f4f160e0630aa9a1430a950a22b8f35e1247dac2902ab51c8011f4de3
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x8418a402411008020062900c00c5202
  | 4, 0 => 0x18a2020000000a1a201000000000200000000000000080000000800c810220880400003144040064080800000010000000000000008822010010440200860824010c104802182090000000001
  | 5, 0 => 0x4000000080000002000042000000000000030800000000100004200001004000060080000c410000000002001004000000001000000020001420000000008000000000000002001082000020040000000010004110000000002000184000003080000000020018020000000004002008000006100000042000002840000000010000210000000000001004000064080000000010008220000100400000000080000000000000000032040000000000000000000000002003104000003080000021000000000400000000000000080000002
  | 6, 0 => 0x40000000400000000000000000000002000000000000000000000000000000000000000000000100000000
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
  ⟨dom, goal, roots, pairs, 52, 6, 112, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffffffff00000000, 32)]], false⟩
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
end Restriction4
namespace Restriction5
def dom : Nat := 0xcccccccccccccccccccccccccccccccc
def goal : Nat := 0xc888c880c888c080c888c080c888c000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(272221739762645505794109810002268782592, 3, 19)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xc8800000c0800000c0800000c000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4153774105264976589875943145786572, 12, 14)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0x88888888888888888888888888888888
def goal : Nat := 0x88888880888880808888808088888000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(181481159841763670529406540001512521728, 3, 19)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaaa8880aaaa8080aaaa8080aaaa8000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(181483929024500513847133123963609712776, 13, 15)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xcccccccc000000000000000000000000
def goal : Nat := 0xc888c880000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(272221739699263942908596861548351193088, 99, 115)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xffff000000000000000000000000
def goal : Nat := 0xc880000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def essential : List (Nat × Nat × Nat) := [(4153774104297850691354322228215808, 101, 103)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xff00ff00000000000000000000000000
def goal : Nat := 0xea00c800000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (105, 107), (105, 121), (106, 107), (106, 110), (108, 110), (109, 111), (109, 125), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126),
  (104, 107), (104, 110), (104, 111), (104, 121), (104, 123), (104, 125), (104, 126), (105, 127), (106, 127), (108, 127), (109, 127), (120, 127),
  (122, 127), (124, 127), (104, 127)]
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
end Restriction11
namespace Restriction12
def dom : Nat := 0xf0f0f0f0000000000000000000000000
def goal : Nat := 0xe0a0c080000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction11.lower
end Restriction12
namespace Restriction13
def dom : Nat := 0xffffffff000000000000000000000000
def goal : Nat := 0xeaaac880000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (97, 113), (99, 103), (99, 107), (99, 115), (101, 103), (101, 117), (102, 103), (102, 110), (105, 107), (105, 121), (106, 107), (106, 110),
  (108, 110), (109, 111), (109, 125), (112, 113), (114, 115), (116, 117), (118, 119), (118, 126), (120, 121), (122, 123), (122, 126), (124, 125),
  (124, 126), (96, 103), (96, 107), (96, 110), (96, 111), (96, 113), (96, 115), (96, 117), (96, 119), (96, 121), (96, 123), (96, 125),
  (96, 126), (97, 127), (99, 127), (101, 127), (102, 127), (105, 127), (106, 127), (108, 127), (109, 127), (112, 127), (114, 127), (116, 127),
  (118, 127), (120, 127), (122, 127), (124, 127), (96, 127)]
def dictW : Nat → Nat
  | 0 => 0xff00ff00000000000000000000000000f0f0f0f0000000000000000000000000f000f000000000000000000000000000cccccccc000000000000000000000000aaaaaaaa000000000000000000000000aa00aa00000000000000000000000000555555550000000000000000000000000f0f0f0f000000000000000000000000
  | 1 => 0xffff5555000000000000000000000000ffff0000000000000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x9700000319f80480000018c03fda3fffff39816667ffe718f0f
  | 1 => 0x70f0000f83f802666000639c3c1030000300e00054540006d0cce
  | 2 => 0x3fda3fffff3980fe00001ff8000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffff7fb5bf3bfffffb852c19c100002012903100000066431870d
  | 1 => 0xfffff0efc3fc27fffe66f39e3cbffff03390f101ffff55f6d3dde
  | 2 => 0x3fffffd3ffb553fffffe1ffc229
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x976435
  | 5, 0 => 0x8764158764316876543608743058764326
  | 6, 0 => 0x876435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0xc3cc337f
  | 5, 0 => 0xbbfac6a291772a4d788824cc353637550131d073
  | 6, 0 => 0xa9f9a293
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xa9f9a29368d25c772a2a49cb153de7e1
  | 5, 0 => 0xfecd0aa3f69ec5e1cc2fed68cbf5c762c74cda9ea9f9a293961648ea9608b2158ef43de98b2218256f042a8e6dfcc4e169ab9e124819bb133c51e6313474910a2b37258e226cf3c320e8240a19448e3f
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x3e
  | 5, 0 => 0x50181e045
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
def facts : List SliceFact := [(Restriction9.dom, Restriction9.roots, Restriction9.goal, 5), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 5), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 4), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 10, 4, 128, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xf000f000f000f000f000f000f000f0, 4)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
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
end Restriction13
namespace Restriction14
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeaaac88000000000eaaac08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340282366841710300949110269838224261120, 43, 107)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction13.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeaaac880eaaac0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 8 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction14.lower
end Restriction15
namespace Restriction16
def dom : Nat := 0xcccccccc0000000000000000
def goal : Nat := 0xc888c0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (67, 71), (67, 83), (70, 71), (70, 78), (74, 78), (75, 79), (75, 91), (82, 83), (86, 87), (86, 94), (90, 91), (90, 94),
  (66, 71), (66, 78), (66, 79), (66, 83), (66, 87), (66, 91), (66, 94), (67, 95), (70, 95), (74, 95), (75, 95), (82, 95),
  (86, 95), (90, 95), (66, 95)]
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
def dom : Nat := 0xcccccccc00000000cccccccc
def goal : Nat := 0xc888c08000000000c888c000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(63382529996654074815867518976, 7, 71)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xf0f0f0f000000000f0f0f0f0
def goal : Nat := 0xe0a0c08000000000e0a0c000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction17.lower
end Restriction18
namespace Restriction19
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0a0c080e0a0c080e0a0c080e0a0c000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320265757027492047969465424854248325120, 7, 39)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction18.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0xff00ff0000000000ff00ff0000000000
def goal : Nat := 0xea00c80000000000ea00c00000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338958310939602478766428906920565800960, 43, 107)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xea00c800ea00c000ea00c000ea00c000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338958310939602478784803873775702507520, 75, 107)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Restriction21
namespace Restriction22
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeaaac08000000000eaaac000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(63382529996654074819303492812, 12, 14)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Restriction22
namespace Restriction23
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeaaac080eaaac000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction22.lower
end Restriction23
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaaac880eaaac080eaaac080eaaac000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 17), (3, 19), (5, 21), (6, 14), (7, 15), (7, 23), (7, 39), (7, 71), (9, 25), (10, 14), (11, 15), (11, 27),
  (12, 14), (13, 15), (13, 29), (16, 17), (18, 19), (20, 21), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30), (28, 29),
  (28, 30), (33, 49), (35, 39), (35, 51), (37, 39), (37, 53), (38, 39), (38, 46), (41, 57), (42, 46), (43, 47), (43, 59),
  (43, 107), (44, 46), (45, 47), (45, 61), (48, 49), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62),
  (60, 61), (60, 62), (65, 81), (67, 71), (67, 83), (69, 71), (69, 85), (70, 71), (70, 78), (73, 89), (74, 78), (75, 79),
  (75, 91), (75, 107), (76, 78), (77, 79), (77, 93), (80, 81), (82, 83), (84, 85), (86, 87), (86, 94), (88, 89), (90, 91),
  (90, 94), (92, 93), (92, 94), (97, 113), (99, 103), (99, 107), (99, 115), (101, 103), (101, 117), (102, 103), (102, 110), (105, 107),
  (105, 121), (106, 107), (106, 110), (108, 110), (109, 111), (109, 125), (112, 113), (114, 115), (116, 117), (118, 119), (118, 126), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (0, 14), (0, 15), (0, 17), (0, 19), (0, 21), (0, 23), (0, 25), (0, 27),
  (0, 29), (0, 30), (0, 39), (0, 46), (0, 47), (0, 49), (0, 51), (0, 53), (0, 55), (0, 57), (0, 59), (0, 61),
  (0, 62), (0, 71), (0, 78), (0, 79), (0, 81), (0, 83), (0, 85), (0, 87), (0, 89), (0, 91), (0, 93), (0, 94),
  (0, 103), (0, 107), (0, 110), (0, 111), (0, 113), (0, 115), (0, 117), (0, 119), (0, 121), (0, 123), (0, 125), (0, 126),
  (1, 127), (3, 127), (5, 127), (6, 127), (7, 127), (9, 127), (10, 127), (11, 127), (12, 127), (13, 127), (16, 127), (18, 127),
  (20, 127), (22, 127), (24, 127), (26, 127), (28, 127), (33, 127), (35, 127), (37, 127), (38, 127), (41, 127), (42, 127), (43, 127),
  (44, 127), (45, 127), (48, 127), (50, 127), (52, 127), (54, 127), (56, 127), (58, 127), (60, 127), (65, 127), (67, 127), (69, 127),
  (70, 127), (73, 127), (74, 127), (75, 127), (76, 127), (77, 127), (80, 127), (82, 127), (84, 127), (86, 127), (88, 127), (90, 127),
  (92, 127), (97, 127), (99, 127), (101, 127), (102, 127), (105, 127), (106, 127), (108, 127), (109, 127), (112, 127), (114, 127), (116, 127),
  (118, 127), (120, 127), (122, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xffff0000ffff0000ffff0000ffff0000ffff000000000000ffff0000000000000000ffffffffffffffffffffffff00000000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f000000000aaaaaaaaaaaaaaaaaaaaaaaa0000000000000000ffffffffffffffff
  | 1 => 0xff00ff0000000000ff00ff0000000000f000f000f000f0f0f0f0f0f0f0f0f000f000f000f000f000f000f000f000f000aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aa005500550055005500ff00ff00ff00ff000f000fffffffff000f000fffffffff000f000f000f000f000f000f000f000f
  | 2 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a050505050f0f0f0f050505050f0f0f0f00ff00ffffffffff00ff00ffffffffff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000
  | 3 => 0xf0f0f0fffffffff00000000000000000f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000f0f0f0f00000000ffffffff000000000f0f0f0f000000000f0f0f0f000000000f000f000f000f00ff00ff00ff00ff000f000f000f000f000f000f000f000f00
  | 4 => 0x50f050f050f050f050f050f050f050f050505050f0f0f0f050505050f0f0f0f0333f333f333f333f333f333f333f333f0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00000000000000000fff0fff000000000fff0fff000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0fffffffff0f0f0f0fffffffff
  | 5 => 0x5f005f005f005f005f005f005f005f0055ff55ff55ff55ff55ff55ff55ff55ff555f555f555f555f555f555f555f555f55555555ffffffff55555555ffffffff5555555555555555ffffffffffffffff555555555555555555555555555555555555555500000000ffffffff0000000055005500ff00ff0055005500ff00ff00
  | 6 => 0xa000a000a000a000a000a000a000a00088888888888888880000000000000000888888880000000088888888000000008880888088808880888088808880888088808880888088800000000000000000888088800000000088808880000000005fff5fff5fff5fff5fff5fff5fff5fff5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f
  | 7 => 0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000000000000000aa00aa0000000000aa00aa0000000000a0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000a0a0a0a000000000a0a0a0a000000000
  | 8 => 0xaaaa0000aaaa0000aaaa0000aaaa0000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aa00aa00aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0aaa0aaa0aaa0aaa00000000000000000aaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0aaa0aaa000000000aaa0aaa000000000aa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
  | 9 => 0xaaaaaaaaa0a0a0a0a0a0a0a000000000aaaaaaaaa000a000aaaaaaaaa000a000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa000000000000000000000000aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0aaaa0000aaaaaaa0aaaa0000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa8880aaaa8880aaaa8880aaaa8880
  | 10 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaa0a0a0a000000000aaaaaaaaaaaaaaaaa000a000a000a000aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaa00aa00aa00aa00aa00aa00aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0
  | 11 => 0xafafafaf0f0f0f0fafafafaf0f0f0f0faf0faf0faf0faf0faf0faf0faf0faf0faaffaaffaaffaaff00ff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ffaaaaaaaa00000000aaffaaff0000000000ff00ff00000000aaafaaaf000f000faaafaaaf000f000faaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 12 => 0xc800c800c800c800c800c800c800c800c800c800c800c800c000c000c000c000c800c800c000c000c800c800c000c000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000c080c080c080c080c080c080c080c080c000c000c000c000c000c000c000c000afafafafafafafaf0f0f0f0f0f0f0f0f
  | 13 => 0xc8c8c8c800000000c0c0c0c000000000c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0c0c0c0c0c0c0c0c0c8c0c8c0c8c0c8c00000000000000000c8c0c8c0c0c0c0c0c8c0c8c0c0c0c0c0c8c0c8c000000000c8c0c8c000000000c888c888c888c888c000c000c000c000c880c880c880c880c880c880c880c880
  | 14 => 0xcc00cc00c000c000c000c000c000c000c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0c8c8c8c8c8c8c8c80000000000000000c8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0c0c0c0c0c0c0c0c0c8c8c8c8c0c0c0c08888888800000000c8c8c8c8c0c0c0c00000000000000000c8c8c8c888888888c0c0c0c000000000
  | 15 => 0xcc88cc88cc00cc00cc88cc88cc00cc00cc80cc80cc80cc80cc80cc80cc80cc80cc80cc80cc80cc80cc00cc00cc00cc00cc80cc80cc80cc800000000000000000cc80cc80cc00cc00cc80cc80cc00cc00cc80cc8000000000cc80cc8000000000cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00c000c000cc00cc00c000c000
  | 16 => 0xccc0ccc0cc00cc00ccc0ccc0cc00cc00ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c00000000000000000ccc0ccc0c000c000ccc0ccc0c000c000ccc0ccc000000000ccc0ccc000000000ccc0ccc000000000c0c0c0c000000000ccc00000ccc00000ccc00000ccc00000cc88cc88cc88cc88cc00cc00cc00cc00
  | 17 => 0xccccccc0ccccccc0ccccccc0ccccccc0ccc8ccc8ccc0ccc0ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00cc00cc00ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0ccc0ccc0ccc0ccc0c000c000c000c000ccc0ccc0ccc0ccc00000000000000000ccc0ccc0ccc00000ccc0ccc0ccc00000
  | 18 => 0xcccccccccccccccc0000000000000000ccccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c0ccccccccc0c0c0c0c0c0c0c000000000ccccccccc0c0c0c00000000000000000ccccccccc000c000ccccccccc000c000cccccccc00000000cccccccc00000000cccccccc00000000c0c0c0c000000000
  | 19 => 0xeeeaeeeaeeeaeeeaeeeaeeeaeeeaeeeaeeeaeeea00000000eeeaeeea00000000eeeaccc0eeeaccc0eeeaccc0eeeaccc0eeea0000eeea0000eeea0000eeea0000eaaac000eaaac000eaaac000eaaac000cccccccccccccccccccccccccccccccccccccccccccccccccccccccc00000000ccccccccccccccccc000c000c000c000
  | 20 => 0xf0a0f0a0f000f000f0a0f0a0f000f000f00ff00ff00ff00ff00ff00ff00ff00ff000f000f000f000fffffffffffffffff000f000f000f000f000f000f000f000f000f000f000f0000000000000000000f000f00000000000f000f00000000000f0000000f0000000f0000000f0000000eeeecccceeeecccceeeecccceeeecccc
  | 21 => 0xf0f0f0f0f000f000f000f000f000f000f0f0f0f0a0a0a0a0f0f0f0f000000000f0f0f0f000000000fffffffffffffffff0f0f0f000000000f0f0f0f000000000f0f0f0f0000000000000000000000000f0f0a0a0f0f0a0a0f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0a0f0a0f0a0f0a0f000f000f000f000
  | 22 => 0xfa00fa00f000f000f000f000f000f000f33ff33ff33ff33ff33ff33ff33ff33ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00fff0fff0ff00ff00fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0a0a0a0a000000000f0f0f0f0f0f0f0f00000000000000000
  | 23 => 0xfaaafaaafaaafaaa0000000000000000faaafaaaf000f000faaafaaaf000f000faaafaaaf000f000aaaaaaaa00000000faaaf000faaaf000faaaf000faaaf000faaa0000faaa0000faaa0000faaa0000faa0faa0f000f000faa0faa0f000f000fa00fa00fa00fa00f000f000f000f000fa00fa00f000f000fa00fa00f000f000
  | 24 => 0xfaf0faf0faf0faf0f0f0f0f0f0f0f0f0faf0faf0faf0faf0aa00aa00aa00aa00faf0faf0faf0faf00000000000000000faf0faf0f0f0f0f00000000000000000faf0faf000000000faf0faf000000000faf0faf000000000f0f0f0f000000000faaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaaf000f000f000f000
  | 25 => 0xfafafafafafafafaf0f0f0f0f0f0f0f0fafafafaf0f0f0f0fafafafaf0f0f0f0fafafafaf0f0f0f0f0f0f0f0f0f0f0f0fafafafaf0f0f0f0aaaaaaaa00000000fafafafaf0f0f0f00000000000000000fafafafaaaaaaaaaf0f0f0f000000000fafafafa00000000f0f0f0f000000000faf0faf0faf0faf0faf0faf0faf0faf0
  | 26 => 0xff05ff05ff05ff05ff0fff0fff0fff0fff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000ff00ff00f000f000f000f000f000f000ff00ff0000000000ff00ff0000000000ff00ff00000000000000000000000000ff000000ff000000ff000000ff000000fcc0fcc0f000f000fcc0fcc0f000f000
  | 27 => 0xffa0ffa0ffa0ffa0ff00ff00ff00ff00ffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0ffa0ffa0ffa0ffa00000000000000000ffa0ffa0ff00ff00ffa0ffa0ff00ff00ffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0ffa0ffa000000000ffa0ffa000000000ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f
  | 28 => 0xfff0fff000000000f0f0f0f000000000fff00000fff00000fff00000fff00000ffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ff00ff00ff00ff00ffaaffaaaaaaaaaaff00ff0000000000ffaaffaa00000000ff00ff0000000000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
  | 29 => 0xfff0fff0fff0fff00000000000000000fff0fff0fff00000fff0fff0fff00000fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0ff00ff0000000000fff0fff0f0f0f0f00000000000000000fff0fff0f000f000fff0fff0f000f000fff0fff000000000fff0fff000000000
  | 30 => 0xffff0000ffff00000000000000000000fffafffafffafffafff0fff0fff0fff0fffafffa00000000fff0fff000000000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00000fff00000fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f000f000f000f000
  | 31 => 0xffffaa00ffff0000ffffaa00ffff0000ffffa0a0ffffa0a0ffff0000ffff0000ffffa0a0ffff0000ffffa0a0ffff0000ffff5555ffff5555ffff5555ffff5555ffff0fffffff0fffffff0000ffff0000ffff0f0fffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000aaaa0000aaaa0000
  | 32 => 0xffffccc0ffff0000ffffccc0ffff0000ffffccc0ffff0000ffffc0c0ffff0000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000ffffaaaaffffaaaa0000000000000000ffffaaaaffff0000ffffaaaaffff0000ffffaaa0ffffaaa0ffffaaa0ffffaaa0ffffaaa0ffffaaa0ffff0000ffff0000
  | 33 => 0xfffffaaafffff000fffffaaafffff000fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000fffff0f0ffff0000fffff0f0ffff0000fffff000fffff000fffff000fffff000ffffccc0ffffccc0ffffccc0ffffccc0ffffccc0ffffccc0ffff0000ffff0000ffffccc0ffffccc00000000000000000
  | 34 => 0xfffffff0ffff0000fffff0f0ffff0000ffffffa0ffff0000ffffffa0ffff0000ffffff00ffffff00ffffff00ffffff00ffffff00ffff0000ffffff00ffff0000fffffafafffff0f0ffff0000ffff0000fffffafaffffaaaafffff0f0ffff0000fffffafaffff0000fffff0f0ffff0000fffffaf0fffffaf0ffff0000ffff0000
  | 35 => 0xffffffff333f333fffffffff333f333fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff00ff00ff00ff00ff00ff00ffffffffff00000000ffffffff00000000ffffffff000000000000000000000000fffffff0fffffff0fffffff0fffffff0fffffff0fffffff0ffff0000ffff0000fffffff0ffff0000fffffff0ffff0000
  | 36 => 0xffffffffccc0ccc00000000000000000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000ffffffffaaaaaaaa0000000000000000ffffffffaa00aa00aa00aa00aa00aa00ffffffffa0a0a0a0ffffffff00000000ffffffffa0a0a0a0a0a0a0a0a0a0a0a0ffffffffa000a000ffffffffa000a000
  | 37 => 0xfffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f00000fffffffff0f00000fffffffff000f000fffffffff000f000fffffffff000f000f000f000f000f000fffffffff0000000fffffffff0000000ffffffffccc0ccc0ffffffffccc0ccc0
  | 38 => 0xffffffffffffffff5555555555555555ffffffffffffffff0000000000000000fffffffffffff000fffffffffffff000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffff00000000fffffffffff00000fffffffffff00000ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ff00ff00ff00ff00
  | 39 => 0xfffffffffffffffff000f000f000f000fffffffffffffffff000f00000000000ffffffffffffffffccc00000ccc00000ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffa0a0a0a000000000ffffffffffffffffa000a000a000a000
  | 40 => 0xffffffffffffffffffffffff00000000ffffffffffffffffffff0000ffff0000ffffffffffffffffff00ff00ff00ff00ffffffffffffffffff000000ff000000fffffffffffffffff0f0f0f000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xe1f0e1f0e1f0000000000000000003e0ff01f07f80f83f8000004cc64cc64cc70000000000000000018e7078c7383c639c3f00000055c055c056e0000000000000000000374f801ba7c00dbef00000001fffffffffffffffffff0000000000003ffffffffffff
  | 1 => 0x80ff01ff01ff01fffffffffffff801fffc00fffe007fff003fff807f800000ff800000000000000000fffe000000003fff80000020003ffffffffffffffffffffffe000000fffffffffffffffffff0001fffe0001fffffffffffffff0000007fffffc000001ffffff
  | 2 => 0x700070007000b8000000000000000fc00003e00001f00007bc7840f040f078f07fffffffffffc1f01800f806007c03f83e03fe0c0ffffc180fffffffffffffffe01800fffffff806001fffffff06060c060c060c03fffffffffff00c007806001c03000e018003
  | 3 => 0xf0f00001e0f00000000000000003e03fc0000000f807f00000006060c064cc64cc70000000000001c01e00e0078c7383c639c3f03030603060306038000000000000e00f007003c03801e01c01f8000e02ae000e02b70000000000000001f801ba7c00003e006df7
  | 4 => 0x8f0fffff1e0ffffffffffffffff83e03fffffffe0f807fffffffc7878f07fffffffffffffffffffc1f01fe0f807fffffffffffffe3c3c783c783c783fffffffffffe0f80ff07c03f83e01fc1f01fe1e1e3c1e000000000000000000007c07f83e01fc000000000000
  | 5 => 0x1700570057005b800000000000000cfc001d3e000e9f0006fb800980ab802980adc0000000000000061e006e9f000743801b7dc004c014c014c01460000000000000030f0007438003a1c001a076640cce6cc40cce3fffffffffff38c6001c63e1ce30200718f03
  | 6 => 0x33330000ffff0000000000000001c63c3c000001ffffff0000001999800033398000000000000000e31e1e00000038c7c38000000c0c181c387c387c000000000000700f003807c07c1fe03e0fe006060c0e0c0e0c0e0000000000003807801c03e00e01f00700f00
  | 7 => 0x3333ffff00000000000000000001c63c3ffffffe0000000000005999b339fffffffffffffffffffce31e1e718f87ffffffffffffecccd99cd99cd99c7ffffffffffe718f0f38c7c39c63e1ce31e066666cce6000000000000000000038c7879c63e1c000000000000
  | 8 => 0x3f3f7e7f00000000000000000001fe3ffcff1ffe0000000000001f9f80003f3f8000000000000000ff1ffe0000003fc7ff8000000f0f1e1f1e1f1e1f8000000000007e0ff03f07fc1f83fe0fc1ff96667fffecce7fffffffffffffff38c787ffffffce31f0fffffff
  | 9 => 0x4c4c988c988c988e0000000000063843c31c20f18e1078c7087e26244cc64c444cc70000000000031c21818e7078c70830639c3f35f5ebe5ebe5ebe4ffffffffffff93f33fc9f84fe4fc27f27e20f7e7efcfefcfefcfffffffffffff3fc7ff9fe3ffcff1ffe7f8fff
  | 10 => 0xff68fea8fffffffffffffffffffffe7303ff22c1ffffffffffffffb47f547f547f523fffffffffffff3981ff9160ffc8b07fe4821fda00003fffc000000000000001ff9cc00000007fffffc000000e0c1c3e1c141c3e000000000000f80e007c1fe03e02201f07f00
  | 11 => 0x7070e0f0e0f0e0f0000000000007c07c03e03f01f01f80f80f807fb7ff57ff57ff57ffffffffffffff39ffff917fffc8bfffe4bfffdaffaaffaaffa97fffffffffffff9ccfffc8b3ffe459fff2417fed1fffffd51fffffffffffffffffce607ffffffff22c1ffffff
  | 12 => 0x4000000000000000000000000000001c0000000000000000000000002000000000000000000000000000000007000000003fdfffbfffbfffbfffffffffffffff9fffffcfffffe7fffff3ffffef7fdf7fdf7fdebfffffffffffffcfe7ffe7f9fff3fcfff9f0b
  | 13 => 0x8001000100010000000000000001800000c000006000003000000100210000000000000000000000001c000e06000000000000000080000010800000000000000000000e00000000038180000000000008000800090000000000000000000003800001c00000cf0
  | 14 => 0x8701070107010b8000000000000180fc00c03e00601f00307b804200820082008500000000000000c06000601800300c00183d002100410000000000000000000000603000300c0000000000000010800000208000000000000000003018000000000c030000000
  | 15 => 0x90015001500150000000000000018c0000dd00006e80003680004800a80000000000000000000000c600006e800000000000000024000000540000000000000000006300000000001ba000000011f1e3e1e3e1e3e1ffffffffffff07f07f83f81fc1fc0fe0fe0ff
  | 16 => 0x94015400000000000000000000018cc000dd30000000000000004a008200aa008500000000000000c66000601800374c00183d0025000000550000000000000000006330000000001ba60000000012602a602a602a300000000000003187801ba1c00dd0e006d03
  | 17 => 0x4a00aa00aa00ad00000000000000c660006e9800374c001b7d002500550054005400000000000000633000374c001ba0000da00012802a80208021400000000000003198001ba6000c0300060f4
  | 18 => 0x9401540154015a000000000000018cc000dd30006e980036fa004a000000aa000000000000000000c66000000000374c000000002100410041004280000000000000603000300c001806000c1e80000008000800090000000000000000000003800001c00000cf0
  | 19 => 0x97010401040000000000000000018cfc00c030006018000000004b808000ab808000000000000000c67e00600000374f8018000025c0000055c00000000000000000633f000000001ba7c000000012e0000000000000000000000000319f8000000000000000000
  | 20 => 0x97015700000000000000000000018cfc00dd3e000000000000004b800000ab800000000000000000c67e00000000374f8000000025c0540054005400000000000000633f003740001ba0000da00012e0208020802140000000000000319f801806000c0300060f4
  | 21 => 0x97015701570000000000000000018cfc00dd3e006e9f000000004b80ab8000000000000000000000c67e006e9f0000000000000025c055c041000000000000000000633f00374f8018060000000012e02ae020002000000000000000319f801ba7c00c000006000
  | 22 => 0xf9f1e0f015700000000000000003f8ffc1f00fe006e9f00000007cf80000f0780000000000000001fc7fe00000007c03f80000020e5c180c1d5c1807ffffffffffe01e33f00c003807ba7c030006012e02ae02ae02b70000000000000319f801ba7c00dd3e006df7
  | 23 => 0xb3b7667367776671fffffffffff9c7bcfce31f0e71ef9f38c781d9d9b3b9b3b9b3b8fffffffffffce3de1e71ef8738f7c39c7bc0e3e7c7d7c783c783fffffffffffe0fe3ff07f77f83e01fc1f01ff1f3e3c1e3ebe3c1ffffffffffff07f1ff83e01fc1fddfe0f80ff
  | 24 => 0x8081008100800000000000000003003001800c00c0060000000000000000000000400000000000000000000000000000000003c00000000000000000000000000000000000000000000000000001676eceeecce6cce3fffffffffff38f79f9c7be7ce31f0e718f03
  | 25 => 0x4000400040000000000000000000001c00000e000006000000002000000000000000000000000000000e000000000000000000000000100000000000000000000000000000000380000000010102010201020180000000000006006003001801800c00c00f8
  | 26 => 0x80810081048100c0000000000003003001800c00c0e6006007c0404000008240000000000000000180180000000060730000000000080108000000000000000000000000e00070300000000000000000008000800090000000000000000000003800001c00000cf0
  | 27 => 0x80a0000100800000000000000003003380000000c006000000004040824082408260000000000001801800c0e6006073003033e02020412040204030000000000000c00c006073003001801801f01010209000000000000000000000600600303980000000000000
  | 28 => 0x80a10081008100c0000000000003003381800c00c006006007c040508040021000000000000000018019c0c006000070300000002028402000000000000000000000c00ce060030000000000000010140084201000000000000000006006700038181800c0000000
  | 29 => 0x2020000000000000000000000001803000000000000000000000040508250804080600000000000018019c0c0e6606003003003e02028412800000000000000000000c00ce06073300000000000001014201020942018000000000000600670300180181ccc0c00f8
  | 30 => 0x2020406040604060000000000001803000c01e00600f003007001010000020300000000000000000c018000000003007800000000808101810181018000000000000600c003007801803c00c01c004040000080c00000000000000003006000000000c01e00000000
  | 31 => 0x2022406040624060000000000001803038c01e00600f063007001010203020302034000000000000c01800600f003007801803bc0808101810181018000000000000600c003007801803c00c01c00404080c000000000000000000003006001803c00000000000000
  | 32 => 0x2828000050680000000000000001b033000000006c0f600000001414000008040000000000000000d819800000000600300000000a001400140014000000000000006c00003600001b00000d80000404480c480c080c0000000000003006071803c18c01e00600e00
  | 33 => 0x2828406050684060000000000001b03300c01e006c0f603007001414080428340806000000000000d819800c00603607b003003e0a0a0402000000000000000000006c0cc0060030000000000000050500000a0d00000000000000003606600000000d81ec0000000
  | 34 => 0x282850681008100c000000000001b03300d81ec00c006006007c1414283400000000000000000000d819806c0f600000000000000a0a141a000000000000000000006c0cc03607b000000000000005050a000a0d0a000000000000003606601b00000d81ec06c0000
  | 35 => 0x2a2854685468546c000000000001b43300da1ec06d0f6036877c1415283428352836000000000000d8199c6c0f603607b31b03be0a0a141a141a141b0000000000006c0cc03607b01b03d80d81df05050a0d080c080c0000000000003606601b03d80c01e00600e00
  | 36 => 0x2a2a100800000000000000000001b433381800c0000000000000151500002a350000000000000000da199c0000003687b30000000a8a8000151a80000000000000006d0cce0000001b43d9800000054540000201000000000000000036866700000001800c0000000
  | 37 => 0x2a2a546a00000000000000000001b43338da1ecc000000000000151508042a350806000000000000da199c0c00603687b303003e0a8a8402040204030000000000006d0cce06003003001801801f054542010201000000000000000036866703001801800c0000000
  | 38 => 0x15152a352a352a36800000000000da199c6d0f663687b31b43be8a8a951a951a80000000000000006d0cce3687b31b43d980000005454a8d400000000000000000003686671b43d98000000000000
  | 39 => 0x28bf517f517f517f800000000001b1bffcd8dffe6c6fff3637ff945f800028bf8000000000000000d8dffe0000003637ff8000000a0a141a141a141b0000000000006c0cc03607b01b03d80d81df05000a000a000a000000000000003600001b00000d800006c0000
  | 40 => 0x40c081800000000000000000000601c00300e0000000000000002060000040c0000000000000000300e000000000c038000000001000200020002000000000000001800000c0000060000030000005454a8d4a8d4a8da000000000003686671b43d98da1ecc6d0efa
  | 41 => 0x40c481808184818000000000000601c0c300e001807018c0380061e1c3c1c3c1c3c0ffffffffffff03e01f81f007c0f803e07c00f03020603fffffffffffffffffff807000c038007fffffffffffe818103010301030000000000000c03800601c00300e001807000
  | 42 => 0x4ccc00000000000000000000000639c3c000000000000000000026424c824c004c000000000000031cc0618e6018c7000063800013002600260026000000000000018e0000c7000063800031c0000818903090301030000000000000c03818601c06300e001807000
  | 43 => 0x4ccc81808180818000000000000639c3c300e001807000c03800266600824cc600000000000000031ce1e0006018c7383c000000333300003fffffffffffffffffff8e70f00000007fffffffffffe999800013318000000000000000c7387800000031ce0f0000000
  | 44 => 0x4ccc998c998c998e00000000000639c3c31ce0f18e7078c7387e26664cc64cc600000000000000031ce1e18e7078c7383c00000013332663004100000000000000018e70f0c7383c0018060000000999933180000000000000000000c73878639c1e0000000000000
  | 45 => 0x40d081808180818000000000000601cc0300e001807000c038006bebd7cbd7cbd7c9ffffffffffff27e67f93f09fc9f84fe4fc41f3f3e7e3e7e3e7e3ffffffffffff8ff0ffc7f83fe3fc1ff1fe1ff9f9e3c1f3f1e3c1ffffffffffffc7f87f83e01ff1fe0fe0f80ff
  | 46 => 0x4000800080008000000000000006000003000001800000c00000206a40c040ea40c000000000000300e661807000c03f4c601c001034207420602060000000000001807300c03f40601c00300e00081a1030103a1030000000000000c03980601c00300fd01807000
  | 47 => 0x40d781d70000000000000000000601ccff00fd3e000000000000206bc0c040ebc0c000000000000300e67f807000c03f4fe01c001035e0600055c00000000000000180733fc03800001ba7c000000818103010301030000000000000c03800601c00300e001807000
  | 48 => 0x4cdc000099dc000000000000000639cfc00000018e7ef8000000266e00004cc600000000000000031ce7e0000000c7383c0000001035e075e075e076e0000000000180733fc03f4fe01fa7f00fbee81af03af0301030000000000000c0399fe01fa7f00e001807000
  | 49 => 0x4cdc99dc998c998e00000000000639cfc31cfdf18e7078c7387e266e4cee00a800a80000000000031ce7e18e7ef8003740001b4013372677000000000000000000018e73f0c73f7c000000000000099b933180000000000000000000c739f8639c1e0000000000000
  | 50 => 0x4cdf998c0000000000000000000639cfff1ce0f0000000000000266f80abccc600000000000000031ce7fe006e9fc7383c0000001337c000266300000000000000018e73ff000000639c1e000000099b933b933b933bc00000000000c739f8639fbe31cfdf18e7dfc
  | 51 => 0x4cdf99df998c998e00000000000639cfff1cfdff8e7078c7387e266fccc64cefccc70000000000031ce7ff8e7078c73f7fe39c3f1337e663266326638000000000018e73ffc7383c639c1e31ce1f899bf331802ae000000000000000c739ffe39c1e000dd3e000000
  | 52 => 0x70f00000e1f00000000000000007c1fc00000001f07f800000003878000000000000000000000003e0fe000000000000000000001c00380038003800000000000001f00000f800007c00003e00000d1d10301a3d1030000000000000f63e60601c003d8fec1807000
  | 53 => 0xf3f0e7f0e7f3e7f1ffffffffffffc7fc03e3ff01f1ff87f8ff81b87870f870f870f8000000000003e0fe01f07f80f83fc07c1fc01c3c387c00000000000000000001f07f00f83fc00000000000000e1e103010301030000000000000f83f80601c00300e001807000
  | 54 => 0x70f40104e1f4010a000000000007c1fcc000c031f07f9800307a387a000070fa0000000000000003e0fe60000000f83fcc0000003cfcf9fcf9fcf9fc7ffffffffffff1ff0ff8ffc3fc7fe1fe3fe07e7e7cfe6cce6cce3ffffffffffff8ff87fc7fe1ce31f0e718f03
  | 55 => 0x70f4e1f4e1f0e1f0000000000007c1fcc3e0ff31f07f80f83f80387a70fa00820085000000000003e0fe61f07f9800300c00183d1c3d387d00000000000000000001f07f30f83fcc0000000000000e1e9c3e1c3e9c3e000000000000f83f987c1fe03e0ff31f07f00
  | 56 => 0x70f7e1f0e1f0e1f0000000000007c1fcffe0ff01f07f80f83f80387b80abf0f80000000000000003e0fe7e006e9ff83fc00000001c3dc000387c0000000000000001f07f3f0000007c1fe00000000e1e9c3e9c3e9c3f400000000000f83f987c1fe63e0ff31f07ff4
  | 57 => 0x7cfc0000998c0000000000000007f9ffc00000018e70780000003e007c007c007c00000000000003fc0001fe0000ff00007f80001c3df87df87c387c000000000001f07f3ff83fcffc1fe03e0fe00e1efc3e1c3efc3e000000000000f83f9ffc1fe03e0ff3ff07f00
  | 58 => 0x7cfc998ce1f00000000000000007f9ffc31ce0f1f07f800000003e7e4cc600000000000000000003fcffe18e70780000000000001f3f20603e7f2060000000000001fe7ff0c038007f9ffe300e000f9f80001f3f8000000000000000ff3ff80000003fcfff0000000
  | 59 => 0x7cfcf9fc00000000000000000007f9ffc3fcfff00000000000003e7e7c007cfe7c00000000000003fcffe1fe0000ff3ffc7f80001f3f387c3e7f387c000000000001fe7ff0f83fc07f9ffe3e0fe00f9f93319f3f9331c00000000000ff3ff8639c1e3fcfff18e70fc
  | 60 => 0x7cfcf9fcf800f800000000000007f9ffc3fcfff1fe0000ff00003e7e7cfe70f870f8000000000003fcffe1fe7ff8f83fc07c1fc01f3f3e7f26632663800000000001fe7ff0ff3ffc639c1e31ce1f8f9f9f3f90301030000000000000ff3ff87f9ffe300e001807000
  | 61 => 0x7f00fe0000000000000000000007fe0003ff00000000000000003e7ffcfffcfe7cff000000000003fcfffffe7fffff3ffc7f9fff1f3fc0003e7f0000000000000001fe7fff0000007f9ffe0000000f9f9f3f9f3f9f3fc00000000000ff3ff87f9ffe3fcfff1fe7ffc
  | 62 => 0x7f3ffe7ffe00fe00000000000007fe3fffff1fffff8000ffc0003f99ffffff007f00000000000003ff1e1fffffffffc0007fe0001fc03f803f803f80000000000001ff8000ffc0007fe0003ff0000fe01fc000000000000000000000ffc0007fe0000000000000000
  | 63 => 0x7f90fe00ff50fe00000000000007ff8c03ff0001ffee80ffc0003fc27f827f007f00000000000003ffc061ffe018ffc0007fe0001fe13f803fc13f80000000000001ffe030ffc0007ff8063ff0001fed1fd51fd51fd48fffffffffffffce607fe4583ff22c1ff9208
  | 64 => 0x7f97ff5700000000000000000007ff8cffffdd3e0000000000003fcbff007fabff00000000000003ffc67fff8000fff74fffe0001fe53fd53fd53fd6800000000001ffe330fff74c7ffba63ffdbe8ff29fea9fc01fc0000000000000fff1987ffba63ff0001ff8000
  | 65 => 0x7f28fe00fe68fe00000000000007fe3303ff0001ff8f60ffc0003f947f007f047f00000000000003ff1981ff8000ffc0307fe0001fe5ffd5ffd5ffd6e00000000001ffe33ffff74ffffba7fffdbeeff2ffeaffc01fc0000000000000fff19ffffba7fff0001ff8000
  | 66 => 0x7fc0ff80ff80ff80000000000007ffc003ffe001fff000fff8003f947f347f347f36000000000003ff1981ff8f60ffc7b07fe3be1fca3f9a3f803f80000000000001ff8cc0ffc7b07fe0003ff0000fe51fcd00000000000000000000ffc6607fe3d80000000000000
  | 67 => 0x7fd7ff80ffd7ff80000000000007ffccffffe001fffe9ffff8003fe67fc67fc67fc7000000000003ffe1e1fff078fff83c7ffc3f1ff33fe33f803f80000000000001fff0f0fff83c7fe0003ff0000ff99fc01ff19fc0000000000000fff8787fe0003ffe0f1ff8000
  | 68 => 0x7fdfff8cfe00fe00000000000007ffcfffffe0f1ff8000ffc0003fefffabffc67f00000000000003ffe7ffffee9ffff83c7fe0001ff7ff803fe33f80000000000001fff3ffffc0007ffc1e3ff0000ffb9ffb9fc01fc0000000000000fff9f87fffbe3ff0001ff8000
  | 69 => 0x7ffcfe00ff8cfe00000000000007ffffc3ff0001fff078ffc0003ffa7f007ffa7f00000000000003fffe61ff8000ffffcc7fe0001ffc3ffc3ffc3ffc000000000001ffff00ffffc07fffe03fffe00ffe1fc01ffe1fc0000000000000ffff807fe0003ffff01ff8000
  | 70 => 0x7fff000000000000000000000007fffffc0000000000000000003ffe7ffe7ffe7fff000000000003ffffe1fffff8fffffc7fffff1fff3fff3f803f80000000000001fffff0fffffc7fe0003ff0000fff9fc01fff9fc0000000000000fffff87fe0003fffff1ff8000
  | 71 => 0xffffaf97ffffaf93ffffffffffffffffff27e13fffffffc9f883ffffb339b339b338fffffffffffffffffe718f8738c7c39c63c0ffffc783c783c783ffffffffffffffffff07c03f83e01fc1f01fefffe0001fffe000000000000000ffffff8000003fffffe000000
  | 72 => 0x7fff015001500150000000000007fffffc00dd00006e800036803fff80827fff8000000000000003fffffe006018ffffff8000001fffc04100410042800000000001ffffff00300c001806000c1e8fffe0201fffe020000000000000ffffff8018003fffffe006000
  | 73 => 0x7fff506800000000000000000007fffffcd81ec00000000000003fff80abffff80adc00000000003fffffe006e9fffffff801b7ddfffc055ffffc000000000000001ffffff00374fffffffc000000fffe02ae0000000000000000000ffffff801ba7c000000000000
  | 74 => 0x7fff8180ffff8180000000000007ffffff00e001ffffffc038003fffc0c040c040c0000000000003ffffff807000c03800601c001fffe0003fffe000000000000001ffffffc000007ffffff000000fffea0d1fffea0d800000000000ffffff9b03d83fffffe6c0ef8
  | 75 => 0x7fff998cffff998e000000000007ffffff1ce0f1ffffffc7387e3fffccc67fff8000000000000003ffffff8e7078ffffff8000001fffe66326632663800000000001ffffffc7383c639c1e31ce1f8ffff3001ffff300000000000000ffffffe380003ffffff8e0000
  | 76 => 0x7ffffe00ffff0000000000000007ffffffff0001ffffff0000003ffffc007ffffc00000000000003fffffffe0000ffffffff80001ffff87c3ffff87c000000000001fffffff83fc07ffffffe0fe00ffffc3e1c3e1c3e000000000000fffffffc1fe03e0ff01f07f00
  | 77 => 0xfffffffffea8fea47fffffffffffffffffffffffff9160ffc9043fffffff80000000000000000003ffffffffffff0000000000001fffffe03fffffe0000000000001fffffffff8007ffffffffe000fffffc01fffffc0000000000000ffffffffe0003ffffffff8000
  | 78 => 0x7fffffff01570000000000000007fffffffffffe006e9f0000003fffffff80000000000000000003ffffffffffff0000000000001fffffffc0410000000000000001ffffffffffff8018060000000fffffffe0200020000000000000ffffffffffffc00c000006000
  | 79 => 0x7fffffff81808180000000000007ffffffffffff807000c038003fffffffc0c00000000000000003ffffffffffffc038000000001fffffffd4001400000000000001ffffffffffff9b00000d80000fffffffe02ae02b700000000000ffffffffffffc00dd3e006df7
  | 80 => 0x7ffffffffe00fe00000000000007ffffffffffffff8000ffc0003ffffffff0f870f8000000000003fffffffffffff83fc07c1fc01ffffffff8003800000000000001fffffffffffffc00003e00000ffffffff3318000000000000000fffffffffffff1ce0f0000000
  | 81 => 0xfffffffffffe000000000000000ffffffffffffffffffe000000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x786f0de18000003f0ef81f877c0fc3f8c0000000000000000000333e67ccc000001ce737ae739bd739dbf00000000000000000000ff5febfc0000005bf35fadf9afd6fdbee0000000000000000000001fffff0000000000003ffefffffff7f
  | 1 => 0x780700e01800f7580076d4003b6a001b6c0000000000000000003c00007000007bac000800001db500001000000000000000000001fffffffe000000fffbfffffdffffffffe0000000000000000000ffe003ff0000007ffdffc000001ffffbf
  | 2 => 0x788790f21e01e01ec0f007e07803f03c07380000000000000000000000790f000000000000003c01f81e019c0000000000000000061ffc0c7fe018009fffbff8060017ffff7e00000000000000000300300600c00c004806001403000a018003
  | 3 => 0x788000f20001e01ec00000007803f0000200000000000000000030430e67ccc0c00e406003ae739bd739dbf000000000000000001821843086006007203001d01800e80c01c800000000000000000f17fa1e5fe03c03dadf9afc0f007eb7edf7
  | 4 => 0x78fff0f3ff81e01efffeffe07803fffffff800000000000000003c43cfffffc0f00f607803ffffbffffffffc00000000000000001e21e43c87807807b03c01f81e00fc0f01ce00000000000000000f10f20000003c03d81e00fc000000000080
  | 5 => 0x1f99f93f27e0de1dfc6f197e378cbf1bc4f380000000000000000cc9fe9987f8630e1ab7eebf18c642adfb6dc0000000000000000664660cc19831870d18c6428c632146312060000000000000000000330000cc0000000c61214000000318903
  | 6 => 0x199000ffe000c61c34001001ffffff00002000000000000000000cc800198000630e1a00080018c64280000000000000000000000604603c37863007041806407e1ff03f0fe300000000000000000302300600c01803820c03200601900300900
  | 7 => 0x1997ff000000c61c37fffffe00080000004000000000000000000cc8cc7ffffc630e1a318c85ffffffffffdfc0000000000000000664660cc19831870d18c6428c6321463120600000000000000003323300000018c3868c63214001000000000
  | 8 => 0x1f99f9000000de1dfc6f197e00080000004000000000000000000fcc001f90006f0efe0008001bc65f80001000000000000000000786784f09e03607761b065d0d832e86c13c80000000000000000332ffe663ff18c386ffffffc63190bffffbf
  | 9 => 0x462c638c718d3863ca9c22f54e117aa709760000000000000000201333c02cce903101ce737aa408a0739daf00000000000000000ae0ae15c2b893c22949e04aa4f025527820e00000000000000003f33f27e4fc1bc3bf8de32fc6f197e3789e7
  | 10 => 0x402402fffffd206202902281fff7ffffffbf8000000000000000201201402806903101481140a408a052048200000000000000001008003ff8014818800000007ffdffc0000800000000000000000804f0d00bc3a40c407e1df02902281f87f18
  | 11 => 0x583582b0560de07e12f03b81781dc0bc0d84000000000000000023d63dc7b8f69f31f74f917fa7c8bfd3e4bbc000000000000000106906a0d41b499889a4c8a2d2645169324160000000000000000804fff00bffa40c407ffdffe902281ffffbf
  | 12 => 0xffffffffffffffff945945000000909558485c540008000000407fffffffffffffffca2c00145000484aac000800121715000010000000000000000017ef7eefddfb7f9fffbfceffdfe77feff37de0000000000000000b36b3566acdbccfc6de67716f33b8b799b0b
  | 13 => 0xffffffffffffffffa0420440881201800100c4008062004032087fffffffffffffffcaacaa8000004a4abc252e2e0004000000203fffffffffffffffe556000aa80025255e000400094b8b8000081ffffffffffffffff28b28a514a21212ab090b8a8485c54242cf0
  | 14 => 0xffffffffffffffffa7ca7d4fa9f21f81ed0fc47e87e23f43f27bffffffffffffffffd32532a654c90cc0e486623a43311d21993d3fffffffffffffffe9929940000086607243311d0000000000101ffffffffffffffff4c90009940043303900000010cc474000040
  | 15 => 0xffffffffffffffffb85384708e12c19c1160dd00b06e805836887fffffffffffffffdc29c200000160ce08b06e800004000000003fffffffffffffffee14001c2000b067040004002c1ba00000001ffffffffffffffff4f94fa9f53e43f03da1f88fd0fc47e87e4f7
  | 16 => 0xffffffffffffffffbe5be5000002d99dd96cdd740008000000407fffffffffffffffdf2d32be54c96cceec866a3a5b375d21993d3fffffffffffffffef96001f2800b667760004002d9bae8000081ffffffffffffffff73a738e71ce58f386ac7ba1563dd0ab1ed13
  | 17 => 0xffffffffffffffffbf83f87f0fe2df08a56f892ab7c4955be493ffffffffffffffffdf2df2be57c96cceecb66eba5b375d2d9b7d3fffffffffffffffef96f95c2384b667765b375d2c1ba0160db21ffffffffffffffff7cb7ca995325b33bb2d9bae90cd4748664f4
  | 18 => 0xffffffffffffffffbfdbfd7faff2df9dfd6fdd7eb7eebf5bf6fbffffffffffffffffdfedfc3fd7f16fcefeb7cc955bf75fadf259ffffffffffffffffeff2ff5febfcb7e27b5bf35fadf9afd6fdbefffffffffffffffff7fb7faff5fe5bf3bfadfbafd6fdd7eb7edf7
  | 19 => 0xffffffffffffffffbfda654ca002df9dfd0cd474866a3a0000607fffffffffffffffdfed023fd4096fcefe806a005bf75fa019143fffffffffffffffeff6001fe800b7e77f0004002dfbafc000081ffffffffffffffff7fb000000005bf3bf8002000001000000000
  | 20 => 0xffffffffffffffffbfdbfd000002df9dfd6fdd7e0008000000407fffffffffffffffdfedfc3fd7f16fcefeb7cc955bf75fadf259ffffffffffffffffeff6e11c2384b7e77f5837402c1ba0160da21ffffffffffffffff7fb4ca995325bf3bfa19a8e90cd4748664f4
  | 21 => 0xffffffffffffffffbfdbfd7fa002df9dfd6fdd7eb7eebf0000607fffffffffffffffdfedfebf87f16fcefeb7eebf5be64aadf269ffffffffffffffffeff6ff532800b7e77f5bf75fa19a8e8000181ffffffffffffffff7fb7fa811025bf3bfadfbafd00d400806490
  | 22 => 0xffffffffffffffffbfd8797fa002df9dfc0f107eb7eebf0000607fffffffffffffffdfec000790016fcefe00080003c41f8000103fffffffffffffffeff6061fe818b7e77f00c402adfbafc030087ffffffffffffffff7fb7faff5fe5bf3bfadfbafd6fdd7eb7edf7
  | 23 => 0xffffffffffffffffbfd9987fa662df9dfc63190ab7eebf18c4a1ffffffffffffffffdce9ce39c73963ce1ab1ee8558f742ac7b44ffffffffffffffffeff6ff43c878b7e77f5bf75f81e20fc0f01cfffffffffffffffff7fb0f2ff43c5bf3bf81e20fd6fdd7e0780e7
  | 24 => 0xffffffffffffffffc46c4788e00530e34a9866d54c336a0000607fffffffffffffffe23623c4788e9871a54c336aa619b5530dbe3ffffffffffffffff01901a03407483880a419a0520cd02906c31ffffffffffffffff7fb7fa660cc5bf3bfadfbafc63190a318983
  | 25 => 0xffffffffffffffffd07506a0d41da0f612d07e81683f40b41f0c7fffffffffffffffe83a8340680ed07b09683f40a41da0520d863ffffffffffffffff41d01a83407683d84a41da05a0fd02906c31ffffffffffffffff88d88f11e23a61c69530cdaa9866d54c36f8
  | 26 => 0xffffffffffffffffd47c47a8f11db0f75a9876d56c3f6aa61b7c7fffffffffffffffea3c00547002d87bac000800b61fb50000103ffffffffffffffff55f55e034076d3ddeb69fb7520ed02906d31ffffffffffffffffa8fa8f51ea3b61eeb5b0fdaad87ed56c3ef8
  | 27 => 0xffffffffffffffffd5780088e005b4f7780010014c3b6a0000207fffffffffffffffea3ea3d47a8ed87bad6c3f6ab61fb55b0fbe3ffffffffffffffff51f51e23c476c3dd6b61fb5530edaa986df1ffffffffffffffffa8fa8e00000b61eeb5b0fda8001000000080
  | 28 => 0xffffffffffffffffd57c4788f11db4f77a9876d54c3b6aa61b7c7fffffffffffffffeabe23955002da7bbd4c3b6a1297170000303ffffffffffffffff55f11c000016d3ddea61db50002000000101ffffffffffffffffaaf2ab11c00b69eef094b8ba9876d40000c0
  | 29 => 0xffffffffffffffffd0740680d01da0f612907681483b40a41b0c7fffffffffffffffeabeabc4788eda7bbd6d3f6ea61db5530dbe3ffffffffffffffff55f55c000016d3ddeb69fb70002000000101ffffffffffffffffaaf88f55e23b69eef530edaada7edd4c36f8
  | 30 => 0xffffffffffffffffd47d06a8f41db0f75ad07e816c3f6ab41f2c7fffffffffffffffea3c00547002d87bac000800b61fb50000103ffffffffffffffff41d41a83507683d84b41fa05a0fd02d07c31ffffffffffffffffa0e80d41a03b41ec2520ed02d07e81483618
  | 31 => 0xffffffffffffffffd57d06aaf41db4f77ad07e816d3f6eb41f2c7fffffffffffffffea3ea3d47a8ed87bad6c3f6ab61fb55b0fbe3ffffffffffffffff51f51e835076c3dd6b61fb55a0fd02d07d31ffffffffffffffffa8fa8e00000b61eeb5b0fda8001000000080
  | 32 => 0xffffffffffffffffd47800a8e005b0f7580010016c3f6a0000207fffffffffffffffea3c00447002d87bac000800a61db50000103ffffffffffffffff501502a05416c0000b602005b01002d81041ffffffffffffffffaafaaf41a83b69eef5b4fdbad07e81683e98
  | 33 => 0xffffffffffffffffd47d06a8f41db0f75ad07e816c3f6ab41f2c7fffffffffffffffea3e23d4788ed87bad4c3b6ab61fb5530dbe3ffffffffffffffff51f11c000016c3dd6a61db50002000000101ffffffffffffffffa8f80d51e03b61eeb520ed02d87ed5483658
  | 34 => 0xffffffffffffffffd47d4788f11db0f75ad87ed54c3b6aa61b7c7fffffffffffffffea3ea3c0680ed87bad6c3f6aa41da0520da63ffffffffffffffff51f51c000016c3dd6b61fb50002000000101ffffffffffffffffa8fa8151ea0b61eeb5b03002d87ed56c0860
  | 35 => 0xffffffffffffffffd57d57aaf55db4f77ada7edd6d3f6eb69f7d7fffffffffffffffeabea3d57a8eda7bbd6c3f6ab69fb75b0fbe3ffffffffffffffff51f51ea3d476c3dd6b61fb55b0fdaad87df1ffffffffffffffffa8fa8f41a83b61eeb5b0fdaad07e81683e98
  | 36 => 0xffffffffffffffffd57c47000005b4f77a9876d40008000000407fffffffffffffffeabe0355780eda7bbd483b40b69fb7520d963ffffffffffffffff55e002ab8016d3dde0004005b4fdb8000081ffffffffffffffffaaf00111c00b69eef00020029876d4000040
  | 37 => 0xffffffffffffffffd57d57000005b4f77ada7edc0008000000407fffffffffffffffeabe23d5788eda7bbd4c3b6ab69fb7530dbe3ffffffffffffffff55f11e23c476d3ddea61db5530edaa986df1ffffffffffffffffaaf88f11c00b69eef530edaa9876d40000c0
  | 38 => 0xffffffffffffffffffe7feffdfffffeaa7ffefabfff7d5ffff9fffffffffffffffffeabeabd57aaeda7bbd6d3f6eb69fb75b4fbebffffffffffffffff55f55eab8016d3ddeb69fb75b4fdb8000181ffffffffffffffffaafaaf01a03b69eef5b4fdba907681483698
  | 39 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc007ff003fffffe000800ffffff8000103ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0ff1fe3fcffe114fff1257ff892bffc927
  | 40 => 0xffffffffffffffffe0660600000721e20390e6800000000000007ffffffffffffffff0300060600390f100000000e439a00000003ffffffffffffffff80180300601c84000e420007210003908001ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 41 => 0xffffffffffffffffe66e06ccf81f39e3cb90e681ce737ae43b2c7ffffffffffffffff0f30f61ec3f93f113c9f345e4f9a2f27d86fffffffffffffffff81981bfffffc87880e439a07ffdffffffeffffffffffffffffffc0cc0d81b03e43c40721cd0390e681c87618
  | 42 => 0xffffffffffffffffe6680000000739e3c80000000000000000007ffffffffffffffff32732e60cc39cc0e5ce623ae720087390293ffffffffffffffff98198330661ce4020e7200873900439c8049ffffffffffffffffccdccf81b03e73c79739cdeb90e681c87698
  | 43 => 0xffffffffffffffffe66e06c0d81f39e3cb90e681c87340e43b0c7ffffffffffffffff33532e670039cf1e486623ae739bd0000303ffffffffffffffff99a003fffffce78f20000007ffdffffffeffffffffffffffffffccd00199c00e73c7900000039ce6f4000040
  | 44 => 0xffffffffffffffffe66e67ccf99f39e3cb9ce6f5ce737ae73b7e7ffffffffffffffff33733e670039cf1e5ce737ae739bd0000303ffffffffffffffff99b99d32801ce78f2e739bd21988e8000181ffffffffffffffffccdcce00000e73c79739cde8000000000080
  | 45 => 0xfffffffffffffffff87606c0d81fe1fe1390f681c87b40e43b0c7ffffffffffffffff5f35f6bed7fb7f553dbf3d5edf9eaf6fdc7fffffffffffffffff9fb9ff3fe7fcff8fbe7f9bff3fcdff9fedffffffffffffffffffcfd0f39fc3ce7fc7d81e00ff9fe6fe0780e7
  | 46 => 0xffffffffffffffffff87f8ff1fe7ff08a7ff892bffc495ffe493ffffffffffffffffff3f037e7c0ffcffedc87b40ff3ffd721d963ffffffffffffffffe1de1b03607f87f84fc3fe0721ed0390ec31fffffffffffffffff0ec0de1b03fc3fc2721ed03f0ff81c87618
  | 47 => 0xffffffffffffffffffffff000007fffffffffffe0008000000407fffffffffffffffffff037ffc0fffffffc87b40fffffff21d963fffffffffffffffffff819fe801ffffffe43da02dfbafc000081ffffffffffffffffffcffdffbfffffd54fffdf57ffefabffff3f
  | 48 => 0xfffffffffffffffffe7800fce007f9ffd8001001fe7ffa0000207fffffffffffffffff3c00667003fcffec000800e73dbd0000103ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff81b03fffffffffffff90f681c87698
  | 49 => 0xfffffffffffffffffe7fe7ccf99ff9ffdbfcfff5ce7b7ae73b7e7fffffffffffffffff3ff3b8470bfcffedfe7ffa5837402c1b643fffffffffffffffff9ff9c00001fe7ff6ff3ffd0002000000101fffffffffffffffffcfcce00000ff3ffb739ede8001000000080
  | 50 => 0xfffffffffffffffffffe67000007ffffff9cf6f40008000000407ffffffffffffffffffdfee67003fffffeb7eebfe73dbd0000303ffffffffffffffffffe00333801ffffff000400739ede8000081fffffffffffffffffcffcff9ff3ff3ffb7f9ffebfcfff5fe7ffc
  | 51 => 0xffffffffffffffffffffffccf99fffffffffffffce7b7ae73b7e7fffffffffffffffffff33fffccfffffffce7b7afffffff39dbf3fffffffffffffffffff99f33e67ffffffe73dbd739edeb9cedf9fffffffffffffffffffcceff400fffffff39ede96fdd7e0000c0
  | 52 => 0xfffffffffffffffff87000f0c007e1fe10001001f87fc00000007ffffffffffffffffc3800000003f0ff080008000004000000003ffffffffffffffffe01e03c0781f84200fc22407e11203f09201ffffffffffffffffe8fc0dd1f03f63eeb721ed03d8fed5c87658
  | 53 => 0xfffffffffffffffff87786f3de7fe1fe13f0ff81f9ffc5fcff8dfffffffffffffffffc3bc3786f0ff0ff09f87fc0fc3fe07e1fc63ffffffffffffffffe1de1800001f87f84fc3fe00002000000001fffffffffffffffff0ec0d81b03fc3fc2721ed0390f681c87618
  | 54 => 0xfffffffffffffffffe7a65fce997f9ffd90cd475fe7ffa43327a7fffffffffffffffff3c007e7003fcffec000800ff3ffd0000103ffffffffffffffffe7de7bcf79ff9ff8dfcffe2fe7ff17f3fe37fffffffffffffffff3ef3c660ccfcffc6fe7ff1463190a318903
  | 55 => 0xfffffffffffffffffe7fe7f0de1ff9ffdbfcfff5f87fc0fc3fcc7fffffffffffffffff3ff3a654cbfcffedfe7ffa43351d21993d3fffffffffffffffff9ff9c00001fe7ff6ff3ffd0002000000101fffffffffffffffffcff0df9fc3ff3ffb7e1ff03fcfff5f87f58
  | 56 => 0xffffffffffffffffffff86f0de1ffffffff0ff81f87fc0fc3f8c7ffffffffffffffffffdfef86003fffffeb7eebffc3fe00000203ffffffffffffffffffe003c3001ffffff0004007e1ff00000001fffffffffffffffffcffcff9ff3ff3ffb7f9ffebfcfff5fe7ffc
  | 57 => 0xfffffffffffffffffe7800cce007f9ffd8001001ce7b7a0000207fffffffffffffffff03f07e0fc3fc8441fe4490ff22487f92493ffffffffffffffffffffffc3787fffffffffffffe1ff03f0ff31ffffffffffffffffffff0dfffc3fffffffe1ff03fffffff87f58
  | 58 => 0xfffffffffffffffffe7e67f0c007f9ffdb9cf6f5f87fc00000407fffffffffffffffff3f33800003fcffedce7b7a0004000000203fffffffffffffffff9f81bf3e07fe7ff6e43da07f9ffeb90ecb1fffffffffffffffffcf001f9c00ff3ffb0002003fcfff4000040
  | 59 => 0xfffffffffffffffffe7fe7000007f9ffdbfcfff40008000000407fffffffffffffffff3ff07e7fc3fcffedfe4c90ff3ffd7f92593fffffffffffffffff9fe1bf3f87fe7ff6fc3fe07f9ffebf0feb1fffffffffffffffffcfccff9f33ff3ffb739edebfcfff5ce76fc
  | 60 => 0xfffffffffffffffffe7fe7fc1f87f9ffdbfcfff5fe4c90ff24d27fffffffffffffffff3ff3f86f0ffcffedfe7ffafc3fe07e1fe63fffffffffffffffff9ff9f33e67fe7ff6ff3ffd739edeb9cedf9fffffffffffffffffcffcf81b03ff3ffb7f9ffeb90f681c87698
  | 61 => 0xffffffffffffffffff87f8000007ff08a7ff892a0000000000007ffffffffffffffffffffffe7fcfffffffffffffff3ffd7f9fff3ffffffffffffffffffe003f3801ffffff0004007f9ffe8000081fffffffffffffffffcffcff9ff3ff3ffb7f9ffebfcfff5fe7ffc
  | 62 => 0xffffffffffffffffff9ff9ff1fe7ff1dffff997fffcc95ffe4d3ffffffffffffffffffcbffff8ff3ff8e5bffffffffe64afff269ffffffffffffffffffe1fe3fc7f9ffc229ffe24afff1257ff924fffffffffffffffffff0ff0fe1fcffe114fff12556f892ab7c927
  | 63 => 0xffffffffffffffffffd7f8ff9fe7ff9cb7ff992bffee95ffe493ffffffffffffffffffe7feff8ff3ffc4f7ffe6bfffe24afff269fffffffffffffffffff3fe3feff9ffe27bffe24afff9affff92cfffffffffffffffffff4ff5febfdffed54fff5757ffababffdb2f
  | 64 => 0xffffffffffffffffffdffd000007ff9dffffdd7e0008000000407fffffffffffffffffeffc7fdff3ffceffffcc95fff75ffff259fffffffffffffffffff7ff7feffdffe77ffff75ffffbaffffdbefffffffffffffffffffbffbfe3fcfff3bffffbaffff992bffc9a7
  | 65 => 0xfffffffffffffffffffff8ffffe7ffffffff992bffffffffe4b3fffffffffffffffffffffc7ffff3ffffffffcc95fffffffff259fffffffffffffffffff7ff7feffdffe77ffff75ffffbaffffdbefffffffffffffffffffbffbfe3fcfff3bffffbaffff992bffc9a7
  | 66 => 0xffffffffffffffffffe7feffdfffffeaa7ffefabfff7d5ffff9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc7f9fffffffffffffff3257ff934ffffffffffffffffffffffe00000ffffffffffffc001000000080
  | 67 => 0xfffffffffffffffffffffeffffffffffffffffabffffffffffbffffffffffffffffffff7fffffffffff5f7fff7fffffbfffffffffffffffffffffffffffbffffc7f9fffafbfffbfffff1257ff934fffffffffffffffffffdff1ffffcfffd7dfff1257ffefffffc967
  | 68 => 0xffffffffffffffffffffffff1fe7ffffffffffffffcc95ffe4d3fffffffffffffffffffffefffff3ffffffffeebffffffffff279fffffffffffffffffffffe3ffff9ffffffffe64afffffffff92cffffffffffffffffffffffffe3fcfffffffffffffff992bffc9a7
  | 69 => 0xfffffffffffffffffffff8ffffe7ffffffff992bffffffffe4b3fffffffffffffffffffffc7ffff3ffffffffcc95fffffffff259fffffffffffffffffffdffbff7ffffffadffffeafffff57fffe7fffffffffffffffffffeff1ffbfcffffd6fff3257ffffabffc927
  | 70 => 0xfffffffffffffffffff800000007fffffc0010000008000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc7f9fffffffffffffff3257ff934ffffffffffffffffffffff1ffffcfffffffff3257ffffffffc967
  | 71 => 0xfffffffffffffffffffab8ffeae7fffffd27912bffffff49e0a3fffffffffffffffffffccc198333fffffe318c8518c6428c6240fffffffffffffffffffe1e43c879ffffff03c41f81e20fc0f01cffffffffffffffffffff001ffc00ffffff8002003fffffe000040
  | 72 => 0xfffffffffffffffffffb84708e17fffffd60dd00b06e805836887ffffffffffffffffffd32fff003fffffe866a3affffff8000303ffffffffffffffffffe99532a65ffffff43351d219a8e90cc9e9fffffffffffffffffff409ffd02ffffffa01a803fffffe806450
  | 73 => 0xfffffffffffffffffffd47000007fffffed87ed40008000000407ffffffffffffffffffdfefff7fbfffffeb7eebfffffffadfb7dfffffffffffffffffffeff7ff801ffffff5bf75fffffffc000181fffffffffffffffffff7fa00000ffffffadfbafc001000000080
  | 74 => 0xfffffffffffffffffffe06fff81fffffff90f681ffffffe43b2c7fffffffffffffffffff03606c0fffffffc87b40e43da0721d863fffffffffffffffffff803ffe01ffffffe424007ffffff908081fffffffffffffffffffa8fffea3ffffffdb0fdabffffff6c3ef8
  | 75 => 0xfffffffffffffffffffe67fff99fffffff9cf6f5ffffffe73b7e7fffffffffffffffffff33fff003ffffffce7b7affffff8000303fffffffffffffffffff99f33e67ffffffe73dbd739edeb9cedf9fffffffffffffffffffcc1fff30fffffff392043ffffffce4064
  | 76 => 0xfffffffffffffffffffff8ffe007ffffffff992bffffff0000207ffffffffffffffffffff07fffc3fffffffe4c90ffffffff92593fffffffffffffffffffe1bfff87fffffffc3fe07fffffff0feb1ffffffffffffffffffff0de1bc3fffffffe1ff03f0ff81f87f18
  | 77 => 0xffffffffffffffffffffff80500fffffffffffff481940a409447fffffffffffffffffffff800003ffffffffffff0004000000203fffffffffffffffffffffbfffffffffffffffeaffffffffffefffffffffffffffffffffff1ffffcfffffffff3257ffffffffc967
  | 78 => 0xffffffffffffffffffffff7fa007fffffffffffeb7eebf0000607fffffffffffffffffffffbf87f3ffffffffffff5be64aadf269ffffffffffffffffffffffd32801ffffffffffffa19a8e8000181fffffffffffffffffffffe81102ffffffffffffd00d400806490
  | 79 => 0xffffffffffffffffffffffc0d81fffffffffffffc87b40e43b4c7fffffffffffffffffffffe06003ffffffffffffe43da00000203fffffffffffffffffffffea0541ffffffffffffdb03002d81141fffffffffffffffffffffeff5feffffffffffffd6fdd7eb7edf7
  | 80 => 0xffffffffffffffffffffffff1fe7ffffffffffffffcc95ffe4d3fffffffffffffffffffffff86f0ffffffffffffffc3fe07e1fe63ffffffffffffffffffffffc0781fffffffffffffe13203f09301ffffffffffffffffffffff99c00fffffffffffff9cf6f40000c0
  | 81 => 0x1ffffffffffffffffffffffffc00ffffffffffffffffffe0000c0
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x9b471363447c9dcc6584
  | 4, 0 => 0x9b471486823acda389b469615f2b24a9dcb0b368e1848e3457cba94e9a2c2b51649a2c11d5f2d665218b0b368e26d344656b2cd2a5723abe566993b9615f2d44c990b0b3484b58c85856b1d0a6471c2c71f2a43f15960cd65822cb0af95bab9345859b419488b2c2c71487e2991d638f9541b4b0ad659254b04759b3e57c8b2c2be566943b9615f2b24d1dcb0af952229065857cb114e9a2c2cda38f9309215f2d6571ccb0ad659a689e4756b2b12c5523abe5488d2b1355f2d63b14872b2b7cb011a585
  | 4, 1 => 0x26d1c5e2808caf944a0cc2585a23e4ee642c2a91344721905638f95422cb0aa44694c9a4756a2cd345723acda38bc4e9616690952234b0af96a268c6585
  | 5, 0 => 0x9b3e5488d2c019a6cf96d1e4c85867cb599297321619f2d658244ec58692471f2a446961a38f95ca5cc85869b3f5f2d63a1619f2d6561d0b05368e3e5489a2b119a4af95bacd345867cb5992a84d161a38f952234b023693c71f2a4469619f2d6489d8b03968e3e5667938161a6cf9522791a586a23e566953b961a39047ca911a5869b35958952c11da6cf95d2cd345868e35960762c11d9f2f26aa44c85867cb7196b34d161a88d659a68a0476a1c71f2a437161a6cf970291345267cb597cb34d159a6cd63a1608e3869b471ac64238d1a38f96b1d8a64969b3e5c8b335961a6d1c7cb051a376
  | 5, 1 => 0x8e3e4f2642c08da6d287ca91065869bc71f2a446961a831c7ca911a5868e3e5487e2c14da38f96aa30c8586a1be5d0a446961a6cf946a0cc258695be5488d2c14d9f2c93c990b05368e3e580a4469619f2d637990b05368e2911a582991d9f2d659a68a44369b3e5488d44161a6cf932990b04d67cacd22802c0f9a38f9521b4b0536a1be5acac3a1619f2d667a68a43969b471f26632161a69096b2cd1a5869b471f28b30961a32f974291345867cae1669a2b1359f2e852234b05367cbd1489848961a56f96b260c85867cba9c8b34d161a6d0c7cb58e85869b3e51a612c1359f2df48990b0536
  | 5, 2 => 0x9b3e5a67f32161a6cf95c1d0b03867cba0f2642c14da38f96e25cc85868e3e5607633161a5ed656268aa4769f471f2a446961a871c7ca90fc5869b3e4f6642c135a38f95225d0c5867cbbdac8332161a6d357ca911a5869b3e5489a2692d9f2d659a61245867cb91669a2b0f5a872b7ca911a5868e3e5489745961a7b1c7ca911a5867cbc1d0a44d161a6d1c80a91344769b471488d23919a751c522688e4668e3e560953b961a871c52234b04767ca912e8d2c135a6d1c85291025869b3e5a0a446961a6d1c5e2688e4669fc71f2b33f161a6d347ca34c25868e3e4ec662c0e5a38f95fa911a586
  | 5, 3 => 0x9b35906642c11da6cf9649e4c85867cb4d66973f961a6d1c7c9b8c25868e3e5488d2c1599f2d6562190a5867cacd2e7b2c135a6cf96b1c8c85869b3e570b14d1619f2d656255265869b4c9f2a446961a6cf978af9345869b4716679238d19f2e854268b053677ba1489a2c11da6d1c4d1848e4668e3e5807932161a6cf952218b04d67cb596676299499f2d656218b05368e3e58ea84d161a6cf95222cb04d69b3e5dca446961a6d1c7ca913e3469b3e5ac7a311619f2d6659d0b03869b471489a238d1a38f952234b04367cbbd489132161a6d1c52274b04767cb75ac9132161a6d1c522688e446
  | 5, 4 => 0x8e3e5de8d309619f2f374291345867cb5912642c135a44f95cacd345868e3e54897371619f2d64b990b0416a1be5ac742c0e1a6cf952234b04e68e3e5acaa3b161a6cf96b2f9344967cb59669a299299f2d6561ccb05369b471488d238d19f2d656254b05369b3e5488f2c135a6cf952234b03568e3e4f2642c10d9f2d63b1bcb03968e291349723919a6cf96b2ccfc5269b3e54e8d2c135a6d297ca911a5869b4d1f2a443161a6cf974a911a5869b4d1f2a4459619f2d63a160a63867cb59989732161a38f9521b8d85869b3e5488641961a39097ca911a5869b47176a446961a86f96b2b10c586
  | 5, 5 => 0x7cb95aa9132161a6d34522688e4667cb5922642c08da6cf93f990b03d69a3e5ac8932161a871c7ba911a5868e3e5ac69321619f2ef5f2cd345868e3e5a897321619f2ef52269065869b47148a023919a72f96b2cce85867cae522642c14d9f2da6b2cd345669dbe5acb3399619f2d644a0cc85869b471f27732161a6cf9521b8b04d68e3e5709732161a39087ca911a5868e3e5488d44961a6d267ca911a4d69b3e5488332161a751c52234b0476a1be5acac4a961a38f9651e4c85869fc71f28d30961a6d1c5e234b04769b3e5488d421619acb34d11c864167cb59607637961a38f96b2a0ec586
  | 5, 6 => 0xa23e5a89a32161a6d1c7c984b03467cbbdac642c0d5a7ef952235065868e3e548973f161a6d1c522689647695be5489746961a7f1c7ca8d1a5867cbbd488d41961a38f9602cd1a5869b41df2d6321619f2d660244c85869fc71f2a443161a6d1c7c2911a5868e3e5488d2c0cda7f1c7ca91165869b47216a146961a851c7ca91165869b3e5b8b33a1619f2e85225d1a5868e3e5608b3c961a38f9629e4c85867cb4d6697439619f2f452268ac4d69b3e566913e961a6d1c7c9f8c25869fc71f2a44d12da6d1c853e4c258695be5e8c04d1619f2d659a34ac4d69b3e5709a26925a6d1c46984b0476
  | 5, 7 => 0x7ca911a892c135a38d65822cb04768e465f2a4469619f2e76b25cc85867cb598697321619f2c95ca68b03969b3e4f2642c06da7f1c7ca90dc5868e40df2a446961a38a44d11c8c4369b471f2a44e961a88d659a54b04767cacd12833c961a6cf9561e4e85869fc71489a23919a6d1c7ca90d05868e3bd489a239199f2d65625d0c5869b4b9f2a446961a711c7ca911a5869b2911a832c11da38f9521f8f85869b471f2bc4d119a7f1c7ca911e5869b3e558863c161a88f959a68ee5869c471f2b33f161a38f958254f25867cbb1acca4d161a6d1c5222cb04769b3e5c8b343161a6cf9522491a586
  | 5, 8 => 0x9b47182a44691da891b7ca911a5867ca911a5829935a7f1c7ca90fc5868e3e4f2762c0e5a62f96b2c12a5867cbbdd09a30961a89367ca910c5869fcadf2a446961a6d337ca911a5869fc71488d2c11da6d1c7cad91a5868e3bd488d2c11da751c7ca911a5869fbe5d0a446961a6d1c7caf11a5867cb912e642c0f5a38f9751e4c85869a3e5488d44961a6cf96b2c4e85867cb9584b34d1619f2d664990b03669b471486e2c11da38f95c990b03667ca911a89419619f2e852268b04367cb5958974a961a6d1c82a911a4767cb7d669a29949a6d2c7ca911a5869b419acb345961a38f96e2cd34566
  | 5, 9 => 0x7cb91a6b34d159a38f978aa1345869b471f8a446961a88d459a68b0476a1cd1f2a446961a6d1c7c9ecc85869fcadf279321619f2d659a44d25869b471487e2c11d9f2a44d16086416a1be5488d2c1359f2ef741e4c85869b47df2a446961a6d1c7ca911a4869b471489c46961a6cf95222d04586
  | 6, 0 => 0x95be5acc059a68b0f368e35966952c11ddf2d6652cd3458263cd9f2d659a68b25877cb59669a2c14c44f367cacd488d2c135e38d659a688e4621bbe5cad559a69225879b3e5aca446a0cb0f367cb7134642c135df2d659a69225811bcda38f952234b03a79b4d1f2d6599f8b0f187cb59669a2c14de6d1c7cb45488d2c38026d1c52234b0076a1be5c8b34d1607aef972b5992b34d161c011c7ca911a580034d9f2b34d1fcb03d79b3e5d0a44d234b0f137cb59669a2c135e5af96b2b134972c3cd9f2d64d190b01b78e3e5cab959a68b0f1c7cb59669a34961e39107cb59669a2c38026d347ca911a5867cb599ec94d16072f1c7cb51669a4b961e68f96b315669a2c3cda56f97029134587
  | 6, 1 => 0x8e435f2d667a68b0f369a3e5acb33b161e5b1c6b2c1345823b8026d1c522688e466a1be5acb34d16044f367cacd488d41961df2d6612cd345829bcd9f2e469a68c85879b3e598b34d1e4b0ef96b32992b34d161e39197cbd1489a2c3c71f2c559a68f25877cb5996b34d16070f367cb59668d2c0c9e38f97a2911a5829bcda38f952268fc5879b459f2d659a68b0f1c7cb59668b44961c011c7cb59608b2c34d9f2f45f291345879b3e5c0a44d244b0f3695be5489a46961df2d659a35125826bcda38f95227d1a5879b4d1f2d652234b0f367cb51669a2c135e6cf96b2cd2a902c3c7232f96b2cd1a5879b3e570b34d16070f1c7dbe5acb34d161e6ce86b2cd3447233c721cf95ca68b0537
  | 6, 2 => 0x9b471f2a4371607ef368e3e5489a2c111df2ef6b2cd34581abd0df2d667268b03878e3e5baa44d16074f1c7cbd134612c14de6d1c6b2913447233cd9f2b959a69225877cb5992b33b160a6f347cb59668d44961e6cf959a68f25820bc7208f96b2ccec5878e3e572b33b160a6f368e3e558a446961e871c7cbd1488d2c38026d1c7ca90dc5869b3e5acbe4d190b0f368e405f2a44d161e6cf96b2ccd65826bcda38f96da91345879b471f2a4469608cf368e3e5ac7e31161e6d347cacd488d2c3c71f2ea6b268c85877cba166a44d160a6ef96b301669a48961e6d1a7ca91345826bbe5acb346a25065877cb71669a4b9609af367cb59668e2c135e6d1c7ca911a58023be5d0d659a68b0437
  | 6, 3 => 0x9b4b5f2ac4d1e4b0f3f7cbd1d0a44d161df2e872acd345829b80238f977a911a5869b471f2a4469606ef1c77b59668d2c11de871c7cb21489a2c3c71f2e563acd345879b409f2b859a68b0f1c7cb2d669a3c961df2d659a69225821bcda38b3522688e4679b471f2a4469608ef368e429f2a446961df2ef59a68f25826bcda38f94d184b04677cb59669a41960a6f3f7cb59669a2c139df2d667a6922581cbcda38f976268c25878e3e5e4d54d190b0f1c7cb4d80b34d161e6d1c7caccfc581bb80238f96b2c12a5869b471f2d6521b8b0f1c873e5acc04d161e38f963a91345829bc71f2f478291345879b3e5acb3371a8b0f368e3e5489a2c0d1e6cf96b2b134862c3d0df2e859a9134587
  | 6, 4 => 0x9b471f2a44696068f3f8e3e5aca446961df2e86b2cd34892c3c71f2d659a18b05378e3e5e8a44d260b0f1c7ca9134972c119e38f96b2cd165829bc71f2ec522692e5879b3e5acac4d254b0f1c6b2cd589a2a91de6cf96b2cd16822c3cfe56f97a291345877cb5994b34d244b0ef977ba1ac9a32161e86f96d359669a2c3be5accb4d190b04d78e3e5acb04d1d8b0f3f8e3d1489a2c11dc01367cb5958742c3471f2b352268b04379b41df2d659a34b0ef975359669a2c135e6cf95c268c85826bc71f2f454268b05378e3d1dea44d1608ee009fc71f2a446961a6cf9742c1489a2c3cda1cf96b1d0b04d7813e5accb59a68b0ef96b33d609a48961e6cf96b30d34642c3c71f2d64d1d8b0397
  | 6, 5 => 0x9b471acb34d11c84f367cbc5489a2c135e7f1c7cacd488d2c3cd9f2e959a91345879b3e5e8a44d16044f1c7cb95acb33b161c01368e3e5487e2c350df2f452268b04d79b471f2a44d16042f367cb9134642c0f5e871c7cb5966862c3c71f2d6679d8b03979fbe5e8a44d244b0f367cbb1489a2c135e4b1c7cae5669a2c3cfe56f96b268c85877cbb1acac4d160a6ef96b2cd345821905c01368e2911a5823b3e570b34d25cb04d77cbc9aab34d1609af437cb59668d2c135e39127cb59669a2c3be5e8ef52269225879b3e5b8ce59a68b0f3687be5acb34d161df2e76b2cd34972c3be5acc359a692e5879b3b5a6b34d1608ef368e46df2a446961e6cf959a68f2580dbc71f2f1522692e587
  | 6, 6 => 0x9b47166a4469608ef368e3e5be9a32161e7f1c8d3e5489a2c3be5d0d659a35125879b471f2a446a0cb0f369a3e5489a2c119e38f977a9134642c3be5c8b34d25cb03d78e3e5bad64d190b0f3c9b471f2a446961e6cf95f2cd34792c3cd9f2d64d190b02278e3e5d4b34d1e4b0f1c7cbbd669a30961e6d1c6b2cd34470bbc71f2d6599ccb05379a3e5e4d559a68b0f1c7cb5966952c14de39007cb59669a2c3c71f2a44d234b05379b471f2a450a34b0f438e3e5c0a44d161df2d664acd34581b3d0df2ec6b2b1345878e3e5aeb34d160a6f367cb59667e3d161e6d1c6b2911a5823bc71f2b959a68b03678e3e5aac059a68b0ef96b35598b34d161e6d1c7ca911a5826bc71f2f452268b0547
  | 6, 7 => 0x8e3e5accf54268b0f1c7cbbd489a2c0e9e38f96b2cd34702c3cd9acb34d1608e1b79b455f2be59a68b0f368bbe5acb34d161e6d1c7cb4d488d2c3be5accb59a69225879b3fdf2e459a68b0f438e3e5acb337161e6d1c7cb2134612c3cd9f2d359a9d345879dcd9f2d6599d0b0f367cbd17cb34d161e6cf97a29134832c3cd9f2b859a692258700471f2d63b16072d437cb5966742c135e6cf9672b134792c3cda38f952234b02a79a3e5beb34d160a6f368e3e5eea446961e38f9599d8cc5829b80238f952235125869b471f2b3521f8b0f1c6b2cd1a892c11de6d1c6a2cd345823bcda691c7ca911a5878e3e566a44d224b0f3f7cb59669a49161e6cf96b2f5669a2c3cda68f978a9134587
  | 6, 8 => 0x9fc71f2a44d1608cf368e3e5cca446961e7f1c7cbb1489a2c3cda38f959a68f65878e3a9acb34d1608eef96b2ccec6f2c14de38f978ac134792c3c65f2e86b2cd345878e3e5dea44d1608cf367cbd1488d41961df2e86b2cd1a5829b8026d1c7ca99345869fcadf2b34d1e4b0f1c7cadd669a2c14de6d1c7caccec662c3c71f2d6599d8b03978e3e590a44d25cb0f438e3e5b8b34d161e6d1c7cacd2a772c3cfe6d1c7ca911a5878e411f2f452268b0f368e42df2a446961e6d1c7ca911a812c3cda38f959a68ca5879b471f2ef52234b0ef9742cd489a4b961df2ef742cd34792c3be596b34d1e4b04d79b471acb34d1408ef1c7cacd347d2c14de39047cb59668d2c3be5ead659a68b0537
  | 6, 9 => 0x9b3e59c9a3c96070f4395be5e8a44d161e6d1c7a2913447233c71f2b34d198b05379b4720af952234b0ef97a29134972c135df2d659a68b45829bcda28f9722cd345877cb59669a389609af368e3b1489a2c11de38f96b2911a5829bcda38d659a348e4677cba1ac9a32160a6f367cbb1c8b34d161e86f97a3a1489a2c3cda38f959a18f05878e3e5bab34d1e4b0ef96b2cd345811889e56f97a291345829bcd9f2b34d1e4b02278e3e5acb33a1c4b0f368e3e5c09a30961e39047cb7d669a2c3cda38f952234b0247a1be5d0d659a34b0f1c7ca9134582310dc01368e3e5345810b4d9f2d659a68b658700471f2a446960a6d3688be5acb34d161df2da6b2cd34972c3be5e8e852268b0537
  | 6, 10 => 0x9b4a238f952234b0f368e359668d238d1e7f1c7cbd1488d2c3c71f2e559a34b05379b3e57cb859a68b0f368e3e5a6a443161e68f972b55669a2c3c71f2c059a68b03e78e3c5acb04d1608ef368e3e548a346961e38fe7cb599e9a2c3cda38f952234b03f79fcadacb34d1608ef3f7cb59669a2c089e38f96b268c85821bcd1f2b959a68b0537a1c71f2b859a68b0f2d7cb59589a2c14dc00f977ba1489a2c34d9f2d664a68c85879b471f2a43f16074eef74359669a2c11ddf2f26aacd34912c3c71f2f452268b04379b471f2b94d190b0f1c8cbe566a44d161df2ec6b2b134972c3d0df2d659a68b04178e3e9f2d659a68b0f368e3e5488d2c095e38f96b2cd1a5821bcd9f2b353a68b03d7
  | 6, 11 => 0x9b471f2a952234b0f368e3e5488d2c01de6d1c7cb58dc581bbcd9f2ef7429134587813e5ded659a68b0e009b471f2a4468a9a6d1c7ca91346e2c3cd1f2d667ac134587a24da38f952234b0f1c7cb7566a44d161df2cb5c2cd345826bbe5accd56268b0537004da38f94696048d367cb4d669a3f961e38f96e2cd34972c3ce240f96b2cd345878dbe5acca59a68b0f3f8e3e590a44d161e6d1c7a2911a5823bcd1f2d6602cd345878e3e5acb33b1d4b0f3f8e3e5e89a30961e38f96aacd348c2c3c71f2f477a68c25878e3bd66a44d1608ef366b2cd345823889e7ef9742cd489a2c3cda38f960a911a587004da38f9521604ad1c7cb59949a32161e6d1c7ca91348b2c3cd9f2f452268b0357
  | 6, 12 => 0x9b471f2d65222cb0f367cb39709a2c0e1e6d1c7cacd34772c3cda38f9599b8ce5879b471f2a44d11c8ce009b471f2a445961a6d1c6b2cd165823bcda38f96a268c8587
  | 7, 0 => 0x9b3e5acb34d160482289b471f2d659a35125889b48e38f96b2cd34588003e5dee86b2cd345879b3e5acc359a68b03f8003e5accb59a68b04d79b471f2d6599f8b03a89b471f2d652268b04688e3e5e8d659a68b04389b471f2d659a68b00c89b471f2ec6b291345889b471f2d659a68b04089b471f2eb6b2cd345889b47236f96b2cd2a588004da38f96ca68b01879b3e5ded659a68b04d8004d9f2b34d0a822047004d9f2b859a68b04d79b471f2d659a34b02588e3e5acb34d160a60889b471f2d6662cd345889b3e5c8d659a68b04c8004d9f2e76b2cd34587004d9f2d661acd345878e3e5c2d659a68b05389b471f2d659a68b00e89b471f2f47429134588004da38f978a91345878e3e5acca59ab134588004d9f2d64d0a83a0478e3e5e8d652268b05389fc71f2d659a68b0378
  | 7, 1 => 0x9b3e5acb34d1609a2489b471f2f45228d345889b471f2d659a68b02f89b471f2d669acd0c5889b471f2f452268b03f800471f2f16b2c1345878e3e5ded659a68b04d8004d9f2e459a68b03d79b3e5acb34d1609a1e88e3e5acb352268b0238004fe56f96b2cd345879b471f2d659a68b01689b471f2d659a34b03f88e3e5bed659a68b0538004d9f2d659a68b00978e46df2e56b2cd345889b471f2d659a68b01989b471f2b352268b04689b471f2f259a91345889b471f2d664268b03787cb599ccb59a68b04d88e3e5acb34d160a60a89b3e5acb34d17cb04d89b3e5acb859a68b04d89b471f2d659abd345889b3e59cb859a68b04d898471f2d659a68b05389b4b5f2d659a68b04d89b471f2d659a9d3458800471f2df59a68b05378e3e5e8b352268b05389b471f2d659a68b0458
  | 7, 2 => 0x4d9f2d667268b03879b471f2d6632cd3458800471f2d659a68b01f79b471f2d659a68b02d89b471f2d659a68b0018004da38f97a2911a587004da38f96facd345879b471f2d659a68b027895be5acb352268b05388e3e5acc059a913458800471f2ef59a91345878e3e5dad659a68b053800471f2dd6b2cd345879b4adf2d559a9134588004d9f2d659a68b0227003e5669a2c044080079b3e5acb34d1609a2689b471f2f45829134588004d9f2f452268b00479b3e5acb34d1608c4189b3e5c8d659a68b03d88e3e5acb356268b05588e3e5c4d659a68b05388e3e5acb34d160a61888e3e5e8e559a68b05389b3e5acb34d1609a128004da38f96b2ccb02579b3e5b2d659a68b04d8003e5ac9a2c074080079b471f2d659a68b02889b471f2d659ac11a588004d9f2d659a34b0047
  | 7, 3 => 0x8e3e5e8d659a35125889b3e5acce59a68b03889b471f2c852268b03f88e3e5a6b352268b0538004da38f96b2cd1a2a78e3e5e2d659a68b05389b471f2d65f2cd345889b3e5acb351a68b04d87cbd1ded659a68b04d88e3e5d8d659a68b05389b471f2e26b2cd345888e3e5e4d659a68b05389b471f2e059a68b03789b3e5acb34d170b04d800471f2ef59a68b0117004da38f964291345879b471f2d659a68b0178004da38f97a268b02479b47638f96b2cd345888e3e5ded669acd345889b471f2f452268b053800471f2ef6b268b01d700471f2b34d160561179b3e5accd59a68b04d89b3e5c8d6672cd345889b471f2d65a2cd345889b471f2d659a34b05389b471f2d659a68b04289fc71f2b352268b03f800471f2d64d160561d78e3e5ded659a9134588004da38f96b2cce8587
  | 7, 4 => 0x9b471f2e46aacd345888e3e5accb59a68b04d8004da38f970291345879c471f2d659a68b0378004d9f2d659a35065878e3e5acb34d160a62989fc71f2d659a68b02489b471f2b859a68b04d800471f29a2c14c3a1178e3e5cad359a68b053800471f2e56aacd34587003e5669a2c134220079b471f2d659a68b0508004d9f2f452268b04d79b3e5acb352268b04e89b47236f96a2cd34588004da38f96b2cd165878e3e5aab35829134588003e5ac9a2c1343a007004d9f2d659a34b04d79b3e5acb353a68b04d88e3e5acb34d160a60d89b3e5acb34d1609a1489b471f2de6b2cd345889b3e5dee86b2cd345889b3e5accb59a68b04d800471f2d659ab534587004da38f97a291342a79b471f2d664291345888e3e5acb559a68b0538a0471f2ed6b2cd345889b3e5accc59a68b04d8
  | 7, 5 => 0x9b471f2f452268b04689b46df2ed6b2cd34588003e5acb34d1605604700471f2d659a68b04378dbe5acb356268b05388e3e5ded659a68b03f89b471f2d65cacd34588004da38f96b2ccdc5879b471f2d659a34b04689b48638f96b2cd345889fc71f2d652268b03a89b471f2e059a9134588004d9f2d6599d0b04d7004b638f96b2c1345878e3e5accf599d8b0538004d9f2d664acd345878e3e5e8d659a34b0538004da38f95cacd345879b471f2d259a91345889b471f2d659a68b03b8004da38f96b2cd2a5879b471f2f452268b03a89b471f2ef59a913458800471f2d6602cd345878e3e5aab352268b05389b471f2d659a34b03a88dbe5acb3582b1345889b471f2d86b2cd345889b3e5acb34d1609a2889b471f2d659a68b0518003e5d0d659a68b05379b471f2d659a68b0318
  | 7, 6 => 0x8e3e5d4d669acd34588004da38f96b2ccfc5879b471f2d352268b03a89b47236f97a29134588000026d1c7ca911a5869fc71f2f46b291345888e3e5ecd659a68b0538004d9f2ed69acd345879b47236f96b2cd1a5889b471f2d659a34b03489b471f2d659a68bc588004fe38f97a291345879b471f2b352268b03d89b4adf2d659a8d345889b471f2d659a68b003800471f2f477a91345879b471f2f452268b0378003e5acb34d0a8080079b3e5d0d659ac1345888e3e5c6d659a68b053800471f2ef6b2cd1a5879b471f2d969acd345889b47a38f96b2cd34588004d9f29a2c0742204700471f2d6652cd345879b3e5acbe59a68b04d88e3e5acc759a68b0538003e5ded659a68b00479b471f2df59a68b03a89b471f2d6599b8b03f800471f2d667ac1345878e3e5bad659a68b03a8
  | 7, 7 => 0x8e3e5ded659a68b04688e3e5acb34d160a61a89b471f2d659a68b02689b471f2ef6b2cd1a588004da38f959a34b01179b471f2d959a68b03f89b471f2f469a91345888e3e566a44d160a63e89b471f2d6599d0b04d88e3e5ded659a68b03a89fcadf2d659a91345889b471f2d669acd1a588004da38f96b234b01d79b471f2d66a2cd345889b471f2d659a911a588004da38f95aa68b00d7004da38f96a2cd345877cb5966ac4d160a64c89b471f2e052268b03a8004da38f959a911a5879b471f2ec69a9134588004da38f952268b00879b471f2d659a68ba588004da38f94d0a83a1179b3e5acb34d1609a1089b471f2d659a68b0028004da38f96b2911a5879fc71f2f459a91345889b471f2d659a68c058800471f2ef6b2cd342a79b471f2d65aa68b03a87cb59a6b356268b0538
  | 7, 8 => 0x4da38f952268b04679b471f2f452268b02489b471f2d659a68b03c89b4aa38f96b2cd3458800471f2d659a9534587
  | 8, 0 => 0x9b471f2d659a68b03a18480238f96b2cd34580880226d1c7cb5966ac52268b12009b471f2f46b29134588004da38f96b2cd345805c4da38f97a359669a2c136401368e3e5669a2c0e82300000471f2b34d16022007004d9f2d659ac134580240026d1c7cb59aab34d0aa001367cb59669a2c1343b000004da38f97a29134587004da38f96b2cd449a2c44da38f96b34d669a2c0ea401368e3e5acb34d1601f0009b471f2d64d160741d8004d9f2d659a68b04d26400238f96b34d669a2c002000008e3e5ac9a2c07400f368e46df2f46b2cd34589000026d1c7cb59668d2c38026cf96b2cd34582684626d1c7cb5966b04d1607f2009b3e5acb34d1607e048004d9f2f474359669a2c44da38f96b2cd489a2c0ea4011c7cb5966a44d160010009b471f2d659a68b01a8004da38f96b2cd342a0ec0026d1c7cb5934580e862000009b3e5669a2c13422e009b471f2d659a6854118
  | 8, 1 => 0x9b471f2d659a68b03f1748026d1c7cbd1669a2c046001368e3e5acb34d160311368e3e5acb356268b01d99b471f2d65aacd345808c8026d1c7cb5966b04d0aa000009b3e5acb34d0a808f368e3e5e8d669acd34589004da38f97a35934580ec0026d1c7cb59669a2c0ba001368e3e5669a2c0441b1368e3e5acb356268b0119004da38f959a68b0110840027f1c7cb5966a44d16226d1c7cbd1acb352268b12009b471f2b559a68b01189b471f2d659a9134581bc8026d1c7cacd589a2c0460013698471f2d659a68b10009b471f2f459a9134588004d9f2d659a68b0530244da38f972359669a2c13666d1c7cb59669a2c0e83b2009b3e5acb34d1609a2c8004da38f96b2b134580ec00238f96b2cd34580e80226d1c7cb81acb34d160752008e3e5acb34d160a63e89b471f2ec6b34d669a2c4cda38f96b2cd34581d046401368e3e5acb34d160110009b3e5acd559a68b04d8
  | 8, 2 => 0x9b471f2d659a68b04d0ec8026d1c7cb5966ab4d162001368e3e5acb559a68b10008e46df2d659a68b05389b471f2d659a68b04d08c8026d1c7cb5934580e872001408e3e5acb356268b10009b471f2d359a9134588004da38f96b2cd34582340026d1c7cbb1acb34d16226d1c8dbe5acb34d1603b3368e3e5acb358268b03a9004d9f2d659a68b03a02400000f96b2cd345802001c01368e3e5669a2c134231368e46df2d659a68b01199b4b6391b7cb59669a2c480238f97a359669a2c14e26d1c7cb59669a2c0e8732009b471f2d64d1609a1d80047236f96b2cd609a2c44da38f96b2cd489a2c136401368e46df2b34d160231368e3e5acd559ab1345899b471f2d659a68b03f1f48026d1c8dbe5ac9a2c076001368e3e5dad659a68b10008e3e5acb356268b0538004da38f96b2cd34581f44da391b7cb5966a44d16266d1c7cbd1ded659a68b12009b3e5acce59a68b04d8
  | 8, 3 => 0x238f96b268b0530eb8026d1c7cacd34580e846000007cb59669a2c13400e009b471f2f46b2cd1a5889b471f2d659a913458124cda391b7cb59669a2c0fe4011c7cb5966a44d160a71368e3e5acd359a68b01d99b471f2d659ab1345829ccda38f97a35966b04d162401367cbd1acb34d160091368e3e5acd359a68b0119004da38f96b268b01d08c4da38f96b2cd489a2c076401368e3e5c8d659a68b11368e3e5acb352268b01199b471f2f46b2cd34581fccda38f96b2cd34581f8de401368e3e5a6b34d16023000004da38f94d1603a1179b471f2d66aacd345826c8026d1c7cb59a69a2c076000008e3e5ded659a68b0e009b471f2b352268b0118004da38f96b2cd34581bc4da38f96b2cd60ac4d162401368e3e5acb34d160411368e3e5e4d659ac134589004da38f96b2cd345806c4da38f96b34d66a44d162401368e3e5aca44d1603b00000471f2d659a68b02b7
  | 8, 4 => 0x4da38f96b33d669a2c44da38f96b2cd34581f846401368e3e5c0d659a68b10009b471f2d659a68b04c8004da38f96b2cd34581840026d2d8e3e5acb34d162001368e3e5669a2c0fc230009b471f2d6692cd345889b4c2391b7cb59669a2c48026d1c8dbe5acb34d0aa26d1c7cb59a6b34d1607f2009b471f2ef6b2cd34588004da38f96b268b03f0ec00238f96b355669a2c14e26d1c7cb5966a451a68b12009b471f2d659a68b02b89b471f2d659a9134581fc8026d1c7cbd1acb34d0aa26d1c7cb65acb34d1603b3368e3e5acc859a68b03f9004d9f2d659ab1345826c0026d1c7cacd489a2c0fe0011c7cb59aab358268b10009b471f2d6642cd3458800471f2e56b2cd345829c4da38f96b2cd34580e84666d1c7cb599cb34d1609b3368e3e5acd569acd34589004da38f96b2cd345802c0026d1c7cb65ac9a2c076001368e3e5acb34d160710009b471f2d64d1603a158
  | 8, 5 => 0x26d1c7cb59489a2c0ea000009b471f2b34d0a822e00004da38f96b268541d79b471f2f46b2cd34582348026d1c7cb5966a44d0aa001368e3e5669a2c044171368e46df2d659a68b03a900471f2d659a68b0531cc0026d1c7cb65acb34d162001368e3e5acb34d1602b0009b471f2d659a68b0138004da38f96b2cd34581244da38f97a359669a2c0ea66d1c7cb59669a2c0fc3b3368e3e5acb34d16074379
  | 9, 0 => 0x9b471f2d659a68b03f89b471f2d659a68b01d89b471f2d659a68b0118004da38f959a68b01179b471f2d669acd34588004da38f96b268b01d79b471f2d659a91345889b47236f96b2cd345889b471f2f46b2cd345889b471f2d659a68b03a8004d9f2d659a68b04d7004da38f96b2cd342a79b471f2d659a68b05389b471f2d659ac134588004d9f2d659a68b0047
  | 10, 0 => 0x4da38f96b2cd34587
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xd9dab0db1dbed59c
  | 4, 0 => 0xfc5f877bf7fb7d48f3ef0b7bf10be86cea6f8ebde5d8e45fce9ed66fce89b878b72c97ddae1051dbadc36778ac9fc711a2953a0a98e416268728d3518701d9b1835176ed7dcc03bd7b7d51e3741ecea568f4ce656796f9aa5f6630545d6700405d45275a477be177433f3dd33c8545a6363ac14c33e055252fddf5202d209d3e260a292924e6f6132173337a1b59cc451b00284514c0261009bb5f4006ba9ef9063a5afe036ebd4a
  | 5, 0 => 0x2a7e42fc2a1e19f72933835b28aa203427cdcc3327648552260b1270255292d12506c3762450717a23eb5f6922b098a42282115d221f144121e204c1219ffc26208c409a1f74f75f1f0d36451e7da9801deff22c1dba19351cd0dfcf1c89b2ba1c277fb11b9abb931b900add1b0717031a9a97ff1a64d91a1a4885eb19b94c2a1985d1a61916debb183deaf31768a8ef17621ed4168b4cd4165280d4149cdf68149008a313812e1e13197dbd12373fbe0fdbef630f63cb040f2ab8170ce33e6d0bf598db0afe445d0a5db367096e38fd07c737e307a7e6a306365eb704b9c90604b373e503fb3d9a035e65dc0305498b027f5e6101b8350500e52cb300e4b35c
  | 5, 1 => 0x44ec6c494428b3dc43d5fdba436a38074363cbf74229f749403b046e40300ff33fa4eeea3f49e0a73eaf0bd93e1f3c423dff60523dfc88993d2e2ce83cd569083c3262a73bc05b083aee8e583aea60a23ad718083a9fb1093a0cb3c139e475e2388fc9b3386cf0c7376d59883742e4a736d8642f3697813a3609a1d735c2e46e3440c4b2340dfbaf33e1bed13385935c32f2748332d2786b32a9ad5d323e231030a5cb66309489b930529db83022b1112fe528402fd7c4ff2fd2efdd2f771a532f73dfba2f4443602f16f1812ea62a442e2e33772e0ee4682cf890002cf2683a2ceb85d62c64e59b2bc186892b3228612b06912e2b04713a2aed96982ab19320
  | 5, 2 => 0x6ba59e2b6b6025916ac162df67e56ac26748a3ec66e26ef16694732566900d4865e4d339654098df646d503d63f5a22262e0f33e6276ab7461c9ac146196c58361799a71613909415fbf40385f2b5e255f04acf95e59f0485cfbd7e15ce2a7bc5c77779a5c1e58715aefc5f55a05ebb55917be9f579969c4578b5d5d57226e3f570f5dcb56be7017568cb89d5619a990560d37f255f16b2a551f0dbe541b892f5390616e535d6c2c52f4f6dc52a339355214fc94520720bd51ddb3a24f962d814f89e7e54f867f724f7868f34d29e13b4d22259c4ce9e8024c7c46574c33d8424b5b9c584aaeb6e14aa14175496b8a6046ca67ee468e13274608f42f455ab77f
  | 5, 3 => 0xa62256d0a6064101a59a5b48a49002cba394c36ca38e2836a23ef408a1e0494ba0f77b49a0ed719b9e1930f29d40b3f69d16c7749c51c33b9b4b7a4c990bee05976b122296b47b8c96a09d20948ed45d94820a7c934cf81192b3d8199284f3ac90dd6fdd8f6a87fa8df478338da1fc448ce3b0288c00577a897e1e0d860c5354844087ba842c9cb383e5110583c8a4158397e71d8145ceb180d0de60805da19f7fe83beb7f86f8217d4a556e7c75828a7c679b127c525f557b626e9a7b46f1137a983d7979a430d3777136bf7764d67d7564922a750ef6cb73f30750726951ac71b9247370f4e732708c684a7059f05a6f1d6ffd6d4820516c2686016ba92c5c
  | 5, 4 => 0xfc2e49cdf8b0d5dff77c6f87f0623882ec4dad18e988218fe4eaf2f7e25794f9e0245edddc546ef9db91c1c9d79e82ead492eb01d48ab2b3d3f23891d24b0383d1c8d06ed13b011dd1216aeccf6af876cf20ab21ce47ef39cdfeb53dcd340ac2cca3efb9caf54028ca1f3da0c87ae1d6c63ed576c4645774c337e7d6c1879b6dba885a3bb8add16db6de421fb53ebc0ab3f61986b37e965fb299afb2b1cbf840b12c63b6ae323c19add13ba7ad63ffd0ac0b58a3abe92458a9ccbf2ba8d028fe
  | 6, 0 => 0x1493ced313aa1492139a5e981386906b133f272f131ef76c12ebf3b212c9f7a2120786dd11c2e0a611490dfb108a734a10675e73105a8d7b105a16d40f7e2a940f52e7c70f38320c0d87f0b90d6648980d24ada00cb721d70cafd8280ca98c180ca7813d0c8c21070c85d8150c27dca00c08695b0bac9efa0bab0c410b3112540ad440160acb42ec0a7ac70a0a53d84808ced0520814ea86077af2f307211aaa06f5a2d4068980aa063cdf5e061202b3060d2513060ad46c05d6629f056cdde904aa12ad03eb5afc03c4e8d60360e741034b19f4032fa1260327ef24023a6e960238bcdd020fefa401e8f57d01b5989d018d055901604fb8008766ff0007eead
  | 6, 1 => 0x2f12b80d2ee69a892ece65d82dc0852e2cf5db2d2ccc56ce2c613fe52ba8f5472ba7635e2b847ab82b4884472aa1cda32995642f298ad6c828a0aec2281def952811561e27c6515c27a719862783c3092760414e273cdff0265b7f0325c55ad3250d480a24c5a1a024114e1b23d64cc223a5135f22b5e015229abf03227eac9c21e5ac17210b6afb1f608d841f32975f1f0ddae61f014c651e78790b1e34b21f1dfdea311d6bc3771d57b0921cf2c0521c4b4c121b48814a1aca6db11a1b5f6a19fa13b119eeb0d119b4eb06198109951976ba041967a37118d0d5d518a94bfb180e55bf17f0ff0917bc684717b9e50e161eb9b2153cfd5e1510866714bfbd71
  | 6, 2 => 0x4acc832c48e0f82b48bc2a9048a7726e486fe71b47f44b7e47a60e954740747c46ff848e466e9db245c847044595f5db456f615f4552944344f02abb44e66d85447c99dd42e1f051425a53bf4258668e42214ba5421f432141dfb496418ef9354184c06040b982d9400b7f4a3f103feb3edef7393ec590133dba70873db526dc3d5d83213c92d5f83c8185c33b57f0273b4865883ac0ef803a3746283a26c2f439b77f1e391c683238d884db3852a26c37dcf4d33799fd78374dce443722229e3721039a35cdf053347521ca33b67ed3336d74f9336a565232c32d8632bbe3da31ed882931a0ed58317ae8d730f4bf11300658762fabf7712f7b06e32f1c25af
  | 6, 3 => 0x6f65bcc16f4ee15e6f2632a56e5c1f5e6d67f5166ccbda656c398e526bc79a9b6b9395166b40f53d6b1804076a16d0ac69df3ace6901e15067b26ce76768a583674409b066986fa166654cdc6608f3a064ee9c7b63856ae65fa1c9f25f04acf95ec14bcd5e107e995decc7785c7468bd5b78472559b71b8159a5f724599ce37a597590f75949e9375863a851572928cf56c28a5456a8ac1e5690beda5603d6ba55c1fc82557ec008557a15a25503b23454294dec5382f7f7535f3cda5310c8ba52dd36f45274b0425234d69f51dbdd1450a85b824f9d00c74efa12de4eecf0ba4edb25ae4da580584d4c3c5f4d4774bf4cece9364c1c91064bb87d6e4af3ad0c
  | 6, 4 => 0x9c7724559b25cd0699dce62a99932c4998ac865d989a3889984cf48997e8fa1e974518b996b33ab494f5a9b594bbb4cf93dd395f9310574891b9c523914aff629141fe7391024efb90b576299083b4258f483e6e8e53c4e98e0f8a9d8da9b86f8c9893c88c35f8288b7fe00e8aab7b2f8a03c11588c868c888a7925187496e46869400d9867abc4985f9d44d85039e0e84cafcc3843ab2cc83a5d94c8317341282b398af825a0ff382283ceb8136d3ab80666f767f8c81ec7f7a0c547e5f46e87dbb03f27da74bce798027d177bcd5df76acf71076869a5e7670e1c575fdcece73dc6db573d870a97319ff6972a2248f724457fc71993cbc718bc5b570fa42af
  | 6, 5 => 0xedf3f5c5eca7ee59eca77b40eacbc527e604e2a9e2421ccbe1f37b69df65cb43dd2c2d28d9f318e2d44c858ad382e9f5d22a13efcfbc4131cf010fdbcc7ad2e6c9e7effbc98e154bc8b0a97ec7aad2dbc77a2754c69e78a8c2e001d1c2be107ec2b26fa2c12562fcbfab8202bd1156fbbc666ae9bc19d2ffbb5a2331bb44e034ba762245b8a27decb7f74317b7df0e66b724769db7003c0cb6daee7cb645b04fb4478823b4185c3eb2af6b33b1a65024b1081e4db06bfc95af856273ae16438fa9e0f8aaa75dd43aa4afdca0a4242e6aa3dc0dd1a3bbae40a3236322a2f1975aa271904ba20df574a046b4c7a013239c9f05f84e9ee629f49dd065ff9dbb76bc
  | 6, 6 => 0xfe73efd2fe218550fcf516f0fb721968fac1a0dbf3820732f28dd8d2f1cb16b0
  | 7, 0 => 0x20ad40921fc70ef11e8f61481d8dbd641d5502d71bc937db1b82dd711a11fe3219d04193199cc28a1889ce05187fe1b51833d17c1806eff517ee2a0f16cf3a71167eccec15ea543014919ab41455474013f9dc4b139e3832116ac542115876a60fe04e260f9ae7330f6a2db60ec14ff80d69fe910d1507550ccdb1000c99f53e0c74c7ac0bae16d80b7590f50b3d5df80ae8b4100ac5831e0a698f2909c0ff98097f18b20928b18f0926d30c0904ba7707a4ee5a07367f4006fc50bf06dff5d806d1bb8e06668e060573ab4c0543a97304e9b58c047e19920419a6c2031e676302b2cbb50215ac9801e080c801c34e540129b15200c4bf4d00a45c6800a0a35a
  | 7, 1 => 0x4be884104bb5c01c4993781748d4e61c48cf9e2348788d4a485c4451471be461471a631044ea29624435bf97442b9c7243ba5cba422efd4141da712141c92b6a3ea7c3673dd8c6a23c3f3fa53c03ee553bce5c4f3bcd74e03b9802db3ae665b338360f1437fc0b4136ad2af4361509b935ded431358b069a352607fa34e2b14f349a82e433b549513316a5fc32ed022c32dff06b303259362ced49b72c8b27a72c6c46422b50e2352a341f5a29db927429655d022960342528a712b428548799280a25e7263a4418260068fa2515c5ae2503e6d22464eebf245d7d3523be9dbb238dc119234e12d422f3ec412252221422478b5822273ee8211912bd20df379f
  | 7, 2 => 0x85256cb783de915283d9a8048328c2f38180d9b08170b0278106d96b80a8e0c280043b5c7e93f68d7e2132287c2029847c005b267b1c0e507a4a293577c78eea76e7982c7614f0cb7583d193742b8d46724cf2a471c0b566705007e16fd13db56e84ef626c9f840b6becc179699eb0406944e8bf6867bcbc678099df6778b3eb66dc31886584533e6504ec4c638e8a5f62913b8c61edc4a26154809c61255e266044be6e5f94f6355f0159565efc7ea05d8cde895ca860015b810bfb5a5803cc5a0f888a58f0d72b58ef825f57872ea65487a86854288f31539dee265224aef05159467f50e16ba550161f414df0cf7e4cbb140a4c70030f4c25cb3f4c075f63
  | 7, 3 => 0xe9411a07e8a2505be0ec7c10da69ef0dd89d9276d80cdc4ad7e84105d7ddb67bd6bf2b46d5dc62b6d4097285d2c70faad2909635d0605fd0cbe9294fc87a0f69c56e7730c213b0bfc13aeb88c0f740afc0927547be8e6a7db8b59a7ab8831a24b7fc08aeb567db90b4cdec17b46add43b21f6bcab20c7cceb1630775aef4d7efaeaa3756ae338fedadc7ea82aa7442c6a9dc0377a84188aba8355e8ba660a6f1a553116ba3eb0479a246836f9d4fa00b9c51ce8e9b013ceb99e19a50996f37e198a48de09886934698086a2f952d805c944e068692a01a7891ff80f79092b3a08fbd337f8f79ee288a9ecf738a1c164a892348f388732d6f878c361d859b5c3e
  | 7, 4 => 0xfecf16f8f9586b22f381ed9ff00dc795f0067130
  | 8, 0 => 0x45fbdd3f444c45294396e01d4070ae343f6e3bb83ed789053e9dade73e75c25d3e3f48e83e3190923c34df3a3a5455dd39126c7e390670243797dc02347c5318345b5df92f626d3d2f4270182ca5f3622c7b3ab82b9cfffe2b3a2f9d29a4c269295570fc28ed15c027c86ce0274ffa9b271ff69f251dd746251bebd524ed1fbb24e1973522d0bd6922ae0416207c9eca20788fb41df4b1791a2beea617ded4c916e7228116358f381621da38158ab62a145f7d2214556bda145468ef141ef265125bef45120851fd11d1d8881101c41e106984cf100581e10e3bbc5e0e01e1400daf32000d77857f0b2a6ba2087a92bd076a49b505bdf18305139941014df15e
  | 8, 1 => 0x9810b0c797383e0896c870f996bfda8e950f3b3b9275bb0c916943e19161bb3c8d7205bb8cc7c5708c8dea528b4562e58b0ee9708a83d4e189c0860784677c8a83e2842f80a6062680537a45801d00d07fabefdb7a467e0479a6637a797593ea78dbb97977dded84769b9c9b74b36cc27400d193739f111e736897a97363f53470e0aa586ed286146c4845716ad32bfd6ac452016a8d915569a055ff68ad287e655c985064c26bc463edbcfd62a76eed626d93cf602079f25fd269615dd164a65c8d32bd5c3ff5205aa2910259c56d20553f13c6531e003a52df7c064f3bf3b74ef289aa4cd27fc549b3d4d647561d3447283cfd462b12df4618a1c04613e4c7
  | 8, 2 => 0xf65c4847f65c08bef04f0c7debb2ee0fe9a79f97e8ac9d5be6e16d9bde944f64db34783ddaad9165da3fc912d98f96bbd84e36bed6ce7d0ed511b8b5d413cdeed0b224b7cb926da4cb3e456ec8ab97f9c7a3a621c5c03c17c4f615b3c42bfcb4c31187b3bfe9b94bbfc24c01bfb33fd6bdf73382bb7ddf0ab97fddbbb90bd2f0b47e50d6b476c6dbb020f96fae4c096dae19ea50a8631b4ba856acc2a82953faa22a26a8a0d2b4e7a02d00bf9e5b036b9d5b89a39d40370f9cd4a2cb
  | 9, 0 => 0xfd8c2e70cf043061c8e7d80abdf5ef6ab81f6c9eb7e8f329b14186438aab6e5f7c18378251f7e0ff3cdf8b9a2e27fb171c0587e806716fb106379493
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xaa039be5
  | 5, 0 => 0xe8c77e69e8438ea2d50f9deac78fcf66c082c089a9dc0377a5ed4ec0a33675399fb37c289061321d8d64aafc8b3a74028996903a835f88888286da897bf62c4d7081d9476a49706f68a4512c674409b0612d939c5d34996d583f6c0b4dcc81ad485b4cbb4288db063fbaead1398ae100390f619536e718333466a19d30e2367d2fc91b542bccd06727b0e2cc25975fee24f56972221626131e5c95601df57b031289f47c0f6f0ec60cd21c26083b892307d44ed306ca1fae00fa7ab9
  | 6, 0 => 0x172279551610315e15b1d3ae158ab62a156c210814e2981f14c24082147eab6e13abaf6a131bff2e12db7b3811cfa79e11096797106984cf10604ec71045df32101b13530f77ca460f72b9570f6f0ec60f1dc6220e9341130dd293090dcccade0dc2c8030d740ae00d1507550c63733a0bfe1a440bfd55c60ac5831e0a9d446a0a5992b00a3adb4e09dd20be09cdac600991e344088dd184084f8dfd07f9429d07df4525072cec2107200eca06c8efbb068b9d2b06668e0604c263ae0463b4450463a633041fcdab0419a6c2040d785b03cd793e03b2c6ef031e676302fa5a2e02ee294302b31f1e024f4fd3024d05cd01c34e5400faa1d400eb4170003d8710
  | 6, 1 => 0x3627b33035f76a0b35e46aed359d44ad349a82e434986cfc33c18c1a3316a5fc32c471c032b8363531369ca2303259362f6fe42a2e52981e2e24504b2e092bc32dfe10d22d6ecfc22ced49b72cdd77672b8d879b2b2ad8a52b0954b62b06325f2a341f5a2a2e2fad2a20fcda29dc9fcd298bb211296d03d029655d022947e6df28a712b4285843fd283b83c7268a4bfe264c483b25120cb924e807f324a32df1239ea2b621f0e908218f5a1a215e9db7204c5655200a86651e1afef81de4b8631d9f36b31d8e59841d769a761d480c561d33c62d1d202ddf1cede1ed1caa8d881ba7133b1b816e6d1acf870a1a11fe321927310a186d28291805a87a17855e32
  | 6, 2 => 0x55ea9c19550cf0c554834027544ecfb45432b12c541db37153a3d94052c864b15297f7355294263c528db54252100a5750276ee24f25b10a4eb4cb364e7f87af4e66b3fd4d3361114d30a4194c3ae31c4c1cb8d94b90a0d14b905f024b81500a4ade4c354ac8a3bd49ced39548656ee5471b7cc146b1e03546a2c8da4627f92545ecc0cf452ca9ea44dbc26644a79d05442641a144049d2d43e9907d43c1277d425b34514213ff4c41f80fa641f2a90d41c92b6a4168cb3f412c222140a93d7b40a896323e87cac53da97af73ce9b3d03ce0980b3cd01d9f3bc00ff13b33f5303b2ef8a73b206c593ab8bbed3a897f7e3915083a38b26dce37c8827537aeec44
  | 6, 3 => 0x7a3985537a344fd379a6637a788ab7917825c61877c78eea7795caac7697716c761a159f7614f0cb75eba49a73c6d10073b9cd3a7336f4f172ab3172716efbe170d8650770c4e3577057bb706fdb42fe6fd13db56f7fb9756d49feda6ca9a1c26c93660f6c2a6dad6be1435a698cebe1687c478e681ff0fc67e525ac67e0a7f967cb7895678099df666afd236623bd7c6601232b65b1c99d6546fb566504ec4c6488e1c763a33b32634931f562d5d0da62913b8c618661bb613f50cf60d870b760d09e606090c4f65fe161165d9d47f75ce5071f5c2818c45a7be1c65a4be69059ea9705598131d359425d99593b8db9586de3de5855780857e3e83a560e7f92
  | 6, 4 => 0xa343d366a08e80f0a08756c0a071f73a9f70a1cd9ee4de4e9ea992249e875e5a9dffd0c19d5a58409cda685b9bb14cca9ac9b85f9a89d34099abf04a99764073996f37e198a8678b982e6eb097c7cce8974d674097129ddb95a2ccbf958c8dc094c2f9e794397acf941abeaa9303036091c9bc0390021c978fd56ceb8fbd337f8f40d7348f33f1ea8f090e398eeddb0c8eaa80948e5b4d8b8e3d93a78e30c4108cbc46758c5b787a8af03b228a52a30a8a3bd06389883835890f92b588c5742c87e577f5866c280a85a7d00b83bf0b21839c486f8328c2f3831e52158283389f8054c3aa8016dea27eeba86a7d86cba47d01f9be7c005b267bbaedcc7b47fb27
  | 6, 5 => 0xfd833c94f5c1e1c3f13f031bf0024f93ee0263f6edc7e4eeed53e02feccd74d6eb46617cea46194ce840e84ce3f9292de3462501e2867b6ce2561e37df288345de1cc4b4dcf6abe5da477bb2d9949a1bd9360d89d6c643fdd48ade14d44259bdd32adc14d1cb6393d19c34becff57040ceb4b0afcea9dff4ccb02a69cadbbdd0c99d7bb3c95d9694c859dbcac7484ce6c5c3a2c6c56edf21c56e7730c3d422c6c1e3ad4ac11b1d2ac0aaa606c09fc122bfb54b36be5115eebbcb19d8bb1e692ab6eee78cb6b2c026b416daedb1ce2b17b0c4bfceafa1c540ad5ff237ad058042ab5355eaab0bf3faa8d29d5aa85cfaa6a61f032da5ab0a14a5a7f97ea355024b
  | 6, 6 => 0xfecf16f8
  | 7, 0 => 0x5f37f7605ec363b05cf995405aa2516053573fe0524f32605249b01051cd8800514dd590513529d04def1ca04c695b904b4f0b0049d70810462ccff045fb674045b391004507e810443fe2b0443f4ad0428b3f303f36ee403dd216303d6cbfc03b02adf03957ea903845bf90381141003517c45034d2566033f9832030e941602ebffab0283f73b0271c061026244970253a544023161f7021ea647019683b801909e9e01843cca015739b70138ec8f012b78c6011f77110117549800e92ace00e7ee3b00e2ade800cf1ff400b9eeb300a04d52009d879200706d6e006a678200401515003cb071003aceed003041e80023cbad0022caa500190cae0002e920
  | 7, 1 => 0xd08577a0ce889a00ce22d180cd008660ccd35140ccc914b0c8348860c80444f0c7f21db0c5e1b990c3de1b20c36a2920c23a0280c1e1e630c1d10880c1520b20c13bf8a0be2457c0bb32fbc0bb2e9f30ba6f52d0ba4a9eb0b4c88ab0b14b3450b10a42f0afe039f0af0eee40ae9ce8b0ac05e020abef2d90a83d80a0a5d7ac209cc800709c3c1ce09b70479099eb63e099dfa68098b06ec098a228109669d50095caf1f0935bd8308e3661a08925367087a92bd0876f1cf086f4f42084a3628079117bd0784462c077bc3f60750d65c07301df60714d81807123cf9070f36df070a30e506fddaea06b1cff9069c689206716fb10637a4dc0637949305f58a6e
  | 7, 2 => 0x13898eb31372cc3f135701931355c0631342a47d133d2212131eb46313097a2312f9c49e12f5cccf12d00a7112bbf1b112b0177b12ab2549127058401263c729125bef451238e16c1224b3c2122160e511f676f211c12c0111c0175311bc6265115a09c1115972e1115307fe1133c4c6112fbce410ec371910cd980010cce9d2107091001069b33310432160103fbcbc1039df4110334e33101a6f811005f56b1005a67610059aec100581e10fda62450fc941d00fb400500f8534360f1f40330f19ece30ee3b8120ed34b550ea470440e8ff0160e7644990e7608f60e744be10dbaf0be0daf32000d7c59a40d69cf660d45002a0d24682e0d1c33200d1a3341
  | 7, 3 => 0x1b393b941b3177c51afbc6a51aec94c01aa45c451aa21ea11a28ca7a1a25300419da849319ab31601993c127197e446c1941ad8419381157192e8ff2192b6d51190b340f18fe202b18ef32b518cc1ab0189b51181869479e1866c46f186538db182241851820b22e17fdca9a17ebafda17d729ca17ab32bc179be1271789c9431753fd66173e07dd17288b32172650c517088f7016f2476816d1738b16b1fab3169f69ed1631a19a1628aade1621da38160376ed15d238ea15d0c8a815bfb75815a3e8a315a23e5c15816f4315777e8b15691a61155027a4154374e0151b80981503babe1491ceae146806c5145f7d22145468ef143cd6e4141721d113aae955
  | 7, 4 => 0x223ed64f21f4e6bc21e7a48921d2618c21cb3b3c21c624ce21ae08b7215d72e9215c7f2c213ca95c211e0b7a211d33eb2103a39d20fb7acd20cf081220a3efff209c7e4c20852d1f20788fb4204fb96e2013ced01fdb2b821fd8b68b1fab20e41f9caaf31f92a8da1f7d3b471f63459b1f5f4aa51f2840701f1830501f01de1a1ee70e0f1ec56b851eaa68df1e78f11a1e777e511e5ac0f11e594e301e3d05f71e178df71e0984e91e08012c1dd811911da18c691d79d1001d6d092a1d5cddfc1d4ad4ef1d368d001d0d5cdc1ce4d0d51ccfaad91c64144f1c2092e71c182cfd1c13630f1c0587e81be2830f1b83b6881b722ad31b6fb5091b68894e1b5d41c0
  | 7, 5 => 0x2aa1d6032a8c2ce22a0b9da82a0a18f029fc7cac29e7942929e4b49c29a4c26929990d3a2935c262293556382923d74229187d762912af8d2900a76928d60eab28c9a50d28c009ae28a3b2cb289b1e27284791a4283cc224280cbb7e27f3d4df27b5eb36279eed72277b45b3276ee6fc275daa27274ffa9b272d427a271e46cd2719dca526909b30263ba26525e316ce25d3d4f325b1f93b256c8bd32549200b2526ba772525b660251bebd5250fe31724ed966624eb2c1624bbcf9a24bbb10a24a13eaa2495e137248d3312247debcd245323af23ef806b23e646a323b0ca3b23a672ec236c02ca2317da9422d3a96422b8a83e22b89f0a228b0e17228645aa
  | 7, 6 => 0x32a271c932a15e1b3287268b3268950232685abe325478cc324e20cf324de1463225eba132195e3831c051783194a4c7317038c131692be131588d1531541f813140e10430d0747530c57a84309c9f3630962453308f010f3088396a3080456e30659869303b476a3030a1ca302afd0b302671472feb17ec2fde37cd2f8047922f7ab0112f46c1412f3e2ad62eff9d632ef267022ee0ac662ed099662e88a9902e2ef4982e27fb172db6d7262dae84d82d45d4842d21cd412cd2b7242c6086542c5ada0a2c5a37a32c5958b92c4e73d52c40e5052c3ec8c02c3820752c252c3e2c06c3f12c04a0d22bed63142be03ed72b99b5f52b1282ca2ad646012ac93146
  | 7, 7 => 0x3b4a6fb63b2eeefd3b2441d63af875883ae813783ad5c7d53acf7d3a3a8f392d3a60adb83a5e6a4e3a250ea33a22def83a0f302939f1418739d76c5a39a5b9a7399557dd38c775173851c93f38272e0337df325737b7bb84379c221b378833dd3778e21d376cb65437307edb3705802736dc9d1f36d953b3369bfd50367cf318366de48a35d7d60235d353a335be87573597f9ba356ab401354c2e6635360ed4351e1bb4350c99a4350c494734d7323d34a4096134a0c9e4345c7e27345108a2344be951344b3ddc343f631e3409fe2333f2c46f33767a94336f0f15334fcae9333dabc1332c539b331ae6df3318b477330e0d6332fb98d232e4751332d20700
  | 7, 8 => 0x421c6a834203ad6f41f02ca341dd8f1241c75cad418de5f0416c382c413e820f412c2842411e2251411d81d1410c2d6d410571c9410243b04101ff7140e4d03740e16b9340d4fd0a40c9bea240b3acb940b1086f40a7a4424066eb904020f0203fec11323fe4567f3fcc95bc3fc38ee13faddd0a3f5aaf3e3f5182033f1bf1ec3f0fd2ab3eea1cbf3ed98ec73ebc7aa83eb88ec53e97781c3e72c2753e7193903e60e38a3e54bda83e3e72d83e170a7c3def788d3dbde4013db72de63db474b53d8866ff3d79f21e3d79b2953d53c5553d0bda083cdf8b9a3cc6244f3caab1e53ca3e95e3c6221613c4e4c803c233cd63bf06f5f3bf013123ba231503b7d958c
  | 7, 9 => 0x4b183f544a68b5104a31628b4a2c3ded49d6da4b49cb776749c2cc3849b6671c49b3d4d649a10a884999bf2a48f203f048e39f8f48dadfdb4880fcc14830865f4828a1a34803dde247fbc01e47e9988047aa3e47479b0e44474d966e47283cfd46f21f0746d056c846ca59b546c8ea5a46b914f546983a98467ac4bf467aab894670f0d5465da7cc463eb32c4613e4c745e475a245deb19645bad94b45b6049d458a3b9d458455ee457b425c456c819c44e4c03c4479810c446c6b45444d9773443b744944394eb1442eb70243fc74ce43efbf7b43e4535443d8772543c42a2743b9ae804396e01d431119ae42fa611942ee43f0428a32d6428228d3427e79b8
  | 7, 10 => 0x533e1fad53356fb153226eff52e8e42752e8b21852dd405d52b38ae5529bb3455294fadf527f7c93525f6ef752575843522b433f521b0ae45213b2c051fe2e0351f7e0ff51ece33051d3e2d451aa14cb517c8eb251788b55516679c851606f0f515db8245149bf3b51061c7550eb328850acc1eb50766e16505155aa502359955014df1e4ff789104ff4accb4f983c944f900d4f4f5a803f4f2442af4f145b194efa43b24e9bf34f4e7f256b4e4dc7cd4e3bf3a24e35dd6d4e359de44e11f74b4dc5cfc24d4b17094d3a35db4d292d314cfa0fa34cf8d0f14cd52f344ccc59c14cc497124cb9dbd44c7d6dae4c45d5dd4bf75a694bdfe6ef4b5cee894b24295f
  | 7, 11 => 0x5b12aacb5afef9225ad1e9b85ac741955a9777725a8522475a6e77535a35f78f5a2e80475a19172b59bfe7a259b1ef3759b137c559a2a8785986a84f596a9a8f5963b63759477b8b59037717590292e258e468a25856a10c58409c49582badee58276aa5582291dd57d7cfb057d64e5f57bb70b257ab2853576b86bd5760a9fe5757891856fbb04d56f5142f56e059ec56cfd01656c91a4256a16dbe5698e55c567583ca564626ec56451c4c5639aba456197b15560161e955fff59255f4cbff5586f8bd54c4ed77548fe54e54868b3e5481771d5466dcf6543b47105423803e53e8977253e1618753ac9a1b53a0b41f5396ee69538808a95359e03453453cf9
  | 7, 12 => 0x63bc95b663b019746373cdf46347fd20630e4e3b62b6a96d62abf66862764da962724e20625548c1621607b661e520626177e05d61641d036151ff54614f22336129e841610dc45d60dcf64160a473b36091386460873a12605427e3603bd18b6021f6695fd292e75eb2743b5ea5b68c5ea0fed05e98e60e5e38e9b85e05f8c55ddd37835dd996a85db824945db3b6785da31d335d8ac50d5d7a65115d7465fb5d5f87955d568dcc5d4b10ad5d301c7e5cedb5ce5ca103d65c9528625c6e77525c6a683c5c611eb75c5b4ce05c3001845c2f84695c2622855bfb605d5bb431a15b9f0f985b8cf9ec5b81a0f85b7d26f95b7673525b71eb3b5b4d367c5b429cd8
  | 7, 13 => 0x6ed3950d6ed286146ea8e4e26ea202146e3532f36e25606a6e15d1b36db0a4576d4ab2086d4216746ceeeb8d6cc84d706c921e366c66dffa6c63e3f76c4845716c3dfdf76c3912486bfa5f416bcc73d46b9771466b80ecab6b3448a06b1b0a356b0bdf7f6afa4d676af11c0f6ab5154b6a8e30126a595ce569f341f669c1b81c69af1cad69ab6dae6987dcfe697569b5692fef7768dcd12b6897cbea687befbb6876e660684c324e684319f567f0061067dadbfb67d95aaa6793b0976759d57967391c7266f19c0266e9f28266e33e7166b866d3668b7477665fa65265d2ba4665bf731465630fa4655c985064c26bc4649863cd645cca886410bdec63e51ead
  | 7, 14 => 0x7ba576937b9e07bf7ad259107a5527407a23691a7a1411c379f776e479a6637a79a028b0798c0f577956dea5790d930478f5463f78dbb979787a7d2f784626407818824b77d68f5377129fac76ff64be76dd799b76bb1d4f76a1532f7626c92c761349e276107456760babec75debf7275c5b7e375b388a274c0f4a774be5a6b7400d19373d0beb373b2c88573b2bcb473a0c60573370d7073322296732be1ad72cfeee072be195a72acfa2f7273dc3b72708447726cd99572605ced720de70371f0f0bc71b41f767193fdbd71851552714ec67b711b909c70f86f7870eca1c27036a027702157b06ff6d4ec6ff37f9d6fb869ef6fa68c616f8145896f3202f0
  | 7, 15 => 0x8859403b885531258841429c8836612c87c3246b8748d36287400a21872815f48698ea1485cac4f685adb2df85aafca8859fc1e38559ffa4855118518544ff7b8532f230844262f684041bce83a89b6b838c14df83899fee83821d328365e2d483380ee0831a158582cdfaaa829b3f638208c27f81c6070481bbf036819bb3468157ef09811ad3bb80bf391a80b8df3580a655ab80a2740280853446807c32298048bc4d802f105f7fd58c0d7f88b8a57f2af9ce7f23d1257ed895677eb0e9747e968bf47e8f8ba97e82c1097e18299c7e15b55b7d65c4db7d4e3ecd7d315ca37cb5f76c7ca608167c310a607c1e92e87c1837827c0843e67bf9a2607bf3be89
  | 7, 16 => 0x9527b4f49509c7fe95061a779446a714924d62b592374b889217048f91fc011b91b937d091b481849193b3b7911f0b4490bc1f289096a622906a212590303d079022e587901fce5590185820900de3df8f89bb1a8f5953048f2c9c0c8f278ce78eda988f8ec4e27f8eb8eea38e9943f88e5b5b8c8e494e948e45e6d48e41a7ee8e1631b88e0b8e0d8dfc7e748dcd482b8d71d6208d6471d28cfaab1f8cf88d468cde972c8c91e9898c7d19728c3e19f78bf1308d8b2ea6cb8b28b97c8aab6e5f8aa6d9e68a8847bb8a55f1688a376db58a009dae89cfa5d58980f210896a4d968957ef5a8943616d890831d988f317e688e3b4d688cf5cae889c94a0887e6a60
  | 7, 17 => 0xa181d8fda1747212a0f68228a0e31195a0da67d5a0be5faca0652562a05d7113a0471fafa034ffb29ff5b75c9fc094b49fb22d789fa6d7439f01d2239ed10ad89ecb6db69e1c99ec9e061fec9de1c3029d876f449d40370f9d3c75239d2d27089c8ec9749c58e8729bf6d54a9bf457299bcafd8d9ba846259b4e3c859b3fdaf09b2f25949b25ee549b1b5ea29b0738959a305c0c9a2e885999f45e4d99e3d1f799b78c509986c0139978ebf7996c843c9967dbb699300f5c9927f69798f4eaea98a4e4f1988cbc4a987c8ad2987b09819834fa3297c05e579787354597503b8e972fcb7d971f118996d7e6a396bfda8e95d1ead5959ac119958416ed954416e2
  | 7, 18 => 0xacbdedd1acaaafd4aca5ba91ac7055b4ac67ebf0ac4e05e3abca0e88abacbe1cab7c7b63ab73818eaac83281aaba8913aa8a53c7aa50993ea9e312cfa9bd5656a9811645a9415ae6a916fc5ca9006d8ca8e7d517a8858cf2a856acc2a8408e2fa82953faa776f404a736bed3a6ab93a5a6959f91a68c531aa67a4f58a65ba3dea60e3203a60302faa5ee7b6ea5cafe57a5c0afa3a53858f9a522287da501b807a4e40647a4d99756a4cf5a09a4b064faa4ad8cd2a4931fa6a47c058ca4612081a4153c0da3f4ed17a3e3e16ca3cf9effa3cd363fa3b8f8f3a3a7604da3773528a35d9ef7a2f83c1ba2d05290a2c02d19a2a868a0a25d33f8a23f64e0a219e1b4
  | 7, 19 => 0xbfb9aae3becd91b6be9cf1babdff2d20bdf5ef6abdbe55c8bd9a3c1dbd4aac37bd1e4032bc935aa4bc724e5cbc612cb1bc570e35bc45a1b8bbee7829bbc8ca0abbb15464bb10c17fba7665cbba2e3a62b9c50411b9b1e844b8faef12b8f6dffcb8d0f109b856f460b81f6c9eb7e8f329b6eafb83b637e060b61d2587b5ece4f8b5ac71b3b573dd42b5424c8eb512508bb505c2beb3bd6b9db37ebe8eb37427c1b31cb9ccb2da555ab2ce850fb299aad7b27a1f8ab214861ab1f0d5d4b1e617a0b1907647b1418643b105ed7cb0bdffd6b09a5411b08a7519b03a7e7eafd9aeadaf32bea5ae5a6d11ae38b0eaae090672adcdf5d4ad71c24dacf68d2bacd0375f
  | 7, 20 => 0xd6af2785d69d5345d5d05dd2d5a0c2a2d5373decd4bfbacbd4b34c42d485f37ad4623ca5d424e6e2d36bf809d1b7a653d184c06cd09ebe70cf9c0672cf043061cef4cfa6cd5bdd6fcd3939c1cc9f0d35cc9674f8cbd47caecb926da4cb4fbd83cb16631fcb10e7f7caef27c8cab7a2ebca4b2076ca355e27ca30bc8aca28cf47c9c5c8c8c8e7d80ac8b7f3fdc86ad1b1c7fd1b63c7c0c060c7a8e80cc7828ffac72d905cc6b14c8dc6a6c1e6c62e748cc5bdc6f9c52443aac4f615b3c4b0a265c452f615c45063fcc3e69ff9c387e5ffc31c7a0ec2913e29c1fff3ebc179eb25c177592cc1480f18c137e648c0ee8b07bfdd54f0bfd90429bfce4ae3bfc24c01
  | 7, 21 => 0xe99eb17be9137b26e904a641e8b0ac71e886bfd2e83eff56e7b9fba8e6acfeeee5878175e554ed10e53b56dfe530dab5e4be2152e4918de4e38f7b16e3693906e2f74495e2c49da2e2354d11e232251ee19a574de18304ebe1665daee0b85aeae074b2a9e0009cf6dff54367dfd46d7cdf687feddf4bf7e3df47f0cfdf2e5a9ede944f64ddecdfbcdd783760dd6a1887dd4af49add3a7868dcfe631ddc7925f2dc7553f3dc2c01e4dc153065dc066e23dbdd7304dbaddb42db90a710db835df8db4acf54db4096a5db34783ddaf81d48dabc7d19daad9165da7689d0d9bccae0d98f96bbd8a083e9d8883c0ed886edb8d768c2edd6ea5755d6cce9dbd6afe0da
  | 7, 22 => 0xffc9715dff3a07b5fe9c7bfffddae898fd8c2e70fd7f120ffaa84002fa593347fa0f1ad6f89eca3af80a7535f7ef0d24f79ae4eef6e38728f6632e07f64997d6f5c1e1c3f5a43a52f5083779f5081cf4f4b58167f4249bfdf40563c6f40045a1f3c8bbdcf384bb68f3743c49f334ac54f283ace3f2296efcf195ffdcf152b533f0ddc7d3f046d5b0f02d3f7feff67d02efabadbcef14dae2ef02a3c7eecd04c8edfbb6caed83200ded716ec6ed083da1ecf29e8eecc1b646ec74ed8bec355163ec239051ebcdaf45eb1c1dd0ea50c819e9abd36d
  | 8, 0 => 0xcffca580cfa1c960cd260b50cc041780cb92f6e0c859f6e0c5fb4c20bd7b74b0bb3c2ec0ba1486e0b64fd180b172fa80af608e90ad60ace0ab9043a0a6ce5cb0a64cf170a2c156409b2d437095001250939c912091d9dc2091b1b69090ad98d08f86c7308f7354708ef2cbd087082ca083e2abb0836a7ac079868f007332d7c06d4a10706b5d233069d9c630644431b05b520ed055fc3d70540acdc050a336704fe9eb404d9b092049046450414db5504131c0903fcdae903bc12b0032e794b02d2deaa02b6199202545a1202463ee102432c68020de1b80189e04201866610016dcc220158bbbb011295f000cd92f600c1da4c00b899dd00731478006abfe4
  | 8, 1 => 0x1cd92ebb1cd1a3d41c8006ca1c7609331c59441b1c25709f1c1d05681bba68451b3864871a67b98d1a5a36861a0191af19f04e9219c6c4dc19c14e6c19ac1cc91986c9dc19617c19191e27b418c00f9218b58a4317d982721757bc721609184815cf8490158359ff15777e8b1567d7e41549091014f566e3149a3047149687ca1419cbc61412badf13e3525113c7bef813b047101379cd9b131c22af1310d67013104e3e12db873b12d11c2712a84d06127c0d1911d01b43111f9f9510cd980010adc878105cc85210409b261024013e0ff901c40fc2884f0f74b3680f4e20ea0eacb4e20e8372e60e4fb8b50e417f3f0e24d1280db4c1470d3be56b0d2ca1b7
  | 8, 2 => 0x2aedf6af2ab77d3a2ab03c452a950ad32a2be57a29e8cdf029d40014298bea7129860cfb292a725a290dad4228b524ff284f3431284791a427baf4132777a0152759b559271e46cd26ddc58725f302ce25ca34cb25b927b0252a731224f86f2524e2373224b037eb2478b27c2437f8d62410105423cfd49523af8a2f237910ba235b4fbf2353ef8e23372a762329bea7231d7619230adf9f2300b10122eca229228e34cd225ac53f223bf66b21e7683221cbe984216ebe182147529c20d7c70520c16d30209b60c6201dca421ffc0e0f1fc5949a1f6dcaa01f46ec6e1e35f3271e32c8bd1e0782221e049b011d7e0a4a1d20df691d0dc18d1d0749381cf90fc2
  | 8, 3 => 0x3a944df23a38b3513a2d2dad3a1bee3939f6b43839e9825539c19962397e06f83953f46338c5fb0b384527ab383f06d137d8cd5637b85b4337a329a037a253e1372c3fc836e0d1d2364e2af035f247c435c19ef135a90b0a34dbfd2034b0a7fc3477f59b341c5afa33ff95e233d7e4a333bda9ef334f475233449007333e00b932ce0f3132cb2fb332a2a9f732943413321f9e9d321183ae3211652731e3fe89319a6640317a79d331695f9d31608b22310c072831068c8b30fae6fb30dc582130c4797b30270e30301cac022fe0b9ca2fc44b4a2f35d11e2eb09cc82e61ab732e402b722e06a5692d4211c82c87e8562c2ea6ad2bb00e802afe8f892af0b622
  | 8, 4 => 0x4a36c10049e94c6949bfd68b49af714b493d5a934903f8d449037f7548b8297248b258ef48a138c248622768485649aa4827d8a54804d5fc475c30d84747e3be472e7e774726c7da46d85e88465818dd4522009744e8257944a9d8474493f36c4454d5ce4404551e4368387f431eface42e6806942dbd62342c705a142bd074f42a55cae42296d1b41d2ba7241a420be4179bcf2411e2251410dc2ff41040b2841015d3940d1e0f140c863e540b0974a405819524020f0204003b0793fbe1d0e3f15bd663e9009083e7b4a083dc640d23daf50223d5885c43d454b8c3d43d3a53c8ff57a3c3cbf563c369c323c1289173bfdefc83bb6621b3b871b053b66303d
  | 8, 5 => 0x5ce442d45c611eb75c547b085c31bbaa5ab618ce5a9be19e5a849a975a5e36e45a53c1d359dfa24f59c22dac59c099e659868d9859614797591d08e259122a2e58b6f05458808de458557965580dde4e5766865b56e9808756e422a956bb0f8256743fb255fee27c55b0186455a300195565c396555a862054d6727354b93f23546ba13c53f6f41853cb4be353a4418f537264d152ec2ba85289589651c67411516d1ac95147c3295111f170509dbce6506743714f66692a4f55b1994f3e2dc94ee2bc574ebd91194eac42e24e5a13424df4d97a4da8f4434d1e16e64d08f93a4c58b0ad4af599194af321db4ab0cd164aad6eae4a8961ff4a7a18654a4f86e1
  | 8, 6 => 0x6cd88bfd6cacef1a6c9cd9746baab2a46afc6bc16aeaedb26ae8ba686ac4f2876a81586f6a6fc41c6a27a2076a19d39f6a0cf10a6998abfb691c4c0168fdbfec68c0b16068a3ec48678280a967082afa66b04bfd6656f2b56635ea2e6615b0be65c7801a65a7f1b46568cfe1652528ee640412ce63f1bd7363d9eb8963c2292f63adfcdd638bafba6373ede5636ca9f0633cc7f06332ef67632331bf63037797626bced96231f3bb62024a2361c86f05617824c8616628526131a82e60fb2eb960f664b360a608e660a2010460873a12605a55106027d20a601d7a366008b47d5fdd36f35fab27c35f7d64a05ee8150d5edbf8195ed172ca5ebbab095e97f68d
  | 8, 7 => 0x7f2258ab7efc41e87efbdaf17ef6c8f67e54807f7e174a9b7dec1d2a7d86cba47d7f986b7d5127667d458f287d20d78e7bc867277b803d507b493b557b1cf2827ae6790d7aa6ecf27a22df9379f3cd2a797bf14579544009793ff9c279061ea478d16422783b872478166bf177ffe71077b7dfe27796625a75ee6d47754382da74ea2992748a949b744c5cc7743f0c277415e35273df1d0e736fb840733222967316620f723fed65721f221d72018d4271fa139a719fd7cf71892d897179741c714f526b70f3e5f97099da54708e54b0705ab8816f3416f46e67efa96e4e11226e1436046e09454e6dcb0d2d6d93889c6d6e766c6d6be3226d1abf656cef759b
  | 8, 8 => 0x960fd34d960a7eb896049c88958416ed956fbdb79525ea3294f7792d94c3cbe1944f7e2992dbf52d92168f8a9201b645915b0a6b913dc06e91341b44912dd936910f0a6290f3fe1890d52f4490b0c62f90a871e59067db2a900ee2898e8c43ab8de9b9878da34f8f8cacbb188caa81788be55dee8b31208a8a5dfa538a3401928a319f478a225a3f8a05908d8a00cbd889b8d5898976aa1c89723275893a5f5588c57589888972e9884897f58753a08e864bd7ce862ad06985f0f54b85ef373885480ab08514c83384abef3184639289845d7ec6842f0dc18427055183f8944c83e22959839a5b0b82a0e46781a8ce8d819c95a7811e8cb680f3754e7f821402
  | 8, 9 => 0xaf1db489af19a873adf24027ad88bb71ad7f7afbacc67250ab724194aa3fce94aa2d017caa14397aaa0d880ca92eeb01a9015c32a874d702a834aa9da7845c48a7412e11a6efef84a6b9760fa69e6a00a6763d97a63c6279a4289655a330d7a2a320381ea25e27d1a227ae5ca0f68528a05d76a8a01209299f1b9f6c9eefbff99eb5e4db9e0f73929d34bf6a9d000b309cfae44c9ccc07609c9d53ed9c8e39ce9c76cc119bd9afbe9b99ca9f9b8041769b7c0bcd9b5afc4d9b4242899b21212f9b13d1849adfc0409a7ced2e9a2d69a299b818a8995c7e07993fb8ef98e72545983eef029838f0c6982265519802775197fa38e197e25c9897188d8f96100360
  | 8, 10 => 0xcd9e00d8cd775941cc9ae539cae6eb23c99bcf93c95bff45c8e7d80ac85258bcc710b930c6c56eabc6b6a2edc518f8bbc4f802ddc4c66b10c47e9c4fc476d9c7c425493cc3e7cb06c3a2b42bc26c78aac22b9e64c174a990c089b454c03029d0bff50283bf90143abf07f4bcbeed4ca9bee42264bec66fd8bea81983be71a00ebe17ca27bdfb9810bde201dfbdd4b347bd87fe90bd829587bd2c63efbd0f9ed7bb664d64bac8c868b9e80642b9d48270b9b91e99b942eb94b8e4649cb7ca3328b7b85af0b7080ddfb5d464eeb44f9fd4b3efe003b340995cb326933db1eed1ecb1de8627b06e6befaffc86dbaff810b7afaa3173af686133af49d023af43c322
  | 8, 11 => 0xf5c1e1c3f5597891f544778af4b962fbf410ce99f40d7125f39e85fbf2880fd0f146191bf12580fbeff21729eefcef24eee6c193eea04ff0ee85c37eedb29d47ed83200dec5cb156ec53250eeb391cdaea763147ea528eeae91ee5f9e8bb30b8e8696b27e7cae9a3e7b2ef8fe732a277e72ff55ae6a5cd87e63c48d1e491aff4e3f4d8f3e36225aae311e9b8e2867b6cdfce88fddf63a501dda5b298dd9e25c3dd778287dcd90103dcb44a84dc6a7cd2da905ee0d841a0ced81296aad7a911f4d7a0ffbbd76a8646d73a36a7d6bd07fdd697600fd5aeef57d58cdd46d537e7d6d2609a95d1b141b7d0c31960d00ae15bcf7084efcf043061cec360adce234b17
  | 8, 12 => 0xfd79f870fca68050fc3801bbfc00e577fbd1983afb60cfe1fb0a1c8ffab4de0bfa379c3afa2d26f0f699840ff5c32c37
  | 9, 0 => 0xfc4a8ea8f5c1e1c3e49264a9e0009cf6d5db65ebc1fff3ebc1d182e6b8bf67a7b1eed1eca1649e549ed41d538e40320b8c85317c807e4b4877cfa2d2757b427b68906bd46151ff5460f664b360d99f9b5d9e833451bc40eb5152bc354d9b76e942e3220139d9d4113939be7b388dcca5347272a931b3ba4b29120b7428166d1d2675dec5221e814320ead852154374e0
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x84107
  | 5, 0 => 0x140042083e2041200c22924098d20080c0000002800841080010820e0021041f108290000084108c629240800210421926410200084108001082100021042000420840008410800108211845248100042083800000034290840400210420004208380084107c62924060021041c004208380084107c4a8040885210800004208400084108c02a24068521080000420840008410842908400002104200042084000841070010820e0021041c0042083e1081200
  | 6, 0 => 0xc61024078910080000a0081800000050000000a000000160a82101601052026499040600000017086490200000008ca900406000000169864102641452020000000b495208099264101e5085200ca1924098851480800a008200000007c4a884058420480c000000400084107ca10a40400000023288290100000005c21924099421480b2042900654842020000000a000000232a42101530c82030000000a0021041f1060901800841070000000f8841480b08a490180000008c420a404000000200000002800c9104ca9904078432480c000000280000005c028a404000000199264101800c91030000000a0000001f00a2901324c8204
  | 6, 1 => 0x2802000000001c00a0082000000050000000e0000001b086490180000007c810a40191210808000000280000005c89084040000001f2842901625402040000000d94214800000000364085202c4a08404000000100000002800000050000000a0000000c0000002800000050000000a0000001c0000003600852000000000e0050040f2a8210165085200ca9904080000002000a008200000005a4a9040685210808000000400000004000000094551080b00a490180140103c6900406852108080000003631492030000000a0021041e804290021484200ca10a4059420480f08a490180000007c010a4058021480a8aa210163480204
  | 6, 2 => 0x10000000200000002e0145202c4a88404000000200042084000000070000000c000000180000001654842020000001000000014000000300000005000000098c5248100042084650c9203000000118c5248100000002e2105202c22924060000001400a0081e3480204000000058021480b12a01018000000842908404852108080000002e10c9204ca192406852108000000002800000050000000a000000219264102610812040000000a000000232842901000000050000000a0000001c0000002b24c82030000000a8521080800a4881801401030000000f8432480c000000200000004429084040000001b0864901e0085202
  | 6, 3 => 0xe0000001c000000280000008ca20a404000000140000003000000020000000c000000140000002e21052020000000d8941080b128210163480204ca90840400000014000000321484202ca908404000000180000003e5484202429084059420480c0042084654c8203002802080000001b12a010180000008c61024079021480800000040000000200000009952108080000003000000060000000c00000017184090263149203c810a4000000000b0a8010052548202c010a404000000180000003b24c8204c2292409804148080000002e30812030000000885210803284290100000005a010a4000000000f18a4901b24c8203
  | 6, 4 => 0xca20a4058950080c0000002e0085202c420a4058841480b0aa810063149203c6292407885148080000002800000080000000a0000001708a4901800000060000000a0000001b0864902000000044290840400000023204290100084108c4a80408000000200000003615402000000000a000000140000003e5504202000000100021041f00429016408520042908401802148090a4210121484202c2102406000000172805101e4544202ca192408c93208130042901000000036499040985520800000000280000007c6900406000000200000002e54c820300000006000000161284101000000040000000d85400800000000400000007
  | 6, 5 => 0x42908404000000000000002e01492030000000b802148010a42100631492030000000a8521080312a010260085202c810a4040000000c00000028000000542908400000000190a42101000000060000000ac932080c00000038008410742908400004004000000004654c8203ca81c407455108080000002800000030000000a000000150a4210100000008c010a404000000140000002e0145202ca10a4058041480b28429000000000500000006000000200000002e10c9203ca908404000000200000002d25482040000000600000018004208461480200c6900409802148080000003e1500200a4a9040591510808000000400000003
  | 6, 6 => 0x21484202
  | 7, 0 => 0x641804021a210800000000100000000002002000000001800000046404020000290204000000080000003e240e201000000101a10080000000035008520064990402120188000000002800000070002c20589500800006488200000008001902078554080000000026400e201002a02040030041000a0081800000010000000100038804000000380000003000000000000000f2a8410080000004c010a4041a5008000000002e44c8201861904020000001c0000002d000e201000000100000001f12a6100c000a201000142040005840b0aa0100600c9201ca0144034c52080400a0082624c0201a0210400c9320804000508263540201
  | 7, 1 => 0x60000001f0a8410062500200002802080000000c006088200000005c401c402000000200000001c000a200c4a88400000000180000003625402010000000e000584080000004000000050010a204000000219264101b24c8201c001c4020000002308a010000000001002802090841080000000018480a2000002420400000020000000462100201000000040000001a0064100e4085200ca01c403504108000000002000000020000000b4c50080400a008180084102c480c401891008000000002e51082010000001000000017206490084806200c000c400000384110a4210106908200000000081a540800000000180000006
  | 7, 2 => 0xa00000000000000200140103c82804000000002000000040010810200280203445008000000003500122000010a204000000080000002500c82010000000f9032480728649008014c1030000000a000000000000003e2140201001082041a5008040000003d00c82010019020740028800000000242084200c2a90401942148032803100521442000000000f852008000000003e2540200c2a80400000000200005081000000020000c2041a32480400a0082001491020d2104021a400800000b082000000080000001000000010000000464085200a8200400000000170042900000000080019220600000014240510000000005
  | 7, 3 => 0xc204005144080000000800021030000000a1a5008061864100868c82010029a2080000002000a408180100101a02184020000001000a288100000004a00144039402880318a010080000006070144028521080000a008080000006000000119020080000000038000000100014206000000072864900a1484200a0192402c9320806000510062406200a000c4000000001c000000380000006c000c4001a420802088010000006102ca1804060000001298a0100800000080000000a000000003442100000000030000001000000014000000100000004a00244020021040b0a05100000000070000000c1a400804000000180000006
  | 7, 4 => 0x2122040000001f0aa4100400852000000c205942148020042100000000070d28040000000014000000186940200c219240788100800000000280000006002922081a200804000000361100200c4a804018d5008040000000a1040200000000019151080000a4881801401048010a4000000001680071008580a2000000000c0004840800000018690020000000008000000200005081001401030000000b90214800000000380000000861904038c40080400a0081800161020000000c004004000000003e500a201002982060032040f0805100615402004290840000000008000000186940200000000000042040800000038014c104
  | 7, 5 => 0x101a5208071840100d000e2010901c402002104080000004000000070000000e120088040000003e35402010001c206000000200000003000000060d18040285210808000000280000005000000060a018800008008063540201c81004019421480000a408200000004ca19240800000020000000280000002c6a80402000000100082881640c9201a4280400005104080000001000c9104001902060003840c0000002d0012200000000100030040e004210000000008000000080000001c000000443100201ca990402120288040000002000021040000000f8d20080400a0081869002000500440194214800000000380000006
  | 7, 6 => 0x2982060000000f00051008000000800280208000184090820100028022000002c2040003840c006008265080201800144001a320804000000400000003ca10a4000005840c0084081000000070010a204000184083420100000161020000000e120188002c0110000000005a00144020000001712a010061550200c4a004000005840b086490081802200000142060000001400800800000a104c60144020000000800a208100000001a021040200000023288410064140201ca1084019432481328429000000000503004401943248040000003000000030d2104000000000f12a0100e254420084200401002148000000003e5040200
  | 7, 7 => 0x500c40108400800000000340006200c2a004000000001b28429010694420000004206000000230aa810000000002001902080032440ea084100d41002000000000f943008040000003001401040000000c005244132864900800c81030000000e0001840aa0a4100868c0201c89904021a540804000508152084200c42804020050040f284290100104102000000114c5208040000002e2540201000000060a0088000000002e40062000000000600000008006008240084200c6a104020050040000000038694c201c4a804080000001b1220100000000080000000a00000017288010000000008c681440390214808000000280000001
  | 7, 8 => 0xd210400000000228009100801001010d280400000284083442100000c81030000000e0004840b08649008014010380014401903248072a821006500a201a62904020021440800a0081a1484200c80144000052440a808410000000003c4a8040000530410000000200000005000142080050040c00a00820000000800280200000000010a4210000080103ca2004019442080690a010080000000a0208400000084100084881000000050000c2040000001600031000010010000108204002104080005081000c91030000000c00000008004288000080104ca10a40100028800000000200000002c2a8040000000020006008200000002
  | 7, 9 => 0x2982080000000f2a641008010010100280206852108028086100800000070000000d9021480328641008014c1030000000ac932080f0a401000000000305004402004104080000004640852000000c204000000140000002800000080000000c000000100082081000c81040000000600210408000000380000004c2280401403208059264100801051020000000c000000040007082000000050028820400214408000b081000000040000000a000000132003100000161040b0144000040040000000028000a1020000000e0054040b0a801004000a200c2192406000000171203100000000070010020980018800000000140006200
  | 7, 10 => 0xa000c401843248040000001800c91040000000a000000040000003000000060d1004000050040c0000001000000080000000e00000006000310000016102000000040e008804000000280000004429084001a2148000000001001401040000000d484008000000004520842000001c209852008032042100000000020000000400000023006490080000007caa104038943080434801008010810200000010003244100000003e5100200a0024400c82008041c011008000000200292208000184080000004000000080000000e00000007000510000000006a82804020051440800a008200000002800144000a008804000000300140100
  | 7, 11 => 0xc8a88400000000182c0710080000003800144020032440c000000280081104002002020052440c00000028000000300108204c93208040000001801481040000000c0000001c0042081214842000000000ac9320807286490081802200002802078c4008072864100e50c9201000000060002840c00a60818000e1040000000f002108000000002e240e201001022060002841000a68818000000500290205942008072864900a10802000000000a1a4008000000000214842000000420616028804000000280000003c2192402000000150a4210000000000002802060021440310a0100640802000000000c000000180000001430c8201
  | 7, 12 => 0x2a0205000288031840100800000026418040200000001926410080000008000000079521080000000040000000800000004000384100000001e00c92010000c2041a2148002405100c000e20100280200000000100005081c0084200c4aa0402005304100000001654c820400000011880388050820100000000020000000e0000001c0007081801401038000c401843248040060081e510c2010000000e000000180000002800000060000000a000000080000001a1484200c00144000000000b0aa0100001401000000000594214800000000380085102c4aa0400000000000000001000000070001c20800000020000000280000005
  | 7, 13 => 0xc42004000000001f12a0100c000a2000000000e0000000000000020001610300000010120088043440100800000080028a2040001840b086490080000005000042080032040f0864900e20402000000000a0054040b12a8100320802010000000a1200880000000040380a2010d100401400188000000003001441020000000616028804000908100016104c4a804020032440d0a4210000000006ca19240284100803086490080012102ca1084019421480290a0100d00122010d2804000000001c2407100c0006200000000100000000800a4081e414020100108205952108000042881000000050000001000000008004288100000006
  | 7, 14 => 0x1922098432480c34a21005000a2010d100401803248040000003e50852000000000a000000100040081800000070019020800210408000000200085100001002079432480400a2081000000010000000a000000080000001b20802010000000b894108031220100000000030000000e000284080000001400062000000000c0000000b1a05100d0104200a428040380214808000000100006102a42004021a43080400000038000a102c2a00400000000043480100868c8201c81924028521080000a4081b24c820100000004c932080400000038014010300280201895008000000003620062000b01c40200018408000000400104102
  | 7, 15 => 0x42908401800288000000003e4484200001902095042080414031000014010300212204002104080080080651002010000000a0000001400600820000000800000006004204080000003615402000900c401484008000003081000000070010a2000000002000a008080000002000000040000001e808410054144200c21924020000001592641018000000500000000000000180000004600c9201862104039421480000000046200620000000000000000040000002a14842000000000e00000010000000465504200002082040002840824011000000000100280202852108032005100001401030000000a00000000000000280140103
  | 7, 16 => 0x11082108000000001800c01030029020400000014004208142084200c010a4000000001c0000002e1508200ca9084040050040c000000280000006c219240200500403086490080080104000000100000001f10a010000000004001082041604880688a010000000002000000080040040400a4081000841020000420780038804000b08200080103c8908400000000000000001068852000000000c000000082c091000001210200290208004144080000000800000030000000e000000000000004000000070000000e00000002888010000000002c810a401802148000000002800161040000000485210802804290000085102
  | 7, 17 => 0x142040052040c0000000e548420000000008000000100000003e100a2000000000c0052440f12a2100069402000000000e1a3248072860100858122000001420400000014006408180000005000000100000001c34a2100000000070000000e000000200000001800c81040028020600000014000000100016102ca20840000000018000000000000003000000081200880400000020000000200014205942148000000002000841020000000a00000010000000280108102c28144000000000f2864100e50c920100000002c8300804000000100000005a82804018954080000000030000000500000010000284100000001b24c8201
  | 7, 18 => 0xe0053040c0000001800000020010a20485210800000b08100000008030044018801880000000008000e1030000000f4440080000000038000a1020000c20400000004000000000000005c21924020000001c00000028000000400292204000000140000002800000050000000b941008002401100000000070d1004019421480000a6082000000080000000188100800000000380149102000000060000000b2842900615002000001420600210408000000300000006000000080000000400000038000000800000004000000100000004000c91030010a2041a4108000000003000000070000000e0000000834a8100000c9104
  | 7, 19 => 0xa0a0188010a4210000000002000142019432480434649008000a104ca10a4001a210803286490080140104649904020000000400000038000a1030b02440200000017288610080000005000000020000000d92641008000a102ca9904039421480000000018000610000000004000000071280100000021040001c2060000001800000030000a1040000000c000000180007082001051020000000a000000200000004000c1104000000021a50080000a808100080103c4a08400002104000084881000000070000000e00000014000000000000005a0208400000000080000000b24c82018019240200028410006488200000008
  | 7, 20 => 0xca208400000000080000000650c9201ca192403485108030a40100625402000000000185028800000000321484202ca990402c93208040000000000000050d28040200000007004290061508200c010a404000000180000003000000070000000c1a1008030a0510006950200000000040000001c000000280000005000000000000001b2807100800851020b0244018d54080400000000000e1040000000a0050041000000010000000500000002c93208040000003800c9103000000060000001f2a821016200e2010010a20189018800000000200149103000000000020441000a0081e000a2010000000a0000001c00a408100000008
  | 7, 21 => 0x800144020000000800400820000000600000004003004100000002e5484200000000080003840c00050816300a2010000000c0050041000000030000000180190402000000099264100e35082010000000b9421480000000016204020000000008000000080000000001041020000000c0000001000050818000610200000010000000080000003d0012200a820840140324807086490080000005000000020021040b180510080000006c20144000e0288040000003000000050000000c1a5008000000003000000020000000e000000150840100000801040d1084000032040d0a4210000084102421004000000001c00000018000a102
  | 7, 22 => 0x6c21924020021440000428810000000205004400000000190a42100000000050b02440285210803122010065100200000000020002840c0003081000000000000000a1a1008000000001000000060000000a0000000b0aa8100000000050000000e8420080000420810015010264990402000000072884100000000020001c206000284080000002c000e201c4aa04000052440c000000280150102000000040021440b0864900800000030000000f94214800000000280000002a828040200000000006008180000005
  | 8, 0 => 0x1c2020051040000640808001210000000008000000100005080000161020001c2020020040400000030000e1010000c20000000008000000180100100002a02020052040000a4081801441000000000800500410006408080000003002902000000000800800808000000400280200000484000005080001481040000000c00000014000000200000002002882040000001000000018000a1010000000400028400004008080080100000000080040040400000038000000300000006004004000005081801401000002c2020003840400050818015010100014200000184000000001000c01030001c2020000000c000708080080100
  | 8, 1 => 0xa0032040c00a4080000c8103001082000002840400648820001610100000004002104000000001001401010001c2020000000c00a4080001001000001c20200500400004208000002101002802020000000c00000010000e1010001c20200000008000000180150101000000080010040000a0080000c9101002182020000001c000508080000003002182020002840400050808000000100280200002144000082081000161000000c20000028404000000200000004000000100053040400820800014810000000006000284040000000001041000000000e000000100000001000021000000000400018400006408080000002
  | 8, 2 => 0x2102000001840000000020000a10100208200002004000040080800000030001c2060003840c000508000000002002982020000000c00428810010010100280208000000080005080801441020000000e000484080042880001501000001c20200000020000708080085100001082000000000800000018000a103002082040000000c0084080001501010001420600500404000308000080101002802000040040400a00820014c101000142080054040000a4080001081010001c202005304040020080001081000000c2000000000800a00818008010400000004002004040000002000000030000000600000008000000100100100
  | 8, 3 => 0xa0002840c0084080000061000000c200000584080000002000801000000001000510400004288100000001002182020000001000a00820000a101001922020001840000000020000000200192202005304040009080800021000001c2060003840c000000300000004002a0200002104000000003801081010028820000540400000000200012100000000040000001c002008000140101002882000050040400010818001210000190202000084000064080800c010300014200000084000000001000801000002c20000000020006488080000002001802020000000800a808000000003000000060000000800050808014c101
  | 8, 4 => 0x600510400006408080012100002902020053040c0009080801401000001c2020003840400a0080000000060000000a00210400000000380104100000000040000001800a80810000a10200288200000484000000001000000010000000800000018008008000000002001002000043040400840800014c10400014202000484000003080000c0101002802060050040c0000001800801000028020000058408000000100100100001802020000000c0005080001001000010a20000000000000b080801401000001c202004004000000001800000030010020200200400000000100080104001902020002840000000010000a102
  | 8, 5 => 0x108204000000080005080800000050028020000400400000108000000002001082000000001c00000010000a101001802020021040000600808000000200192202001004000000001800c8101000000000000001000a0080801501010001c20200420404000000180000002001802020000001400200800000a1000000000400100400000000100000006000000080005840c000b08000108101002082040040040400030800010c1010001420200000008000000200000006002102000002840400030800014010000290206005404000084080800000030000c200000284000000002000801000018020200520404000000080012101
  | 8, 6 => 0x42000000000800a8080800401000000000000320404006488080150100000142020000000c0000001800021000000000600028408006008180140100001802060020040000050808000a100001922020000001800640808000a1000000c20000038410004008000000001000000040000001c00640808010810200200202000184080000002800000010000000600510400000000100000002002902020004840400a40808001210100004206000384040084080000061000000000600500404000000180000004000000080000001c00a008080006100000000080002840000a0080000000000000420200500404008008080085100
  | 8, 7 => 0x1902080000000c00a0080000851000008020000214400006408080000004001902080032040400000010000000200000004000384040001080801081000000c20000018408000508100000004002a02020000000c00a20800001210000200200000000080003080001401010020020000500404000000200000004002a0204000284080084081000841000000c204005004040005080800000020000c20000008404000308000148103000142000000840000a208000000002000242000000840400070820000e101001002000000000c000000100144100000242000000001400a00808010010100108204000000200000003800c0101
  | 8, 8 => 0x1002020000000800010800000000300080200000000180007080800801010000000400000014000000100006100001082000002840000a8080001481010000000800048404000b08200000003000802000053040400000000000e101000802000000000400a608180000004000142000001840800000010000e1040000c200000084040007080801001010000420200520408000000200006100000000040000000800600808000000700014200005204040009080801481000010020600028408000000100000007002982080043040400050820000a1010028020000038404004288000000005000142020030040c000508000000008
  | 8, 9 => 0xa005004000040080800801010000000400038404000000280000002002a02040000000000000020000000200014200002144000005081000161010010a20000430404000508080080100000000080005841000a40808000000600208200004204080003081000021000029020000320404000000200148101000242020002840000a2080001401010002420000058404000000380000001000000040000001400000028008410200200200000000100005082000000030000000a0000000c00000018000a101000042060000840c00010800014010000014200004204000000001800061000000000400420404000000100084100
  | 8, 10 => 0x20054040400a00820000a1000018020200540400000508000100101000000040001840800400808000a100000000040010040000050800008410200280200001004000000002000c81010000000e000000080040080000c91010001420000214400000000180100100001922020000000c008408000006100000000000000000c00000010000a10100100206000000140040081800401000001c2020021440000030800004010000000004000184080001080800841000001c2020054040000a8080000000030000000a00210400000000300000002001002000000000c0082080000000000000c2040032440c000908000150102
  | 8, 11 => 0x32040400050800008410000014200003204040000003001501000001c206000084000042080000c01010010a2000000000c000000280000002000000040000000800000028000a103000000040002840000050800000000200014204000000080000000000c01010000000c0054040400a8080800c81030010a20000000020000308000000003000000080000001c004008000084100000142040000000800400808008410000108200002144000064880800c91010021020400018408000108000000007000000040000001000030800000a101000000020000000800420810000a100000142000001840000a808080150100
  | 8, 12 => 0x2a02000002840000070818000a101001922020001840000200800000a1010000420200018400000308000150100
  | 9, 0 => 0x80000002000000000000001000000008000000000000004000000080000000000000010000000000000004000000000000001000000000000000c0000001800000000000000000000004000000080000001000000020000000400000000000000100000000000000000000001800000000000000200000000000000000000002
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
  | 3 => 2
  | 4 => 42
  | 5 => 304
  | 6 => 392
  | 7 => 261
  | 8 => 175
  | 9 => 15
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 1
  | 5 => 47
  | 6 => 385
  | 7 => 1461
  | 8 => 780
  | 9 => 36
  | _ => 0
def facts : List SliceFact := [(Restriction5.dom, Restriction5.roots, Restriction5.goal, 9), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 9), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 8), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 8), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 8), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 6), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 6), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 6), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 325, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffffffff00000000, 32)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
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
private theorem tagChecked_324 : ∀ i, 324 ≤ i → i < 325 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 1 324 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 325 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split (range_split tagChecked_36 tagChecked_48) (range_split tagChecked_60 tagChecked_72))) (range_split (range_split tagChecked_84 (range_split tagChecked_96 tagChecked_108)) (range_split (range_split tagChecked_120 tagChecked_132) (range_split tagChecked_144 tagChecked_156)))) (range_split (range_split (range_split tagChecked_168 (range_split tagChecked_180 tagChecked_192)) (range_split (range_split tagChecked_204 tagChecked_216) (range_split tagChecked_228 tagChecked_240))) (range_split (range_split tagChecked_252 (range_split tagChecked_264 tagChecked_276)) (range_split (range_split tagChecked_288 tagChecked_300) (range_split tagChecked_312 tagChecked_324)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 2 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → dat.check 3 i = true := z3_0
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
private theorem z4_36 : ∀ i, 36 ≤ i → i < 42 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 6 36 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 42 → dat.check 4 i = true := (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36))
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
private theorem z5_300 : ∀ i, 300 ≤ i → i < 304 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 4 300 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 304 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split z5_36 (range_split z5_48 z5_60))) (range_split (range_split z5_72 (range_split z5_84 z5_96)) (range_split (range_split z5_108 z5_120) (range_split z5_132 z5_144)))) (range_split (range_split (range_split z5_156 (range_split z5_168 z5_180)) (range_split z5_192 (range_split z5_204 z5_216))) (range_split (range_split z5_228 (range_split z5_240 z5_252)) (range_split (range_split z5_264 z5_276) (range_split z5_288 z5_300)))))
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
private theorem z6_384 : ∀ i, 384 ≤ i → i < 392 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 8 384 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 392 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 z6_36)) (range_split (range_split z6_48 z6_60) (range_split z6_72 z6_84))) (range_split (range_split (range_split z6_96 z6_108) (range_split z6_120 z6_132)) (range_split (range_split z6_144 z6_156) (range_split z6_168 z6_180)))) (range_split (range_split (range_split (range_split z6_192 z6_204) (range_split z6_216 z6_228)) (range_split (range_split z6_240 z6_252) (range_split z6_264 z6_276))) (range_split (range_split (range_split z6_288 z6_300) (range_split z6_312 z6_324)) (range_split (range_split z6_336 z6_348) (range_split z6_360 (range_split z6_372 z6_384))))))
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
private theorem z7_252 : ∀ i, 252 ≤ i → i < 261 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 9 252 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 261 → dat.check 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 (range_split z7_36 z7_48))) (range_split (range_split z7_60 (range_split z7_72 z7_84)) (range_split z7_96 (range_split z7_108 z7_120)))) (range_split (range_split (range_split z7_132 z7_144) (range_split z7_156 (range_split z7_168 z7_180))) (range_split (range_split z7_192 (range_split z7_204 z7_216)) (range_split z7_228 (range_split z7_240 z7_252)))))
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
private theorem z8_168 : ∀ i, 168 ≤ i → i < 175 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 7 168 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 175 → dat.check 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_12 z8_24)) (range_split (range_split z8_36 z8_48) (range_split z8_60 z8_72))) (range_split (range_split (range_split z8_84 z8_96) (range_split z8_108 z8_120)) (range_split (range_split z8_132 z8_144) (range_split z8_156 z8_168))))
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
def target (x : Fin 7 → Bool) : Bool := (311926108175372685876247762764294701056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [11, 1]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [16, 9]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114414

theorem PEqualNP.Outside.L_meta_114414 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 311926108175372685876247762764294701056 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 311926108175372685876247762764294701056 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 311926108175372685876247762764294701056 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (311926108175372685876247762764294701056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114414.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [11, 1]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [16, 9]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
