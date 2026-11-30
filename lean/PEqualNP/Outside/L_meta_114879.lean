import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114879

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
end Restriction0
namespace Restriction1
def dom : Nat := 0xff00000000000000ff0000
def goal : Nat := 0xe800000000000000a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(308276084001730439550074880, 22, 86)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xff000000ff0000
def goal : Nat := 0xe8000000a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction2
namespace Restriction3
def dom : Nat := 0xff000000
def goal : Nat := 0xe8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xff000000ff000000
def goal : Nat := 0xea000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18374686479671623680, 25, 57)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction4
namespace Restriction5
def dom : Nat := 0xffff0000
def goal : Nat := 0xe8a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xff00ff0000000000ff00ff00, 24), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction5
namespace Restriction6
def dom : Nat := 0xffff000000000000
def goal : Nat := 0xeae8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xffff0000ffff0000
def goal : Nat := 0xeae80000e8a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (17, 19), (17, 21), (18, 19), (20, 21), (22, 23), (22, 30), (22, 54), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30),
  (28, 29), (28, 30), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62),
  (60, 61), (60, 62), (16, 19), (16, 21), (16, 23), (16, 27), (16, 29), (16, 30), (16, 51), (16, 53), (16, 54), (16, 57),
  (16, 59), (16, 61), (16, 62), (17, 63), (18, 63), (20, 63), (22, 63), (25, 63), (26, 63), (28, 63), (49, 63), (50, 63),
  (52, 63), (56, 63), (58, 63), (60, 63), (16, 63)]
def dictW : Nat → Nat
  | 0 => 0x333300003333000011110000111100000f0f00000f0f00000c0c00000c0c00000a0a00000a0a0000030300000303000000ff000000ff000000000000ffff0000
  | 1 => 0xa0a00000a0a000008888000088880000808000008080000070700000707000005f5f00005f5f0000555500005555000044440000444400003f3f00003f3f0000
  | 2 => 0xcfcf0000cfcf0000cdcd0000cdcd0000cccc0000cccc0000c8c80000c8c80000c0c00000c0c00000bbbb0000bbbb0000aaaa0000aaaa0000a8a80000a8a80000
  | 3 => 0xeeee0000eeee0000eeee000000000000ee000000ee000000ecec0000ecec0000eaea0000eaea0000e8e80000e8e80000e0e00000e0e00000dddd0000dddd0000
  | 4 => 0xff000000ff000000fefe0000fefe0000fcfc0000fcfc0000fafa0000fafa0000fafa000000000000fa000000fa000000f8f80000f8f80000f0f00000f0f00000
  | 5 => 0xffff000088880000ffff000000000000ffa00000ffa00000ff880000ff880000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x24400000e1c1c923fff0870e0e38ffff83f80ff03ffffc003fff
  | 1 => 0xdb57fff9cf9c5ec89fffce0c022db3fff9cf9f0e4910000c60c04
  | 2 => 0xffffffffffffffeddfffff8f1f092a00018c18e9ffbffffffff8f
  | 3 => 0x9260003183078
  | 4 => 0x200000000386dabfffce7ce2c09100000387060000000000000
  | 5 => 0xb6efffe73e7fbda55fff39831d092a00018c18e80040000000070
  | 6 => 0x26400000e1f9801000000001c000800000000e1fb77ffffe3c7c
  | 7 => 0x26ec00063e7fb930000031f00008300001801f004950000c60c74
  | 8 => 0x4a000018ce00020a0000c00ce0124c00063060f09260003183078
  | 9 => 0x71c0001f01fc037fe000f7ffffdb6e0007bc78f896e800319f3fb
  | 10 => 0x7e00001ffe0003f00000fff0001c700007c07f00e380003e03f80
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xc9231a342800020008408000000e383d80be00000fc003dbf
  | 1 => 0x152494c985000000000000000003248c68d0a0001124424485
  | 2 => 0x2ed37bb7728001120a50a18000089052850c00003b6d6bd78f
  | 3 => 0xfffd12c84488d7ffe44d1091257fff002000002000066cb9cb96a
  | 4 => 0xfffe2494a14387ffeedf5af5e7ffff76fad7af3ffffb37d4ad59f
  | 5 => 0xfffeedb7bb77affff56db59b3d7fffab6dacd9ebfffd5b6d66cf5
  | 6 => 0xfffffffffffffffffdfff7bf7fffffcdb73972f5fffd5b6d66cf5
  | 7 => 0xffffffffffffffffffc0fff0903ffff1c7c27f41ffff7ffdefdff
  | 8 => 0xfffff81ffe1207fffe38f84fe83fffefffbdfbfffffe6db9cb97a
  | 9 => 0xffffc71f09fd07ffffffffffffffffefffbdfbfffffffffffffff
  | 10 => 0xfffff9bffe36afffffc0fff0903ffff5f7d37f75ffff9f7e37fb5
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xaa76d04aa250f49de64e4aa885f4aa76914ae785f4
  | 4, 0 => 0x2a9e17d15aa781c456792354f5aa7953456a9e07ce5aa74d1416a9e17ce5aa8855456aa207ce5aa7959456b9e15515aa76d53d6a9e0591581e755456a9e56d15ae781f396a9d544c5ae8815456a9e05115aa781f416a9e450f5aa07dd39678e05115aa7854456a9e14d15aa75113d6a7595515
  | 5, 0 => 0xaa79554d16aa781544b6aa781f54e6aa78154496aa78175516aa78154446aa7818551602a8152815aa79205116aa79607d16ae781544e6aa7815446602a9d11c55aa7960551602a9e054a5aa78154456aa78154506aa781544360278152805aa78154916aa07dd5516aa79205516027551140502a9e05115aa7815511602a8111c15aa78154d169e48e05516aa791544f6aa981544f602a9e04475aa755344f6
  | 5, 1 => 0xaa781544f6aa781544a6aa79a05516aa781544d60205510405aa78154486aa781c44f6aa781b551602a9e0287502a9e0711502a9e54d1502a9e07ce5aa781c5516aa78154426
  | 6, 0 => 0x2a8154415aa781544f602a9e05515aa781544a60278154405aa7960551602a9e054a5aa78154456aa79205516aa78154d1602a9e04475
  | 7, 0 => 0x2a9e05515
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xe5ccb958e2b43fe5883ef4103df1807422830b1207a5f712
  | 4, 0 => 0xc287bde1ae9f96b2ae6da854a9e2f4c0a8bbb9d69a788540934e88738513edb67466d0a95928c2024ec864544c5e3f5947a0f18746f4eca445787d183e1b474730b214822fe0ac8a282b034726dce2c61c53be7b13f77f761399e82112bdd1e411bf565a0d7809ac0a614d7f
  | 5, 0 => 0xe00058eac9c072b1c75b0cadc759a122c5d28cedc43d3667bfc9e756b7528d34b522b67eae9f96b2a9e2f4c0a8bbb9d6a33013d1a24829a59e7371df9e1834df9d4c36f5957e08348d3ca58d8bb986638bb31f2e8aedf56587480c568688a686853db4897f444c157ef33dc37d69bf88797f1e716f2ceff56dff5008654e6fb15f0ccc244d2b0c3137c132032df3115528dd5369282b03471cbb80661be877471bbd04dc1961f62f134017ba0cb4029c0a79a053010a0b41
  | 6, 0 => 0xe044df3ae00058eaced60846c9c072b1b463b5f97d69bf88797f1e716f2ceff52df311551bbd04dc0a79a053
  | 7, 0 => 0xced60846
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xe820b271dc312120ced60846ba44ed20b4c0f392a975401fa7662158a65ae7c1a1e878b99a811f1999f184b4868535917efa286a643595b75459c1723a11cde62993d87c266985341fa2ccd51c06a36205bfc9bb
  | 5, 0 => 0xf0be72a1e044df3adf6e4f94d3dfbca1ced60846ce207053cce8f57ec349caccba44ed20b463b5f9aea5490f9a811f19996aa8938ff005698e630ea68bd1d7278a0ece428782953f80ef09067ccf671e6f2879226adfa22568c0b399643595b75f03adf55ad8f71e498f0c4748588dfb4805ba43460da9fc410b70083a11cde639e0ae00378bb74c337b1e7f316022d930fa69bd2b7cba202b0f602922fcf37808110dfa030f357f00fefc01
  | 6, 0 => 0xf0be72a1df6e4f94ce2070538a0ece4268c0b399498f0c474805ba43410b7008378bb74c2b0f602908110dfa00fefc01
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x2c9b946d00f
  | 5, 0 => 0x22806869ab34dc04303e68
  | 6, 0 => 0xe61039
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def NN : Nat → Nat
  | 3 => 6
  | 4 => 27
  | 5 => 46
  | 6 => 11
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 21
  | 5 => 43
  | 6 => 12
  | _ => 0
def facts : List SliceFact := [(Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 5), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 44, 6, 64, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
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
private theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 44 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 8 36 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 44 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36))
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 27 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 3 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 27 → dat.check 4 i = true := (range_split z4_0 (range_split z4_12 z4_24))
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
private theorem z5_36 : ∀ i, 36 ≤ i → i < 46 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 10 36 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 46 → dat.check 5 i = true := (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 11 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 11 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → dat.check 6 i = true := z6_0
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
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeae80000e8e80000eae80000e8a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340277174703306882224190799899808235520, 22, 86)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeae8e8a8e8a8e8a8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18446462603027742720, 38, 54)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xff0000000000000000000000
def goal : Nat := 0xe80000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (89, 91), (89, 93), (90, 91), (90, 94), (92, 93), (92, 94), (88, 91), (88, 93), (88, 94), (89, 95), (90, 95), (92, 95),
  (88, 95)]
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
def dom : Nat := 0xff0000000000000000000000000000
def goal : Nat := 0xe80000000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction11
namespace Restriction12
def dom : Nat := 0xff00ff000000000000000000000000
def goal : Nat := 0xe800a8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(1324035698926381045275276563951124480, 102, 118)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xff000000ff0000000000000000000000
def goal : Nat := 0xea000000e80000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338953138925153547590470800371487866880, 89, 121)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xff00ff00000000000000000000000000
def goal : Nat := 0xea00e800000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction13.lower
end Restriction14
namespace Restriction15
def dom : Nat := 0xffff000000000000000000000000
def goal : Nat := 0xe8a8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction12.lower
end Restriction15
namespace Restriction16
def dom : Nat := 0xffff0000000000000000000000000000
def goal : Nat := 0xeae80000000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction13.lower
end Restriction16
namespace Restriction17
def dom : Nat := 0xffffffff000000000000000000000000
def goal : Nat := 0xeae8e8a8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (97, 99), (97, 101), (98, 99), (100, 101), (102, 103), (102, 110), (102, 118), (105, 107), (105, 109), (105, 121), (106, 107), (106, 110),
  (108, 109), (108, 110), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121), (122, 123), (122, 126),
  (124, 125), (124, 126), (96, 99), (96, 101), (96, 103), (96, 107), (96, 109), (96, 110), (96, 115), (96, 117), (96, 118), (96, 121),
  (96, 123), (96, 125), (96, 126), (97, 127), (98, 127), (100, 127), (102, 127), (105, 127), (106, 127), (108, 127), (113, 127), (114, 127),
  (116, 127), (120, 127), (122, 127), (124, 127), (96, 127)]
def dictW : Nat → Nat
  | 0 => 0x333333330000000000000000000000003030303000000000000000000000000022222222000000000000000000000000111111110000000000000000000000000f0f0f0f0000000000000000000000000303030300000000000000000000000000ff00ff0000000000000000000000000000ffff000000000000000000000000
  | 1 => 0xa0a0a0a0000000000000000000000000888888880000000000000000000000008080808000000000000000000000000077777777000000000000000000000000555555550000000000000000000000004c4c4c4c000000000000000000000000444444440000000000000000000000003f3f3f3f000000000000000000000000
  | 2 => 0xe0e0e0e0000000000000000000000000cdcdcdcd000000000000000000000000cccccccc000000000000000000000000c8c8c8c8000000000000000000000000c0c0c0c0000000000000000000000000bbbbbbbb000000000000000000000000aaaaaaaa000000000000000000000000a8a8a8a8000000000000000000000000
  | 3 => 0xf3f3f3f3000000000000000000000000f0f0f0f0000000000000000000000000eeeeeeee000000000000000000000000eeee0000000000000000000000000000ee00ee00000000000000000000000000ecececec000000000000000000000000eaeaeaea000000000000000000000000e8e8e8e8000000000000000000000000
  | 4 => 0xff00ff00000000000000000000000000fefefefe000000000000000000000000fcfcfcfc000000000000000000000000fafafafa000000000000000000000000fafa0000000000000000000000000000fa00fa00000000000000000000000000f8f8f8f8000000000000000000000000f5f5f5f5000000000000000000000000
  | 5 => 0xffffa0a0000000000000000000000000ffff8888000000000000000000000000ffff0000000000000000000000000000ffa0ffa0000000000000000000000000ff88ff88000000000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xb6cfffe73e7c3c923fff0870e0e38ffff83f80ff03ffffc003fff
  | 1 => 0xdb57fff9cf9c5a488000c60c0200910000038707b227fff383008
  | 2 => 0xfdbbfffff1e3e125400031831d092a00018c18e9ffbffffffff8f
  | 3 => 0x1fffffffffffff
  | 4 => 0x200000000386dabfffce7ce2c09100000387060000000000000
  | 5 => 0x200000000385a55fff39831d092a00018c18e80040000000070
  | 6 => 0x20c00006007c0125400031831d009900000387e60040000000070
  | 7 => 0xdb77fff9cf9fda498000c60c1e09bb00018f9fee4c00000c7c000
  | 8 => 0x4a000018ce00020a0000c00ce0124c00063060f1fb77ffffe3c7c
  | 9 => 0x71c0001f01fc037fe000f7ffffdb6e0007bc78f896e800319f3fb
  | 10 => 0x7e00001ffe0003f00000fff0001c700007c07f00e380003e03f80
  | 11 => 0xfc00003ffc000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xc9231a342800020008408000000e383d80be00000fc003dbf
  | 1 => 0x152494c9850000892422442800054925326140000000000000
  | 2 => 0x22414a14300001569b59b39400089052850c00003b6d6bd78f
  | 3 => 0xfffd12c84488d7ffe44d1091257fff00200000200006ecbbdbb6a
  | 4 => 0xfffe2494a14387ffeedf5af5e7ffff76fad7af3ffffb37d4ad59f
  | 5 => 0xffff36dce5cbd7fff56db59b3d7fffab6dacd9ebfffd5b6d66cf5
  | 6 => 0xffffc71f09fd07fffdfff7bf7fffffffffffffffffff7ffdefdff
  | 7 => 0xffff76ddeddbd7fff9b6e72e5ebffffffffffffffffff03ffc240
  | 8 => 0xfffff81ffe1207fffe38f84fe83fffefffbdfbfffffe6db9cb97a
  | 9 => 0xffffc71f09fd07ffffffffffffffffefffbdfbfffffffffffffff
  | 10 => 0xfffff9bffe36afffffc0fff0903ffff5f7d37f75ffff9f7e37fb5
  | 11 => 0x1fffff5bffd35a
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xaa76114aa76504b2791a4aa250f4aa885d49dc5ce4
  | 4, 0 => 0x2a9d34505aa7855456c9e454f5ae7855456a9e56515aa7796456a9de5115aa75d1396aa6454f5aa8855456a9e54d15aa7915416a9de44a5aa7757396ba1e55159dc5d5456a79d6ce5aa7954456a9de64e5aa7697456a9e14d1579c6d5456a9de74e5a9b5d5456a9e469159e48d53d6a9e468f5
  | 5, 0 => 0xaa779544b6aa779544f6aa755344f69e48de551602a9e54d15ae779544e6aa77975516aa779544260275510c0502a9d11c35aa7799551602a9d52c35aa791e54f6aa489e5516aa979544f6aa779d5516aa781e5516aa791e511602a9d54435aa77954916aa77954456aa799e551602a5510c15aa77954d16aa779544c6aa77954466aa77954506aa779a551602a9de74e5aa77954496aa77954446aa795e7516
  | 5, 1 => 0x277952c0502a9e1551501e551040502a9de54b5aa779a44f6aa779544d6aa77954436aa795e5516aa79554d1602a7952c15aa77954486aa77de5516aa791544f602a9de5115
  | 6, 0 => 0x27795440502a9de54b5aa77954436aa795e551602a9de551502a7954415aa779544b6aa779544f6aa779d551602a9d54435aa77954d16
  | 7, 0 => 0x2a9de5515
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x807e5f3b382c2e441d22444e18e046161088833207273d2c
  | 4, 0 => 0xe3762a5ad5ac2b04bcbb11a0b3b5c0b99f98718b9b55ce8e9ad62e2092ed3a038cd8e95f8b2cd344756609f66b26be0455707d284fc919f63d83e08832fb5b4a2f5d6d72254f745820cb3d3a1e1fa388169f4c2f128faec6107dc813082499d503e3c5d40311836602dade8d
  | 5, 0 => 0xde311177d5ac2b04bcadb4f7bbfac6a2b347ce09b28c4322ae46dba6ad838d1cace639fbac788e31a65591bea5817a2ca37c93269ad62e2091772a4d7e6d1ef77dcfcbd67d2b0efe756609f6692badda625598c75efb5868576c822a52896f604c9f5b5847375b644710d3cc403d5ea13d45d8db3c51e6313986544238f646a0353637553072bf642a6fc0de2715c0a325b3fee4226cf3c31d267aa81c96d8f51b93ad80165481aa107dc8130fa0edcb08fcce88085ba0b5
  | 6, 0 => 0xcc2fed68bbfac6a2ae46dba6ad838d1ca9f9a2939a776a2291772a4d7e6d1ef73c51e63135363755226cf3c3
  | 7, 0 => 0xa9f9a293
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xe0e30720df0af67ebb122c59a9f9a293a21d462198de799f92afef2f91f52542880338487d313e3f7733e15e5f7a4ad34f5814d842393dcd3c1e35723c0b0c062713faa81b039b741421287d0f114d5703605878
  | 5, 0 => 0xfb242f5debc55cabdf0af67edcbb6eeaced7b404cc2fed68cbf5c762ac49dd78a9f9a293a21d46219a776a229a2de29b9608b215880338488552c35477a2b38671517a116dfcc4e169ab9e125f7a4ad35ef61cc45d791bb65390ec7b51e7d7c64fb874c63e385e7e3e0a599937faf5ed3474910a33c32d202eae7ec32b37258e24b4abc923dd27292323ea7820e8240a18846a211679de8315701acc149f8d5413b3278e05d2ab610131d073
  | 6, 0 => 0xfb242f5dcbf5c7629608b21577a2b3866dfcc4e169ab9e125d791bb63e385e7e3474910a2b37258e20e8240a0131d073
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x8017e693db
  | 5, 0 => 0xeea006c087902891fb198
  | 6, 0 => 0x7d8848
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def NN : Nat → Nat
  | 3 => 6
  | 4 => 27
  | 5 => 46
  | 6 => 11
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 21
  | 5 => 43
  | 6 => 12
  | _ => 0
def facts : List SliceFact := [(Restriction12.dom, Restriction12.roots, Restriction12.goal, 5), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 5), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 5), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 45, 6, 128, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 27 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 3 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 27 → dat.check 4 i = true := (range_split z4_0 (range_split z4_12 z4_24))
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
private theorem z5_36 : ∀ i, 36 ≤ i → i < 46 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 10 36 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 46 → dat.check 5 i = true := (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 11 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 11 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → dat.check 6 i = true := z6_0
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
end Restriction17
namespace Restriction18
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeae8e8a8e8e8e8a80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(340282366841710300949110269838224261120, 89, 121)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeae8e8a800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 8 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction7.lower
end Restriction19
namespace Restriction20
def dom : Nat := 0xff000000ff000000ff000000ff0000
def goal : Nat := 0xe8000000e8000000e8000000a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1324035698926381045347052683012341760, 22, 54)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal : Nat := 0xe800a800e800a800e800a800a800a8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1324035699234657129348783122579128320, 38, 54)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Restriction21
namespace Restriction22
def dom : Nat := 0xff00ff0000000000ff00ff
def goal : Nat := 0xe800a80000000000a800a8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(308276084001730439566786560, 70, 86)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction22
namespace Restriction23
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xe8e8e8a800000000e8a8e8a8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78919881707896124288626917120, 6, 14)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction22.lower)
end Restriction23
namespace Restriction24
def dom : Nat := 0xff00ff00ff00ff00
def goal : Nat := 0xea00e800e800e800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18374686483949813760, 41, 57)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction24
namespace Restriction25
def dom : Nat := 0xff00
def goal : Nat := 0xe800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14), (8, 11), (8, 13), (8, 14), (9, 15), (10, 15), (12, 15),
  (8, 15)]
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
def dom : Nat := 0xffff
def goal : Nat := 0xe8a8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def essential : List (Nat × Nat × Nat) := [(65280, 6, 14)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction25.lower)
end Restriction26
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeae8e8a8e8e8e8a8eae8e8a8e8a8e8a8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 3), (1, 5), (2, 3), (4, 5), (6, 7), (6, 14), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14),
  (17, 19), (17, 21), (18, 19), (20, 21), (22, 23), (22, 30), (22, 54), (22, 86), (25, 27), (25, 29), (25, 57), (26, 27),
  (26, 30), (28, 29), (28, 30), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 46), (38, 54), (41, 43), (41, 45),
  (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (52, 53), (52, 54),
  (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (65, 67), (65, 69), (66, 67), (68, 69), (70, 71), (70, 78), (70, 86),
  (73, 75), (73, 77), (74, 75), (74, 78), (76, 77), (76, 78), (81, 83), (81, 85), (82, 83), (82, 86), (84, 85), (84, 86),
  (89, 91), (89, 93), (89, 121), (90, 91), (90, 94), (92, 93), (92, 94), (97, 99), (97, 101), (98, 99), (100, 101), (102, 103),
  (102, 110), (102, 118), (105, 107), (105, 109), (105, 121), (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 117), (113, 121),
  (114, 115), (114, 118), (116, 117), (116, 118), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126), (0, 3), (0, 5), (0, 7),
  (0, 11), (0, 13), (0, 14), (0, 19), (0, 21), (0, 23), (0, 27), (0, 29), (0, 30), (0, 35), (0, 37), (0, 39),
  (0, 43), (0, 45), (0, 46), (0, 51), (0, 53), (0, 54), (0, 57), (0, 59), (0, 61), (0, 62), (0, 67), (0, 69),
  (0, 71), (0, 75), (0, 77), (0, 78), (0, 83), (0, 85), (0, 86), (0, 91), (0, 93), (0, 94), (0, 99), (0, 101),
  (0, 103), (0, 107), (0, 109), (0, 110), (0, 115), (0, 117), (0, 118), (0, 121), (0, 123), (0, 125), (0, 126), (1, 127),
  (2, 127), (4, 127), (6, 127), (9, 127), (10, 127), (12, 127), (17, 127), (18, 127), (20, 127), (22, 127), (25, 127), (26, 127),
  (28, 127), (33, 127), (34, 127), (36, 127), (38, 127), (41, 127), (42, 127), (44, 127), (49, 127), (50, 127), (52, 127), (56, 127),
  (58, 127), (60, 127), (65, 127), (66, 127), (68, 127), (70, 127), (73, 127), (74, 127), (76, 127), (81, 127), (82, 127), (84, 127),
  (89, 127), (90, 127), (92, 127), (97, 127), (98, 127), (100, 127), (102, 127), (105, 127), (106, 127), (108, 127), (113, 127), (114, 127),
  (116, 127), (120, 127), (122, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0x7070707070707070707070707070707050f050f050f050f050f050f050f050f050505050505050505050505050505050333033303330333033303330333033303030303030303030303030303030303020202020202020202020202020202020101010101010101010101010101010100ff00ff00ff00ff00ff00ff00ff00ff
  | 1 => 0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f000f000f000f000f000f000f000f000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a08080808080808080808080808080808
  | 2 => 0x222222222222222222222222222222221f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f15151515151515151515151515151515131313131313131313131313131313131155115511551155115511551155115511111111111111111111111111111111101010101010101010101010101010100f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f
  | 3 => 0x404040404040404040404040404040403f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c373737373737373737373737373737373333333333333333333333333333333332323232323232323232323232323232303030303030303030303030303030302a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
  | 4 => 0x57575757575757575757575757575757555f555f555f555f555f555f555f555f55555555555555555555555555555555555055505550555055505550555055505500550055005500550055005500550054545454545454545454545454545454505050505050505050505050505050504c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
  | 5 => 0x7070707070707070707070707070707070707070707070700000000000000000666666666666666666666666666666665f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f00000000000000005f5f5f5f000000005f5f5f5f000000005f5f00005f5f00005f5f00005f5f00005f005f005f005f005f005f005f005f00
  | 6 => 0x88008800880088008800880088008800808080808080808080808080808080807f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7777777777777777777777777777777777777777777777770000000000000000777777770000000077777777000000007777000077770000777700007777000077007700770077007700770077007700
  | 7 => 0xa888a888a888a888a888a888a888a888a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000a000a000a000a000a000a000a000999999999999999999999999999999998f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8888888888888888888888888888888888808880888088808880888088808880
  | 8 => 0xaaaaaaaa00000000aaaaaaaa00000000aaaa0000aaaa0000aaaa0000aaaa0000aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa88aa88aa88aa88aa00aa00aa00aa00aa00aa00aa00aa00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0
  | 9 => 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbabababababababababababababababab3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0afafafafafafafafafafafafafafafafaf0faf0faf0faf0faf0faf0faf0faf0fababababababababababababababababaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 10 => 0xc800c800c800c800c800c800c800c800c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000000000000c080c080c080c080c080c080c080c080c000c000c000c000c000c000c000c000bfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbf
  | 11 => 0xccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc88cc88cc88cc88cc00cc00cc00cc00cc00cc00cc00cc00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c80000000000000000c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0c888c888c888c888c888c888c888c888
  | 12 => 0xcfcf0000cfcf0000cfcf0000cfcf0000cf00cf00cf00cf00cf00cf00cf00cf00cececececececececececececececececdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd0000000000000000cccccccccccccccccccccccccccccccccccccccccccccccc8888888888888888cccccccccccccccc0000000000000000
  | 13 => 0xe0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e000e000e000e000e000e000e000e000dddddddddddddddddddddddddddddddddd55dd55dd55dd55dd55dd55dd55dd55d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0000000000000000cfcfcfcf00000000cfcfcfcf00000000
  | 14 => 0xeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaea00ea00ea00ea00ea00ea00ea00ea00e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8a8a8a8a8a8a8a8a8e8e8e8e8e8e8e8e88888888888888888e8e8e8e8e8e8e8e80000000000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e00000000000000000
  | 15 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaeaeaeaeaeaeaeaea0000000000000000eaeaeaeac0c0c0c0eaeaeaeac0c0c0c0eaeaeaea00000000eaeaeaea00000000eaeac0c0eaeac0c0eaeac0c0eaeac0c0eaea0000eaea0000eaea0000eaea0000eac0eac0eac0eac0eac0eac0eac0eac0
  | 16 => 0xee88ee88ee88ee88ee88ee88ee88ee88ee00ee00ee00ee00ee00ee00ee00ee00ececececececececececececececececececececececececa8a8a8a8a8a8a8a8ececececececececa0a0a0a0a0a0a0a0ecececececececec0000000000000000eccceccceccceccceccceccceccceccceca0eca0eca0eca0eca0eca0eca0eca0
  | 17 => 0xeeee0000cccc0000eeee000000000000eeee000000000000eeee000000000000eeeceeeceeeceeeceeeceeeceeeceeeceeeaeeeaeeeaeeeaeeeaeeeaeeeaeeeaeee0eee0eee0eee0eee0eee0eee0eee0eecceecceecceecceecceecceecceecceecc0000eecc0000eecc0000eecc0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 18 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000000000eeeeeeeee0e0e0e0eeeeeeee00000000eeeeeeeecccccccceeeeeeee00000000eeeeeeee00000000eeeeeeee00000000eeee0000eeee0000eeee0000eeee0000eeee0000eeee0000eeee000000000000eeee0000eeee00000000000000000000
  | 19 => 0xf0f0f0f0f0f0f0f00000000000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f000f000f000f000f000f000f000f000efefefefefefefefefefefefefefefefeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee00000000eeeeeeeeeeeeeeeeee00ee00ee00ee00
  | 20 => 0xf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f300000000f3f3f3f300000000f3f30000f3f30000f3f30000f3f30000f333f333f333f333f333f333f333f333f300f300f300f300f300f300f300f300f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 21 => 0xf8f8f8f8f8f8f8f88888888888888888f8f8f8f8f8f8f8f80000000000000000f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0f888f888f888f888f888f888f888f888f800f800f800f800f800f800f800f800f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
  | 22 => 0xfaf0faf000000000faf0faf000000000fac8fac8fac8fac8fac8fac8fac8fac8faaafaaafaaafaaafaaafaaafaaafaaafaa0faa0faa0faa0faa0faa0faa0faa0fa88fa88fa88fa88fa88fa88fa88fa88fa00fa00fa00fa00fa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8a8a8a8a8a8a8a8a8
  | 23 => 0xfafa0000fafa0000fafa0000fafa0000fafa0000fafa0000fafa000000000000fafa0000fafa00000000000000000000fafa0000f0f00000fafa000000000000fafa0000c8c80000fafa000000000000fafa000000000000fafa000000000000faf8faf8faf8faf8faf8faf8faf8faf8faf0faf0faf0faf0faf0faf0faf0faf0
  | 24 => 0xfca8fca8fca8fca8fca8fca8fca8fca8fc00fc00fc00fc00fc00fc00fc00fc00fafafafafafafafafafafafafafafafafafafafafafafafaaaaaaaaaaaaaaaaafafafafafafafafa0000000000000000fafafafaa0a0a0a0fafafafaa0a0a0a0fafafafa00000000fafafafa00000000fafaa0a0fafaa0a0fafaa0a0fafaa0a0
  | 25 => 0xfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8fcfcfcfcfcfcfcfc0000000000000000fcfca8a8fcfca8a8a8a8a8a8a8a8a8a8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcccfcccfcccfcccfcccfcccfcccfccc
  | 26 => 0xfefefefe00000000fefefefe00000000fefe0000fefe0000fefe0000fefe0000fefe0000cccc0000fafa000000000000fefcfefcfefcfefcfefcfefcfefcfefcfefafefafefafefafefafefafefafefafefacc00fefacc00fefacc00fefacc00feeefeeef000f000feeefeeef000f000fe00fe00fe00fe00fe00fe00fe00fe00
  | 27 => 0xff0fff0fff0fff0fff0fff0fff0fff0fff0cff0cff0cff0cff0cff0cff0cff0cff05ff05ff05ff05ff05ff05ff05ff05ff00ff00ff00ff00ff00ff00ff00ff00fefefefefefefefefefefefefefefefefefefefefefefefeaaaaaaaaaaaaaaaafefefefefefefefe0000000000000000fefefefef0f0f0f0eeeeeeee00000000
  | 28 => 0xff88ff88ff88ff88ff88ff88ff88ff88ff80ff80ff80ff80ff80ff80ff80ff80ff55ff55ff55ff55ff55ff55ff55ff55ff55ff5500000000ff55ff5500000000ff550000ff550000ff550000ff550000ff33ff33ff33ff33ff33ff33ff33ff33ff30ff30ff30ff30ff30ff30ff30ff30ff11ff11ff11ff11ff11ff11ff11ff11
  | 29 => 0xffc80000ffc80000ffc80000ffc80000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ff00ff00ffc0ffc000000000ffc0ffc000000000ffc00000ffc00000ffc00000ffc00000ffaaffaaffaaffaaffaaffaaffaaffaaffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
  | 30 => 0xffecffeca0a0a0a0ffecffeca0a0a0a0ffeca0a0ffeca0a0ffeca0a0ffeca0a0ffec0000ffec0000ffec0000ffec0000ffccffccffccffccffccffccffccffccffccffcc00000000ffccffcc00000000ffcc0000ffcc0000ffcc0000ffcc0000ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc800000000ffc8ffc800000000
  | 31 => 0xfff8fff8fff8fff8fff8fff8fff8fff8fff8fff800000000fff8fff800000000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff000000000fff0fff000000000fff00000fff00000fff00000fff00000ffeeffeeffeeffeeffeeffeeffeeffeeffee0000ffee0000ffee0000ffee0000ffecffecffecffecffecffecffecffec
  | 32 => 0xffff00004c4c0000ffff000000000000ffff000000000000ffff000000000000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffc00000000fffcfffc00000000fffc0000fffc0000fffc0000fffc0000fffafffafffafffafffafffafffafffafffafffa00000000fffafffa00000000fffa0000fffa0000fffa0000fffa0000
  | 33 => 0xffff0000f0f00000ffff000000000000ffff0000ecec0000ffff000000000000ffff0000e8e80000ffff000000000000ffff0000e0e00000ffff000000000000ffff0000cdcd0000ffff000000000000ffff0000cccc0000ffff000000000000ffff0000c8c80000ffff000000000000ffff0000c0c00000ffff000000000000
  | 34 => 0xffff0505ffff0505ffff0505ffff0505ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff000000000000ffff0000ffff0000fafa000000000000ffff0000ffff0000eeee000000000000ffff0000ffff00000000000000000000ffff0000fcfc0000ffff000000000000ffff0000f8f80000ffff000000000000
  | 35 => 0xffffa0a0f0f0a0a0ffffa0a0a0a0a0a0ffffa0a0ececa0a0ffffa0a0a0a0a0a0ffffa0a0a0a0a0a0ffffa0a0a0a0a0a0ffff8888ffff8888ffff8888ffff8888ffff8888ffff88888888888888888888ffff8080ffff8080ffff8080ffff8080ffff3030ffff3030ffff3030ffff3030ffff1111ffff1111ffff1111ffff1111
  | 36 => 0xffffffff30303030ffffffff30303030ffffffff11111111ffffffff11111111ffffffff05050505ffffffff05050505ffffffff00000000ffffffff00000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffa8a8ffffa8a8ffffa8a8ffffa8a8ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0a0a0a0a0
  | 37 => 0xffffffffccccccccffffffff00000000ffffffffc8c8c8c8ffffffff00000000ffffffffc0c0c0c0ffffffff00000000ffffffffa8a8a8a8ffffffffa8a8a8a8ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff88888888ffffffff88888888ffffffff80808080ffffffff80808080ffffffff4c4c4c4cffffffff00000000
  | 38 => 0xffffffffffffffff0000000000000000fffffffffcfcfcfcffffffff00000000fffffffff8f8f8f8ffffffff00000000fffffffff1f1f1f1ffffffff00000000fffffffff0f0f0f0ffffffff00000000ffffffffececececffffffff00000000ffffffffe8e8e8e8ffffffff00000000ffffffffe0e0e0e0ffffffff00000000
  | 39 => 0xffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffff8888888888888888ffffffffffffffff8080808080808080ffffffffffffffff3333333333333333ffffffffffffffff1111111111111111ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0c0c0c0c0c0c0c0cffffffffffffffff0505050505050505
  | 40 => 0xffffffffffffffffffffffff00000000ffffffffffffffffff88ff88ff88ff88ffffffffffffffffff00ff00ff00ff00fffffffffffffffffafafafa00000000fffffffffffffffffa00fa00fa00fa00ffffffffffffffffeeeeeeee00000000ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffa8a8a8a8a8a8a8a8
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x92449224912247ffffffffffff0870e0c3861830870e0c3818618122491048912200000000000000387061c30c180387061c0c30e4000001000000ffffffffffffc200000000000020000000000011c78e3c71e3c7ffffffffffffe0fe03f80fc0fe0fe03f80ff03f
  | 1 => 0xb6cdb66db366cfffffffffffff39f3e1cf9e78739f3e1cf839e3db469a36d1a347ffffffffffff9cf980e60f3039cf980e601cc1ed224913489122ffffffffffffce60c043061810e60c04300860934a9a54d2a54affffffffffffe1ce1c587cc3161ce1c5870b0cb
  | 2 => 0x30c1860c3060c00000000000003803e00f807803803e00f801e01244922491224400000000000018c180860c30218c18086010c100912488244891000000000000001c3830e1860c01c3830e061860000000000000000000000000000000000000000000000000000
  | 3 => 0xbeddf6efb76edfffffffffffff3ff3e3cffe78f3ff3e3cf879e7db66db36d9b367ffffffffffff9cf9f0e7cf3c39cf9f0e7c1cf1cd3269934c99320000000000000e60f843e61e10e60f843e08788658b2c5962c58800000000000070e7c19f0cf0670e7c19f033c3
  | 4 => 0xdd3a69d74e9d3bffffffffffffcf8c1f307987ccf8c1f307e61e6c89244b224489ffffffffffffe706011830c046706011802302124492249122440000000000003183008c186023183008c0118117dfbefdf7efdfffffffffffffe7fe7ff9ffcffe7fe7ff9fff3ff
  | 5 => 0x24492209122440000000000000070e0c3861830070e0c381861ffefff7ffbf7effffffffffffffffff1fffffc7fffff1ffc3ff3ff66db37d9b366ffffffffffffffe3c0cf1e7833fe3c0cf019e19b6adb56dab56afffffffffffff9cf9c5e7cf3179cf9c5e70bccb
  | 6 => 0xdb56dab6d5ab57ffffffffffffce7ce2f3e798bce7ce2f385e65a5ab6d596ad5aa000000000000633e7179f3cc5e33e7179c2f32d24492249122440000000000003183008c186023183008c0118100489244122448800000000000000e1c1870c30600e1c187030c3
  | 7 => 0x20010008102000000000000000001c000007000001c00780187fefff7ffbf7effffffffffffffffff1fffffc7fffff1ffc3ff3db66db36d9b3660000000000003de3c0cf1e7833de3c0cf019e19ffbffdffefdfbfffffffffffffffffc7fffff1fffffc7ff0ffcf
  | 8 => 0x71830c1c60c180000000000000f80f003c01e00f80f003c0078036ddb6edb76edc0000000000007bc78f9e3cf3e7bc78f9e3f3cf124c926493264c0000000000003183078c1861e3183078c1f187049524a9254a95000000000000063063a1830ce863063a18f4334
  | 9 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbefff7efdfffffffffffffffff8ffe3ff3fffff8ffe3ffcfff6edb77dbb76effffffffffffffe3c7cf1e79f3fe3c7cf1f9e78f3669b3cd9b360000000000001fc1e3c78c3cf1fc1e3c78f8f38
  | 10 => 0x7fffffe0000000000000000000fffffffffffff00000000000003ffe000fff80000000000000007fffffe0000007fffffe0000001f80fc07e03f800000000000003ffc000fff8003ffc000fffe000e3871c38e1c380000000000001f01fc07f03f01f01fc07f00fc0
  | 11 => 0x493249924c9930000000000000c60c1e3061878c60c1e307c61c249924c000000000000000000063060f1830c3c000000000000009bb6dda6eddbb0000000000000c7cff73e79fdcc7cff73fee7efffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 12 => 0x7fffffe0000000000000000000fffffffffffff00000000000003ffe000fff80000000000000007fffffe0000007fffffe0000001f80fc07e03f800000000000003ffc000fff8003ffc000fffe000e3871c38e1c380000000000001f01fc07f03f01f01fc07f00fc0
  | 13 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 14 => 0xb6cdb66db366cfffffffffffff39f3e1cf9e78739f3e1cf839e38122491048912200000000000000387061c30c180387061c0c30c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0x1b224912c891227ffffffffffff9c180460c30119c18046008c08
  | 16 => 0x4082001020400000000000000000e003801800000e003800600020410008102000000000000000007001c00c000007001c0030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 17 => 0x24400009100000000000000000070e0c0000000070e0c0000000100480040110000000000000000380001c300000380001c0c000010208004081000000000000000003800e006000003800e00180008104002040800000000000000001c007003000001c007000c0
  | 18 => 0xb6cdb66db366cfffffffffffff39f3e1cf9e78739f3e1cf839e3db66db36d9b367ffffffffffff9cf9f0e7cf3c39cf9f0e7c1cf1e4912489244891ffffffffffffc21c3830e1860c21c3830e061860489244122448800000000000000e1c1870c30600e1c187030c3
  | 19 => 0xdb56dab6d5ab57ffffffffffffce7ce2f3e798bce7ce2f385e65a5ab6d596ad5aa000000000000633e7179f3cc5e33e7179c2f32f6d5b6adb56ad5fffffffffffff39f38bcf9e62f39f38bce17996922491248912200000000000018c180460c30118c18046008c08
  | 20 => 0x20010000000000000000000000001c00000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffbffdffefdfbfffffffffffffffffc7fffff1fffffc7ff0ffcf
  | 21 => 0x125492a4952a5400000000000018c18e860c33a18c18e863d0cd249924c9264c99ffffffffffffc21c3f30e187cc21c3f30fe61e60040020010204000000000000000003800000e000003800f0030
  | 22 => 0x20010008102000000000000000001c000007000001c00780180010008000000000000000000000000e0000038000000000000000080040020408000000000000000007000001c000007001e00600000000000000000000000000000000000000000000000000000
  | 23 => 0x20a105082850a000000000000030031c0c0067030031c0c781981050828414285000000000000018018e060033818018e063c0cc082041020810200000000000000c00c003001800c00c003000600410208104081000000000000006006001800c006006001800300
  | 24 => 0x34a9254000000000000000000039831d0c186740000000000000125492a4952a5400000000000018c18e860c33a18c18e863d0cd092a49500000000000000000000c60c7430619d0000000000000049524a8000000000000000000063063a1830ce80000000000000
  | 25 => 0x3601b00d80760000000000000039f0000f9e00039f0000ffb8001860c3061830600000000000001c01f007c03c01c01f007c00f009bb6dda6eddbb0000000000000c7cff73e79fdcc7cff73fee7ef69524a9a54a957fffffffffffe73063a1830ce873063a18f4334
  | 26 => 0xfdbb6ddf6eddbbffffffffffffff8f1f3c79e7cff8f1f3c7e79e5b76dbb6ddbb77ffffffffffff9cf9fee7cf3fb9cf9fee7fdcfdcdbb6dd80000000000000000000e7cff73e79fdc00000000000006dd8001b76000000000000000073e7fb800000073e7fb8000000
  | 27 => 0x3f6edb77dbb76effffffffffffffe3c7cf1e79f3fe3c7cf1f9e79fb76dbbeddbb77ffffffffffffff1e3e78f3cf9ff1e3e78fcf3c
  | 28 => 0x20010000000000000000000000001c000007000000000000000010008000000000000000000000000e0000038000000000000000080040020408000000000000000007000001c000007001e00600040020000000000000000000000003800000e00000000000000
  | 29 => 0x24492209122440000000000000070e0c3861830070e0c3818618020410008102000000000000000007001c00c000007001c003000080040020408000000000000000007000001c000007001e00600040020000000000000000000000003800000e00000000000000
  | 30 => 0x26400009900000000000000000070fcc0000000070fcc0000000110488044191000000000000000380e01c303800380e01fcc0c00802400200c80000000000000001c0000e1800001c0000fe600000c106003060c00000000000000001f807003e00001f807f00f0
  | 31 => 0x26493209932640000000000000070fcc3861f30070fcc3f98798132499048912200000000000000387e61c30f980387061c0c30c09924c8000000000000000000001c3f30e187cc000000000000004c8020132204000000000000000e1f980000e000e1f980f0030
  | 32 => 0x24a9254000000000000000000031831d0c186740000000000000125492a000000000000000000018c18e860c33a0000000000000092a49524a952a0000000000000c60c7430619d0c60c7431e8668410208104081000000000000006006001800c006006001800300
  | 33 => 0x20c186083060c00000000000003003e00f807803003e00f801e01060c3041830600000000000001801f007c03c01801f007c00f0092a49524a952a0000000000000c60c7430619d0c60c7431e866849524a8000000000000000000063063a1830ce80000000000000
  | 34 => 0x20e187083870e00000000000003003fc0f807f03003fc0ff81f81274d3a49d3a7400000000000018c1fe87cc3fa18c1fe87fd0fd09006802401d000000000000000c600003e60000c600003fe8000458b2c5162c58800000000000060e7c19f0cf0660e7c19f033c3
  | 35 => 0x2601200980000000000000000031f0000c1800031f000000000013000004c0000000000000000018f800000000018f8000000000093a69d24e9d3a0000000000000c60ff43e61fd0c60ff43fe87e845cb2e5172e5c800000000000060e7f99f0cfe660e7f99ff33f3
  | 36 => 0x26ec0009bb000000000000000031f3fdc00000031f3fdc0000001300d804c03b0000000000000018f80007cf00018f80007fdc0009806c026000000000000000000c7c0003e78000c7c00000000004c03600000000000000000000063e0001f3c0000000000000000
  | 37 => 0x26edb76091224400000000000031f3fdcf9e7f70070e0c3818619376dbb000000000000000000018f9fee7cf3fb800000000000009bb00426ec0000000000000000c7cff700001c0c7cff700000004dda4a9376000000000000000063e7fb9830ce863e7fb8000000
  | 38 => 0xb6edb76dbb76efffffffffffff39f3fdcf9e7f739f3fdcffb9fb9376dbb4ddbb7600000000000018f9fee7cf3fb98f9fee7fdcfdc9bb6dda6ec0000000000000000c7cff73e79fdcc7cff700000004ddb6ed060c18000000000000063e7fb9f3cfee6007c01f003c0
  | 39 => 0x49324980000000000000000000c60c1e306187800000000000002091048824489000000000000060060e1800c3860060e183c30c104082041020400000000000003003000c006003003000c0018008204102081020000000000000180180060030018018006000c00
  | 40 => 0x51428a1450a140000000000000c80ce03381980c80ce033806606c9924cb264c99ffffffffffffe7060f1830c3c67060f183e30e124c926493264c0000000000003183078c1861e3183078c1f1870926493000000000000000000018c183c60c30f00000000000000
  | 41 => 0xdb76dbb6ddbb77ffffffffffffce7cfef3e79fbce7cfef3fde7dadba000b6e8000000000000000673e7f6000000673e7f60000001680b405a02e80000000000000339c000cf9800339c000cff6001b6adb56dab56afffffffffffff9cf9c5e7cf3179cf9c5e70bccb
  | 42 => 0x41020810408100000000000000c00c003001800c00c0030006007fffffffffffffffffffffffffffffffffffffffffffffffffffff6edb77dbb76effffffffffffffe3c7cf1e79f3fe3c7cf1f9e78db76dbb6ddbb70000000000001ef1e3e78f3cf9ef1e3e78fcf3c
  | 43 => 0x49324980000000000000000000c60c1e30618780000000000000249924c000000000000000000063060f1830c3c0000000000000124c926493264c0000000000003183078c1861e3183078c1f18708204102081020000000000000180180060030018018006000c00
  | 44 => 0x41428a1050a140000000000000c00ce03381980c00ce0338066020a145082850a000000000000060067019c0cc060067019c0330124c926493264c0000000000003183078c1861e3183078c1f1870926493000000000000000000018c183c60c30f00000000000000
  | 45 => 0x497000125c0000000000000000c60cfe0000000c60cfe000000020b145882c58b000000000000060067e19c0cf860067e19fc33c10d1a68c3468d1000000000000301f383ce1e60f01f383ce0798682851420a142800000000000018019c067033018019c06700cc0
  | 46 => 0x4a000012800000000000000000c670000000000c6700000000002500000940000000000000000063380000000006338000000000125cb2e4972e5c00000000000031833f8cf867e31833f8cff19f092e59724b972e00000000000018c19fc67c33f18c19fc67f8cf8
  | 47 => 0x4a02d01280ba00000000000000c6700033e6000c6700033fd8002501680940000000000000000063380019f300063380000000001280b400000000000000000000319c000cf980000000000000000940480250000000000000000018ce00060c00018ce0000000000
  | 48 => 0x4b76dba0000000000000000000c67cfef3e79fb000000000000025ba00096e8000000000000000633e7f6000000633e7f600000012dd0004b74000000000000000319f3fb000000319f3fb00000009405a0250174000000000000018ce00067cc0018ce00067fb000
  | 49 => 0x61830c1860c180000000000000f00f003c01e00f00f003c0078030c1860c3060c00000000000007807801e00f007807801e003c012ddb6ecb76edd000000000000319f3fbcf9e7ef19f3fbcff79f696edb7412244880000000000018cf9fde7cf3f600e1c187030c3
  | 50 => 0x6c036000000000000000000000f780003c78000000000000000034d9a6cd366cd80000000000007b078f1e30f3c7b078f1e3e3ce1a6cd3669b366c0000000000003d83c78f1879e3d83c78f1f1e70cb565ab2d5ab50000000000001e31e3a7833ce9e31e3a78f4f34
  | 51 => 0xfdbb6ddf6eddbbffffffffffffff8f1f3c79e7cff8f1f3c7e79e36ddb6edb76edc0000000000007bc78f9e3cf3e7bc78f9e3f3cf1b6edb700000000000000000003de3c7cf1e79f00000000000000db76db80000000000000000001ef1e3e78f3cf80000000000000
  | 52 => 0x6bf7dfbafdfbf4000000000000f67ffeffe7ffbf67ffefffdffdb541ea0d507d400000000000007b39801ff33007b39801ffecc019fb82067ee0400000000000003c7fff7c006003c7fff7c001800c3871c30e1c380000000000001e01fc07f03f01e01fc07f00fc0
  | 53 => 0x6ffc001bff0000000000000000f7ffffc000000f7ffffc0000003701f80dc07f000000000000007bf8001fff0007bf8001fffc001b804804a000000000000000003dfc000306000319c0000000000dbf7dfb6fdfbf0000000000001ef1ffe7ff3ff9ef1ffe7ffcffc
  | 54 => 0x6ffffffbfffffc000000000000f7ffffffffffff7fffffffffffb7fffff04891220000000000007bfffffffffff80387061c0c30dbfffff80000000000000000003dfffffffffffc0000000000000dffc9313760000000000000001efffffe0c30f063e7fb8000000
  | 55 => 0xf7cfbe7df3e7cffffffffffffff9ffe1ff9ff87f9ffe1ff83fe3bae5d72eb972e40000000000007cc7f09fccfc27cc7f09fc13f13d72eb975cb972fffffffffffffe63f84fe67e13e63f84fe09f88e3871c38e1c380000000000001f01fc07f03f01f01fc07f00fc0
  | 56 => 0x7c03e01f00fc00000000000000ff80003ff8000ff80003ffe0007debef5f7af5ebffffffffffffff3ff17ff3fc5ff3ff17fc2ff2de74f3a79d3a740000000000003f83f88ff87e23f83f88fe11f91f3a79d3ce9d3a7fffffffffffffc1fc47fc3f11fc1fc47f08fc8
  | 57 => 0x71c38e1c70e1c0000000000000f80fe03f81f80f80fe03f807e038e1c70e3870e00000000000007c07f01fc0fc07c07f01fc03f03f7efbf7dfbf7effffffffffffffe3ffcffe7ff3fe3ffcfff9ff8fbf0003efc0000000000000001ff1ffe0000001ff1ffe0000000
  | 58 => 0x7003801c00f000000000000000f800003f80000f800003ff800039e3cf1e78f1e20000000000007c3ff07fc3fc1fc3ff07fc0ff0dc70e3871c38700000000000003e03f80fe07e03e03f80fe01f80e3871c38e1c380000000000001f01fc07f03f01f01fc07f00fc0
  | 59 => 0x7003801c00f000000000000000f800003f80000f800003ff800038f1c78e3c78f00000000000007c07fe1fc0ff87c07fe1ffc3fc1c78e3c71c38700000000000003e03ff0fe07fc3e03f80fe01f80e3c00038f00000000000000001f01ff80000001f01ff80000000
  | 60 => 0x75e8001d7a0000000000000000f98ffd0000000f98ffd00000003a01d00e807a000000000000007cc0001fcc0007cc0001ffd0001c78e3c71e3c780000000000003e03ff0fe07fc3e03ff0ffe1fe0e3c00038f00000000000000001f01ff80000001f01ff80000000
  | 61 => 0x75e8001d7a0000000000000000f98ffd0000000f98ffd00000003a01d00e807a000000000000007cc0001fcc0007cc0001ffd0001d00e807403d000000000000003e60000fe60003e60000ffe8000ebd75ebaf5ebd0000000000001f31ffa7f33fe9f31ffa7ff4ff4
  | 62 => 0x7803c01e00f800000000000000fe00003fe0000fe00003ffc0003bf7dfbefdfbf60000000000007cfffeffcfffbfcfffefffdffddd80ec07603d800000000000003e7c000fe78003e7c000ffee000ebd75ebaf5ebd0000000000001f31ffa7f33fe9f31ffa7ff4ff4
  | 63 => 0x79f3cf9e7cf9f0000000000000fe0ffe3fe1ff8fe0ffe3ffc7fc3cf8000f3e00000000000000007f07ff00000007f07ff00000001e7cf3e79f3e7c0000000000003f83ff8ff87fe3f83ff8fff1ff0f3e0003cf80000000000000001fc1ffc0000001fc1ffc0000000
  | 64 => 0x7c03e01f00fc00000000000000ff80003ff8000ff80003ffe0003dfbefdf7efdfa0000000000007f3fff7ff3ffdff3fff7ffeffedefd0007bf40000000000000003f9fffb0000003f9fffb0000000f407a03d01f400000000000001fce0007fcc001fce0007ffb000
  | 65 => 0x7e01201f800000000000000000fff0000c18000fff00000000003f00000fc000000000000000007ff80000000007ff80000000001f7efbf7dfbf7e0000000000003fe3ffcffe7ff3fe3ffcfff9ff8fbf0003efc0000000000000001ff1ffe0000001ff1ffe0000000
  | 66 => 0x7e01201f800000000000000000fff0000c18000fff00000000003f00900fc000000000000000007ff800060c0007ff80000000001f800007e000000000000000003ffc0000000003ffc0000000000fc00003f000000000000000001ffe0000000001ffe0000000000
  | 67 => 0x7e02401f800000000000000000fff0003060000fff00000000003f00900fc000000000000000007ff800060c0007ff80000000001f800007e000000000000000003ffc0000000003ffc0000000000fc00003f000000000000000001ffe0000000001ffe0000000000
  | 68 => 0x7e03f009800000000000000000fff0003ffe00031f00000000003f01f8000000000000000000007ff8001fff00000000000000001f80d807e000000000000000003ffc000f1e0003ffc0000000000fc04803f000000000000000001ffe00060c0001ffe0000000000
  | 69 => 0xfe8bf45fa2fe8bfffffffffffffff3013ffe604fff3013fff9823f01f80fc07f000000000000007ff8001fff0007ff8001fffc001f80fc07e000000000000000003ffc000fff8003ffc0000000000fc07e025000000000000000001ffe0007ffc0018ce0000000000
  | 70 => 0x7e03f000000000000000000000fff0003ffe00000000000000003f01f80fc07f000000000000007ff8001fff0007ff8001fffc001fc4fe27f13fc40000000000003fff008fffe023fff008ffff811fe27f13f89fe27fffffffffffffff8047fff011fff8047fffc08
  | 71 => 0x7e02401f800000000000000000fff0003060000fff00000000003f00900fc000000000000000007ff800060c0007ff80000000001f800007e000000000000000003ffc0000000003ffc0000000000fc07e03f01fc00000000000001ffe0007ffc001ffe0007fff000
  | 72 => 0x7e47f220912244000000000000fff0e0fffe1830070e0c381861bf01f80fc07f000000000000007ff8001fff0007ff8001fffc001f80fc07e03f800000000000003ffc000fff8003ffc000fffe000fc07e03f000000000000000001ffe0007ffc001ffe0000000000
  | 73 => 0x7ffe489fff8910000000000000fffffff061808fffffff0046047fff244fffc489fffffffffffffffffff830c047ffffff8023023fff4917ffd122fffffffffffffffffff3061813ffffff3008608fff8003ffe0000000000000001ffffff8000001ffffff8000000
  | 74 => 0x7ffc001fff0000000000000000ffffffc000000ffffffc0000003ffe000fff80000000000000007fffffe0000007fffffe0000001fff0007ffc0000000000000003ffffff0000003ffffff0000000fffa4abffe0000000000000001ffffff9830ce9ffffff8000000
  | 75 => 0x7ffd255fff0000000000000000ffffffcc18674ffffffc0000003ffe008fff80000000000000007fffffe0000387fffffe0000001fff0047ffc0000000000000003ffffff00001c3ffffff0000000fff8003ffe0000000000000001ffffff8000001ffffff8000000
  | 76 => 0x7ffe499fff0000000000000000fffffff061878ffffffc0000003ffe92afff80000000000000007fffffe60c33a7fffffe0000001fff0047ffc0000000000000003ffffff00001c3ffffff0000000fff8023ffe0000000000000001ffffff80000e1ffffff8000000
  | 77 => 0x7fffffe0000000000000000000fffffffffffff00000000000003fffb6efff80000000000000007ffffffe3cf3e7fffffe0000001fff9267ffc0000000000000003ffffffc1861e3ffffff0000000fffc933ffe0000000000000001ffffffe0c30f1ffffff8000000
  | 78 => 0xfffffff6448913fffffffffffffffffffffffffce0c0230046047ffffff6d9b367fffffffffffffffffffffffff9cf9f0e7c1cf1dffffffa4891220000000000003ffffffffffffcc60c043008609ffffffda448917ffffffffffffffffffffffffe7306021804304
  | 79 => 0x7fffffe0000000000000000000fffffffffffff00000000000003ffffff00000000000000000007ffffffffffff80000000000001ffffff80000000000000000003ffffffffffffc0000000000001ffffffedab56affffffffffffffffffffffffff9cf9c5e70bccb
  | 80 => 0x7ffffff050a140000000000000fffffffffffffc00ce033806603ffffff4dd80000000000000007ffffffffffff98f9fee0000001ffffff82448910000000000003ffffffffffffc01c3830e06186ffffffc0000000000000000001ffffffffffffe0000000000000
  | 81 => 0x7fffffffff0000000000000000fffffffffffffffffffc0000003ffffffe3870e00000000000007fffffffffffffc07f01fc03f01fffffff1c38700000000000003fffffffffffffe03f80fe01f80ffffffe5ba0000000000000001fffffffffffff8cf9fd8000000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x400000200000084080020000008408002000000000000000000020000010000004204001000000420400100000000000000000000000000000000000000000000000000000000000000000000000071c71c38e38e0f602f80fc0be0f602f80df01f
  | 1 => 0x4000002000000840800200000084080020000000000000000000041041020820804800a005002804800a0014014000000000000000000000000000000000000000000000000000000000000000000a0820850410414c105044801414c105040a00a
  | 2 => 0xc104106082081841a006802801841a006800a000000000000000449249224924884890a245142884890a2414514000000000000032492499249246346851a28a146346851a0a28a00000000000001124924892492212242891450a2122428905145
  | 3 => 0xd965966cb2cb1af1a3c6ae28f1af1a3c6878a7800000000000006492493249248c68d0a3451428c68d0a3414514000000000000032492499249246346851a28a146346851a0a28a00000000000001924924c9249231a3428d1450a31a3428d05145
  | 4 => 0x2002001000000500100050040050010006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d24d24e924923ba3628db458a3ba3628dc5145
  | 5 => 0x1524924a924924a64c2932490a4a64c29305245000000000000006492493249248c68d0a3451428c68d0a341451400000000000000000000000000000000000000000000000000000000000000000080000040000010810004000001081000400000
  | 6 => 0x1524924a924924a64c2932490a4a64c2930524500000000000000a924925492492532614992485253261498292280000000000000449249224924908910a449242908910a441491400000000000003b6db6ddb6db6b5ebc7af5d71eb5ebc7af0f5cf
  | 7 => 0x2241241120820a50a182851460a50a18287051000000000000000edb6db76db6dad7af1ebd75c7ad7af1ebc3d73c000000000000066db6db36db6d4ad58f56bae3d4ad58f561eb9e00000000000002a4924952492494c985264921494c985260a48a
  | 8 => 0x2041041020820a00a082801420a00a0828105100000000000000112092089041052850c1428a3052850c1438288000000000000008904904482082942860a145182942860a1c1440000000000000055a6da6ad34d36b3672d9b6dcb6b3672d9e5b65
  | 9 => 0x2641241320820ad4a982a51460ad4a982a70510000000000000011619618b0c30d2cd0cb42da32d2cd0cb439689400000000000008904904482082942860a145182942860a1c1440000000000000044824822410414a143050a28c14a143050e0a20
  | 10 => 0x2ed36d2000000bddbb96edb6e5000000004000000000000000001769000bb48005eeddca1000005eeddca11000000000000000000ba05a05d02902f74240bb68102f74240bbca000000000000000058a28a2c514517097505d02d417097505d20b60
  | 11 => 0x3365b659b2cb2e72e5ab975d6ae72e5ab975755000000000000019b2db200000073972d5cbaeb5000000002000000000000000000dd96d96ecb2cbbdbb6aedd75abbdbb6aedd5d5400000000000005da6da6ed34d37bb772ddb6dcb7bb772dde5b65
  | 12 => 0x3765b64000000ef6edabb75d6a000000004000000000000000001bb2000dd900077b76d410000077b76d411000000000000000000dc06c06e03203bd8240edd0103bd8240edd4000000000000000068c30c3461861d09d907603a41d09d907620ea0
  | 13 => 0xfffffffffffffc810410408208100120048028010012004800a07ffffffffffffe0040040020820000020000008000002000400400000000000000ffdffdffefbefffffeffffffbfffffefffdffde00000000000006ecb6cb765965deddb576ebad5deddb576eaeaa
  | 14 => 0xfffffffffffffcc9a49a64d34d18d1a5468a29518d1a5468a8aafffffffffffffe64d24d3269a68c68d2a34514a8c68d2a3454557fffffffffffff2269269134d344244951228a54424495122a2abfffffffffffff903083081861820024809005202002480910150
  | 15 => 0xfffffffffffffd8bacbac5d75d509565558ab95509565558aaeafffffffffffffe89649644b2cb211223489248d2112234886926bfffffffffffff408208204104100110044024010011004400901fffffffffffff913493489a69a21224a891452a21224a8915155
  | 16 => 0xfffffffffffffdcbacbae5d75d58d5e5578ab9558d5e5578aaeafffffffffffffee1861870c30c2c22f00bc05c02c22f00bc01703fffffffffffff66fb6fb37df7d4ad59f56bae7d4ad59f563ebbffffffffffffffb279a7993cf3ca44acd2b49734a44acd2b1a5da
  | 17 => 0xfffffffffffffddbe000edf0005af5e7c2000005af5e7c2000007ffffffffffffeec06c07603e02d78400bd70002d78400bc7c003fffffffffffff76fb6fbb7df7d6bd79f5ebae7d6bd79f5e3ebbffffffffffffffba79a79d3cf3cb4cbcd2f49734b4cbcd2f1a5da
  | 18 => 0xfffffffffffffddbedbeedf7df5af5e7d7aeb9f5af5e7d78faeffffffffffffffee5965972cb2cac6af0abc55c2ac6af0abc15717fffffffffffff76fb6fbb7df7d6bd79f5ebae7d6bd79f5e3ebbffffffffffffffbb7db7ddbefbeb5ebcfaf5d73eb5ebcfaf1f5df
  | 19 => 0xfffffffffffffddbedbeedf7df5af5e7d7aeb9f5af5e7d78faeffffffffffffffeedf6df76fbefad7af3ebd75cfad7af3ebc7d77ffffffffffffff54b24b2a5965929931a4c9246929931a4c34935fffffffffffffa25925912cb2c84488d224923484488d221a49a
  | 20 => 0xfffffffffffffe249248000000a50a1c285147000000000400007fffffffffffff0248248124925005061400a18500506140c28c3fffffffffffff8104104082082802820a005082802820a041441fffffffffffffbb7db7ddbefbeb5ebcfaf5d73eb5ebcfaf1f5df
  | 21 => 0xfffffffffffffe851451428a28b00b282c816a0b00b282c905b07fffffffffffff12492489249252850e1428a3852850e143c28c3fffffffffffff9924924c92492b52a70a9451c2b52a70a9e1461fffffffffffffc4924922492494a143850a28e14a143850f0a30
  | 22 => 0xfffffffffffffeadb6db56db6db59b3d6cdb6f5b59b3d6cfadbaffffffffffffff56db6d0000005acd9eb66db7a80000000200003fffffffffffffa9659654b2cb2d42cf0b345bc2d42cf0b3e16e1fffffffffffffd1b69b68db6db61365ad916d6b61365ad935b75
  | 23 => 0xfffffffffffffeadb6db56db6db59b3d6cdb6f5b59b3d6cfadbaffffffffffffff52cb2ca965965a859e1668b785a859e167c2dc3fffffffffffffa36d36d1b6db6c26cb5b22dad6c26cb5b26b6ebfffffffffffffd0a28a28514516016505902d416016505920b60
  | 24 => 0xfffffffffffffeadb6da000000b59b3d6cdb6f500000000400007fffffffffffff56db6dab6db6dacd9eb66db7adacd9eb67d6dd7fffffffffffffab6db69134d36d66cf5b36dbd4424495132a2abfffffffffffffd5b6db40000016b367ad9b6dea0000000080000
  | 25 => 0xfffffffffffffee81681740b40bdd0902eda040bdd0902efa8007fffffffffffff628a28b145145c25d41740b505c25d417482d83fffffffffffffbb6db6ddb6db6f76ef5bb6dbd6f76ef5bbeb6ebfffffffffffffd5b6db6adb6db6b367ad9b6deb6b367ad9f5b75
  | 26 => 0xfffffffffffffe249249124924a50a1c2851470a50a1c28785187fffffffffffff76db6dbb6db6deeddeb76db7adeeddeb77d6dd7fffffffffffffbb6db68000002f76ef5bb6dbd40000000100001fffffffffffffddb4002eda0017bb77a84000017bb77a8440000
  | 27 => 0xffffffffffffff16d96d8b6db6e22e4eb925d3ae22e4eb91d75d7fffffffffffff830c30c186187007241c80e907007241c883a83fffffffffffffab6db6d5b6db6d66cf5b36dbd6d66cf5b3eb6ebfffffffffffffd4a2ca2a514516a167059a2dc16a167059e0b60
  | 28 => 0xffffffffffffffbffffe44d34df7bf7ffdfffff10912544ca8aaffffffffffffffdfffff0000007bdfbffefffff80000000200003fffffffffffffcdb6db66db6db9cb97ae5d75eb9cb97ae5f5d75fffffffffffffe6db6d8000001ce5cbd72ebaf40000000080000
  | 29 => 0xffffffffffffffdffdffeffffffaffefffaffbffaffefff9ffffffffffffffffffe38e38f1c71c7c27f41fc0fd07c27f41fc83f83fffffffffffffeffffff7fffffdefdfff7fffffdefdfff7fffffffffffffffffff7ffffd9befbfef7efffbffffea56acfab9f5df
  | 30 => 0xffffffffffffffffe001fff000ffffffc200000ffffffc2200007ffffffffffffffe4fe4ff27f27ffd4e1fffa387ffd4e1fffe8c3ffffffffffffffe07e07f03f03ffc240fff8103ffc240fffe001ffffffffffffffcf3cf3e79e79fa9ff87fa3fe1fa9ff87ff0ff0
  | 31 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff76fbeffffffffffffffad7af3ebe7d77ffffffffffffffffffff8000003ffffffffffffc0000000100001ffffffffffffffffe493fff249ffffffd4a28e1ffffffd4f0a30
  | 32 => 0xffffffffffffffbffffe896596f7bf7ffdfffff422446914d24d7fffffffffffffdfffff0000007bdfbffefffff80000000200003fffffffffffffebefbef5f7df7d67df5f76ffd7d67df5f7ebfebffffffffffffff2fbafb97df7de45edd7b4bf75e45edd7b3affa
  | 33 => 0xffffffffffffffcfbcfbe7df7df8dfed7f8bfb5f8dfed7f9affaffffffffffffffe38e38f1c71c7c27f41fc0fd07c27f41fc83f83fffffffffffffeffffff7fffffdefdfff7fffffdefdfff7fffffffffffffffffff7ffffd9befbfef7efffbffffea56acfab9f5df
  | 34 => 0xfffffffffffffff7df7dfbefbeff6ffebff5ffaff6ffebffd7fd7ffffffffffffff7df7dfbefbefeeffebfedffafeeffebffd7fd7ffffffffffffffa07a07d03d03f74240ff68103f74240ffea001ffffffffffffffbffbffdffffff5ffdfff5ff7ff5ffdfff3ffff
  | 35 => 0xfffffffffffffff81681fc0000fff0902eda040fff09002600007ffffffffffffffc0000fe00007ff84801000007ff84801100003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 36 => 0xffffffffffffffffe001fff000ffffffc200000ffffffc2200007ffffffffffffffc0fc0fe07e07ff8481fff0207ff8481fffc003ffffffffffffffe07e07f00003ffc240fff8103ffc2400980001fffffffffffffff03f00000001ffe1207ffc0800000000080000
  | 37 => 0xfffffffffffffffffffeedf7dffffffffffffff5af5e7d7cfaefffffffffffffffffffff0000007ffffffffffff80000000200003ffffffffffffffffedb7ffc003ffffffedd75ebffffff0980001ffffffffffffffffedb7ffe001ffffffddb6debffffff84c0000
  | 38 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc003fffffffffffffffffff0980001ffffffffffffffffffffc71c71ffffffffffffff09fd07fa0fe0
  | 39 => 0xffffffffffffff36db6c000000e72e5eb975d7a00000000400007fffffffffffff934d34c9a69a72872e1ca8eb872872e1cbc3ac3fffffffffffffc5b65b62db6db88b93ae4974eb88b93ae475d75fffffffffffffe0c30c3061861c01c907203a41c01c907220ea0
  | 40 => 0xffffffffffffff461861a30c30e84ec83b01d20e84ec83b107507fffffffffffff9b6db6cdb6db73972f5cbaebd73972f5cbebaebfffffffffffffcdb6db66db6db9cb97ae5d75eb9cb97ae5f5d75fffffffffffffe6db6d912cb2dce5cbd72ebaf484488d229a49a
  | 41 => 0xffffffffffffff76db6dbb6db6ef6edebb75d7aef6edebb7d75d7fffffffffffffbb6000ddb00077b76f410000077b76f41100003fffffffffffffdc06c06e03603bd8240edd0103bd8240edf4001fffffffffffffeacb2cb565965d4dd95764ba55d4dd95762aeaa
  | 42 => 0xffffffffffffff871c71c38e38f00f683d81fa0f00f683d907f07fffffffffffffbb6db6ddb6db77b76f5dbaebd77b76f5dbebaebfffffffffffffcdb6db66db6db9cb97ae5d75eb9cb97ae5f5d75fffffffffffffe6db6db36db6dce5cbd72ebaf5ce5cbd72faeba
  | 43 => 0xffffffffffffffbffffe44d34df7bf7ffdfffff10912544ca8aaffffffffffffffdfffff0000007bdfbffefffff80000000200003fffffffffffffedf7df76fbefbdcbdfaf7d7febdcbdfaf7f5ff5ffffffffffffff1f79f78fbefbe13edafb17f6be13edafb35ff5
  | 44 => 0xffffffffffffffcfbcfbe7df7df8dfed7f8bfb5f8dfed7f9affaffffffffffffffe38e38f1c71c7c27f41fc0fd07c27f41fc83f83fffffffffffffeffffff7fffffdefdfff7fffffdefdfff7fffffffffffffffffff7ffffd9befbfef7efffbffffea56acfab9f5df
  | 45 => 0xfffffffffffffff7c001fbe000ff6ffe8200000ff6ffe82200007ffffffffffffff7df7dfbefbefeeffebfedffafeeffebffd7fd7ffffffffffffff7ff7ffbfffffebffbffebfeffebffbffe7ffffffffffffffffffafbafbd7df7df4dfdd7f4bf75f4dfdd7f3affa
  | 46 => 0xfffffffffffffff81681fc0000fff0902eda040fff09002600007ffffffffffffffc0000fe00007ff84801000007ff84801100003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbefbf7df7dfedffd7febff5fedffd7ffaffa
  | 47 => 0xfffffffffffffff81f81fc0fc0fff0903ffe040fff0903fff8007ffffffffffffffc0fc0fe00007ff8481fff0207ff84801300003ffffffffffffffe07e00000003ffc240fff81000000000100001fffffffffffffff03603f80001ffe12076e8081ffe12004c0000
  | 48 => 0xfffffffffffffffffffe000000fffffffffffff00000000400007ffffffffffffffff496fffacb7fffffe99248d7fffffe996926bffffffffffffffff8007ffc003ffffff0800003ffffff0880001fffffffffffffff5bf5bfadfadffe9ad7ffd2b5ffe9ad7fff49a
  | 49 => 0xffffffffffffff9ffdffcffffff2bf6ffdaffbff2bf6ffd9ffffffffffffffffffc38e38e1c71c7807b41ec0fd07807b41ec83f83fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddbefbfffffffffffffeb5ebcfaf9f5df
  | 50 => 0xffffffffffffffbbffbecdf7dff7b577fdfebdf52b567d5cfaefffffffffffffffdfffffeffffffbdfbffeffffffbdfbffefffffffffffffffffffedf7df76fbefbdcbdfaf7d7febdcbdfaf7f5ff5ffffffffffffff5f7df7afbefbeb3efafbb7febeb3efafbf5ff5
  | 51 => 0xffffffffffffffbfffffdffffff7bf7ffdffffff7bf7ffdfffffffffffffffffffdfffffeffffffbdfbffeffffffbdfbffefffffffffffffffffffefffffb37df7fdefdfff7ffffd4ad59f573ebbfffffffffffffff7ffffc000001ef7efffbffffe0000000080000
  | 52 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe8fe8ff47f47ffddc1fffb707ffddc1fffed83ffffffffffffffffe187fff0c3ffffffec07483ffffffecc1d41ffffffffffffff8e38e3c71c71f09fd07f03f41f09fd07f20fe0
  | 53 => 0xffffffffffffffffe001fff000ffffffc200000ffffffc2200007ffffffffffffffc0fc0fe07e07ff8481fff0207ff8481fffc003ffffffffffffffe05a07f00003ffc240bb68103ffc2400980001ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 54 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff76fbeffffffffffffffad7af3ebe7d77ffffffffffffffffffff8000003ffffffffffffc0000000100001fffffffffffffffff6dbffe001fffffff6ebaf5ffffff84c0000
  | 55 => 0xffffffffffffffcf3cf3e79e79f8dfe97f8bfa5f8dfe97f92ff2ffffffffffffffe79e79f3cf3cfc6ff4bfc5fd2fc6ff4bfc97f97ffffffffffffff1c71c78e38e3e13fa0fe07e83e13fa0fe41fc1ffffffffffffff8e38e3c71c71f09fd07f03f41f09fd07f20fe0
  | 56 => 0xffffffffffffffe01e01f00e00fd40903fd0040fd40903ff00007fffffffffffffebaebaf5d75d7d37f55fd2fd57d37f55fcabfabffffffffffffff5d75d7aebaebe9bfaafe97eabe9bfaafe55fd5ffffffffffffff8e38e3c71c71f09fd07f03f41f09fd07f20fe0
  | 57 => 0xffffffffffffffcfbcfbe7df7df8dfed7f8bfb5f8dfed7f9affaffffffffffffffe3ce3cf1e79e7c27f61fc0fd87c27f61fcc3fc3ffffffffffffff9c79c7ce38e3f53fe0ff47f83f53fe0ffc1fc1ffffffffffffffce0003e70001fa9ff00400001fa9ff00440000
  | 58 => 0xffffffffffffffe01e01f00f00fd40903fd0040fd40903ff80007fffffffffffffeffefff7fffffd7ff7ffd7fdffd7ff7ffcfffffffffffffffffff7ff7ffbfffffebffbffebfeffebffbffe7ffffffffffffffffffafbafbd7df7df4dfdd7f4bf75f4dfdd7f3affa
  | 59 => 0xffffffffffffffe81e81f40f40fdd0903fda040fdd0903ffa8007ffffffffffffff3cf3cf9e79e7ea7fe1fe8ff87ea7fe1ffc3fc3ffffffffffffff9e79e78e38e3f53ff0ff47fc3e13fa0ff41fc1ffffffffffffffcf0003e78001fa9ff80400001fa9ff80440000
  | 60 => 0xffffffffffffffefa001f7d000fddffd4200000fddffd42200007ffffffffffffff40f40fa07a07ee8481fed0207ee8481ffd4003ffffffffffffffbefbefdf7df7f77ff5ff6ffd7f77ff5ffebfebffffffffffffffdf4003efa001fbbffa8400001fbbffa8440000
  | 61 => 0xffffffffffffffffe92dfff596ffffffd32491affffffd32d24d7ffffffffffffffd6fd6feb7eb7ffa6b5fff4ad7ffa6b5fffd26bffffffffffffffe07e07f03f03ffc240fff8103ffc240fffe001ffffffffffffffdf7df7efbefbfbbffaffb7febfbbffafff5ff5
  | 62 => 0xfffffffffffffff01f01f80f80ff60903ff4040ff60903ffd0007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe07e07f03f03ffc240fff8103ffc240fffe001ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 63 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000fff8007fffffe1000007fffffe1100003ffffffffffffffdf7df7efbefbfdbffaffd7febfdbffafff5ff5ffffffffffffffef8003f7c001fedffd0400001fedffd0440000
  | 64 => 0xfffffffffffffff81f81fc0fc0fff0903ffe040fff0903fff8007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8007ffc003ffffff0800003ffffff0880001fffffffffffffff03f03f81f81ffe1207ffc081ffe1207fff000
  | 65 => 0xfffffffffffffff81681fc0000fff0902eda040fff09002600007ffffffffffffffc0000fe00007ff84801000007ff84801100003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc003ffe001ffffff8400001ffffff8440000
  | 66 => 0xfffffffffffffff81681fc0000fff0902eda040fff09002600007ffffffffffffffc0b40fe00007ff848176d0207ff84801300003ffffffffffffffe05a07f00003ffc240bb68103ffc2400980001fffffffffffffff02403f80001ffe12054a0081ffe12004c0000
  | 67 => 0xfffffffffffffff81b01fc0000fff0903b74040fff09002600007ffffffffffffffc0fc0fe00007ff8481fff0207ff84801300003ffffffffffffffe07e07f00003ffc240fff8103ffc2400980001fffffffffffffff03603f80001ffe12076e8081ffe12004c0000
  | 68 => 0xfffffffffffffff81f81fc0000fff0903ffe040fff09002600007ffffffffffffffc0fc00000007ff8481fff02000000000200003ffffffffffffffe07e07f00003ffc240fff8103ffc2400980001fffffffffffffff03f03f80001ffe1207ffc081ffe12004c0000
  | 69 => 0xfffffffffffffff81f81fc0fc0fff0903ffe040fff0903fff8007ffffffffffffffc0fc0fe07e07ff8481fff0207ff8481fffc003ffffffffffffffe07e07f00003ffc240fff8103ffc2400980001fffffffffffffff03f03f80001ffe1207ffc081ffe12004c0000
  | 70 => 0xfffffffffffffff9bf9a44d34dfff1b57ffe2d510912544ca8aafffffffffffffffc4fc4fe27e27ff84a1fff0287ff84a1fffc043ffffffffffffffe97e97f4bf4bffd34afffa52bffd34afffe915fffffffffffffff03f03f81f81ffe1207ffc081ffe1207fff000
  | 71 => 0xfffffffffffffffadb2dfd6596fff4d6bb7495afff4d6936d24d7ffffffffffffffd6fd6feb2cb7ffa6b5fff4ad7ffa6b49b6926bffffffffffffffeb24b7f5965bffd35a4c9246bffd35a4cb4935fffffffffffffff37f37f9bf9bffe36afffc5abffe36affff155
  | 72 => 0xfffffffffffffffbffbeedf7dffff5f7fffebdf5af5e7d7cfaeffffffffffffffffdffdffeffeffffafbffff5effffafbffffd77fffffffffffffffeb7eb7f5bf5bffd35afffa56bffd35afffe935fffffffffffffff5bf5bfacb2dffe9ad7ffd2b5ffe9ad26da49a
  | 73 => 0xffffffffffffffffe925fff492ffffffd32490affffffd3252457ffffffffffffffff000fff8007fffffe1000007fffffe1100003ffffffffffffffff8007ffc003ffffff0800003ffffff0880001ffffffffffffffffc003ffe001ffffff8400001ffffff8440000
  | 74 => 0xffffffffffffffffe92dfff596ffffffd32491affffffd32d24d7ffffffffffffffff24dfff9a6ffffffe34514affffffe3554557ffffffffffffffff8027ffc413ffffff0800043ffffff08a0021ffffffffffffffffeda7ffe001ffffffddb6dcbffffff84c0000
  | 75 => 0xfffffffffffffffff6dbfff000ffffffeedb6f5ffffffc2600007ffffffffffffffffb6dfff8007ffffff76db7affffffe1300003ffffffffffffffffc927ffc003ffffffa9451c3ffffff0980001ffffffffffffffffdb7fffefbfffffffaf5d73fffffffaf5f5df
  | 76 => 0xfffffffffffffffffb6dfff000fffffffb75d7affffffc2600007ffffffffffffffffffffff8007ffffffffffffffffffe1300003ffffffffffffffffffffffc003fffffffffffffffffff0980001fffffffffffffffff6dbffe001fffffff6ebaf5ffffff84c0000
  | 77 => 0xfffffffffffffffffffe000000fffffffffffff00000000400007ffffffffffffffffffffff8007ffffffffffffffffffe1300003ffffffffffffffffffffffc003fffffffffffffffffff0980001fffffffffffffffff6dbffe001fffffff6ebaf5ffffff84c0000
  | 78 => 0xfffffffffffffffffffe000000fffffffffffff00000000400007fffffffffffffffffff324924fffffffffffff8c68d0a3614517fffffffffffffffffff9124927ffffffffffffc424485130a28bfffffffffffffffffffc000001ffffffffffffe0000000080000
  | 79 => 0xfffffffffffffffffffe896596fffffffffffff422446914d24d7fffffffffffffffffff2269a6fffffffffffff884892a2654557fffffffffffffffffff8010413ffffffffffffc0000100120021fffffffffffffffffffd524925ffffffffffffe94c985268a48a
  | 80 => 0xffffffffffffffffffffe38e38ffffffffffffff84fe83fd07f07ffffffffffffffffffffff8007ffffffffffffffffffe1300003fffffffffffffffffffbb7df7fffffffffffffd6bd79f5f3ebbffffffffffffffffffffd9befbfffffffffffffea56acfab9f5df
  | 81 => 0xfffffffffffffffffffffff000fffffffffffffffffffc2600007ffffffffffffffffffff3efbeffffffffffffffc6ff6bfed7fd7ffffffffffffffffffff8e38e3fffffffffffffe13fa0ff41fc1ffffffffffffffffffffffe001fffffffffffffffffff84c0000
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x86b70ea4846e354b63e486218e2394852c8b63e48ab70f841487ac8b63e488b70ea4846e2ecb63e488b70fe41483371967f487370ea4848fb718a8546e23ce239487b70ea48487b70fe414853a18a85484370ea484873a18a85484370fe41486370ea4848f3718a85487ba18a854
  | 4, 0 => 0x5dac94262242cc22cdc3a92165b166e1d490b126e238e239592455d0c542ac7624dc62a15637066e2c534b37924598e78587b71625b242c3db8a13212166d166e1fc82b136e24ce23956e31576621f2cbe2ce758a6965b166e1fc82b166e250e239585218e262242c4a0ce862a1561edc2d9207cb086e2c4a848587ba18a621f2c2564a12d9215b890471c472b0b6e284c848598c59b875242c29b8852a12165f165916c7cb358b39d629a592481b8c542accdb892388e5614dc4d1c472b116e314c4415
  | 4, 1 => 0x99c59b87f20aaf164a131121612dc2d9207cb37924596c80588371625b242c922adc3a921614c5591887cb378b39d26755853716254242cbe2c86388e5610dc509dcc4b0a6e2c534395863719c71242c3dceb1311215b8c55e1887cb248ab70fe41589419b875242cbdb892388e5610dc3f9887cb248b371967f585371625b242c29b8a132121622d05098890b1283370fe41587b1564621f2cde48e85f9d5614dc2d9207cb0a74314c43e583b714248102c91b891388e566d166e1d490b0f6e2c534395
  | 4, 2 => 0x88b719c71242c29b8b14d12166f247dad50ab0f6e338fe4856e2ed425b242c922ab22d8f962cdc6c1c472b156e304b63e587b71429a20ac3db8ce2d92162adc2a11c82b0a6e2849020589419645b1f2c21b85424105620e75898890b08509d8c4485843719c7f242c3db8b14d12161edc509fc72b2f8b3a18a85597459645b1f2c3db8ce3892162cdc4a9c472b0a73ac4c448587b714248102cce2cdc3a921612dc5896c90b106e2c4a848599459b875242c41b8b14d0e561edc3f9887cadc479c4c4485
  | 4, 3 => 0x9bc922cb43aac2964a12d92168f166e1f082b116e1509041591c19b8ce3fac45b8ce3f921614dc6296c7cb106e2c5344859bc90f27620ac29b8a14d105647066e2c534b37923ad9c775973717e5b1f2c3db8542410562adc3891c72b0c6e268e2395
  | 5, 0 => 0x92459b8b02a121a8f166e1c48e3969bc59b8c12d8f9a491676a84ee6269b459a0a131121a49166e264e23969245a24e862a15a67166e314c441697c59b8b14d121a51166e2849020697c59b8a13f8e5a6f246e300b63e692459b87530121a83248e371629a69bc5a0cb22d8f9a2506431c4c44869bc922cdc3d105a6f2b8b2c8b63e699c59b862240bda49156e214a84869bc922c7f3b105a6f248b1d8a841699c59b871240e5a491673ac55c9a697c59d0a142921a8f248b2c8b63e69bc922c863a8e5a5f166e338e24869bc922cc62a115a48dc5f284b648692455b89a388e5a6f1660ac8b63e6
  | 5, 1 => 0x89419d0c5310f9a28dc60a84b64868b3713e93388e5a6f168339d629a69bc59b8d72a105a6edc49238e23969bc922c76388e5a8b248b3a18a8569246e2cdc58a699b8c55eae8c43e699c59b8852a121a8f248b39d629a697c59b8ce2d921a4915431c4c448697c59b8c5428f9a2cdc6096cb43e69bc91b89238905a65166e214a848699c59b89a388e5a6f248b2c8b63e692459b8972a105a5d166e16c903e69bc91d0bf2d8f9a6f166e24ce2416923717e9f2d8f9a6f248b1d8ea4869bc59b8c22d8f9a49166e258ea486a1459b893388e5a6f248b399629a6892e964a131121a6f248b1c4b8436
  | 5, 2 => 0x89419b8a132121a491689370fe4169bc922ce8629d5a491574314c43e69bb7182bf2d8f9a49164fa18e2396a0c922cdc3a921a6f248b3999c7f69bc922cdc639fda6716431c4c44869bcaa38dc58a69a49166e25ce23965eae964a131121a66dc5fa84b64869bc922ce758a69a6f248b31ca842697c59b8ce3f9219b890471c4c4486a1c922cb22d8f9a48dc491c4c248692459b87338921a48dc4fa48e2396a0c922cdc3f905a6f248b218e241689419b85b240f9a2cdc499c4c248696c59b8b12a121a5d166e2c4b64868b30564a031121a66dc491c4c44869bc91b8792d8f9a49165916cb43e6
  | 5, 3 => 0x92459d0c450a15a6f246e2fcb63e692455b8b12d921a8b248b370fe41692455b8a132121a25066e2c4a8486a3c59b893388e5a49166e1f4ea4869bc91b8922a105a5f166e3150a4869245a24dc3a921a25066e2c5343969bc922cea5c215a6f248b2711639692459d0c561a15a6f24671e4ec4869bc922cfd5aa15a5f166e214e24869bc59b8932a105a6f245fac8b63e69bc19b8bf2d8f9a6f248e39d629a69bc59b8d7388e5a6f2b6e2fcb63e692455b85b240f9a7d248b39d629a6924590c7130921a69166e288c4486a3c91b8bf2d8f9a49166e1fcfa41689419b8b12d921a5f166e15090416
  | 5, 4 => 0x9bc922ce858a69a250673ac4c448697c59b89a388e5a7d166e24ce2396a04922cdc3f905a48bf59280c44869bc917eb231105a491562ac8c43e699c59b8a132121a6f248b218ea4869fc9242dc62a15a6f2c8b370ea4869bcaa2cdc3a921a5b166e1fcc43e697c59b8c531105a48dc5f96cb43e6a2c922cdc3a921a49156e2c5343969bc922cdc3e105a5f166e188902f69bc91b8923a921a6f248b218a84169bc922ce7671fda6f2c8b370fe4169bc922cb14d21da67166e16c903e692459ceaf50a69a24dc471c4c44869bc917eb242921a250662ac8c43e699c59d0c5310f9a6f166e24cea486
  | 5, 5 => 0x89419b8a124081a2d126e304b63e692459b88438921a83248b2c8b63e69bc922ce958a69a25066e1fcc43e697c590c7131121a48dc62af8c43e69bc9244dc3a921a49166e25cb63e69b459b8ce38921a6f248e218e23969bc922ce862a05a491573ac4c4486a0c59b8c12d8f9a61166e338e24869f4922c86388e5a6f248b340a841699c598ab2310f9a7f248b370ea4869bc91f66f31121a8d248b39d629a6a04922cdc3a921a6f2491370fe4169bc91e4b12e121a49166e280fe3969f491b892388e5a5b166e284ee62697c59b8852a121a6f248b39cea48692459d0c54fa15a6f1c6e24ce2396
  | 5, 6 => 0x89419b8b14d121a5b16509d8c44869bc922cea671e1a5b166e338fe4869bc59b87b3a921a28dc62b04c43e692455b8a124081a66dc50a6924396a2c59b8c12d8f9a83248b39d629a697c59d0c5310f9a2cdc499c4c039689419b8ce38921a6f166e304ea3e69bc922c87388e5a49166e1f8a84169b459b8a14d105a6b166e2c4b648692455b87f310f9a6f248b340e2396923c942612e121a6f166e1fcf64169bc59b87b2a105a67166e288c448692459b89f3f905a48be59284c44869bc91b8d62a105a4916892c8b63e69bc91d6ce28921a6f2b8b3a18a8568b3f1409c31121a6f167431582856
  | 5, 7 => 0xa3c922cdc3f905a49164b218e239692455b8b14d121a49166e1d4e448692459b87e388e5a28c159284c448689419b8a14d105a6d166e150904169bc922c712e909a5f166e2c4b64869bc922ce93f905a6f246e248b63e69bc59b87b388e5a4916431c4c039699b718abf310f9a49156e338e24869bc91b8d6388e5a49166e2b8ea48692459b8832d921a671650a690c39692459b898388e5a5b166e15090416923712c92388e5a6d166e338fe4869bc922cb22f8f9a6f166e24cb63e69bc59b88e388e5a8b248b2c8b63e69bc922ce9671fda6f1d8b3718a8568b3712c93388e5a6b166e2c534396
  | 5, 8 => 0x9bc922cdc3c105a25066e314b63e699c59b8a13f8e5a6f248b370fe4169bc922cf462a01a6f246e1fcf24169bc91b8792a105a6f1683370ea48689371429a470e5a6f248b3a10a7f692449b8bf2d8f9a49156e28534416a3c922cdc3a921a25066e338fe48699c59d0a142921a6f248b3b99c77699459d0a142921a6f2490b70ea48699afd64a131121a6f2475a84ee6269bc5a0cdc3f905a5f166e2c5343969bc922c862d8f9a6f248b3a4ea486923712490388e5a5d166e314b63e692459b8cd38921a6f2479285103969248e2cdc58a69a6f2473ac534926a0c91b8bf2d8f9a66a149218c4486
  | 5, 9 => 0x26f1676284ee62692459b8742a121a49166e1d4a6486a3c59b85423905a6b166e2c53448692459b8cc3a921a49166e1fca641692459b8cc3f905a60dc491c4c448692459b8cd3f921a6f1674304b63e692455b85424105a4916743150a60692459b87538121a49238b3719c7f6a2c91b8bf2d8f9a6f248b370ea48692455b8ce3f921a6f246e1e4ea4869bc91b8bf3a8f9a25066e150904169745964a12d921a49166e368a8416
  | 6, 0 => 0xa3c922cdc509fc72f378b284f67631121e491662ac8c4601f3c922cdc58a692c3979bc59eedc5098890f378b3719c7f3d921e6f166e338f654243cde491674338a848792459b8ce4f9fc90f3e92459429a430e5e6f16833a14285243cde49166e33ca84879bc922cf43897090f3792371acce2a121e6f2b8b284c448143cde49166e315023e79bc5a0cdc671c490f3792459b85424075e6f1649a18e262243cde48dc5fa74c44879bc922cdc5092040f3795c59d0a142921e6f248b39d429a1cbcde49166e1fca8417a04922cdc6298882f248b37162602a121e491650988902b143d0648fb50a70c4487a2c91b8923898890f3a92459426631121e6f167eb053862243cde49167e9bcc4487
  | 6, 1 => 0x9bc9238e750a6872f37923717ea12f921e6f246e2fcc45b1f3cde48e750a48c4487a2c922c863898890f3792459d2a14d105e6f24913718a6220bcde49166e2b4b64879bc922cdc6515090f248b3713e5424105e7d248b39d429a1cbcde491668284c44179bc9242dc50a0490e009bc59b8c12d8f9a49166e3153e5b1f3cde2d066e2c5344879bc5a0cdc509fc72f4192459b85b240f9e6f248b370ee71313ce249166ea84c44879bc922cdc4d1d472f378b4118ca131121e6f2449218e262243c922cdc62b0cc44179bc59cea14998890f378b29946a131121e6f166bb414262243cde491c50a690c397a0c922ce8629887cf378b3cdb8a14d0e5e8f248b371629a243cde491673a68e2397
  | 6, 2 => 0xa0c922cdc5896c90f248b3718a9f42921e6f248b370e24820bd0649166e284c84879bc922cdc58a6890f248b449b85b240f9e6f248b371427f1cbcde57166e3150a3e79bc91b8a13f9e472f3f92459b8852a121e49166e338e270243c91b8bf5ea84b6487a3c922cdc50a6882f4792459b8ce2d921e79166e2994262243cde491674214e2487a3c922cdc62a147cf248b3713e8538921e6f248b3a162622438026f248b2c8b63e69245a24e8629887cf378b3719cc12d921e6f247b3714262243cde57166e285024879fc922ce65098890f378b3718ac1428f9e6f248b3719c7f1f3cde491668284b64879bc9242dc62a147cf3792459b8ce38921e6f248b370fe75243cde49166e1d4a8487
  | 6, 3 => 0x9bc922ce750a686ef3792371aca131105e8d248b39d6262243cde2cd050a4cc44879f4922cdc58a6890f3e92459b8a13f8e5e7d166e284c448193cde491650a690e39792459d0a142a0890f43922fd64a131121e6f246e248e2621cbc922cdc3f988a63e79bc922ca1240a040f3792459b8c537989e6edc5fae9425b243cde49166e2c8b63e792459b8a23118090f37923757ea131121e6f246e2fce262243cde491674b38a84879245964a14f96c90f3792459a0a14d0e5e6f24672852486243cde49166e36cb63e792459ceb13118090f37924599cb22d921e6f248b370fe711cbcde2cdc499c4c43979bc5a0cdc50a6882f37924598ab2428f9e6f248b3a18a85243cde2d066e3150a3e7
  | 6, 4 => 0x9bc922cdc6298880f246e30d7ea12d921e83248b3716254243cde2cdc509ecb64879bc922ce85096c90f3792485b8c52d8f9e6f246e359425b243cde48d050a48c448792371429a4918072f3792459b85b210f9e6f248b371429a20bc922cdc4f988902f79245a24dc5896c90f3792459b8c5428f9e6f248b370ea481f3c922cdc51258c44879245a24dc5099090f4792459b8ce3f921e8b248b3a18a621f3cde49167495090417a0c59b8c5609887cf248b3713e71240e5e6f24803718a621f3cde48dc50a14902979bc922cdc62a00c4f37923d17ea12e121e83248b371629a1cbcde2d016e284b64879bc9238dc58a6890f3792471b8a13f8e5e6f166e3398254243cde38dc5098890327
  | 6, 5 => 0x9bc922cc55916c7cf248b449b8b14d0e5e6f16833718a5b1f3c91b8a14d259243979bc59b8c150a1490f3792459b8c54d105e6f2b8b3718a5b1f3d0a2cdc499c4c4487a3c922cdc2a12082f378b371429a470e5e49166e3399871243cde48fb6e338a84879bc922ce6509fcc4f41924598ab2310f9e6f248b3719c5422bc922cdc509dcc45379bc922cdc671203ef3792459b8bf2d8f9e8f248b3718a5b1f3cde49166e1c4ba4879bc922edd5098890f37924599cb22a121e49166e3153e6220bcde2cf06e284b64879bc922cdc4d1c482f378b419b8ce3f921c013792459ceb14d34de49166e2c5106279bc59b8c56096c7cf379245964a12d8f9e6f248b3a54285243d1649166e16c903e7
  | 6, 6 => 0xa2c922cdc5896c90f37923f57e9c31121e6f166e3158285243cde4916592850a4879bc9142793b18890f3792459429a2e909e6f248b3719c7f243d1649166e284c84879bc922cf450a0090f248b3713e9a388e5e6f246e338fe79243cde48dc671e4a84879bc922ce75698890f248b449b8b12a121e831660ac94262243cde490059284c448792459b8c542a087cf4792459b88538921e6f248b371428c1cbc91b8c55f988c03e79bc922cdc589d490f3792459cedc58a69e6f248b371628a243cde4916742853439792459b87f311807cf248b2853486300e5e6f248b3716262223cde2cdc6bb14c43e79bc91b8d650a6872f378b37182b131121e6f1683370a84820bcde49216e214e2487
  | 6, 7 => 0x9bc922cdc3f92082f3792459b85424105e48dc50a6924901cbcde49166e285105b79bc91b8b14d24872f37923a1429231121e48a149218c460243cde49166e314b63e7a3c922cb25096c90f3795c59b8c542921e6f248b1fcec621f3cde49166e324b64879bc91f6dc5898890f248b2853496430e5e6f2479284b8481cbc922ce750a68c03979bc922cdc2a11882f3792459d0852a121e6f248b1d8e262243cde49166e2c4be4879bc922cb25898890f248b4498ab2310f9e6f16833710a71243cde48fb6e2850a4879bc922cdc589a890f3792459b8a142915e6f16763719c54243c922ca134998c44879bc59d0a14998890f3792459428831111e6f248b3719c78243cde57166e214e2487
  | 6, 8 => 0x92459b8c32d9207cf3792459b88538921e48a14b2490c62243c917eb250988c04879bc9238a13112060f4792459b871240e5e7f248b370b6481f3cde49166e338b24879bc922cea5c1887cf378b35d64a131121e6f248b3fd5662243cde2ca147218c448792459b8cc50a6882f3e924594262240c1e6f248b371423916bd162cdc62b04c43e792459b2d05098890e009bc91b8bf2d8f9a6f248b371428a20bc922ce862b0cc43e7a2c922cdc58a6872f4192459ceb131121e6f16832c9425b243cde48fb50a20c4487a34922ce750a6872f3792459fab5310f9e6f166e305426220bc91b89f491c4c44879bc922cfa50a1872f378b3a982a131109e6f248b39d62a14d3cde491662ac90a487
  | 6, 9 => 0x92459b8a13f98072f248b449ceb131121e83167e284c45c243cde48bf59188903e7a0c91b8a14d24872f3b92459b8a231121e6f248b370e26d243cde2cdc62a4cc43e7924593e863898890f3795459b8b12a121e49166e214e270243cde2d066e188902f7923717ea14f96c90f3792459ccc5310f9e6f248b2851a5c243d16491662ac8c43e79bc922cdc6715490f37923719cbf2d921e6f1683370e2481cbc922ce850a14c04879bc91aca14318890f378b3718ac131105e6f248b2c9426220bc922cd061a84c448792459b8ce3898090f248b3718a5b2d0f9e6f248b3710a7f1f3cde491673a84fe6279bc922cdc5096c88f4592459b8b12a121e6f248b3719c772a3d1e49166e188902f7
  | 6, 10 => 0x9bc91b8a13c96c90f37923719cbf2a121e491659284b65a243cde491659285343979bc59b8a24998890f248b371629a4b121e6f248b370fe3e1cbcde49164e22cc4487a0c59e6a13117090f3792485b8852a121e6f248d3994262243cde49166e1c4903979bc922cea3898884f3792459c0a14d0e5e49166e2150471243c91429248218c448792459b8c35896c90f458b30564a131121e6f248b371449a1cbcde492173284c448792459b8ce661fc90f378b371ae7131121e6f248b370e2461cbcde48f56e2850a4879bc91b8c5491887cf3792459ceb14d0e5e49166e3392c71243cde491662ac8c44179bc91f6dc5096c90f3792459b89a2a105e6f248b3d1625c243cde48f26e314c43e7
  | 6, 11 => 0xa2c922ce75898890f3792459b8a14d0f1e6f246e3157e5b1f3cde2d066e214a84879bca62ce65098890f3f8b3718ac1310f9e49166e338c05b243cde491650a14902879bc922cdc5897890f3792371449231121e6f1674284c448153cde2cb250a4cc44879bc91f6ce4e18890f248b3718a85300f9e6f248b375425b243cde490363284c44879bc922cdc3896c90f3792459b8b14d0d9e6f248b3710a5b243cde2cfe6e2c4c448792459b8713812072f3792459b89a3a921e4916509d8c453243c922cdc671fca64879bc59c0a14998890f248b371985424105e8f248b3710a54243cde49166e1508e4179bc594262240c860f4192459b87f310f9e6f2b8b3994262243c922cdc62a1504487
  | 6, 12 => 0x9bc922cdc429fc90f3792459b8852a121e8b246e28534921cbcde48d668284c44879bc922ca24318890f3792465c2a131121e6f1679b718a621f3cddb8c15fa84b64879bc922ce82d9207cf248b3713e5b240f9e6f278b3854262243cde48dc5fac4c448792459b87f3e9887ce009bc922cdc2a921a491689370fe621f3cde2cdc58988903279bc91b8bf50a1490f378b3714293388e5e832450a490c62243cde491c6e188902f79bc9164a14918890f248b370a85324105e6edc50a6926921cbcfa49166e188902f79bc9238dc3892072f3e923714262240c5e83248b3714248103d122cdc62b04c43e7a3c91b8923898890f439245964a12d921e6f2c8b3a54262243cde49166e304b63e7
  | 6, 13 => 0x9245a24dc671c490f3792459b8ce3f8d9e6f24913a54262243cde48e750a692439792459b8854115090f3750a4d248631121e6f166e188903217bc91b892389c0c448792459b8a13218c90f4592459b87f310f9e6f246e2fd426220bcde4916671fcec4879bc922cce3b15090f3792459d4dc58a69e49166e2c53e5b243d0649166e2c5344879bc59cea14d24c72f37923a97ea131109e6f248b2850c711cbcde49166e2c53441792459b862240cc5ef37922853492430e5e891660ac94262243cde2cdc629887c2a79bc922cdc3891c72f3e92459b89a388e5e6f2a6e28534921cbd02491674a84c4487a0c922cdc671c490f248b449b8a124081e6f1650a6926861cbcde48dc62afd0a487
  | 6, 14 => 0xa2c922cdc671c490f3792459d4a13c189e6edc62afd74621f3cde57166e16c903e79bc962cdc5099090f379245968a131121e6f248b370ea62243cde2cf36e1c4c44879bc5a0ce8629887cf3992459bca131121e6f167ea712662243c922cdc58a7ca84879bc59b8c12d9207cf3792459b8a1468e5e6f167e2d54262243d0649166e285344179bcaa2ce750a6872f4792459d0c5310f9e491689371629a243c922cdc311205e2e7a2c9142924318890f248b3718a8530121e6f248b3f5389a1cbcde491677338a24879bc59f8dc3898890f41923c9429c31121e8b248b3714248103cde48dc62afcc44179bc922cdc3f98882f37923ad426228921e6f2a8b28534861cbcde49165c274c4487
  | 6, 15 => 0x9bc922cb25896c90f4192459b85424105e83248b3718a5b1f3cde2d066e284c84879bc914262240c460f3795459b8a13f8e5e6f248b371428b1cbd1e49166e284c84879bc922cea6e338fef378b37182b12d921e83248b3719c7f243cfe48dc62afcc43e79bc91d0a13112052f4592459b8b14d121e6f248b3719c7f20bc922cdc62988c04179bc9142673318890f3792459b89d3f989e6f248b3a99c54213c922d126e285344179bc922cc6509888af3792459b8b142921e6f16823719c54243cde2d016e314c43e792459b8852a14c90f378b371a2a131121e49166e188c04817bcde491662a70c44479bc59b8d76715090f3792459b88524085e6f248b2c8b6481f3cde2cf35aa84c4487
  | 6, 16 => 0x9bc922cdd5099090f3796459b8a14d105e6f248b3b94277313d1e491662ac8c43e79245a24dc2a12082f3f92459d0a142921e6f246e314c43e14bc922d126e314b63e79bc922cdc3a92082f248b3713496388e5e6f248b3999c54243cde49166e284c84879bc922cdc2d92032f3792459429a1c8c1e6f248b3718e54243d062cdc60a84b64879bc91b8d25098890f3792401b8a12d921e4916509f4ec62243cde491673a84fe39792459b8ce3f9f490f4592459b8a14d105e6f1680ac94262243cde491674315428579245a24dc671fc90f248b371449f31121e7d248b3715a62243cde49166e338ea4879bc85b8c5609887cf378b39142622408de6f248b3a94285213cdd7eba59284c4487
  | 6, 17 => 0x9bc922cf15095c90f3793459c0a131121e6f247db718a621f3cde2cfc6e338a84879bc91b8bf2d9207cf3e92459b8b14d0e5e6f248b3718a5f1f3cde491662ac8c43e7a2c922cdc2a12082f37924598ea131109e6f246e188903117bd1649166e314b63e79bc9230dc5118890f248b44964a12d921e6f248b370a84220bc922cd066284c44879bc922ca14418886f378b370fe7b310f9e6f2b6e284c44814bcde4916741c4c44879bc922ce650a1490f4592459b8ce3f921c013792459b8480eb4fa49166e2c4b6487004de49166e1fc82d378b3711c7131121e6f168331564621f3cde48ef6e284b64879bc922cdc6d95082f378b371aea131105e83248b2c9425b243cde49166e268b63e7
  | 6, 18 => 0x9bc9244dc2a12082f3a92459bca131121e6f248b3419c54243cde4916591c4c44879bcaa2cdc311205ef438b30564a131121e6f248b370ea71243d0249166e15090417a0c91b8923898890f37923c9b8a12d921e87248b31564621f3cde491659284be4879bc59b8a14996c90f379238d42622408de6f167e3716262243d1e48dc50a69243979e491b8a55098890f378b3f1b8a142921e6f248b371343917bcde2cdc60a84be4879bc59d8a13114490f458b37182a12d921e6f2c8b370a84820bcde491659a84c44879bc91e4a14418890f4792459ceb131121e6f248b3a14248103c922ce750a7d343979ec922ce65098890f3792371248538921e49164b218e2622438026f248b370ea486
  | 6, 19 => 0x1379245a0ac62a121e6f2481b719c54243d1e48a149218c448792459b8c54fa147cf37923adb8ce2a121e6f248b371629a1f3cde491c73ac4c4487
  | 7, 0 => 0x9bc922cdc62988b63e89bc922d0259284c44889bc922cdc67150903689bc922cf450970901b8004de49166e188903b7004de49166f988900b79bc922cdc5098890228004de48a149218c44879bc922cdc58a70c44889bc922cdc50950900a89bc922cdc50a690c3989bc91d4dc5fa84c44889bc59b8a13f9ecc44889bc922cdc50988902489bc59b8a13d988a84889bc922ce850988a84889bc91b8ce62afcc44889bc922cdc50a1490258004de49166e284902079bc922cdc50a710a488004de491673a85343979bc922cdc50a20c4398004de491667150900079bc922cdc671fcc44889bc922cdc6a284c44889bc922ca143188901289bc922cdc629887c3989bc922cdc62a84c44489bc922cdc38988904289bc922cdc5ca84c44889bc5a04dc60a84c4488004de2ca149a18c4487
  | 7, 1 => 0x9bc922cdc509a8903989bc91b8c55fa84c43e89bc922cdc429c4c4488004de4916742850a4879bc922cdc50988903a89bc922cdc509fcc43e89bc91b89a491c4c4488004de49166e338e24879bc91b8a149218c4488004de49166e29c901979bc922cdc3898890168004de491650a14900079bc922cdc67150900389bc922ce76e285343989bc922cdc67150900089bc922cdc50a28903989bc922cdc50988901689bc922cdc50988883989bc922ce758988903989bc91c6dc50988902589bc922cdc50a6cc44889bc59b8c150988903989bc59b89a499c4c44889bc922cdc50988900689bc59b8a149a18c44889bc922cdc31150904189bc91f6dc62a84c4488004de49166e214900e79bc922cdc67285344189bc922cdc509889a4889bc922cdc62a84be4889bc922cdc50988900d8
  | 7, 2 => 0x9bc922ca350988901b89bc59f8dc50a68c44889bc922cdf50988900b89bc922ce86e2850a4889bc922cdc5096c902589bc922cfd4e188901b89bc922cdc50a70b64889bc922cdc5aa85346289bc922cb250988b64889bc922cdc50994c4488004de491675188840e79bc922cdc50a14900089bc922cdc50a14902c89bc922cdc62988a83e8004de49166e2c534487004de2cdc60a84c42579bc922cdd62a84c4488004de49166e284fe3979bc922cdc64988a84889bc922cdc629c4c44889bc922cdc62a14c44889bc91b8db5fa84c44889bc922cdc50988903f89bc91f6dc50988903989bc922ca14e188904489bc922cdc50a1490368004de49166e3147c1b79bc922cea50988842589bc922cb250988903989bc922cdc50988a04889bc922cdc67150900e89bc59b8c150988b6488
  | 7, 3 => 0x4de49166e3150a3e79bc922cdc50a6872258004de491659284901b79bc922cdc672850a4889bc922cdc67188902189bc922cf86e2850a4889bc922cdc50a71343989bc59e6dc50a68c44889bb718ac15fa84c44889bc922ce862988903e8004de2cdc53284901b7004de48f250a70c44879bc922cea6e338a84889bc922cdc38988903989bc59b8c150988a84889bc922cdc58988900e8004de48fb6e284c42579bc922ce750a68c44889bc91b8bf50988904289bc922cdc6715090418004de49166e16c900e79bc922cdc5b284c44889bc91b8bf50988901b8004de491659284c42579bc922cdc4e988a84889bc922cdc50a14900e89bc59b8ce50a69264889bc922cf462a84b84889bc922cdc55284c4488004de2cdc60a84901b79bc922cdc67150a24889bc922c9a431c4c4488
  | 7, 4 => 0x9bc91b8a149188902589bc922ce750950903989bc922cce50a690c4889bc922cdc50988900889bc91b8a14e248c44889bc922cdc50988902689bc922cea50988840e89bc922cea6e2850a488004de49166e1c4c42579bc91b8a1311207c2989bc91e4dc50988902589bc922cdc52284c44889bc922cdc50a1490418004de49166e094360e79bc91f6dc50988a84889bc922cdc50a68c44f89bc918abf59284c4488004de49166e150900379bc922cdc64285344889bc59b8a149988902589bc922cdc50988901f89bc59b8a14e24cc44889bc922cb250988a84889bc922d056e338a84889bc922cf450970903989bc922cdc50988901589bc922cdc56284c44889bc922ce15098890198004de48fb6e284901b7004de49166e28534417004de49165096c900079bc922cdc67284e2488
  | 7, 5 => 0x9bc922cd050a68c44889bc922cdc3f988a83e89bc922ce650988903689bc59b8c150988903e89bc922cdc3f9c4c44889bc922cdc38988a84889bc922cdc42988a84889bc922cdc50978903989bc59d8dc50988a84889bc9204dc5fa84c44889bc922cdc509e0c44889bc922cdc389b8c4488004de49166e338fe4879bc922cdc50a68723689bc922cdc50988901489bc922cdc5096c900e89bc91b8a752a84c4488004de2ca14998890007004de48dc49188900e7004de49167a284b82579bc922cea67284c44289bc91b8a13f9e4c44889bc91b8a13c988a8488004de2cfc50a70c44879bc5a08dc67284c44889bc922cdc4d1c4c43989bc922cdc6db38a84889bc59b8d767284c4488004de491650894360079bc922cfd62a70c4488004de491650a68720079bc922cdc5096c90008
  | 7, 6 => 0x9bc91b8a14918890008004de2cfc6e188900e79bc922cdc67314b64889bc922ce750988902589bc922cdc50988b24889bc91f6dc50988903e89bc91b8bf50988903989bc59b8c560988903e89bc922cdc50a68720e89bc922cb250988903e89bc59b8a149988900089bc922cdc50988984889bc922cdc58a68903989bc922cf450970a84889bc59b8a131120723289bc922ce850988903d89bc59f8dc5098890258004de49166e15090417004de49166e18890077004de49166e338901e79bc922cdc67150904289bc922cf46e314c43e8004de49166e314b63e79bc922cdc50988ac488004de2cf350a70c44879bc922cfd4e188903989bc922cdc67284b64889bc922ca143188902589bc922cdc5096c90058004de48a149188900079bc922cdc62a850a3e89bc922cdc50a6872008
  | 7, 7 => 0x9bc922cdc6da84c4418004de491651a84901b79bc91b8d650a68c44889bc922cea6e285343989bc922cdc38988903e89bc922cdc62aa4c44889bc91e4dc67284c4488004de49167ea70901b7004de491659284b6487004de48dc5fa84c4257004de49166e28472127004de2cf36e188900e79bc59b8ce50a4cc44889bc59b8db6ba84c44889bc922cdc50a1490428004de491673988900e79bc922cdc63a84c44889bc922cdc50988960989bc922cdc50988b04889bc922cdc6729cc44889bc91b8bf50988b64889bc922cc559188903e89bc91e4dc50988900e8004de49166e314c42c79bc922cfa6e285343989bc922cdc67285343989bc59e8dc60a84c4488004de2cdc60a84b6487004de49166e214e24879bc922cdc509dcc45489bc922cea6e284b64889bc59b8a149988900e8
  | 7, 8 => 0x9bc922cce50a18c44889bc922cdc69a84c44889bc922cf46e1c4c44889bc922ce050988901289bc922cdc50988844189bc922cdc50a14e24889bc922cdc509889c4889bc91f2dc50a68c44889bc922cdc51188901289bc59f8dc50988900e89bc922cdc50988901a89bc922cdc50988901389bc922cdc509207c2089bc922cdc67278c44889bc922cdc59284b64889bc91b8bf50988a84889bc922ca143188900e89bc922cfd6e314c43e8004de49166e1c4903979bc922cdc6da84b64889bc59d4dc50a4cc44889bc922cdc58aacc44889bc922ce750988903689bc922cdc50988901189bc922cdc67314a84889bc922cdc629887c3d89bc922cdc50a68900a89bc922cdc50a30c4488004de491672a84c4237004de2ce46e284c42579bc91b8ce50a48c44889bc922ce850a68c4488
  | 7, 9 => 0x9bc59b8a149988901b89bc91b8bf50988903e89bc59b8c150a68c44889bc91b8a145224c44889bc59b8a753284c44889bc922cdc50988902f89bc59b8d762a84c4488004de49166e214a84879bc922cdc50a6884398004de49166e338a82579bc922cdc50a14903989bc922cdc50a68721b89bc91b8a14d248903989bc922cdc672e0c44889bc922cdc509b0c44889bc922cdc50988900f89bc922cdc3116c903e89bc922cdc62a68c43e89bc59b8db50a4cc44889bc59b8a131120582a89bc922ce767284c44889bc922cdc62ac4c44889bc59e6dc50988900e89bc922cf45aa84c44889bc922ca131120723089bc922cdc6da85343989bc59f8dc67284c44889bc922cdc62a850a4889bc922cdc5096c901b89bc59fadc60a84c44889bc922ce750988900e89bc922cdc6715090398
  | 7, 10 => 0x9bc922cdc67150901e89bc922cdc50988900c89bc922cfd5aa84c44889bc922cea50988843989bc922cf16e284b64889bc922cdc509fcc4368004de491674188900e79bc91f6dc50a68c44889bc922d026e284b64889bc922cdb50a18c4488004de49166e2850a2579bc922cb250a68c44889bc922cfd6e1c4c44889bc922cdc50a04903e89bc922ca13f9d8c44889bc922ca13b188a84889bc922cdc3f988903e89bc922cdc671fca84889bc91b8a149188901b89bc922cdc50988900289bc922cdc509a8900a89bc922cdc50990c44889bc922cdc54284c4488004de48dc491c4c44879bc91e4dc50988901b89bc922cdc62a84c44189bc922cdc51268c4488004de48dc33988900e79bc59b8a149988904289bc922cdc54988a84889bc922cea62a84c44289bc922cdc50988a4488
  | 7, 11 => 0x9bc922cea6e284fe6289bc922ca14e188904389bc91b8d667284c44889bc922cdc54988902189bc922cea50988a84289bc59b8c150a70c4488004de48fb50a70c44879bc922cdc50988900489bc922ce650988903989bc59b8a134188900e89bc922d0563284c4488004de49166e284901a79bc922cdc58988903789bc922ca131120683089bc922ca135198c44889bc91b8c550a48c44889bc59429a49a18c44889bc922ce850988902c89bc922ce750988901b89bc922cdc62a70c43e89bc9206dc67284c44889bc91b8a133988900e89bc922cdc50a1490148004de49166f188900e79bc922cdc50a14a84889bc922ca143188901b89bc922cee50988a24889bc922cdc5098890388004de48e36e284c42579bc922cd067284c44889bc922cea5c284c44889bc91e8dc5fa84c4488
  | 7, 12 => 0x9bc922ce862a84c43e89bc922cdc50988901089bc922cdc5098890188004de48dc50a48901b79bc922cdc629887c0589bc59b8b85ba84c44889bc922cf46e2c4c44889bc922cdc4e1c4c4488004de49166e284c84879bc922ce650988a84889bc922cdc509acc44889bc922cf46e2850a4889bc59f8dc50988903989bc59b8a14d24cc43989bc922cdc50a6890418004de48fb6e188900e79bc922cdc67170a84889bc922cdc6731534488004de491659188900e79bc922cdc629887c2c89bc922cdc65284c44889bc91b8a131120582989bc922cdc429c4903e89bc922cf46e338a84889bc922cdc50988721789bc922cdb68284c44889bc922cdc311207c2189bc922cde50988900e8004de2cdc60988900e79bc922cdc50988944889bc91fadc5fa84c44889bc922cdc67a84c4488
  | 7, 13 => 0x9bc922ce750988903e89bc922cdc2a1207c3989bc922cf467284b84889bc922ce550988902389bc59c8dc50988902589bc5a02dc62a84c44889bc922ce850a14c44889bc922cdc58a85343989bc91b8bf50a70c44889bc922cdc62ac4b64889bb71429a49238c44889bc922cdc50988900189bc922cdc42950903e89bc922cdc67284c44589bc59f8dc50988a8488004de491662ac8c43e7004de49166e284901c79bc922cdc6296c903e8004de491673a84c42579bc922ce950988904189bc922ca14d218c4398004de2cdc62b04c43e79bc922cdc50a68ba4889bc59b8c15098890058004de2cfc6e284c4257004de49162406c1c0079bc922cf450970902589bc59e6dc50988903989bc91b8db6b284c44889bc922cdc50988924889bc922ce967284c44889bc922cdc31120682f8
  | 7, 14 => 0x9bc922cdc50988902789bc922cdc67318a84889bc922cdc67150902589bc922cdc50988903589bc91b8a149188901289bc922cee6e338a84889bc91d6dc50988a84889bc922ca13117490428004de48dc50a6924397
  | 8, 0 => 0x4de49166e188903e0744de49166e31564a13112266f248b3f5b8a14d1889133792459b8a131150900e9004de49167a28538622444de49166e36d8aa1311224013792459b8a138988910009bc922cdc50a14c4488004de48dc50a6924622440026f248b3719ca13109626f248b3714262240f84b2009bc922cdc50920360e89bc922cdc50a70c4481f4cde49166e284c4542400266f248b395b8a1311204b33792459d4dc50988903999bc922cdc50a68c4480948026f248b3716aa13112200137924598ab2509889113792459b8a95098890259004de49166e284901b0040026f248b37142621283a26f248b37142622a1206d2009bc922cdc311201c0b89bc922cdc5098890420dccde49166e284c4480d85e4013792459b8ce31150910009bc922ca13115090008004de49166e284c4250044de49166e3394262240e6400009bc922cf45097090e009bc59b8c560a84c4488
  | 8, 1 => 0x9bc922cf46e284c4480748026f248b371427f311220013792459b8a1311084b1379245a04dc62a84c4489004de49166e28534621cc0026f248b3f5429c311220013792459b8622e1201d13792459b8a131120843999bc922ce86e284c4481f4cde49166e284c4481c86e66f248b3714262240f80133792459b8a1311207c2c99bc922cdc50988b84812ccde49167537142622a1224013792459e8dc311201d13792459b8a13113c901b99bc922cdc50988903e1b48026f248b3a9b8a12406e26f248b37142622a1449133792459b8c550988904299bc922cf46e284c44812ccde49166e284c4480702e4013792459d0a1311207d13792459b8c550988901b9004de49166e284c44f2440000137923717ea131121e6f248b371426224094432009bc922ca1311207c0089bc922cdc67284c4542448026f248b3a9b8a1310960013792459b8a136988910009bc922cdc67284901b8
  | 8, 2 => 0x4de49166e284c4480cc4de49166e2853462240024013792459b8c850988910009bc922cdc5098890218004de49166e314c4481f40026f248b371424f2406e0013792459b8a1310e44b000004de491675284c44279bc922cdc62a84c454244cde49166e284c4481f06e66f248b3f5b8a1311201d2009bc922ca14d18890008004de49166e284c4481a40026f248b371426d310960013792459b89a311201d0009bc922cdc62a84c4258004de49166e188900e0544de49166e284c4481288e66f248b371429a311204b33792459b8ce50988b84899bc922cdc50a713462244cde49166e31542622d922400009bc922cdc50a1490f3792459b8a131170900e9004de49166e284c4480f44de49166e284c4542410a66f248b3d1b8ce509889133792459b8c55098890399004de49167eb70c4480740026f248b37142482106e0013792459b8a12406c2f000004de49166e338a8487
  | 8, 3 => 0x26f167e37142622438026f248b3714ea13112226f248b3714262240940133792459b8a131150901e9000026f248b2850c62243800013792458c44807001c013792459b8c55096c910009bc922cdc31150903e89bc922cdc50988903e1cccde49166e284fe622a1224013792459426224094010009bc922cdc50950901b89bc922cea6e28534622448026f248b3716262240e6000009bc91e4dc5098890e009bc922cdc311204a0e8004de49166e284c4480940026f248b37138622403a0013792459b86a311201d0009bc922cdc50988a8258000026f166e2852662243cde49166e3154262240fa66f248b37142622e1203733792459b8a13112072379000026f248b37142250dbcde49166e339429a31122400009bc922cdc50a6872f3792459b8a142988903e9004de49166e284c4482244de49166e284c454240e666f248b37142622403815200004de49166e284b6487
  | 8, 4 => 0x9bc922cdc67284c44820ccde49166e284c4482109666f248b3a9b8a1311201d33792459c4dc50988901b99bc922cdc67284c448074cde49166e284c45c2a12266f248b3718aa14d1889133792459b8ce50988900399bc922cdc67284c4480048026f248b37170a13112226f248b3f5b8a131120732009bc922cdc67285344889bc922cf46e284c454244cde49166e284c448070024013792459b8a1311704b0009bc922cce5098890008004de49166fb70c4480744de49167537142622409666f248b3f5b8c550988912009bc922cf46e284c4258004de491650988900e0040026f248b3714262128860013792459b8a14f1889113792459b8a14d188901b99bc922cdc673194262244cde49166e3394262240964013792459b8a1240f837000004de491673a84c44879bc922cf46e284c4481cccde49166e284c4481283a66f248b371426a311201d2009bc922ce56e284c4258
  | 8, 5 => 0x26f248b370901b073800013792459426212801e6f248b37142622a1204b33792459dcdc50988a8489004de49166e284c45d2440026f248b371b6a1311220013792459b8a1311208313792459b8ce5098890429004de491675284c4482140026f248b37142622402626f248b37142622406c1d33792459b8db67284c44899bc922cdc62a8538622448026f248b371429a2406e0013792459b8a131120071379245a0adc67284c4489004de49166e284c42511c4de49166e284c45c240fa4013792459b8a1311206d13792459d4dc67284c4489
  | 9, 0 => 0x9bc922cdc50988904289bc922cea6e284c44889bc922cdc67284c44889bc922cdc50988900e89bc922cdc5098890008004de491650988900079bc922cdc50988902589bc922cdc50988b84889bc922cf46e284c44889bc922cdc50988a8488004de49166e284901b7004de49166e284c42579bc922cdc50988903989bc922cdc62a84c4488
  | 10, 0 => 0x4de49166e284c4487
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xab4490c4aa16aa6da6ead895a6cd20e887c9a2b484dcf5536954115e6887e2725c9178f953478a744ccfa8264904e32d4735bdf83bcf00452f0c67e028b2b64e1b4f816217c3329a0e8ce8fd0bbf74f60761c4d506c28ab9
  | 4, 0 => 0x660d48036368bb27618496f46114f493601403425d68c9ec5b80f6065b05e7b757ad363f577177f656a0ed29525ac8fa510f22dd50fd42da50eca01050a631874adc0ddc4a9cd2f649f32e7248202ac646db338545dcf21345529c713e1975773990ca7138ca47fe37425e5a330dffe432ceaee832b29a7c30ab5479306a9d652fb7d2a72c94da0f28faa29428f89b43285c5460272251f12708465b2622120024eb07f023ecc67e23e8bc141db5faba1d3bb7901c98b3d11c380a2f1be54b6d19608bbe15cf9850155232c5153d8bc7111dd44f0fbb6e530a372ed809a23f9b08c2aa500591337d055409650507e9da03b9f9c901269f07011ac50c003618b1
  | 4, 1 => 0xe74f17a0e57935b9e3bc4938e01b1d22db104a91d7c9fe30d2fd1aa2c43178fdc0966430bb261102b9d3db25b533683eb4e20ca4b2960c09b11ebd3caf1b0e28aea3bf45aaf8a940aa6196a2aa44ed17a733f743a676befaa16c71099e2209409935e56d9935b7b19786a8b294d0c88c93ea02ea92168d268c263e2c8a62fdfc89c56e3489087dab88a8c5e187399ecb82a859bb811eae2c7eb5aca072ed6e6f72e09cf772cfe068711d6c1f70e605fc6fee942a6b9398b76a72ad5567abba3d
  | 5, 0 => 0x202ae1e61ffe817c1f18b4831edc3ede1eb0f9261e64a1f11e3842dc1d3ce35b1be0e6ad1acfa5cc1aa1e80b19ae0fea19accbc3190a29d01890fac6188a168217fccd1c17c09bcd162b799a153524541412a95d131d972d124d7a7e1203ee5312027ca4119ff9631148c85011186ea010cf5bca0f8645730f7ca9bb0edd8d870ea98fe10d1163c00ce06e9a0cc085770ca9df8c0b41038b0aa838a209b1e7bb097f91bd0947452c091fd9f3089e21a3081907ce0799f73007979472067d6dc0062f5e7605c23570056bd2be053ad18f04dd60fe04a02e52032f00b602d6e117029a1fbb0269657e021c69260195c23e01826c140160e1f700c4631e003207fd
  | 5, 1 => 0x47dc2c8a476ed73d4684d1974586c0824586902544ca184141b950464142d36440e5d95b4021d25f3fb4ae2e3f77aafc3e9c20ee3d80c1453ca7147c3bcee9673b5443ff3b2f0fbb3aecfa923ac070a039d1475b38f31c0f38490db037fbe85936ebfc6c36cf27ee35ddcc6d3590a5d434a3186734803aff33f81587330d201b32f9d41532f215c932c08ecf32b79df6326bbae631e6384c31ae035030c2b4df2faa71bf2e71404c2dda80c72daabde72d4bc0e32cc39d302c79cec02c45a3202abc01292aad2b1d2933455d2909276d25deb6032511934c24eb6aeb24d1721c245f405c231048a422e8acf922b66c5821f40e8e219c9b4c21519d8720decc3c
  | 5, 2 => 0x81edaa8e806ded827cb534ea7abbf85e79e5c798797fbaec77e7743b7768a24476ed945276ced01975fb026073cbe03472c2242272970c81726742a471e487f671a7ec13718b3ccb7091aa947025eed76f6ac3636f50fa2b6b72382e6a2afbed6916cbef66e4a4a164d34713644c0e5b64181bfa6307282f61ae5f2160fe5c6b60787918600a50715fa1ad895eda684a5eaf9fc95c8277315c64892b5b2a94185aeda6a15aba496c59f486c459f00e7157ee8ce7579e4fa453281baa53187f25524958e75204670c5146d82e4ee206ad4de5a46c4dba7e5b4db63e2c4d2d760c4c5e2c3a4c5312e84bb344ef496e9788495e3fe0489dd808481eb47247ecc5a3
  | 5, 3 => 0xac98d80bac43d23faaa24752a9c74c7aa8dce1f3a8825ce0a842f304a772603da74ff620a5621c02a3b088a2a3a20017a3a1b7fda3446b6da2cb5d7da2b877d3a28b01dca284419da1c507a3a14b007fa11a00c69fc1ae589f6f2d3f9f21414b9e7a8a6a9da9214e9ca62ccb9b574df59b2237049acfe37999764e769950e78098158b42980e1f2e978ca0b797708f6697096e84960641c9947a669e94765b7f9302983b9200a2ca9194e8619076e7a4902bbbc38f933b568f83cf228f44cd698e1239a18dd1520b8c0c76fc8b2351558a508e028a46d61f8a09a3738a0130b089f83c4889e4bd5b88f2ed5288c2a33c884b2c1187a7cad685ca47e082179d63
  | 5, 4 => 0xfe99eb30fcfed7f0f37c5463f3794f36f1eec7c6ea80d0f2e6b9bbfeddbe388ddb6194f3d7f3a5a2d7bf11dbd42fd5b0d30c9242d290f5d7cfe8eae3cd9100decc272f46cbdeb6becb9541dcca21a3f9c1a319a0c1546e8cc146287ec0ce1fc2c019fca4bfa9a604bf6496e1bf00262bbed2a977be9576cbbe899f64bc4857bbbb4e3601bafc5625bacfaf14b95b7070b951faaeb923ebccb859bbaeb6429f8eb5e0e000b5477894b40d3d4db1c706ffb0e1b177b076a517b0732107af4a0062aed85375aecd66b7aeb3837caeac7b77ae3843e6acf5ab47acbc2231
  | 6, 0 => 0xf687b6f0f6052240f46f33c0e604fd20deab8cb0dda062f0dcf9ba50db4136f0d8bf13d0d81e0710d44874e0d06b94a0cfdb28b0ce06e9a0bf8c3750bc31cca0b6365000b3135d00aec2e4e0a8139490a4c9eb909bc9c3e098704500895915b086771090851575807af4f4a071b9cac06fcd75a06c8b30b0694edd60662c1610635360c061ceb1e05dad1fa05b40bc005b0c56c057f5b56054228aa053e8cad0530c17f04f7a88b04ddaac804b17fe60451b84e042b7289042a89c40419801d03d94d4b03c3fc6b038e258703782c080338cbf803084bc602ef2e2002dc739902543f810207123301a462fa013a1a0f011613cb00cdcd06008799d3005d70c0
  | 6, 1 => 0x24ead637246e69d1242c9d4623eb50b623b605da23564e102317a3f322d38b9a22acc8c4229ce87b225609e422200173211462dd20b3bfe92031ac2b20270cf41f4a58161f1eb5591ec0c1501eabdb2d1e74de8c1e730dcd1e54d9381db395131d474a631cdf80151c7488231c5d2b1b1bf0848c1bc3af181ae1908f1ad485d31aca0afb1a9692b51a052ecb19cbc9891960acac1937e0ae1900f4e218ff26d1186f077817f7f67a17e0a3be1777821e16c2559816c227dc168b29b315eecdeb15a656df15a3d01115541c331535245415038238148aca5b145b305513d112ed13ad10f0136ef95e130c447f12f37858122bc66f1176dd2d0fdc3eaa0f9f0bfe
  | 6, 2 => 0x34b6b77134504b4e33c78e2c32bee9b732997b1231f46a5331f22f2a3145580f30227c342ff5e9432fd07ed92fc391ce2f9c89ee2f6fcd7c2f5f95cf2ecdc02a2eab44152ea9e7ad2e995f382e3e68e82e2f01442db182cf2d9cdc002d1ee20c2d01a7af2cff8c362c79cec02c6b5b302c6201b72c50618c2be8892a2bcc8b672bbe0bee2ba746d02b9c0db52b71df002b6e43032b1ecec82a5b28df29e42f7f29bf82e529add79e298e146e2956c70328d0b5d9287215b5285d2e822849bee827d2746727d15d4227982cf1273a2ccb271b17c22719f4fb26f7d53e26e546ee26b26cf2266971592649a07026034fbb25d9f9fb257a4231255ccd15253b9814
  | 6, 3 => 0x432b6db642ee3b0a4299bcda428582004281418c425efa2a4205499741651e0e41157a4f408ffe6a4043a673401fb5d33fd921543f938eb73f8c2b4f3ee106a83ee0c4ed3ed7da2a3eae3f213e889d073dc712553d76785a3d729ac83d003fcb3cd38be73c9c43cc3c73222f3c6c74c43c661b613c6091ee3c06a4f93b9d3bc63b6560923b1602763affd0f73aee30cc3aa8be763a9fb2983a9d1c183a671f203a60a71b3a166ddf3a0b2eae39cdfc0239c64e5939a2b893399732d93973f05538a3a3cf38446bd438196e1f381484e337f603ad376bb76036efb4aa36edd87836bcb4de369427e5364958aa3620f50035dabe5435725c9b3550ab2834c9db64
  | 6, 4 => 0x54f2cd6a54e2f0c354bc51bc53b9897653547e6752b3a3b4529bc718525cf66c525c349151dc974c5179f13b512591ba50ae91755083cfab503f03f0500b23134ff427054f1932fe4ee8bfb24e6d13324e2085064e061a424df47a174db2151b4d68b5b54d0ec5f64ca591fc4c90133b4c637f7a4c37634c4c16a2b64bf762c64b36bc884b102aaa4b04b0694a909ffa49f6e97149ba90be49a9215749a727b248f76a84489d10174848d9f5483baff547e7b61a47d2f55047d1545947b66d5947708e79476ed73d471d1c6c47025e1246e4f60746dc45e54643a94345f05a9845c6598b45af8d95459fc45d45878f91447f4d91440f0dd743950bf8435486b1
  | 6, 5 => 0x67779b7c67592c9b66f06a5a665ba70765ed253465930349657fbf3a65782e4e651d1bfe6516f4b4650f1cb564d9118364b18cf56463ee3d6461270c6436d7f06403330363bfbf1a6327342f63078a5462f0162562ea7eff628fd0fd61f2413561f005a86147dcb6612d78136103de2c607e05246051b060603b627b60347b685ffdb2585feb35b85f8ae10d5f60ce9a5f1e15eb5e51ec065e1bb6e65df6bd8a5dded5125db2e7a35ce8565a5c864f945c85bd6f5c77c2bf5b41b8c45adf838c5acf91b35a32887059a5d3025968021958f6bdc458bf09f55878d9775867e2065855d53557a2c54f56681c87565acffc55f3482455eab3ee5591bc3c55342d9a
  | 6, 6 => 0x85045c1584fc2e8684d4389084ada346842ac50381d9076c81c38a9e815db0bb810b612880ed05f7802e2d008015e6357fd8b3897fd8910a7fd6dc587ee780b67eb4c47d7e9d767a7e6dd01d7e41ab9d7df5c4e57c60c4837b13c3d07b05f7c07a9bf2b679d821a6799507fe7958dc6c76fdb13776c64ae07667e5ba758e399a7436699573f936e973efd3fe71f1437671eb99b4716508ee7150dde37117cfb770890507703e072d702dd3207000c53e6fe680746fdaa2dd6e585b3e6d75e1f46d27e3b56ba04c546b9a45196b3c6eeb6ad1f04c6a436027699340ba69187aca68ff9ce368f1585d68bfa0026897a8b968282b5467df5a2e67d6b2af679f3eba
  | 6, 7 => 0xa894d054a8750f14a6ebf218a6a7659da657b98ea4c85283a40e429da17936a9a1150076a0401a9aa023f022a0216bec9fe934899f82d64d9f7e1b099efb0f219ef400e69ddb184b9db031d79d1b93569cfde8939c502e989c1e497a9c0b10089b4e5c069acdc2739ab4fa249a89d34099e97e5d9971eca998fbfb2998beca7b979906ce966675c696396c78963772e295b6926794b0a0f293ff4b4593eef2d893d8736e932f863891504c8790a8df1290a7456f8fc482398f9c47258f14e8788eb68bc18eaa447a8cee2b948c3c59a68c359ab08bf4c5d68bd8099e8b717f818acc6f828a733f38895af599889482e5873cb2e0872501208669acfe858fc21b
  | 6, 8 => 0xcc1160c4cc0cc5d1cbfb0871cbf6e3eacb35ae12cb182594caaa8424c9e8f972c91064abc7c11f9fc79d3f08c78747afc77f94f8c76eb80dc6f1b0e2c67f5c05c6304547c5ad1b94c597a264c4141845c1890705c0bf45b9c04c1fb3bf98901fbf6496e1bd1c2910bc4b6990bc40741cbaf76e57ba2c75a5b9680d2fb8a6daaab8167cc9b756f399b73390bdb71d3a9cb67bb9f2b679fa3bb5e00f94b4f29cf6b4cf050cb47407d2b44c5908b444f57fb4180be9b3caef96b33415e8b1135775b0f91509b0f014f1b0564ffeafe0edcbafb8c036afb03e0fae872b1fae35f6f2ae2a9b00adec24f5ad3bae9eac40b36eab4df472ab4308ceaaecdfd4a8b5878f
  | 6, 9 => 0xfe73cd7df698852cf347b239f305bb1cf1e6744cf1cfd513edcebf2aedb4a016ed9df143ecc3c202ec870e67ea8a7f3de80e7fd8e6b5ffbfe23943f2e07abe34df2c6d4ddde71a7bdd269f3bdc55361fdc1a8ed2dc0c7370db01eb87da5fb3fcd93391e7d5107510d4d1e981d1b1af03d1aead0cd0b71a35cfac5d69cf297fc1ce89b305ce176f39cd82d387cd67a518ccce9fd0ccb9ce84cc272f46
  | 7, 0 => 0x1348eb47133de99312e846a9127b3aaa123b3b9911e6198e11b739e31176dd2d110559af11049d23104452cf0fd0a5100e03822b0de116c00d85dfb30d65140a0cd0bf8e0cbeb80a0c7e686a0c695fd50c1139b30be7bbfb0bbe5b1a0bb2e9f30b0c7ae60ac657090aa71d4209c3a8cf09a79896098c9b0c095698f509560288093d3a0d08d4f3620885d2af0766d1f2071cd20a06fc50bf06a5a7640613710f05f51d7205d16000059437fd058be942045930650450dd2d041bfdb9041861bc03cd081c03c987920338cbf8031c3be902ef2e2002e0ba900293f713027538170253a544020bae4a01c0569e0117549800ffc1b100a225d600803da8001a9246
  | 7, 1 => 0x287215b5283c256027c40c0c27b61b9127b0bb2b27ab1378278ed9b7273eaf5025cba4d5253cda252511f6d224ec6b2e249ea49f245e6b932436a22423b7c790238ba37923652a6523177abc2307bf3222b6b1282270012021d5daf42179947a2164bc7420dee607208c3002205fb82a1fafd28b1f6f56521f2e66891e8bdee31e3a80141e1c2bfa1e178df71d6d234a1cbc8feb1c13630f1c0f44421bf3ae2b1bb955241b722ad31b393b941ac28db01a864d9f1a0f3cc71960acac1924dec01914fc2a1900f4e218c9d48c18b7082117db094d171d383116a6bbfa164e80b415ea543015c280ac1547f0f5153f1a57143c71b513cbdd4713a2380a13649f6a
  | 7, 2 => 0x3ee90a123e42b90e3dd43aa23cf4c4a83cea84683cad51bc3bd152e83b927b5e3b4cf73e3b0ea64b3ae07a083aa231613a9d1c183a351e7a3a3163f339d1ee6039c85b6d39bb85c739a7684f39443e61392bae5638e503bd38a7d11137e698213799c5f9375ae477362ff38e3564fadc350c99a4350c4947344342de33b5960933ad4712336a91f43359b3cb332c539b32fffb6932ed022c325478cc31db529c319b8e5831409084308b9f7730570fee30446d2f2eff9d632e9d66dd2e4bc83a2e205a8f2de9fe032dd348c72db468492d8519242d071ca02c8b57de2c50f7382c071b9c2c04fb872b12df282a3a906829d61b0b298e146e28c3ad6928921a65
  | 7, 3 => 0x5672ead6566264155650ba99564df06a556b744054ac2bc254783376543b471053e1392553b34763530297df52a270fd51a0fc48511b80d64f66e4164ec8ec124eaf92674ea7f8da4e6256ed4e5293eb4df3080d4dafd0474da0fdec4d4b17094caf83244c28b95f4bd683444b8c836b4b102aaa4af077c54ace5af54ac9c6be4aa64d30497feda7490f79cf48cecad54880fcc1475b89614676249e455b1a8d455183d545497a6244ad6e6744a5626c4489a33b445601c543eb415443ba5cba4385cc6a42ee3b0a424b72b842390775422a361941af1de741651e0e415ad3ad41091b7740b3acb940a923ea4081ec12400b911b3fb464903f8d52ed3f352b7e
  | 7, 4 => 0x7810250577832d4b778215257749890075f3d12475de5ed474cd09d173f936e973d981e472c602c072c58df87297e21c719481327154f3b27054cce26e40bd866d827dc56d5aafc86d5782426d1a2faa6cbb5ed469f70c0f69bdae35691d0a7f68a692b167df3f5967726069671e2a8667184ca767151b2b65e4294a6588dffb646e8011645dfdf3644d32dc63e121ac626d2d61622b67e261c75d4c6173ff88610f31ef609b2adf5fd523fc5f756e6e5f6ecb345f1777115ed321c55ec50ac75d974a875cedb5ce5c864f945c5fa9e45bc633535b9f5b605ac7c3ef5a6e9e2159e17c8959b137c5591cd301588f6a64583aa1e657cb02fc5799db115763d4bd
  | 7, 5 => 0x9feed5859fba07899fa6ef089e1b2b1d9c8a06e69c3e69ec9bb346059b29825a9ad747ee9a03af5799ef49fc97fd07fd979a17989786fdd3973cee269701ea0696dde1ff938a3b3a932a87919217048f921401ab90f172158c0c19998bfdf4d58b1474218adda8ce8a4b54908943616d88a28900883f3e8187a37f558664ebe785b0e42d84dee9d5845ba266843b20bd83ee021c83d6039582c7966a81e8d9de805117fe8025060b8002b0bd7fd6cadf7f8bcac37f7a010d7eefbb447eb288987e91b32b7e14f8d07e0903ce7dda26a77c8fb23c7c1d117e7bafe2927af3ea2a7ae75c337a2473d17a1bcf4779d634dd7951c4cd78a2755d7893bd4b7811327f
  | 7, 6 => 0xe8d7d9e8e1a55b0fe0f7a935dc0178bbdb91d9d1dab724d9da5356a9d7de099ed6ccd28fd4c4ca0ed22a5aaed1191778d02f3625cadb124ecad0b8f9c9e8f972c8e3bb46c52bf4e3c507f400c2b5a94ac27a6b5cc19443b8c18e2560c03ab6c5bfbef595becd91b6bd0b1536bba45626bb5d7502bac4a592ba2757acb8cc834db8914088b6f161a3b63e1031b630e7cfb6135168b5b33262b58d36cab4b51984b444f57fb3262e17b2f6f34ab2b45541b281d2d0aface793ad54eb43ad4c9b8bad2e737dad2cef8aab3a8c8ca9811645a9076dbca7f4477ea74629e6a577a744a4bdf210a3f5c47ba3cd363fa319320da2e5d6d2a246836fa1a383cea02cfc65
  | 7, 7 => 0xfa2b28f3f78e2c79f68cd995f598b56cf537094af50cc7bcf0c0495bef7b55b3edcdaa5d
  | 8, 0 => 0x3a1bee393976f12735f247c43504ed1c33e751362ca5f3622ab77d3a28b524ff27c86ce027738537251dd74624e1973524bd5bfd237879ae2300b10121d7fc3b201dca421eb12ddc1e083b981d0dc18d1d068fc41cd92ebb1cd684401bcc21c51b4f4f561b4d2e0f1adf64641a2beea6195342a31866b64a17004fd6148bf6d1141ef2651386f6e312db873b127c0d1911675b7b11137f021050b23c0f74b3680e43a6a20e417f3f0e24d1280db4c1470d77857f0c5fb4c20c5049be0b2993850a3be3dd08f7354708950e430872c606079868f0076a49b5075fa7be05bdf1830414db5503e47f3b0238056b016dcc22014df15e01045c7a00de250d00405889
  | 8, 1 => 0x8758dc4185544cfb8514c833848ab93c8454fbe9801d00d0801132df7e54807f7d20d78e7ceecddf7a22df9377ea4f6176c3ecaf759e6f81745eaf4e7415e35273789424736897a9721f221d719fd7cf718778207179741c6f1918b96e0f76f86cd88bfd6c9eb5a46c0f35376baab2a4655c98506462b50a6373ede5608f9fc260658b225fab27c35ee8150d5eb2743b5a5e36e459ffe03c5950f1a659122a2e58bb519858808de4555a862054b93f234fcb43744f66692a4eac42e24da98e344c58b0ad48bed9b248b221a548a9effc4804d5fc47e94ede479c976941d2ba724112dc8441040b2840f323c3406c6b6f3e3f48e83c3cbf563c0c633c3a5fe96c
  | 8, 2 => 0xf699840ff65c08bef566aea4f3e69ccbf2a2f1a6f191ebe5de69b789dda5b298dcd90103daad9165d58cdd46d1ab700dd0c31960cb35c262c9657a82c7cc73b7c4f802ddc4c66b10c3e7cb06c01a211ebe833bb1b9b91e99b942eb94af74ec45af1db489ac08488cac06c499a97efeaaa9015c32a856acc2a7412e11a4c699a5a4517c53a22a26a8a0f685289e0f73929d5b89a39c2d8d1f9b99ca9f993fb8ef97383e0897188d8f96193021930dde619309a8f89208561490a871e58ca1daac8c02962a8b31208a893a5f55888972e9
  | 9, 0 => 0xfd8c2e70e0009cf6d5db65ebcf043061c8e7d80abdf5ef6ab1eed1ec68906bd460d99f9b3939be7b347272a92e27fb1720ead852154374e0
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x8d57f3dd
  | 5, 0 => 0xd7b672f6c359e258a74ab2479e75ba929deb22de
  | 6, 0 => 0x1093a9371068a043101c598a100df4c8100237570fa1ef290eec97f90e1560f90daf30790da66f900da025c30d57725c0cda88fa0b9cc0de0b97f49c0b5a09570b3ea8370b337e3b0b32f846097f2bd10967031e091b2fd20917516708feb7de088471fa0813ea8907f8529407789b0d07718ca0076d1cd20712379806c123d606ad0a8a06804fb50617c746060caa9605cf968e05aec25305a49cc60591c45e048e99b50485d340047eaa3a0478a4360449204803e1cf1f03c17fd2038ace32035241640347b48a033c82df031e676302f1c9740293b8a6027a3d880264d99c023b2f1201fc68160129744500de250d004f30ec003cce7400260cef00082d05
  | 6, 1 => 0x1fd193b71fcf6fe31f64e9a81f37c6b91f2a3fa31f16ffd11f0e79bd1e59d8bd1e38d52a1df1b54c1db3c5371daf135d1dab55c01d95d0fd1d561e981d34b7681d0cb1ab1cfc82d81cb4882b1c97244b1c8519761b7f167a1b4fb4be1b4f4dec1b4d2e0f19eb0a1019b24ede193d3eed18a9b43f185d6edf182d29471806b0d917feb63b17b1d32f178f16b0174e0e721714d9091713d2e216cb2b0916207f11162028d215ebf66715bf59f9158637b1155a5da3148e0b2e1427a7ec13cabc4213c37898139d78a8138c5fda137e914f1336fb67132e3c7413222d37130f83e91283594a127aaf42127468531239d4bd1220ac58119b8ff910e8893310d24c40
  | 6, 2 => 0x3107e8d430a09a3d309ebd412fe4ff692f91513e2f4b4f182e9bcd282e3609912e329ae62dc8bf632dc4aff82dac60892d0c1de02cf9b2252ce537032cc60aee2cc512ab2c3afe4b2b90aa952b7d87112b579bd22b1baea52afe50902afd8a742aecfa882a5d79fa2a44112e2a1e2e3f29e156ab299811b0295f38cb28c4c3952853bb7a28341da028334a2a2799ee67275b588026f6d5f7269b09bb2678a1ee26087af125a3133424a532e124199a2623dde46d23d9b43b23d69e8023c6a41c23a60b84239fd009239d4a9b2399057f23782fe6234401d1233b19cd22a66fa4220403792169453820e15671208a9a21207e51fd2027164b1fe00f581fd816dd
  | 6, 3 => 0x479c9769463b5f9046365a6b45cf6467457394b0450bd1a044c11da844b5429a44a653f544075a2d4377c9f74356356142cbdae842a2532c426c478e42013caa41c92b6a3ff452ec3f8eb0c83f3d528f3f143be33ddb6b3e3c5063d33c0c6ace3c01a5943b8d62953b53013d3b3aabe03b028a0e3a5fe96c3a4b1fc43a217e6639a6cfbb39a21441399536ae3944d2de393824c638b3d4943838381c38372ca0382b74b1381b334437f4ee0e3754f07b36b6486636723e7136441815361965b23607ba5935f7e03035bfc51f35a381bb356ccbbd3521c2a035117ced34d69c64347a1f283450b3c8342f29ac33a53f5233a2b7a632069c8231e595a3311f3a9b
  | 6, 4 => 0x5fae7c3a5f94d60e5f5b92f75ed83f005e5c49f05e26f7405e15d6da5e11495c5d62ad6f5c9c46535b4128da5b087d4c5af048ee5a7bf5845a7be1c65a1c9325597bba9d596bbabf59514cdb59493a3259122a2e58422dda580e487c57ed0e7857e6698f574af37957362b5355c8e5f155892436554aea0455142cef53c6c202535d295c52b042ad52a8820151f1f09751f18bbd51c3dfa5518a4b6f511cb0de50a98f03504dc29c503c6fac4f25b10a4edf5d284e3b43cb4e065dfa4df990ba4de40f994dd7a32b4c67e2a54be331724b76f1d64ab247674ab0d3b449dc962a499f3b4a493c555948b9477448a7726e48a30ea447d77ef247b3b15b479dddb7
  | 6, 5 => 0x776bcbda77392374770a626a765b8b667617f21575d9e37d75d4e344753ab84474dad8c7748dc0cb745eaf4e73d870a973a518607278fbc8719a62707187782071872e5571128cfb70edd6836fae515f6f607df96f0ab0776ef1bc866ed799f36e5119226e3c86c66e0eaca36e0735486d6509146d08ed116c6ad4346c0f35376be57ff06ba34b066b63a53d6ae4f8f06a4b98776a37526f6a37163d69e5b0d56890992a6883af4d6853189b680d680567b048b1662cdfc6661f133865f6391564ebc06a64a347236487a1766367835c62feed0362c2fc9a629368ce627d3a92624e090c6218a0c4620091dc613570be6130e36460c1ec7e608f9fc26079c11c
  | 6, 6 => 0x8fcbe4ea8fbe47bf8f66b84c8f61609a8ef4041e8eb8aec38e7c1c1f8e72822d8da7d56c8d4ca45d8d123ab78ca1daac8c8dd6c38c5afd628b41d8808abec27a8a68d6e389a354258945e27a88fa3f4488e7872f887913bf88497ef4881d17c38765d3f8875b20e68758dc418727ff3f8531ce95852165b3851cc2db84f7ec6f8454fbe9838a22db82e0ae8182aea26d8294022d826c3a218208c27f81d5b01781893f6480674f4b7f82d8cc7f5128c67ec0c12f7eb4087c7e00c56f7dcea2787d3b3a3e7d19f6bb7cfaf3ff7cefbb137cd938027c9d2bf67c10fc387bed636d7bdcd14e7bd495a87ad6c3007a35105179dbdfa7797928f9796294aa77f13eb1
  | 6, 7 => 0xc0123397bfb7cf8cbf96e709bf1a0253be54628cbd5ba88cbccb9e73b9ec4abbb4a266efb4426d6bb3f6ffc9b26870fbb068e880af7b8d8aaf2a2406af21e4cdaeae015eaca6a541abd47df5ab6720f0ab1fea15aafb7c58aa35f035a825ba59a6cef626a61814baa5b27deda5aba303a555eb22a53e1b84a3aa8e91a2f1b078a24403dca235d30aa1f92fada1b2903ea15213cba012c17b9fbcae759f31afc69ec1cfc69e0369889d849f8d9d425a389c38f8fe9bd513229a3cb60e990cbd159880492498193d259703767c96dc781996cc0afc967151c195475e1b952b37f994ab42de94a281f5947e25d293645a54926e7c9290ce493890b1e4e78fe119cc
  | 6, 8 => 0xf9bc3dc7f8677530f684d1d5f5c1e1c3f52ff459f4964ad4f40f9010f3b0200ff37d529ff262fc75eea48c72ee365af2ee1fa94bedcdaa5deac18e26e9c28620e7f9461ee7c2047be6e7a051e62a6f4be5264e78e40ef595e3b51a1ae34da365e20bf915e0e29c46dde70c8cdb6e2005db6a595dda5c3b8fda0dd384da05b790d9aaf254d9aabd8cd91d4f10d7ac3d46d799a914d7337eabd6226dced5657694d49d91c0d45ec6cdd0e4adf3d0541f2fcedbdb5ec8ce0558c828c897c2f73149c2884d6cc19443b8c0c160b9c0a42101
  | 7, 0 => 0x5b5e26205b46b16056266930557530a055448a805366d1304f38ed304eeddb504d85f2c04b8775204b4e6bf04a81994049d7081048551ad0476aa2004628468045b39100443f4ad04349100040e5ca1040a968e0408de7f0404c4ee03dfbbbe03cba66803c9cb9903c7aaca03bcb681038643a5036c6fe6035ac2300349e9a8031e6763030cc95302e72ec402dd382602bef75402bad85202b3225a0298fa15028d7eca0272cf9a026c19b9022465be021df19a02116d1501e583fd01e080c801d72386016b89ab0165cd220145fed8013245ac01179dfa00f8c1d300efbb9500c4bf4d00b1157500946da80040588900353af7002f5994002eb66c0001c484
  | 7, 1 => 0xadbfa780aab51a80aa4890c0a9a1d4d0a4d6daf0a48f0f30a0ac56a0a057bbf09fa224409e789c009e502f209de831f09d96b5309c2242e09ab27d409a6af0909a1db5209669d500962bff409596aaf09483bea0925a9900912149808f7354708ebeb6908c3dbf708950e430883908008816f39084c8ccc07f656a807ed264807e1879e07df9523077bc3f6075e39ec0755c213074b5d11073fd10c07123cf9070f36df07026b9106ebc43106d1bb8e06b1cff906afb1ff069fe7d6069dfb94069034fa066f8a8f0665fa5d0662bcf8065c0091065a5ec906541da2064a11b8063f2a7106335c80061bfa84060c913b060529b205f36fdd05d085fc05cf9954
  | 7, 2 => 0x10fc77391069b3331053c8e81050b23c1039df4110334e331022be4c101817f30feb8d910fe0a3c90f8420790f74b3680f6223ca0f5dc6490f57214b0f38f45e0ef2969a0eaf9bbb0ea6e3170e55ba930e43a6a20e24dd4d0e1cc9680e1cc6960debaf2e0ddd80cc0dd917640dc1c5420db54d5d0db1bf740daf32000da7baf50d9fd3b80d7b05e20d7abbc00d72fed60d63955c0d1c33200ccc914b0c9735b20c8f2b650c7447de0c69e3850c5b3b640c325c530c2924e70c277b9e0c1e1e630c17d9380c14031d0bf1d0510bec66400bd12fdb0bc0d08a0baa8f740ba6f52d0ba681eb0b8e2c440b76769c0b4c88ab0b39014a0b1e17670afbd9f60aee5e8c
  | 7, 3 => 0x1729ac271702d71a17004fd616d97b4416d1b55616ba78cd16b1fab3169f69ed1674cb78163b294515edc296159bfceb1594ee9e158359ff157ee4c1154374e015371297152170c715091e591506159014f4850c149b2fa714637d34144a1b5d14414c1c1433795614161a5113f56fbb13daa991139d78a81397818e138826351372cc3f1363f21713280508131eb4631315fa08130c372d12f8306b12ea3d1112bb919d12893897128920a6126851ed1244ebb2123adca11238e16c1233ad0712303cd0121f1f30121545c611fc568611f676f211f0daeb11988a6a118db2fb118c46061185bfaa1177e96e1172c26e1169304a1153d7dd114a2de1112faba4
  | 7, 4 => 0x1cb09df41c63a4d71c5313d81c3b59c21c315f761c0fb0121c0ecc0b1c0a1aed1be5d01c1be42baa1b8030d91b6806801b62f1211b536f0a1b4f4f561b22f89a1b18fa481afa74f51af64e0e1acca5451aa430541a99b3b01a8dbaae1a896a631a6091e31a5b90111a3907311a3394581a30f85f1a28790219e1f92019da348c19d6158a19c7782819b9ac9d19634af1195cd0e0193e8885193598b51920441d190c8b9e18f654ba18f1983d18cad98b18c3fe3f18c24ac518a583a0189158931869479e1869384d1854188d184b618417fece1817ee2a0f17e1abd117b1f1c817b1d32f179eee291789c943178524cf178107551760158d174ea8bb173f755d
  | 7, 5 => 0x238d25a6238ab04e23858f9f235b20ed23409a622323137a22f36f3522ed2a9d22e3b2b022e1507722b0738f22a3bbcf22a37bbe22912db8228dfa8f226d7d8d2253401022099bc42204d20a21e3414b21bcc22f21a4924421a11ebf218b674821533c44211b926020ed1cc820ead85220d28b4920c055a720ad4b14209292792091a717205720242016f71320119c7c20016bdf1fe6b17b1fcf702f1fc70ef11fb992581fa641821f98ce0e1f791b291f78b67e1f31ef861f0863801edac8511ec984b91eb50c331eb298461ea944f21ea79a7d1e8f61481e8e92951e75b3d61e2c23631e2bbf831d7a157f1d70eade1d51a5451d2a34b11cda790a1cd68440
  | 7, 6 => 0x2b2345292b1e24312b028b482af930892ae8c3462ae19a892ae0a1192a5d79fa2a4aaf3a2a4a82572a27c4f42a2282252a07838229f4c04629e9720629e4b49c29dde4ea29c6cf9729c4a3c029a475cf299fe568298d2a882974f895296e9f10294619a2294195e929306c5228e0dbc828c009ae287b48c8285f0d942851f6ac28312e5328121b112803025627942a96277c3a41275daa27272bbf1d2721cb32271762ad270fc7c226ab32512673c3762649c154263a4418263175e02631451c2627590e2612403d25b89ca6259d8da1257a3f36250a0309250553ae24ff83c524f1dc5024f1dc4b24e1538d2459c9cf2450ac7f23b8a04d23a5cf95239fb3c5
  | 7, 7 => 0x32118c3e320d02d731f24ecb31d4871731b73f8131a714dd3192220f3156482330fba6b330f9f57c30e071913080456e306b17d1303b3b912ff7b87a2fde53ce2faa2b8a2f7892502f702c282f2416f22f0cbb1b2eec4e8c2ecf2eef2ea80e0c2e94ca2e2e7e54a32e78d6632e6cc0122e69e5f32e626dd82e471dae2e3d15162e326c032e27fb172dd1c4ce2dac58022d85961d2d83c46d2d2b6d742d0687822cd044172ccdb1ea2cc2598a2ca6a8922c9f40e52c859eb52c5a37a32c4e73d52c40e5052c30a2952c245b912bfe83962bfcbbfd2bdf66082bd961452bd507f42bd0059c2bc2e0df2b8a005e2b87033b2b5c9d4b2b5850232b34244c2b30df8f
  | 7, 8 => 0x3ae14be13ac4a7263abe24203ab634183aa7aacb3a9ab39b3a5fe8ca3a102d6f39ff078739dde1c439b3bbcd39b2781b398d9b273976f127394daade393ba65b3939be7b390a82b438c3b13838b98f9a38a753a0389858d8387d5445384d475f3844973d3829a885381ed65a37e465dc377f3dd7377549ee37676776372e9e2036ed612f36bc3a2936832b3f366d1a4f3634bb6435d353a33599652835598b99354c2e6634d0d89334c74b663484fe04347272a9345ab6b3343f631e342e4ebe34285189339d168c33847d603376655633754ca2336f0f15335176c43332b06732fb98d232d5837f3291bf37328b5c973257f498324de146322e7eed32283a81
  | 7, 9 => 0x422db39242277da04213fc5041d70fd741cbe2ff41c92b6a4190d434413bce024112dc84410243b040ebbff840ea4f2d409cc176409798c34085c14140609e854034656f403214e83ffecb513fd4a0693faddd0a3f861ded3f657d773f4479fe3f3a3ff23ec7cbd73eaf67ce3e96e5213e3caa643e3190923dfe63583dfe013c3decfadc3dd8c6a23dd5e25f3dc874d83dc58a483db62f8d3da14df23d9719433d54f7093d3e7ae03d1635e23d08e3e43cff849e3cf2f96a3ccffd953cb924943caab1e53c9899fd3c92bcf53c5efc853c4f9fde3c43bff43c3916e13c3231113c1e34193c015fe63bdd90943bcd74e03b9f909d3b670af53b5f58783b3aabe0
  | 7, 10 => 0x48b2dc0048aa19e5489d33e3483ffd6f483b4852482469614803dde247e2ad1447df418447d15636479c97694792780e4784a5954761d006475281cd471fe94d471c73d146f6dac346bf85b846b154014656b54246514118464b421b46466b5846459976462c948045d70f9f45bb241c456d38a7453f00dd4515633a450e6f8444fe3b4944f6175b44e2ab7344b1e62644a96ae344a455984486e6cb4471fb81444d69bf443ca0614437a3c34417e79e43f913dc43f08b9343e1ced543dd96c243be691143ab682e43aa0fef4396e01d438f17a94361f34a432d84b642fc608542e6806942ae461342833005428207a1427d6dca42712677425fd50d424790db
  | 7, 11 => 0x4e02c3b34dff654b4de10af44dccae254dc3e0ec4da1b9694d99cc4c4d5934034d540a664d3c07334cf41fa44cf1d44d4ceea4194ccb9a864cc0a7024cbb140a4cb4ec5e4ca07d654c819cc34c748c0b4c66e74a4c428ac44c37e30b4c1c56374bfb81d84bfb04174be6b5654bdfe6ef4bb00a364b749a4c4b7250814b3e1fb54b1305244b0f775a4b0c89104aee731c4aeb48004addfbef4ad59c3c4ac48e834ab247674aa4d8464a9350554a9218fc4a82eae24a7b28dd4a591ae44a5662254a44096d4a3943fd4a37f1dc4a24def74a1966064a09f4a749f44dd249df0d1749bd4d0b49b6671c499baa82497bacfd48e825e648cb520448c74cea48b4e29c
  | 7, 12 => 0x541cc95853ab81e1539fb70c5396ee69538a4210537b357c5375911853687d64535d0370533971515334e5fc531e5a635316d1285309f41752f20fe052cc145552c8c6de52c7fb40529923c85290d97a524a1c8e523874ab522b433f522a5e8151f7367151f4091651ef08eb51ece33051ec81a851b6b99151aa14cb517c8eb2515d7cb6514a852b5114e45951149c1950ac5e2f5090ab1b5082696e506be58850667feb50649d0c5047476c5044ee1d502359954fe7f2624fcb43744faf28a74f9f60904f9427f34f8f91004f8ce9e84f8b62a64f87a4234f6022a84f5fcdb84f51cbd34f145b194ecdc19a4ec4f7544e9d57c04e9a4f304e3b104d4e04bd66
  | 7, 13 => 0x595aeaaa59514cdb594eb5f859437661592c1d5f59281fb458eb116f58c85cc858b98b1858b17bcf58a5211e5868c2525860d439585e63af584c25575839807d58375ac25829c5b058124a3958064c0357d098bf57bf086e57936027578257db577b2cae577af230574127de573580135718bfef570a242a56fecba256f5142f56e81d8b56cde10556b5a7b6568f65af565a0d155650c0c7563d47fd5624c88855f33a1155ed917d55eb6cdf55d5e08755d34aa255a43007557d203455677bb2555ce016554b76b45541f196554045d4552fd42c552df22c5527975554cad22054c64f7654c544ae54b31fb354af35ab54a398b75471a31a544c44545447fe16
  | 7, 14 => 0x60cfbb0660cc164460acd54e60a38f91608f9fc26078262460658b226057fb0660098afc5ffab3f45fc7d0f35fc392f65f9c5ee75f6f76855f3afc1b5ee8150d5ec6f8e15ebc490e5eb2743b5e9d6a815e9bff2f5e71a5555ddd37835da04fcc5d754deb5d364f065d301c7e5d0b8c435d00cc4f5cb989b05ca0fa0e5c9207f85c90b3ff5c6eff7f5c6c436f5c4d3a2d5c4490c35c3940a45c2f84695c2058195bf0bba25be5380a5be2dcc85bc797c65b81a0f85b5ffcbd5b52fb1e5b429cd85b2506e05b113d475b0f04fe5adfb81d5acb8e025ac70a6c5a8c6a245a7ff8f95a7ed2885a6979915a209ca25a0ccd2759ffabcf59a2a87859950c41597a0600
  | 7, 15 => 0x68839793686801a1684f8b67681eda50680e31396800df9f67e68a9767e0104067d22a4c67bed9756724af57671e3e7266ee73d066e0ef0d66b6030866a5aed46664f917663728666630708e65dc17ac65db044265d6ab2a65d1e83c65c72c936585c91d655c9850651f6acd64c59295649f4495648be12a6469f7f4645994496443357b64063a6263dc8b6563d1044863c203bd63a44516636fbee0636e3136636deb8463638af463288fa4630fb91f62d2b0ab62cc867b62b9ca91628eb2db62495f6c622efa9a622d545a62296f196227c64861f4aefb61b7633b61b50e8961a2c38c6192f0786153c99461401c2f6134fac061109ef560fd9e6c60d99f9b
  | 7, 16 => 0x717bdfe471536bb07147b3c6713f2db0711e73cf70de684c70b6f09d7033ff386fd929be6fae515f6f912d356f8cf40a6f69d0e56f6670626f5099bd6f43d7d76f1f82ce6efde6bd6ece9c6c6e93b71c6e7e09516e663c0c6e3a53086e1be24d6e13ba556e0a03796df0c2de6de03d8e6db0131d6d5c40f86d5141fa6d4574096d334b346ce6979b6cc2f3ec6cb474c66ca5489e6c882f616c61634d6c3947aa6c38737f6c3296b46c12a7fd6be60f586bcc73d46bc7fa976bbf2d5f6bbcbd7b6b88c1a96b7b2ef16b5c601d6b213c356b13e66e6add85e16a2702f769e987a669c1b81c69b2c0946987dcfe697307366968ca956959f25f6897cbea68906bd4
  | 7, 17 => 0x789069c5788882867850946b77b6bd1977b4158677b15f9377a013d4778d617876edc17876e095df76c099b476b76c0776890e117671361e76648e6576295f27760166ee75fd343b75f835ad75e4377975d7864675c5845375c324d6759e6f81758bd371757c15b8754e754a7536136e752a1edb75266ed375263a0b7509b92374fb877274f1c72474a7dee1746ba3f5740ddb9273edad5573ebb11a73d4c6e873cdd77173ca7aac73b115d773a549ae73846ad473811ae5737894247338d65673257ecf73193a71730b499f72ea5229728f5ead72888e25727f70ee7273a2fd726cd99572678802726259d772532d2a71ed38b37197977471947caa71893d13
  | 7, 18 => 0x837e5285834d714b8302325082ee5675826247e08217bcd08208c27f81b4f33f80d4021980a1caf7809785c5807c32298056386b8020efcf801132df7fb3d6997fa99b9f7f579ea57f55d0537f3341477f044aca7eb0e9747ea42c0b7e99c12e7e77dbba7e2afdd57e0e11487dc8f47b7db4c0717d2bd44e7d1242987cca044c7cbbadb07c8723e07c84e8077c84b42f7c7e325f7c28fbfb7c23bad17c228d2b7c2029847bb775b37b8112ca7b7ad1117b725d927aecc11a7aca2dde7aa039ff7a8fc3f67a8bb61e7a8886487a5ee85d79f122c379da257c79d61bd6797f6a02796eafdc7963f71a78fb506d78f9e04078eed5bc78e0afcd78d8909078c51b47
  | 7, 19 => 0x8eb737e48e9fd5e88e8d6b408e7b706d8e1f01a08d6cff2c8d6a4a508cfaab1f8ca1daac8c91e9898c6253df8c5779a88c1f48968bbd1bfc8bbadac78bb489b78b66b5888b342a6b8b2918ca8a8dcebe8a8847bb8a68824b89d100fc89c62730899b25ca8987a0958982ea8f896a4d96895da1b289538c1189301c95890875eb88ceeab788aac8fb887ba03f885a2f0c8837ae65882fe4d7882ec4b88811ec4987eaf21387c3573f878129aa877cfac686ea0d8086dd4ba08681b0ff8662822a864b202e863fa90785c832f4856caf4f85544cfb85256cb784d4621e84a0ad6f8454fbe9840f7889840ba3a483ff5c8783f1de8983de312483ce1692838ac0ee
  | 7, 20 => 0x9a4814b499fcc70299b78c5099971e039991be889978ebf7992c455c9927f697991b27fb98fe7ecb98fde96c98ba2f9b989617439802e6429798dcc09793c34c9770735e975e5863974d9109972909c396f3123496e9205996da8aaa96a0d5159672dbdd965a489496500f6c9619302195f0c3de95c7b1a99596dd09958aedec95276360950ceaab950cb5e394caaeb994bdd7a794b3b8b2946c27599465d0439448cecb93893a0a9359f10b92ca18549252db5c9225b6b692004e5491fadacf91cbf2bd917100a59103636290dcc00590b632b39090a653908f4ee9902cfc4c900429068fe590f18fd8a1e08fbb92a68f46e4898f2328ee8f195ee88ecb1418
  | 7, 21 => 0xa8add1d9a8760445a856acc2a825ba59a7d34bc2a7d0f710a7afa024a7610cbca743bd8aa6c87b50a6ab4e93a6a52ea5a699b08ea658cddaa64b538ba636c8d4a6359b34a6336a6ca5c4a36da5a9a59ca5946c5ca4931fa6a440a0e2a40d109ba396f691a32d71dba2d54635a2ba9f04a247b094a1ce975fa1857cc8a181d8fda16f57b0a14e70d8a135736ba12b0576a0e2f2f3a0af0113a08c63d1a08846cfa0494e399fe6bd769fd178839fadce6f9f4bc3419efdc5319ed5739f9df9cae89d828eb29d2944219d2279779d178d7c9ce5bc059cc9c6289c81784a9bde15109bbe73419ba882a69b97a2e19b437fdc9b146ec39b068ec79ad9ed959ab91ce0
  | 7, 22 => 0xb8b033e7b80cd943b699bbacb660cdc4b64a3b24b5e96c33b5965660b57e10c2b4a304a0b4a05b6cb46add43b41d8f07b3e6c401b3b2543ab3a7208db3768a53b3722f71b317a2f9b2fb0f8db2f024d0b2e580d1b2d11a59b2a188c4b1eed1ecb1732ed7b121d001b11c0c30b0f96e68b0ea23f3b06ec013b05087d6b00a46d4afc888ddae929545ae556299ae18b08daded6854addf8a27adac4067ada17bc0ad9c8266ad5e171cad236b73ad04700faca9c41fac80e19eac718d39ac6a5ddcac3a487eabb85ec7ab526ad3aabb2d1caa788568aa6935c1aa35f035aa3241b9aa315f39aa1a357baa0e93e1a9f04727a8ec3f60a8d56137a8ca6485a8bf4fb0
  | 7, 23 => 0xcbaab100cb9df8b3cb10e541ca88cfa9ca36f72eca24c723ca0d422dc9ba4db0c9657a82c944ab7ac8e7d80ac8757159c7e1d28fc7ad12f3c7a8f5c3c755f821c7350625c72d905cc724712bc6ffc222c5ec5f2cc582e392c51c52f1c446ad1ec4394845c3e7cb06c3dbaaf1c37f1678c3203b51c2fc9e6dc2f73149c23fa358c23e4c57c1d35e3ac1c22a69c0d543d1c0c160b9c0a42101c082130dbff2045dbfdd54f0bfaeaed7bf991ac8bf96e709bf9516a5bf8d6ae0bf1a848cbe98fe38bdf5ef6abde0fb67bd55d7aebcb359f3bc8076ecbc719643bc570e35bc375c8abc191cc2bc0ed958bbc7eaa0bb2a1651ba878c7cba269edbba194a24b938a915
  | 7, 24 => 0xe269837ee1bcfd3ee141c1a0e0009cf6dfd732d0dec81e43dec62d0fde69b789de49910edca48874dc862405dc6b04c9dc4f9116dc3c6363db7d7db0db6fcf6bdb28d332db289e6adaad9165da905ee0da80fdb6da64b752da5c416cda0dd384d9fecd6bd997d415d975f183d943f709d9160327d8cb8ae6d896afbfd8967328d7c3e530d768c2edd7337eabd600965fd5db65ebd5b5dfc0d5634330d508bacdd3f30a0ad32c1cb8d2eb84afd25900eed23ff323d1fc1d95d1ef991dd149c67cd1291a1dd0cdf47dd0cc27a7d0487398d008f837cfa0204bcf497608cf3b7121cf043061ced9dbf9cec80e00cdbec10acd100183ccedc630cc9fa916cc6708b5
  | 7, 25 => 0xfa2c6a3cfa2b653af9c40b10f916f814f66c705df5c1e1c3f55ea6e4f52ff459f4b58167f4775148f40950dbf33f53faf2f5105ef2c66ff8f2a2f1a6f198a6b0f191ebe5f16e535af03cfd27f024da45edfbb6caed6894d9ed4e817fed249d3eecf84eb2ecdfb04becaee5deec00b598ebf20c9aeb3cf023eb2d3a73eb0ebcaaea4ce380ea11b4fce9791160e8fbf42de8be78dce89a8c78e7bf1c2ee7b2ef8fe7a1654fe76a29a7e7653356e746edfde74179b6e6ef6679e62a6f4be602a5fde5cb2d21e5aca22ae59806e9e54b1487e50561c4e4ffbc24e4d49ddce3f45c03e3cdc539e39049e8e3533b69e2fbe6bee2e9b6b3e2d3b84ae2bdd885e2bd4759
  | 7, 26 => 0xfe5a3ea2fd8c2e70fd308b08fcc35935fcbd7447fc7f5aabfaeea425fab4984dfa34fcaf
  | 8, 0 => 0xd3be56b0cffca580cfa1c960ce3a1940cd260b50cc041780c859f6e0c7c5c2c0c3e92340bd7b74b0bd00dad0bb3c2ec0ba1486e0b64fd180b2a6ba20b172fa80af608e90a6ce5cb09ebdb2b092b8f9c08f86c73089539ba087a92bd082ff14507a5e4fe0771061306d4a10706b5d233068f62ed066a8eaf0644431b0577d0a305495f9e050a336704d9b09204bf360b04904645043f37c40413f7c603cd63e20339774902b6199202883e7f0277b60a02545a120249fccb023b2f12023a6123020de1b80189e0420158bbbb0130edf900ebb82900de6d8100d58d0700cd92f600c1da4c00b084d1008213cc00731478006abfe40046e71f00173af10012b064
  | 8, 1 => 0x1c7609331c59441b1c25709f1bf2757e1b5c3c411b3864871b2f53181b28d11a1a83070a1a67b98d19f3583919f04e921988ef971986c9dc19678fbd18a750cd1884d9661822065417ded4c91775a5f617419b011722cc2d16c85a4d16358f3816091848158359ff15777e8b14f566e3149f36111462bca9145f7d2214556bda145468ef14332865141b836f140be64413e352511379cd9b137204e11350c6a7134d4870132c00b9131c22af1310d67013104e3e12acebd012a75b1d125528501211f22111d1d88811d01b4311cd3e7311a2a7641101c41e10b499f80fbb5b380e92f28b0e3bbc5e0e1f197c0e01e1400de931140daf32000da7baf50d7fac5e
  | 8, 2 => 0x2a9d5e432a950ad32a60d84a29d4001429860cfb295570fc292a725a290dad4228ed15c0280a416126d4e2c7266dffa526090c9525b927b025998c78257c50d4252a731224e2373224cf052b2478b27c2440c928242c3cd824188f442410105423d7257f23cfd49523c969c6237cc374237910ba235b4fbf2342f58f23372a76231d761922fca62922e9eb6b22d0bd6922cc87d822ae0416228e34cd2239d3432209d19c21cbe98421a6b3d3216ebe182163d27c2147529c208a6b3520788fb4203da2e62017e1021ffc0e0f1f4f14e61eeb40381e35f3271e32c8bd1e0782221d7eef7d1d6fc7331d2354dc1d1706e01cf87dfd1cd1a3d41c8b86661c8006ca
  | 8, 3 => 0x3906702438e726bc38dcd092383f06d1383c67303827ee0d3810fb8d37b3d72f37a253e13797dc023763afe4372c3fc8367185c235976d0c34d0a83334ce7dfc34a00cf7348b046b347c53183477f59b345b5df9341c5afa33ff95e233fc92fb33f2621c334f47523324113b31d5c51331a832a4319a664031836e52316c405d31695f9d31608b223109137e31068c8b30fae6fb30dc582130c4797b30270e302fe0b9ca2fc44b4a2f626d3d2ee6632b2e9f1a022e6eac142e61ab732e402b722d6425a12d21dd342d17b1c32cfe8baa2ce940be2c89ff622c74526f2c6534b12b9c2e992b8df1b82b7672112b6d45022b4031802afe8f892aedf6af2ac27650
  | 8, 4 => 0x462e98eb462b12df4618a1c045fbdd3f45f771e2458771004510a4ff44e82579448907254418190b4404551e4396e01d43078f8a42e6806942c7cc4f42a55cae4291af494284f21b41a420be4179ed88410fe8db410dc2ff4093c6ec4070ae34406280f6405819524026722e4003b0793f6e3bb83f1d96c23ed789053e9dade73e3944cd3e3190923e0b1cca3daf50223d70ba303cd7defb3cab3b713c8c6c9d3c7b23013c7556f23c34df3a3c184fef3c1289173bfdefc83bfafc1e3bdf20f43bb6621b3b9177683b871b053b7d958c3b66303d3b6239f53b38d1943b15cef03ab3211d3a5455dd3a50f01e3a38b35139f6b43839e98255397e06f839126c7e
  | 8, 5 => 0x577513cf5760eeba5651ed8f55c4acfe5594c6a355265a0254d67273546ba13c543b020353f6f41853cb4be353a4418f538e1bde538572bb533f63ac533c0fb952df7c0652cf270752caad67529923c85200b96a51f39fd2519ed554516d1ac951354d685122e713509dfff5502359954faa22814f82b7604f0a01ab4ef289aa4ee2bc574ebd91194e9b85bb4e0de0c54d5ee8f14cd27fc54c4488a44b351fe64b185ace4b11b40a4af599194ab0cd164aad6eae49f9e12749e94c6949af714b4968e4d349555fd048e733bc48b258ef48a138c248939e9148938a1b4798003a4747e3be472e7e7747283cfd4726c7da46d85e8846abdce9465818dd46332378
  | 8, 6 => 0x678dbf05663728666622c69765a7f1b46568cfe165266fab652528ee6502caa064b99d7b649c367064873732645cca88641b04216410b2bd640412ce63edbcfd63b8310f63b6c334638bafba6332ef676313027a6303779762a76eed6264b51e620e5e05617824c860fb2eb96097cf70608ee398607c86716079009c5fd269615fb9fdae5fa4d81e5f7d64a05edbf8195dfabd505dd164a65d918e7d5c547b085c51b5f85bfd8f8c5b99bfbe5b945d275b010d7c5aff28a95af2dbf25ab618ce5a53c1d35a4409815a376bf659c56d2059c099e659b785a359a1cb1259868d98591d08e258c8d45758c343a458b6f0545894d29f580f5fc257edc10f57e926fa
  | 8, 7 => 0x7b803d507b65c4107b493b557b2de5a37ad3bdb17aca48ea7aa6ecf27a467e047954400979061ea478bf78cd784884eb77b7dfe2779f56d977623a57773e5d8b75e033d174ec57d074ea29927492c59d748a949b744c5cc77400d19373322296725e3fe3723fed657212fac571925a9871892d89717bdfe4714f526b713dd4087119ad5870f3e5f970e0aa5870de5ed770d44f527099da54708e54b070644b31705ab8816f2c5a3f6f08fe476e0c18906db70c7b6cef759b6c89e82c6c4845716bd1d05a6b98395b6b8e49d56ac4f2876ac452016abd067b6a9e37a76a8d91556a81586f6a19d39f69edbb7d6998abfb68eca5f068c0b16068a3ec4867c29c5a
  | 8, 8 => 0x9275bb0c9201b645918d9c9d9161bb3c912708dd8f84cd5a8f46e4898ed411f98e8c43ab8e8444958de9b9878cc7c5708c91e9898c1f5b428be55dee8ba359878b4562e58a3401928a225a3f8a02fe1089b8d58988e3b4d688ad97d0888994d18873cb31884897f58829c9218810e076871d45c086e8295986aff2b386afaf738671ac5c865afeb9844c6c5983f8944c83ae5811839a5b0b82913f7981dd16ed81a8ce8d819c95a781893f64817e227c811e8cb680f3754e80d3927180cf09a48077f7d080537a4580056adc7f2258ab7ef6c8f67e584fb77e2ce4147e174a9b7dec1d2a7d51b0c97d458f287ce5377a7c8277537c7bb2c47c05a95d7bd52baa
  | 8, 9 => 0xac3eaf1eabab84c4aba741d7ab5c56b6ab2a3094a92eeb01a8ec3f60a834aa9da7a4a166a70d01f3a70358c4a6aacc1fa69993e6a670b501a603838ba5def07ca46e416ba451420aa3a58a7da315ebbba2fe22daa25e27d1a2197813a1f99f92a1b579ffa0bf54d2a0a4390aa05d76a8a002903a9fb5a3069f68a8679f2313169eff3b5c9ec092859d90fc569d73e40d9d40370f9c8e39ce9c76cc119be095859b9120009b4242899b13d18499fc660d99aa0465995c7e07994468d698d8ebcf9838f0c69793c34c976c3f31975135ef96b10cba960fd34d95341da39525ea32950f3b3b94ca98ed9478573a9429c94c93aecf21932e2af59322a3da9299023c
  | 8, 10 => 0xc66073a5c5c03c17c4abe8d1c476d9c7c3f62800c31187b3c30fa715c2c75249c26484bcc1f11431c166a07fc149ce2ac13753f0c0efa638c0a0eae3c089b454c02b4a30bfe9b94bbf5be81cbe55b070be0d633fbde8fa0cbdd4b347bd829587bcd3fec3bc87d7f0bc6a7a0dbc38718bbb664d64bb4a4828bb354a2ebacfcfa2bac284faba0ef1d9b9e80642b9b116d9b8f31f33b8e4649cb7b85af0b73595dfb711c482b68033b8b61c1934b5d464eeb5b1ac12b5303672b44a24b8b42017b7b340995cb326933db2f024d0b1eed1ecb1e6ca2cb0f56c2bb06ec013b0585f88b02493b6b020f96faf1d0939ae6cc2dcadfadfd9ade15bcfacc73d63acc67250
  | 8, 11 => 0xe8ac9d5be89d74d2e7d16286e7cae9a3e7b2ef8fe77a5f36e732a277e72ff55ae6ca4e6ce65118bbe5ccaf69e599c291e53efb9de4dc7b0ce439958fe342017ce2d24b33e2a2ceeee217ac61e1adf2dee0c0605de0930053ddab8c32dd84ae39dce1acd9dc887696db163872da905ee0d9cab7a8d95d8adad93e8c61d91cca71d8327811d65cc860d5efb305d4671e83d4208965d2630d14d2491cbdd24594e7d127b6c5d0b224b7d004750ecf043061ced11fdcce6ba23ace2cc8fdce234b17cd9e00d8cd34de20cc8d94e3cc293c90cc0e228bcbecae11c9ca4098c8e7d80ac8770a04c83dd609c81f031ec80e3117c78b1d3ec7027fbac6b6a2edc6800fbe
  | 8, 12 => 0xffccff60ff10122afef4bc78fde86c97fceba703fc3801bbfc1f0c10fb974956fa660d3ff9f8dd78f99bd50cf802b2b3f6434438f5c1e1c3f4babccef4350797f3dacbb1f39e85fbf39b6382f38e5f5bf2f683f7f2e325eaf146191bf12580fbf08585f2f0764fc6efee9e8eef2b7e2feefcef24eeb3483feea9ec6cec5cb156ebd223c1ebc412aeeac06f9ae9e891b9
  | 9, 0 => 0xf9034649f5c1e1c3e82451e1e6e8fb92e49264a9e2f622edddcf75e4c1fff3ebb8bf67a7b81f6c9eaf6b4932a85a4709a1649e54979e5bba95c6afa98aab6e5f807e4b48805f7c747be40b64757b427b694f60ab672e5f9660f664b35b48b5cd51bc40eb5152bc354faac72242e3220139d9d411388dcca531b3ba4b29120b7428166d1d2675dec51c0587e806716fb106379493
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x314c4203
  | 5, 0 => 0x214842028418240f881048080000003324c8200
  | 6, 0 => 0xb8c204806982090190440202a61024060000001b2064901000c1105c6900400000000180000000314c4200c6102404000000190240100904402010000000cc5310809024010000000006c408240200000018000000380081103c48804040000001c000000280000004000000038c2048048220101a0480202c408240400000009926410180000001002082098810480000000008000000600000003942048080000003800c9100a40824060031440f0a4010162041202c29004035010480c000000380000005001882080000000400000030000000100000000000000000000001000000040000000400310412a06290180000006
  | 6, 1 => 0x19020a852108000000002800000060000000c0000001c0082082634802020000000c0000001c0000003e308120000000004000000180084082214842020000000f8810480b0840901000000060000000f901048080000002e40c92020000000e00000019024010063081202000000079031480800000030000000100000004000000131020900800c41040000000e0000001c0000003e2041202a2102406004204100000003e5041202c81024000000000800000000000000400000008000000110240100800000020021020800000004000000100000000a8082406000000180000000800000070019020e41100807284090100000007
  | 6, 2 => 0x629884058d1008090a42101e24402000000000d902048080064083e204120100000004000000080000003e5041202c2900400812008080000003104402030010220190204808000000380000001ca192404000000180000000800000024290840600000000000000110440202c608240200000007102090164081202c6082404411008080000003214842000000000c0000001c006208200104104c6102402000000118a6210121484200c4880405902048010a4210190440203409004018c1048050240100800c8105001902080000001000000008000000064990400812008040000003e2041201000000040000001d926410100000007
  | 6, 3 => 0xc290040188104804000000180000006429084074c10480c0000002a14842020000000588104804000000200000002609804000000001c8220100d10812030000000885210806902090180000006c81024054520080f1020900530412030000000a0000000c000000380000004a4880406852108000000003000000030000000e000000140084082000000040019020a0000001b2040901000000070000000c0000001400000038008110000190208000000040000003630812010000000c000000100000003e14802010000000e8120080e8840901e1480200ca18a4048120080b122010064041202a290040685210808000000200000007
  | 6, 4 => 0x5941048080000003800000074090040485210808006408200000006a80824064110080f2020900000000010000000e00000019024010090440202a81024060020440c000000310440200000000080000001d0a4210162440202000000028521080a884090190440200a4880406004204130a40101000000070000000d4520080c0000003e14802022088040600000010006208251081203208804060000001c0000003001081040000000c003104130a40100904402000000000c000000029a40101800c4104c81024040000001b1a201010000000660980406000000080000003001081040000000685210808000000153081203
  | 6, 5 => 0xc0000000d0a42100634402004290840200000018000000300000003a6102407842048080000003000000060000000e41100805024010180000005001902099032480000000030000000642908402000000170a4010080000002c40824038910080b18209006108120200000007842048000000003104402000000000d4420480f0a40101610812020000000f4c10480c0000003800c4104c4082405942048080000003d404120300188208000000180000003e1480201a818a4060000001f0a40101304c02020000000c000000180000002000000072088040600000018000000280108104c21024000000001b0840900000c8104
  | 6, 6 => 0x2102098420480b1220100800000060000000c0000000b1020900e50412020000000d8910080b184090100000006c2900402000000148220100e3041201208804020000001c0000000904402020019020f8420480800000038000000642908402000000040000002a1484200429084020000001f12201016404120200000008000000069a2010180000007a8082406000000080000002640412020000000600000018000000021484201000000019031480b20209000000000700000005881048040000003000000016098040585200807122010000000004ca082404000000040000003e40c5200c68804000000001c000000100000007
  | 6, 7 => 0xe0000000c00000035108120300000002004104131a2010152041203c808240194314808000000310440203c6880404852108048220100104402030000000d4d20080c000000300000007ca192404000000180000003800000040000000c00000018000000300000001c29004040000000f0840900000000060018220e0032041c000000100000004649904060000001c000000000000007c40824020000001b084090080000006208804040000000c000000380000007c4082402852108080000003214842020019020b4520080f1220100e1081200c290040185200804000000110440201c29004038c104800000000300000007
  | 6, 8 => 0xa000000190a42101000000000000000e0000001c0000002e30412020000000f8520080000000006508120242908406411008000000003520412030000000e000000070a401010000000642908400812008080000001000000030000000594104808000000380000006208804040010440c0000003000000004290840485210804000000100041100000000020000000c0000003d14802030000000c0000001800000038000000600000000004104110a4210180000007000000028120080c000000280000005
  | 7, 0 => 0x60000001b2040900868852010000000c000000090a421008000a1010018a2058d2008000000003000000060d1004020000001908401010000000764990400000000170a0110163041200c090840200000018000508080000005c2102402c83148000060881314c4203c40824018d2008000000003800000060000000b8400880400000030000000664990404000284071020900000000010000000e0001840a8840901b04c02000000000e8410080b184210080000006c2900400000000069220101e14802000000000a0000000c8220100e2440200050044060000001b084090080081103c610240000000018000000151480203
  | 7, 1 => 0x10a20200000010002008061480200428824055020480f1a40101000c0100a2900406812008071020900800000040d1024000001840a902090180000006c21024000000001b0a01100614802020000000d8c10480800000030000000440900406000184031840900604062020000000f8c1048080000002324c8200001802040032440c0000003000061030000000c812008030a40100000000070500c4060000001c0000002038022036499040600000008000308121484201c6900400852108000000003630412010000000600100400000000100000007070144058420480b0840900800000060010a20400000004004088180000004
  | 7, 2 => 0xa400c406001044070805101620412000000000a000000100000003a1040200c488240200000010000000261480200c6082403850288071840900e3480200c6082402000000180000000000000040008220000100400004008100000006208804078930080800000036348020000000009810188000000003000000060000000a0000001b182090062440200a69004060e01880c000000180000002001882040000001c0000003e3440200c210240285210804006408380000006000000044110080400000025348020300000008000000158260100000000040d1084020000000b120310100000004000000048521080c000000300000006
  | 7, 3 => 0x802060000001b0a01100624022010000000d8810480400000036000a2010000000c0000001c0000003610812020000000c0000001b0a0510100081100000000084110080312201008000000400000002000000100000003000411020000000c0000001814011010000a101c2900402000000100001080000000060000000c0000001708409000000000100000008000000040000003000000040000000c8120080400000030000000700000004000000040000002e2006200c2900402000284000000003000000050000000c000000100000000000000060000000e000000000020081800000070000000cc531080f020510106881201
  | 7, 4 => 0xf8c204805024010180000006c6900400c13008010a421008000a1010000000d893008000000002d30812030000000a0000001b0203100000000050000000c0000001c0000002800851010000c2020000001d0a42101800000060500c4058021480708409002148120100000008000000080003080324c8202000142038c2048008220100204802000000000f8c10480400030810000000600000006002144000000002000000060000000c000000140000003e1480200649904074d10080d0a20900000000060000000e00000014000108010440201000000098c018808000000300000007c488040385200800000508080000006
  | 7, 5 => 0xc21024000000001f0a0510053440203000000040000001c00420805108120300000008002144040042081800000040010a200000000140000003a1484201421004040000001b106090020480203001022000000001b1020101000000060018020441100808004088080040100c488040200000000004288080000007429084020020440c0064881000061020000000c000000180000001800000040000000385200804004088162041201c290040190104801926410000000007000000000000840c00000010008410020880400000000100000003800000060000c2000000001c000000380000007c68804040000001f184010163480200
  | 7, 6 => 0xc2102402000000180000000e2006201428824040000001400000000000000000000001902048070801100800000070000000d8520080b102090000000001000000000021040c00000032048020100000002852108070205100e2040202c4004402002044090a4210000000007000000080000000f1262100a10402030000000e0000001b204090121484202000000040000001b0860900000000060000000c00000013024210100084100208804000000001a982090180081102c690040581310804822010061081201c0990404000000171840900800061030000000c812008040000003630412010000000c81200800000000300006101
  | 7, 7 => 0x822034d20080c000000180000006c29004020e018804000000361480200a4880406000000180042081204802010000000e0000001b182090080000006c29004020021040c000000300000007208804001a21480a9840901800000050000000d4d10080c00000021044020300014202001004083442101314c42020d10040400008400000000280002102c000c405891048071840900000000060700c405842048050a4210000000006c210240188104804000000280000006050044034d20080f1220100800401030000000f8c204803024210053480203000822020000001e9020901a1484203070044038d100800000000200000007
  | 7, 8 => 0x429084061a2048080000001800000040000000e00018408000000300000000c29004000000001c0001081000000060000000f81210803000310080002103001082000020440a8a4010186884202000000080e0188040001081104402010000000d4520080c8220100000021010000000988100800004008000000004c60824000000001b1220900e1480200c6102400000084040000003000000030000000d852008088220100800000070000c2004110080c00000028000000600000008002044040000001000000040d108400000000180000001314c42030000000c000184090240100028062010010a2040e008804004088120480200
  | 7, 9 => 0xd0804008120080c00000038000000040900406000000100000003800061010d108400000000180003080000000060000000c00000014000000390440200c001440589100804004008080000004000142040001840c000308000040101c6880400000184090a42101214842032088040400000013182090000080103c6880404000000100020081610c92020000000e0000840d0a4210180000007050044028521080c0000001800c81030d0804041a21480000000030000000700100204002044040000003214842010000000e00000018344010000081103409004058810480000000018000a101000042040000001c000000300000004
  | 7, 10 => 0xc09884040010440b0840900800401010000000b4520080d0240101b04c0200649904078520080b0a40100204802020000000c000000031820900000000060000c20200000018000000180084102c4082400000000180000003304c0202ca102404000000100000003e204120100102204000000140000002000000060000000cc53108000000000000401020000000d8c204803184090080000004001082060010440c00000012048020000000009802148080000000214842000000000f843048018a6210000000004001082040e00880400000026308120100000008000000180000002800000010000000c00000011826010100000001
  | 7, 11 => 0x8c5310803026210062041200c21024040000001f100310100000006a48804060010440c0000003800021030000000a00000009024010000000004000000034c10480c0001080e24402010000000f881048070840900e14c8202c48804020000001b1001101028022000000000cc13008000001080800000060000420485210804000508152440203409004074520080d0a42101800000040000000d84204804006288000000006000000094520080c00000000000000700102202c130080c1401100a048020000000001881008080062082800811000001c206000000170a40100b24c4202421004021a204800822010000000001
  | 7, 12 => 0x2088040200000018000000080000006c201440400000008000000200000007000000048120080b2020900e20412010018820b8102880b0840900000061010000000d880188000000003600c92020018820000204404000000282806200c010a401893108080001081038022000000000d4420480c0000001000000060000c20585320803100110000040102c8192404000000141403100e40412000000000d8c1048030a40100838022010000000d89018804342010052040203c688040000000010000000300000006a21024061a21480b08409006304020000000008000000103440101624402020000000f8c20480b000510000000007
  | 7, 13 => 0xb082406000000188220100904402020000000c000000040000003e3480201429084038d10080102401008000610200000004002044030a40100800061020700c4018430480a8a40101800000050000000f803248000042080800000060000420200000013020310080000006c48824058c10480400000038000000600108204000000180000003838062010000000e812008000000003000841020000000c000084080020080828022020000000e0000001800010808000210120880404000000171020900800c8102c4082400000000180000000e2440202c40824018402880700629010000e103a6102406000000100000003d3081203
  | 7, 14 => 0xc001440581210804342090121484201c21024000000001f100310000000007c6082403893108000000003104402000000000a002004080c0110000000004000822078810480b1001100000000060000000e41100800000000280085102000142024110080c000000300080103001082048120080b1840900000000070000000cc53108000000003000801020d08040000000018000000202806202609804060000001c1c01101000061010000000c1a2048080000002624c0201c488040200000018000000310440200000142060000001b1020900d30812030000000d4910080c34201010180220200000008c93208000000003e0006202
  | 7, 15 => 0xa1a2108040000003d34802034210040189100803102010100000006a2102406852108080000003a1040201c48804039420480800000030000000662988404000000100000003000401010d082400000000000064880650812020000000e0000001b122090052041203c69004058021480a9020901e10812010000000d85008804140110051081203000802040021440c00000035108120300000006411008000001080e4041201c48804040000001c00000036108120100102203881048001c031010008010100014204000384080000001214842010010a2060000001d0240100204802004090040381028803106090100000004
  | 7, 16 => 0xc00000010000000361081201000000020021440d084010003806200208804020000001b1a401016108120100000008000000188220101800000050000000c1a100804000000200000004c0990405852008040042080e308120200004205891008000020080e148020142908402000000001c05101610812020000000c0003840b102090021484203001922064110080c0001081e1081201000000054021480d8a62101e2440202000000080030440f0a6410080040101421004040000001c0000003e308120142908400000000041403100038022000000000d8d200801826010180006101a61004078d100800000000300000004
  | 7, 17 => 0x42908400411008030a4010062406200c488240584204800000000300006100000042020000001b2040900e30412000000000a0a0088088220101000000070000000a00000018822010100084100c4082404852108000000003624402000000000d4c10480c00000030000000700080200002144080042880800c4100c2900404002104070a60100800000060001420400000014000108020480202001022079010480b1840900e040a2024290840000000014342090063480202c6082400000084040000002e24c020100000009890188081c05100610812000000000e0010440c000000200000006000142060000001b1820900e3041202
  | 7, 18 => 0x142058831480b0a40100000c81070000000189100800000000200000007c8102404002144018a6210000000000c68804000000001b0840900214842004090040188104808000000300000006c68804000000001000200810000000342908400002104040000003d3440203c010a404852108000020881d24402030500c405850088088220101e04c820007004404000000190240100e30812000000000c000000040000002510c1203c6880401852008043440900800000060000000f85028804000000280000007a29004060021440b1a20101000000074290840200000010000000380002101c40824000000001c822010080000006
  | 7, 19 => 0xc61024058c204807122010062040201c4082402852108040000003000000040000000c000000100000003000c4102000000081a1008070840900e1480200609804060000001800050816140220000000009852008000000003800000060010a2060000001c000000300000004208804020030040f00429000000a103000000080000000f106290021484202c48044020000001c0000003000061030000000e000000010a42100000000030000000c0000001c0000003e50812020000000e00210407084090000000005c480c400000000180000003800c510200000008000184080042080800c1102c4082401881048010a4090080000003
  | 7, 20 => 0xc018a40400104408000000200000002c610240200000008000000200081101c6880400001044000000002000c41020000000a00000010002088180000006c0988402000084000003081a14412000010820400200404002088100000005c408240485210801024010080000006429084000000001b0a40101624c02020000000e000000080000000d3041203c2900400000000080000003640412024290840200000004000000280000006208804038c2048000042881214412020000000c0000001c0062881624412010000000e0001840b1003101000000050000000c000000180000002800000060000000800000018000000200000000
  | 7, 21 => 0x20002840c0000002000000040000000485210804000708000000007ca1024040000001e8840901800000060d1084040000000e8840901800000040000000ec130080000000032108020142908406000000100000003e3440200c2900401852008000000003314c4203c40824000032040f0a4010080000004c8102404000000180000003204802010000000c000000180000001800000000000c2048521080834409008000000100014205812108090a4210080000003c48804020000001b0a011015344020300000006002004070840900b04c020000000000000084000000003000000010000000e0000001f0a64100e24c0200
  | 7, 22 => 0x10a20400000018344290100000005c408040000000018000000362406202609804001a2108000000002000021010000c2040000001f1840900b14c42000000000e000000100000003000000040000000d4520080c0007080000021000000420588100803102010100000001c280440200000018000000300000005000000098121080400420808000610042908400000000180000003620402000000000c0000000b0a40101604842000000000e000000180000002800000040d10a405880088040000003e3480201000000080000001000000038000000700000008000000068860901800000060000000c852048040c0110080000007
  | 7, 23 => 0xd80214808000000200000006000000000000001d8260101000c11000d10a40000000004000000200000004c0014404000000180000002614802000d10840400000011024010180000006c400c404000000150a42100304c0203c4004405881008018a6210053480203428824020002840c0000003a048020100014204000000040000003634802020000000a000000150a42101000000060000000a4110080f0242101000000060010a2000000001c0000001304c0202000000080000000c000000300000001208804020000001c0000002000061020000000c0e0288043442900614802000000000d4810080d0a4210005880203
  | 7, 24 => 0xe00038408000000300000004c21824040000001712209016008520000000006000000130a40100800000070000000c8521080c00050800008510100000004000000070005100000000040000000e852108070042900000000060000c2038c008805024010180002101c680c404c13008000000001204802010000000c000000100000001800000060010a20000008408000000310440200c400c40000000017020310161480200c40044014420480c000000363085201649884040002840300429000000210100000002001044010a42100b04c02000001420000008408000000361480202c0014400c5310800000000300000007
  | 7, 25 => 0xc411008080000003000000060000000c000000000042081000000070000000c000000190a4210061480201a690040600214408000000300000003c48824000000001c0000003000021000000000c0000000b1820900000000064290840194324808000708100000003a6102407881008070840900a148420000004204000000128a4010182806200070044000000840c344290080000006c29004038d2008040000002a04802010000000c000084040000003214842010000000e00000013084090100000006c21824000000001b1001101624412000500c4040e0088080000003000000000000000e1a104808000000380000000
  | 7, 26 => 0x600000008002144070042900a1484203a010a406c130080c0001080e1480200
  | 8, 0 => 0x800038400000308080000000001902000001840c000000100000006000822000000840400000020000e100001002000000001000640808000e100000142020031040c0062880000851010008020200000018000000280085103001022000010040c0000003000000060010a2000020440c0000003000841010010820000028400000000300000002001002000020440c004088000084101000000040031440c00000038008110200014202000000100000000000000060001c2000002840c00050818000000600102202000000180000001800000040001c200000184040003080000000060018020600018400000000100041100
  | 8, 1 => 0x19020600000010000508000000006000042040000840c0042880000c41000000000c000000100042880000000040000000400038400004208180085100001022060020440c00070808000210200082200001044040064081000021010001c2000000001800000018008010000080200000000100000002000801030000000a003104040000000800851000001420000028400006288000000006000802000000001000050800000000700000002000000080020881000c11030008020600028404000508000085101001882000000001800000030004010000082202000000180020081000c01030000420000000018000000300002100
  | 8, 2 => 0x284000042081800801000001c2060002840c0007081800000060001420200210400000308000084102000000060020440c000308180002100001922000000001000640800000e100001022020010040c0060880000000040018a2000000001800200818000e102000142060000840c0003080000000040001420600214400002008080000006001822000032040c00030808000000600102200000284040003081000411010008020600210404000108000000006000042000000000000000020000210300000006002004040001081800801000000420600028408000108180000001000042000032040c004008080006101
  | 8, 3 => 0x8000284040000000000000060000c2020010440400010810000610300014200000000100000002000000000000c20200104400000000100000004001882000002840800000020000e103000000080003840c00000020000210100000000000000180062080800851000000420000100404000708000085100000042060010040c006088000002103001902000030040400000020000210100180206002144040007081800000000000c206000384080020881800c010000080200003044000000003000061000018a2000010440400030810008110000108200003104000005080000000060008020400028400000000200000001
  | 8, 4 => 0x8220000000018000000300000004001022000030440800010808000610300000000000384080000002000000040000000c0000001000000008000a100000142000020040c0060080000000060010a2060000000c00000008000a1030000c200003004000000003000000060000000800104400000108080002103000802020000001000050810000e1000010820600000018000108000002101001082060000001800000030008410300100202000000100000002000c810100000008003044000040880800000050000000800214408004208080000007000000020003840c00428808000a1030001420200000018006008080000006
  | 8, 5 => 0x180202003104000000003000c41020010a2000002840800400818000210100080202002004040001081800000040000000c000000180020081800c51000000000c000000100000003000000060018a206000084040020080000c110300102202000000100000002000000060018a2000010440000000020000000400082206000284000000003000c510200000008000284040000002000c11030000000c0001840000000030000000400180200000000180042080800841030010a200000000080000002000000060001c200002044040007080800811030010a206001004040000000800000040000420200000018000000200000002
  | 8, 6 => 0xc2060000001000000030000000400000008000184000000002000401000000c206000184080001080000000050000000c0000001c00000020000a1010018a2060010040000050808000000100180204000084000040080800811000000000c00008404000508000085100001082020000840c00428808000e10300182200000000080042080800021000000000c0000001800010808000a1000000000c00214408000000380000003000042000020440c006208000006101001902000000001800000008000a103000142000031040c00050808000000400180200000000080020880800000060008220000204400000508080085101
  | 8, 7 => 0x1c20000000018000108000002101000802020020440800050808000a103000000060031040c0000003000841010010a206000000180001080800061000010a202000084000000003000411010000000c0000840c000000300000004001082000000840000000018000a1000000000c000000180062881800811000018020000008400000508180000001001022000000001000070800000610100000008002044040005080800401000000c2060000001000420808000000400000008000084000042081800851010001c2060000001800000030000a101000142000000840400420800000e1010000000c0030040c000000200006101
  | 8, 8 => 0xc0002840000000030000a10300000002002144000000002000000060000000800104404004008080000006000000080010040c0007080000000060000000800000018000108000000006000042000000000400050800000e1010010a200000000100060080800021010000000c00018404004088180000001000802040021040000400818000a10000000008000000100000003000c11030001420200028400000000180085101000000080003840000408818000000100102206000000100000003000000040019220600018404000108080000006000000080021040000600800004010000004202001004000042080000c8101
  | 8, 9 => 0xc000000180020080000c41000001c204003004040000003000000060010a202001004080000002000841010010a2060000001c0000002000061030010820600008400006288000002103001822000000001000428808000210300004200000084000020080000000010000c2060001840c00600818000210200004206002104080000003000000020000000a000000100001080000c410100000002000284040005080000021010000000c0000840c0062080000851000010a2060000001800608818008110100000008002004000042080000000040000000800210400002008000000006000042040031440c0042080800c1100
  | 8, 10 => 0x18a20400000010004288000000004001082000000840400428810004010300004206000000180005080000021010000000c001004040000003000c010000014206000000100042081000811000000000600214404000508000000006000000080000001800628800000a10200000000000384000000001000811010000000c0003840c00050808000000400108200000084000007080000000060001420200018404000708100040101001882000000840c0001081000c81030019020200000010000000200002100000000040000001000000030000e10000180200000000100007081800c91030018a2000000840000420800000e100
  | 8, 11 => 0xc000000100001080000000040000000c00000010000000000000006000042000021440c00000018000000400004202002104040000003000000060000000a0000840000000028000000000004200003144000000002000061000000000c00000018004208180000004000042020003840c004208080085103000042020021440c000000280000006001882060030440000000038000a103001822060000001000010818000a100001822000003840c0001080800841010000000e003044080020080800000040018a206000000180000002000000040008220200214400000308000000004000000040021440c000000000000003
  | 8, 12 => 0x8000084000001080800000040000000c00000018004288080084103000042020000000c0000003000000020000000a0000000000010800008510100014202000000100001080800000040001c20200210400000708080002100000042060030440c006008000000006000000080030040c0007080000c01000010820000000010006008100084100
  | 9, 0 => 0x300000000000000000000001800000000000000400000004000000080000000000000060000000000000000000000100000006000000040000000800000000000000200000008000000000000000000000060000000c000000100000000000000000000000400000000000000000000000000000040000000800000030000000000000004000000080000003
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
  | 3 => 22
  | 4 => 112
  | 5 => 311
  | 6 => 615
  | 7 => 457
  | 8 => 180
  | 9 => 14
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 564
  | 7 => 1673
  | 8 => 804
  | 9 => 37
  | _ => 0
def facts : List SliceFact := [(Restriction8.dom, Restriction8.roots, Restriction8.goal, 9), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 9), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 9), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 8), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 7), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 7), (Restriction24.dom, Restriction24.roots, Restriction24.goal, 6), (Restriction26.dom, Restriction26.roots, Restriction26.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 328, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction26.lower⟩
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
private theorem tagChecked_324 : ∀ i, 324 ≤ i → i < 328 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 4 324 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 328 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split (range_split tagChecked_36 tagChecked_48) (range_split tagChecked_60 tagChecked_72))) (range_split (range_split tagChecked_84 (range_split tagChecked_96 tagChecked_108)) (range_split (range_split tagChecked_120 tagChecked_132) (range_split tagChecked_144 tagChecked_156)))) (range_split (range_split (range_split tagChecked_168 (range_split tagChecked_180 tagChecked_192)) (range_split (range_split tagChecked_204 tagChecked_216) (range_split tagChecked_228 tagChecked_240))) (range_split (range_split tagChecked_252 (range_split tagChecked_264 tagChecked_276)) (range_split (range_split tagChecked_288 tagChecked_300) (range_split tagChecked_312 tagChecked_324)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 22 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 10 12 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 22 → dat.check 3 i = true := (range_split z3_0 z3_12)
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
private theorem z4_108 : ∀ i, 108 ≤ i → i < 112 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 4 108 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 112 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 (range_split z4_36 z4_48))) (range_split (range_split z4_60 z4_72) (range_split z4_84 (range_split z4_96 z4_108))))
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
private theorem z5_300 : ∀ i, 300 ≤ i → i < 311 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 11 300 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 311 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split z5_36 (range_split z5_48 z5_60))) (range_split (range_split z5_72 (range_split z5_84 z5_96)) (range_split (range_split z5_108 z5_120) (range_split z5_132 z5_144)))) (range_split (range_split (range_split z5_156 (range_split z5_168 z5_180)) (range_split z5_192 (range_split z5_204 z5_216))) (range_split (range_split z5_228 (range_split z5_240 z5_252)) (range_split (range_split z5_264 z5_276) (range_split z5_288 z5_300)))))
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
private theorem z6_612 : ∀ i, 612 ≤ i → i < 615 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 3 612 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 615 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split z6_36 (range_split z6_48 z6_60))) (range_split (range_split z6_72 (range_split z6_84 z6_96)) (range_split (range_split z6_108 z6_120) (range_split z6_132 z6_144)))) (range_split (range_split (range_split z6_156 (range_split z6_168 z6_180)) (range_split z6_192 (range_split z6_204 z6_216))) (range_split (range_split z6_228 (range_split z6_240 z6_252)) (range_split (range_split z6_264 z6_276) (range_split z6_288 z6_300))))) (range_split (range_split (range_split (range_split z6_312 (range_split z6_324 z6_336)) (range_split z6_348 (range_split z6_360 z6_372))) (range_split (range_split z6_384 (range_split z6_396 z6_408)) (range_split (range_split z6_420 z6_432) (range_split z6_444 z6_456)))) (range_split (range_split (range_split z6_468 (range_split z6_480 z6_492)) (range_split z6_504 (range_split z6_516 z6_528))) (range_split (range_split z6_540 (range_split z6_552 z6_564)) (range_split (range_split z6_576 z6_588) (range_split z6_600 z6_612))))))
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
private theorem z7_456 : ∀ i, 456 ≤ i → i < 457 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 1 456 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 457 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 z7_36)) (range_split (range_split z7_48 z7_60) (range_split z7_72 (range_split z7_84 z7_96)))) (range_split (range_split (range_split z7_108 z7_120) (range_split z7_132 (range_split z7_144 z7_156))) (range_split (range_split z7_168 z7_180) (range_split z7_192 (range_split z7_204 z7_216))))) (range_split (range_split (range_split (range_split z7_228 z7_240) (range_split z7_252 (range_split z7_264 z7_276))) (range_split (range_split z7_288 z7_300) (range_split z7_312 (range_split z7_324 z7_336)))) (range_split (range_split (range_split z7_348 z7_360) (range_split z7_372 (range_split z7_384 z7_396))) (range_split (range_split z7_408 z7_420) (range_split z7_432 (range_split z7_444 z7_456))))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 180 → dat.check 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_12 z8_24)) (range_split (range_split z8_36 z8_48) (range_split z8_60 z8_72))) (range_split (range_split (range_split z8_84 z8_96) (range_split z8_108 z8_120)) (range_split (range_split z8_132 z8_144) (range_split z8_156 z8_168))))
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
def target (x : Fin 7 → Bool) : Bool := (312248682786291835626963713796864534696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.or, [6, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [13, 9]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114879

theorem PEqualNP.Outside.L_meta_114879 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312248682786291835626963713796864534696 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312248682786291835626963713796864534696 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312248682786291835626963713796864534696 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312248682786291835626963713796864534696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114879.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [13, 9]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [15, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
