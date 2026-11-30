import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115006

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
def dom : Nat := 0xff000000ff000000000000000000
def goal : Nat := 0xea000000a8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (73, 75), (73, 77), (73, 105), (74, 75), (76, 77), (78, 79), (78, 110), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110),
  (72, 75), (72, 77), (72, 79), (72, 105), (72, 107), (72, 109), (72, 110), (73, 111), (74, 111), (76, 111), (78, 111), (104, 111),
  (106, 111), (108, 111), (72, 111)]
def dictW : Nat → Nat
  | 0 => 0xaa000000aa000000000000000000aa00000000000000000000000000a0000000a00000000000000000008800000088000000000000000000550000005500000000000000000033000000330000000000000000000f0000000f00000000000000000000000000ff000000000000000000
  | 1 => 0xee00000000000000000000000000ec000000ec000000000000000000e0000000e0000000000000000000cc000000cc000000000000000000cc00000088000000000000000000cc00000000000000000000000000c8000000c8000000000000000000c0000000c0000000000000000000
  | 2 => 0xfa000000f0000000000000000000fa00000000000000000000000000f8000000f8000000000000000000f0000000f0000000000000000000f0000000a0000000000000000000f000000000000000000000000000ee000000ee000000000000000000ee000000cc000000000000000000
  | 3 => 0xff000000f0000000000000000000ff000000cc000000000000000000ff000000aa000000000000000000ff000000a0000000000000000000ff00000088000000000000000000ff00000000000000000000000000fc000000fc000000000000000000fa000000fa000000000000000000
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
  | 3, 0 => 0xd51c74d65074d51274ed1864d51874d52074d35874dd1874d5d874e51874a3d874d61854d51674d52244fc9874f51474d55874d4d874b51874
  | 4, 0 => 0xd50e24d524c3aff5461d41aa30e9acd1875d518702835460d35461c2baa30e65d51883afb5461d75461c6a0d30e14d518a3af75461d75461c4baa30e4505187026b1461d75461cabaa45875
  | 5, 0 => 0xd51874
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xf62fe788eaad7a2be434571dd0bb3183cda431decd7f4a67c33a65edbdd37ffbb6ce20b49a99fdec8ec1af625d3b99425978e0ab51b1086151ae60f13aa0135d21a48e5917ea08bf04479d53
  | 4, 0 => 0xeffe8ea2e101a1b5dfc5fb18cda431debefa88d2bce7dda6a6a5b64598c9aeda9222006e831063d77d9e5a1f748ce5946d5866cb5ef1a59c502854314e4687334b644bae46e41bb71f81a1ec04b6a09200201671
  | 5, 0 => 0xcda431de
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
def dom : Nat := 0xff000000ff000000ff000000ff00
def goal : Nat := 0xea000000a8000000aa000000a800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5172014450135379411238308607426560, 46, 110)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xff00ff000000000000000000
def goal : Nat := 0xea00a8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction2
namespace Restriction3
def dom : Nat := 0xff00ff0000000000ff00ff00
def goal : Nat := 0xea00a80000000000e800a800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78919881707896124284348661760, 25, 89)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction3
namespace Restriction4
def dom : Nat := 0xff00ff00ff00ff000000000000000000
def goal : Nat := 0xea00ea00ea00a8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338953139004072225094913792896307036160, 73, 89)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction4
namespace Restriction5
def dom : Nat := 0xff000000000000000000000000
def goal : Nat := 0xe8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (97, 99), (97, 101), (98, 99), (98, 102), (100, 101), (100, 102), (96, 99), (96, 101), (96, 102), (97, 103), (98, 103), (100, 103),
  (96, 103)]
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
def dom : Nat := 0xff000000
def goal : Nat := 0xe8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xff00ff0000000000ff00ff00, 24), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xff00000000000000ff000000
def goal : Nat := 0xea00000000000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78918677504442992524819169280, 25, 89)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xff000000ff000000ff000000ff000000
def goal : Nat := 0xea000000ea000000ea000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953138925153547608845486851159490560, 25, 57)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xff000000ff000000
def goal : Nat := 0xea000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction7.lower
end Restriction9
namespace Restriction10
def dom : Nat := 0xff00ff00ff00ff00
def goal : Nat := 0xea00aa00e800a800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18374686483949813760, 14, 30)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xea00ea00ea00a800ea00aa00e800a800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (9, 11), (9, 13), (9, 41), (10, 11), (12, 13), (14, 15), (14, 30), (25, 27), (25, 29), (25, 57), (25, 89), (26, 27),
  (26, 30), (28, 29), (28, 30), (40, 41), (42, 43), (44, 45), (46, 47), (46, 62), (46, 110), (56, 57), (58, 59), (58, 62),
  (60, 61), (60, 62), (73, 75), (73, 77), (73, 89), (73, 105), (74, 75), (76, 77), (78, 79), (78, 94), (78, 110), (88, 89),
  (90, 91), (90, 94), (92, 93), (92, 94), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110), (120, 121), (122, 123), (122, 126),
  (124, 125), (124, 126), (8, 11), (8, 13), (8, 15), (8, 27), (8, 29), (8, 30), (8, 41), (8, 43), (8, 45), (8, 47),
  (8, 57), (8, 59), (8, 61), (8, 62), (8, 75), (8, 77), (8, 79), (8, 89), (8, 91), (8, 93), (8, 94), (8, 105),
  (8, 107), (8, 109), (8, 110), (8, 121), (8, 123), (8, 125), (8, 126), (9, 127), (10, 127), (12, 127), (14, 127), (25, 127),
  (26, 127), (28, 127), (40, 127), (42, 127), (44, 127), (46, 127), (56, 127), (58, 127), (60, 127), (73, 127), (74, 127), (76, 127),
  (78, 127), (88, 127), (90, 127), (92, 127), (104, 127), (106, 127), (108, 127), (120, 127), (122, 127), (124, 127), (8, 127)]
def dictW : Nat → Nat
  | 0 => 0x33003300000000003300330000000000220022000000000022002200000000000f000f0000000000ff00ff00000000000f000f00000000000f000f00000000000c000c00000000000c000c0000000000050005000000000005000500000000000300030000000000030003000000000000000000ff00ff00ff00ff00
  | 1 => 0xff00ff0000000000ff00ff0000000000ee00ee0000000000ee00ee0000000000770077000000000077007700000000005f005f00000000005f005f00000000005500550000000000ff00ff000000000055005500000000005500550000000000500050000000000050005000000000003f003f00000000003f003f00
  | 2 => 0x50005000500050055005500550055000500050005000500050005000500050004000400040004000400040004000400030003000300030033003300330033000300030003000300030003000300030002000200020002000200020002000200010001000100010001000100010001000000ff000000ff000000ff000000ff00
  | 3 => 0xf000f000c000c000f000f000c000c000f000f000a000a000f000f000a000a000f000a000f000a000f000a000f000a000e000e000e000e000e000e000e000e000c000c000c000c000c000c000c000c000a000a000a000a000a000a000a000a000800080008000800080008000800080007000700070007000700070007000700
  | 4 => 0x1f001f001f001f001f001f001f001f00150015001500150015001500150015001300130013001300130013001300130011001100110011003300330033003300110011001100110011001100110011000f000f000f00ff000f000f000f00ff000f000f000f000f000f000f000f000f000f000f000f000f000000000000000000
  | 5 => 0x330033003f003f00330033003f003f0033003300330033003300330033003300330033003300330000000000000000003300330033000000330033003300000033003000330030003300300033003000300030003000300030003000300030002a002a002a002a002a002a002a002a0022002200220022002200220022002200
  | 6 => 0x44004400440044004400440044004400400040004000400040004000400040003f003f003f003f003f003f003f003f003c003c003c003c003c003c003c003c00370037003700370037003700370037003300770033007700330077003300770033003f0033003f0033003f0033003f0033003300770077003300330077007700
  | 7 => 0x550055005500550000000000000000005500550055000000550055005500000055005500440044005500550044004400550044005500440055004400550044005400540054005400540054005400540050005000700070005000500070007000500050005000500050005000500050004c004c004c004c004c004c004c004c00
  | 8 => 0x5f005f005f005f0000000000000000005f005f00000000005f005f00000000005f0000005f0000005f0000005f0000005700570057005700570057005700570055005f0055005f0055005f0055005f0055005500770077005500550077007700550055005500ff00550055005500ff0055005500550055005500550055005500
  | 9 => 0x7f007f007f007f007f007f007f007f007700770077007700770077007700770077007700770077000000000000000000770077000000000077007700000000007700000077000000770000007700000070007000700070007000700070007000660066006600660066006600660066005f005f005f005f005f005f005f005f00
  | 10 => 0xa0008000a0008000a0008000a00080008f008f008f008f008f008f008f008f008c008c008c008c008c008c008c008c008800880088008800880088008800880088008800880088000000000000000000880088008800000088008800880000008800880080008000880088008000800080008000800080008000800080008000
  | 11 => 0xaa00aa000a000a00aa00aa000a000a00aa00a000aa00a000aa00a000aa00a000a800a800a800a800a800a800a800a800a800a800a800a800a000a000a000a000a500a500a500a500a500a500a500a500a200a200a200a200a200a200a200a200a000a000a000a000a000a000a000a000a000a000a000a0000000000000000000
  | 12 => 0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000000000000000aa00aa00aa000000aa00aa00aa000000aa00aa00a800a800aa00aa00a800a800aa00aa00a000a000aa00aa00a000a000aa00aa00a000a000aa00aa0000000000aa00aa0088008800aa00aa0088008800aa00aa0080008000aa00aa0080008000
  | 13 => 0xbf00bf00bf00bf00bf00bf00bf00bf00bb00bb00bb00bb00bb00bb00bb00bb00b300b300b300b300b300b300b300b300af00af00af00af00af00af00af00af00af00af00af00af000f000f000f000f00ae00ae00ae00ae00ae00ae00ae00ae00ab00ab00ab00ab00ab00ab00ab00ab00aa00aa00bb00bb00aa00aa00bb00bb00
  | 14 => 0xc400c400c400c400c400c400c400c400c300c300c300c300c300c300c300c300c000c000c000c000c000c000c000c000c000c000c000c0000000000000000000c000c000c0000000c000c000c0000000c000c00080008000c000c00080008000c0008000c0008000c0008000c0008000c0000000c0000000c0000000c0000000
  | 15 => 0xcc00c800cc00c800cc00c800cc00c800cc00c000cc00c000cc00c000cc00c000cc008800cc008800cc008800cc008800c800c800c800c800c800c800c800c800c800c800c800c800c000c000c000c000c800c800c800c8008800880088008800c800c800c800c8000000000000000000c800c800c8008800c800c800c8008800
  | 16 => 0xcc00cc00cc000000cc00cc00cc000000cc00cc00c800c800cc00cc00c800c800cc00cc00c000c000cc00cc00c000c000cc00cc00c000c000cc00cc0000000000cc00cc0088008800cc00cc0088008800cc00cc0080008000cc00cc0080008000cc00cc004c004c00cc00cc004c004c00cc00cc000c000c00cc00cc000c000c00
  | 17 => 0xcf00cf0000000000cf00cf0000000000cd00cd00cd00cd00cd00cd00cd00cd00cc00cc00dd00dd00cc00cc00dd00dd00cc00cc00cf00cf00cc00cc00cf00cf00cc00cc00cd00cd00cc00cc00cd00cd00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc000000000000000000cc00cc00cc008800cc00cc00cc008800
  | 18 => 0xe000e000e000a000e000e000e000a000dd00dd00dd00dd00dd00dd00dd00dd00dd00dd00dd00dd005500550055005500dc00dc00dc00dc00dc00dc00dc00dc00d500d500d500d500d500d500d500d500cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf000f000f000f000f00cf00cf00cf00cf000000000000000000
  | 19 => 0xea00ea00ea00ea000000000000000000ea00ea00e800e800ea00ea00e800e800ea00ea0000000000ea00ea0000000000ea00aa00ea00aa00ea00aa00ea00aa00ea000000ea000000ea000000ea000000e800e800e800e800e800e800e800e800e000e000e000e000e000e000e000e000e000e000e000e000c000c000c000c000
  | 20 => 0xee00ec00ee00ec00ee00ec00ee00ec00ee000000ee000000ee000000ee000000ec00ec00ec00ec00ec00ec00ec00ec00ec00ec00ec00ec00cc00cc00cc00cc00ec00ec00ec00ec00a000a000a000a000ec00ec00ec00ec000000000000000000ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00c000c000c000c000
  | 21 => 0xee00ee00ee00cc00ee00ee00ee00cc00ee00ee00ee00aa00ee00ee00ee00aa00ee00ee00ee000000ee00ee00ee000000ee00ee00ec00ec00ee00ee00ec00ec00ee00ee00ea00ea00ee00ee00ea00ea00ee00ee00e000e000ee00ee00e000e000ee00ee0088008800ee00ee0088008800ee00ee0000000000ee00ee0000000000
  | 22 => 0xf000c000f000c000f000c000f000c000f000a000f000a000f000a000f000a000f0000000f0000000f0000000f0000000ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00cc00cc00cc00cc00ee00ee00ee00ee00aa00aa00aa00aa00ee00ee00ee00ee008800880088008800ee00ee00ee00ee000000000000000000
  | 23 => 0xf000f000e000e000f000f000e000e000f000f000c000c000f000f000c000c000f000f000a000a000f000f000a000a000f000f000a000a000f000f00000000000f000f00080008000f000f00080008000f000f00050005000f000f00050005000f000f00030003000f000f00030003000f000e000f000e000f000e000f000e000
  | 24 => 0xf300f30000000000f300f30000000000f3000000f3000000f3000000f3000000f200f200f200f200f200f200f200f200f100f100f100f100f100f100f100f100f000f000f000f000f000f000f000f000f000f000f000f0000000000000000000f000f000f000a000f000f000f000a000f000f000f0000000f000f000f0000000
  | 25 => 0xfa000000fa000000f0000000f0000000f800f800f800f800f800f800f800f800f800f800f800f800f000f000f000f000f800f800f800f000f800f800f800f000f700f700f700f700f700f700f700f700f500f500f500f500f500f500f500f500f300f300f300f300f300f300f300f300f300f300f300f3000000000000000000
  | 26 => 0xfa00fa00a000a000fa00fa00a000a000fa00fa0000000000fa00fa0000000000fa00fa0000000000aa00aa0000000000fa00ea00fa00ea00fa00ea00fa00ea00fa00c800fa00c800fa00c800fa00c800fa00aa00fa00aa00fa00aa00fa00aa00fa00a000fa00a000fa00a000fa00a000fa000000fa000000fa000000fa000000
  | 27 => 0xfa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00f000f000f000f000fa00fa00fa00fa00aa00aa00aa00aa00fa00fa00fa00fa000000000000000000fa00fa00fa00aa00fa00fa00fa00aa00fa00fa00f800f800fa00fa00f800f800fa00fa00f800f800fa00fa00f000f000fa00fa00ea00ea00fa00fa00ea00ea00
  | 28 => 0xfc00fc00fc00fc000000000000000000fc00fc00fc00cc00fc00fc00fc00cc00fc00fc00fc000000fc00fc00fc000000fc00fc00f800f800fc00fc00f800f800fc00fc00a800a800fc00fc00a800a800fc00f800fc00f800fc00f800fc00f800fc00a800fc00a800fc00a800fc00a800fb00fb00fb00fb00fb00fb00fb00fb00
  | 29 => 0xfe00fe00fe00fe00fa00fa00fa00fa00fe00fe00fe00fe000000000000000000fe00fe0000000000fe00fe0000000000fe000000fe000000fe000000fe000000fd00fd00fd00fd00fd00fd00fd00fd00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00f000f000f000f000fc00fc00fc00fc00cc00cc00cc00cc00
  | 30 => 0xff000f00ff000f00ff000f00ff000f00ff000c00ff000c00ff000c00ff000c00ff000500ff000500ff000500ff000500ff000000ff000000ff000000ff000000ff000000fa000000ff000000fa000000ff000000ee000000ff000000ee000000fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fc00fc00fc00fc00
  | 31 => 0xff00a000ff00a000ff000000ff000000ff008800ff008800ff008800ff008800ff008800ff008800ff000000ff000000ff008000ff008000ff008000ff008000ff005500ff005500ff005500ff005500ff005500ff0055000000000000000000ff003000ff003000ff003000ff003000ff001100ff001100ff001100ff001100
  | 32 => 0xff00c000ff00c000ff00c000ff00c000ff00c000ff00c0000000000000000000ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff00a000ff00aa00ff00a000ff00aa00ff008800ff00aa00ff008800ff00aa00cc008800ff00aa00cc008800ff00a800ff00a800ff00a800ff00a800ff00a000ff00a000ff00a000ff00a000
  | 33 => 0xff00ee00ff00ee00ff00ee00ff00ee00ff00ee00ff00ee000000000000000000ff00ec00ff00ec00ff00ec00ff00ec00ff00ec00ff00ec00a000a000a000a000ff00e000ff00e0000000000000000000ff00cc00ff00cc00ff00cc00ff00cc00ff00cc00ff00cc000000000000000000ff00c800ff00c800ff00c800ff00c800
  | 34 => 0xff00fc00ff00fc000000000000000000ff00fa00ff00fa00ff00fa00ff00fa00ff00fa00ff00fa000000000000000000ff00f800ff00f8000000000000000000ff00f000ff00f000ff00f000ff00f000ff00f000ff00f0000000000000000000ff00f000cc00c000ff00f000cc00c000ff00f000aa00a000ff00f000aa00a000
  | 35 => 0xff00ff000c000c00ff00ff000c000c00ff00ff000a000a00ff00ff000a000a00ff00ff0005000500ff00ff0055005500ff00ff0005000500ff00ff0005000500ff00ff0003000300ff00ff0003000300ff00ff0001000100ff00ff0001000100ff00ff0000000000ff00ff0000000000ff00fc00ff00fc00ff00fc00ff00fc00
  | 36 => 0xff00ff00330033000000000000000000ff00ff0030003000ff00ff0030003000ff00ff0020002000ff00ff0020002000ff00ff0015001500ff00ff0015001500ff00ff0011001100ff00ff0011001100ff00ff0010001000ff00ff0010001000ff00ff000f000f00ff00ff000f000f00ff00ff000f000f000000000000000000
  | 37 => 0xff00ff0088008000ff00ff0088008000ff00ff0080008000ff00ff0080008000ff00ff0077007700ff00ff0077007700ff00ff0055005500ff00ff0055005500ff00ff0050005000ff00ff0050005000ff00ff003f003f00ff00ff003f003f00ff00ff003c003c00ff00ff003c003c00ff00ff0033003300ff00ff0033003300
  | 38 => 0xff00ff00aa008800ff00ff00aa008800ff00ff00a800a800ff00ff00a800a800ff00ff00a800a800ff00ff00a000a000ff00ff00a000a000ff00ff00a000a000ff00ff00a000a000ff00ff0000000000ff00ff00a000a0000000000000000000ff00ff0088008800ff00ff0088008800ff00ff0088008800ff00ff0000000000
  | 39 => 0xff00ff00c800c800ff00ff00c800c800ff00ff00c000c000ff00ff00c000c000ff00ff00c0008000ff00ff00c0008000ff00ff00b000b000ff00ff00b000b000ff00ff00af00af00ff00ff00af00af00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff0000000000ff00ff00aa00aa000000000000000000
  | 40 => 0xff00ff00ea00ea00ff00ff00ea00ea00ff00ff00e000e000ff00ff00e000e000ff00ff00cf00cf00ff00ff00cf00cf00ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00cc00cc00ff00ff0000000000ff00ff00cc00cc000000000000000000ff00ff00cc00c000ff00ff00cc00c000ff00ff00cc008800ff00ff00cc008800
  | 41 => 0xff00ff00f000f000ff00ff00f000f000ff00ff00f000f000ff00ff0000000000ff00ff00f000a000ff00ff00f000a000ff00ff00ee00ee00ff00ff00ee00ee00ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00ee00ee00ff00ff00aa00aa00ff00ff00ee00ee000000000000000000ff00ff00ec00ec00ff00ff00ec00ec00
  | 42 => 0xff00ff00fe00fe00ff00ff00fe00fe00ff00ff00fc00fc00ff00ff00fc00fc00ff00ff00fc00fc00ff00ff00cc00cc00ff00ff00fc00a800ff00ff00fc00a800ff00ff00fa00fa00ff00ff00fa00fa00ff00ff00fa00fa000000000000000000ff00ff00f800f800ff00ff00f800f800ff00ff00f500f500ff00ff00f500f500
  | 43 => 0xff00ff00ff00aa000000000000000000ff00ff00ff00a000ff000000ff000000ff00ff00ff00a0000000000000000000ff00ff00ff008800ff00ff00ff008800ff00ff00ff008800aa00aa0088008800ff00ff00ff0088008800880088008800ff00ff00ff000000ff00ff00ff000000ff00ff00ff0000000000000000000000
  | 44 => 0xff00ff00ff00ff001100110011001100ff00ff00ff00ff000c000c000c000c00ff00ff00ff00ff000500050005000500ff00ff00ff00ff000000000055005500ff00ff00ff00ff000000000000000000ff00ff00ff00f000ff00ff00ff00f000ff00ff00ff00f0000000000000000000ff00ff00ff00aa00ff00ff00ff00aa00
  | 45 => 0xff00ff00ff00ff00cc008800cc008800ff00ff00ff00ff00aa00aa00a000a000ff00ff00ff00ff00aa00aa0088008800ff00ff00ff00ff00a800a800a800a800ff00ff00ff00ff00a000a000a000a000ff00ff00ff00ff008800880088008800ff00ff00ff00ff008000800080008000ff00ff00ff00ff003000300030003000
  | 46 => 0xff00ff00ff00ff00ff00ff00a000a000ff00ff00ff00ff00f000a000f000a000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x88022000000000060800030110190045fffffff000e1000060220110047ffffffe00041e0003c3c001ffffffffffc000003ffffff
  | 1 => 0x8154055fffffff801917800cf2e0008022000000000000f0001e1e03301ffffffffe001c3e003fffc066019fffffffc00387c001f8f
  | 2 => 0x81f807ffffffff801ff8000ffff03f00ddfffffff003ff0001e1e004c013000000000063c000303840ee03bfffffffc00f8fc007f9f
  | 3 => 0x81fc07ffffffff801fff800fffe01580760000000000ddf0007fbe07f01ffffffffe007ffe003fffc0fe03ffffffffc00fffc007fff
  | 4 => 0x9244891fffffff8421078410f0e0008022000000000000f0001e1e4902203ffffffe108400104000471e3c7fffffffc1f07fc1f807f
  | 5 => 0xb6cbfeefffffff9ce7087fff0f16d93345fffffff39ce10386602092244880000000631820608c04492356afffffffc21083f22e797
  | 6 => 0x2489122000000018c60818230100008022000000000000f0001e1c000000000000000000000000005b66cd9fffffffce7387ce19f8f
  | 7 => 0x36899a200000001ce6081c330106c0b322000000039c00f3861e1cc3160c40000000701c1e700fc3924689980000000c6307cc11f8f
  | 8 => 0xdb52ac4fffffffe73910645c0216dfb37ffffffff39cfff3867ffedb366cfffffffe739c3e70cfc79b6600000000000e7387c000000
  | 9 => 0xffdfbf7fffffffffff1ffc7ff3fffb77cdffffffffffe30f8fe0636d5ab57fffffff9ce45f9173cbeda956affffffff39c88322e797
  | 10 => 0x5952a540000000671910644cf2092244880000000c63020c0980400010044000000000001e0003c380020088000000000003c000787
  | 11 => 0xdbdeaf7fffffffe73f1fe45ff3fb6ad5abfffffffce722fc8b9e5d6d5000000000019ce45e0000002da15680000000339c80322e780
  | 12 => 0xffdfbf7fffffffffff1ffc7ff3fbefdfbffffffffcff3ffcff9fff7d7af5ffffffff9fe47f91f3cfedff57fffffffff39ffff22ffff
  | 13 => 0x24a952a000000018c6e81ba30d0004081000000000001c00700183ff7efdfffffffffffc7ff1ffcfb6cd9b300000003def0c3c37818
  | 14 => 0x6dbb76e00000007bdef87bef0f09264c980000000c631e0c7981c124c993000000018c63c18f30381254a9500000000c63740dd1868
  | 15 => 0x7ff800000000007ffff80000000ff87fc00000000fffe00fffe001faafea80000001ff9ba1ffcc343af5eb500000003e6ff43fd7868
  | 16 => 0xfffffeffffffffffffffffff0ffffffffffffffffffffffffffffffffffbfffffffffffffffffc3ffffdff77fffffffffffc3fff878
  | 17 => 0x7ffc00000000007fffff8000000fc07f000000000ffc000ffe0001c70e1c00000001f07c01f03fc07ffffffffffffffffffffffffff
  | 18 => 0x71c387000000007c1f007c0ff009264c980000000c631e0c7981c092b54ec0000000631bbe6e8ff7fffffffffffffffffffffffffff
  | 19 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffdfff00000000001fffffe0000003f01fc000000003ff0003ff8000
  | 20 => 0x0
  | 21 => 0x16d9b367fffffff39ce1f3867e3c92244880000000631820608c04000000000000000000000000000
  | 22 => 0xb6c99a2fffffff9ce7081c330100008022000000000000f0001e1c00000000000000000000000000000000000000000000000000000
  | 23 => 0x401100000000000078000f0e000002000000000000000001e0000000000000000000000000000000000000000000000000000000
  | 24 => 0x0
  | 25 => 0x401100000000000078000f0e0008000000000000000f0000000000004000000000000000003c0000000000000000000000000000
  | 26 => 0xb6cd9b3fffffff9ce70f9c33f1e491a2660000000318c1f3047e3e4912247ffffffe10841e1043c3c0aa02afffffffc00c8bc006797
  | 27 => 0xffdfbf7fffffffffff1ffc7ff3fb6ad5abfffffffce722fc8b9e5f6d5ab57fffffff9ce45f9173cbdb66cd9fffffffce7387ce19f8f
  | 28 => 0x4000000000000000038000000008000000000000000070000000000000000000000000000000000000000000000000000000000
  | 29 => 0x24a952a000000018c6e81ba30d124c9933fffffff0843cf0f21f9c008102000000000003800e0030001000000000000000700000000
  | 30 => 0x2040800000000000e003800c0004000000000000001c00000000008000000000000003800000000000200000000000000001c0000
  | 31 => 0x20a142800000001806e01b830c041428500000000300dc0370618082040800000000601800600c000010204000000000007001c0060
  | 32 => 0x2401500000000018c0001ba00004802a000000000318000374000092a54a80000000631ba06e8c341244a9100000000c63040dd1808
  | 33 => 0x2481520000000018c6001ba30004842a1000000003181c03740180908542000000006303806e80301210a8000000000c60700dd0000
  | 34 => 0xa4e952afffffff98c7e81ba30d04952a540000000318dd037461a092a00000000000631ba00000001240a9000000000c63000dd1800
  | 35 => 0x3601d8000000001ce0001fb00016dd3b55fffffff39cfd03f661a297e55bbffffffe637fe06ebc3c5276a9dfffffffcc63f7cdd1fef
  | 36 => 0xfffbfeeffffffffffff87fff0f16ddbb77fffffff39cfdf3f67fbedbb66cfffffffe739fbe70cfc79b7600000000000e73f7c000000
  | 37 => 0x40000000000000000380001fff7fddffffffffffff0fffe1e3ffeffbbfffffffffffe1fffc3c36ddbb700000003def7c3df7878
  | 38 => 0x1000000000000000000f00004081000000000001c00700180008102000000000003800e00300010204000000000007001c0060
  | 39 => 0x2400000000000000e78000000004081000000000001c00700180000100000000000000000e000000020088000000000003c000787
  | 40 => 0x24a8000000000018c6e8000000049500000000000318dd000000000091064000000000039e0e03f380122040000000000073c1c0060
  | 41 => 0x24a953a000000018c6e81ba3fd041020600000000300c003007e0092a54a80000000631ba06e8c341254a9500000000c63740dd1868
  | 42 => 0x2425519000000018c0e79ba0fce4842a1000000003181c03740180900540000000006300006e80001200a8000000000c60000dd0000
  | 43 => 0x24a953a000000018c6e81ba3fd0490aa620000000318c0f3747e1c92054c000000006318006e8fc01254a9500000000c63740dd1868
  | 44 => 0x24ad52a000000018c6ef9ba30d049580220000000318ddf0001e1c92b00000000000631bbe000000125600000000000c6377c000000
  | 45 => 0x412244800000006018e0638c0c082040800000000c03000c018001040810000000018060018030001256a9d80000000c6377cdd1fef
  | 46 => 0x4802600000000063000063c00009264c980000000c631e0c7981c1244991000000018c60418f300820912240000000300c7031c6060
  | 47 => 0x482260800000006300e063c00c09044c100000000c601c0c780181200980000000018c00018f00002401300000000031800031e0000
  | 48 => 0x493264c00000006318f063cc0e092600000000000c631e00000001240990000000018c60018f300024813200000000318c0031e6000
  | 49 => 0x5a02e80000000067200067d0000a2850a00000000c83200c819e0124d997400000018c63df8f33fbedb97667fffffff39cf833ee070
  | 50 => 0xffffffffffffffffffffffffffffff7fddffffffffffff0fffe1e36ddbb77fffffff9ce7df9f73fbadba0000000000339cfbc000000
  | 51 => 0x41020400000000601800600c0009264c980000000c631e0c7981c124c993000000018c63c18f303824993260000000318c7831e6070
  | 52 => 0x412245800000006018e0638cfc0820c0a20000000c0300fc019e1d040814000000018060018033c020810280000000300c003006780
  | 53 => 0x4802600000000063000063c00009004c000000000c60000c780001200000000000018c0000000000209322c8000000300c73f1c67e7
  | 54 => 0x49066510000000631807e3ccf0e9264c980000000c631e0c7981c124c993000000018c63c18f3038241330c8000000318073f1e07e7
  | 55 => 0x493665d00000006318f7e3ccfee926cc980000000c631efc7981c124d004400000018c63de0003c3a49a0000000000318c7bc000000
  | 56 => 0x6c0370000000007bc0007be0000d366cd80000000f63de0f79e1c1860c1800000001e07801e03c006dbb76effffffff39cfbf3ee7f7
  | 57 => 0x6db800000000007bdef80000000db56ed40000000f7bdd0f7de1a1b60dd800000001ef7801efbc003699ba600000003dec783df6070
  | 58 => 0xfffbfeeffffffffffff87fff0f0db76edc0000000f7bdf0f7de1e1b6e99300000001ef7be18f303836dca9500000003def7c0dd1868
  | 59 => 0x6dbe65d00000007bdeffe3ccfeedb780000000000f7bdff0000001b00dc000000001ef0001ef800030c183800000003c0f003c07f80
  | 60 => 0x710385000000007c18007c0cf00e1070600000000f80c00f807e01b6fddfc0000001ef7bffefbfffb6dfbb700000003def7ffdf7878
  | 61 => 0xf7cf9f3ffffffffcff0ffc3ff1eeb972e40000000f9be10f85fe23df2e7cbffffffff3fc21f0ffc438e1c3800000003e0f803e07f80
  | 62 => 0xfffbffeffffffffffff87fffff0fff00000000000fffff00000001e74e9d00000001fc7c41f13fc87de9d7a7ffffffff9f883e2ff90
  | 63 => 0x71c387000000007c1f007c0ff00e3870e00000000f83e00f81fe01c70e1c00000001f07c01f03fc038e1c3800000003e0f803e07f80
  | 64 => 0x71c387000000007c1f007c0ff00e1070400000000f80c00f806001c70e1c00000001f07c01f03fc038e1c3800000003e0f803e07f80
  | 65 => 0x71e3c7800000007c1fe07f8ffc0e3c00000000000f83fc00000001c71e1c40000001f07c1ff03fc3b8e1c3800000003e0f803e07f80
  | 66 => 0x71e000000000007c1fe00000000ebd7af40000000f9bfd0ff5ffa1d7a00000000001f37fa000000038f1e3c00000003e0ff03fc7fe0
  | 67 => 0x75efd7b00000007cdfefffaffdeebd80000000000f9bfdf0000001d7af5e80000001f37fa1febff43af400000000003e6ff40000000
  | 68 => 0x79f3e7c00000007f1ff07fcffe0f3e00000000000fe3fe00000001e28f8a00000001fc1b81ff0c303c01f0800000003f80003fe0780
  | 69 => 0x7df800000000007fdff80000000f3efcfa0000000fe3fefff9ffdde7d00000000001fc7fde0000003cf800000000003f8ff80000000
  | 70 => 0xfe47f91fffffffffe107fff0f0ffc87f01fffffffffc200ffe0001f80fe000000001ff8001ffc0003efdfbf00000003feffc3ff7ff8
  | 71 => 0x7e8bfa200000007fe6087ff3010fc0ff220000000ffc00fffe1e1ffb2ffbbfffffffff9c21fffc3c7f65fd17fffffffff3843ff9808
  | 72 => 0xff53fc4ffffffffff9107ffc020fe27f880000000fff020fff8043fb3fecffffffffff9c3fffcfc7bf6600000000003ff387c000000
  | 73 => 0x7f5400000000007ff9178000000fe27f880000000fff020fff8041f80fe000000001ff8001ffc0007fedff37ffffffffff8c3fff818
  | 74 => 0x7f33fcc00000007ff8f07ffc0e1ffbffefffffffffffe3fffffe7dfe6ff980000001fff861fffc0c7fabfeaffffffffffc8bfffe797
  | 75 => 0x7e03f8000000007fe0007ff0000fc07f000000000ffc000ffe0003fffffffffffffffffffffffffffffdff77fffffffffffc3fff878
  | 76 => 0x7e03f8000000007fe0007ff0000fc000000000000ffc0000000001f80fe000000001ff8001ffc0003f01fc000000003ff0003ff8000
  | 77 => 0x7e03f9000000007fe0007ff0f00fc07f000000000ffc000ffe0001f80fe000000001ff8001ffc0003f01fc000000003ff0003ff8000
  | 78 => 0xfecffb3fffffffffe70ffff3f1efc0ff220000000ffc00fffe1e1df81fe000000001ff801fffc0003f0200000000003ff003c000000
  | 79 => 0x7e23f8800000007fe0e07ff00c0fc47f100000000ffc1c0ffe0181f80fe000000001ff8001ffc0003f89fe200000003ffc083ffe010
  | 80 => 0x7eabf8000000007fe6e87ff0000fd500000000000ffcdd00000001fa8fea00000001ff9b81ffcc303f41fd000000003ff3003ff9800
  | 81 => 0x7e27f9900000007fe0e7fff0fcefc47f100000000ffc1c0ffe0183fbbfeeffffffffff9fbfffcff7bf55fd500000003ff3743ff9868
  | 82 => 0x7eaffaa00000007fe6effff30d0fd5ff220000000ffcddfffe1e1dfab00000000001ff9bbe0000003f55fd500000003ff3743ff9868
  | 83 => 0x7f33fcc00000007ff8f07ffc0e0fe67f000000000fff1e0ffe0001fc0ff000000001ffe001fff0003f57fdd80000003ff377fff9fef
  | 84 => 0x7f37fdd00000007ff8f7fffcfeefe680000000000fff1ef0000001fccff300000001ffe3c1fff0387ffdff77fffffffffffc3fff878
  | 85 => 0x7fbffff00000007ffeffffffffeff77fdc0000000fffdf0fffe1e1feefea80000001fffbe1ffcc343fc1ff000000003fff003fff800
  | 86 => 0x7fc000000000007fff000000000ff800000000000fffe000000001ff0ffc00000001fffc01ffffc03fe000000000003fff800000000
  | 87 => 0x7fc400000000007fff078000000ff870e00000000fffe00f81fe01ff000000000001fffc000000003fe1ff800000003fff803ffff80
  | 88 => 0x7ffc00000000007fffff8000000ffe7ff80000000ffffe0fffffc1ffc00000000001ffffc00000003fe3ff880000003fff83fffff87
  | 89 => 0xfffeac4fffffffffffffe45c020fffa2440000000ffffff3046023fff668bffffffffffffe70cc047ffe0377ffffffffffffc007878
  | 90 => 0x7ffc00000000007fffff8000000fff80000000000ffffff0000001fff00000000001fffffe0000003fff12200000003ffffff026010
  | 91 => 0x7ffd02000000007fffff9803000fff80000000000ffffff0000001fff00000000001fffffe0000003ffe00000000003fffffc000000
  | 92 => 0x1ffffe000000001ffffffffc0003fff02000000003ffffff006000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x2200480020880011120000000000000000000000000000000000004000000040800020000000000000fffc000003effbff
  | 1 => 0x540090009130004a24000000000a80120012260009448000000000c807e000c2a003efd800000000190024001854000c89
  | 2 => 0x8001f801440000f3f6000000001000200028800014100000000002000400051000028200000000003b006c0058dc002d9b
  | 3 => 0xfe01f801f7b800fbf6000000001fc03f003ef7001f7ec0000000035006400754c003aa90000000005900a400ba54005cc9
  | 4 => 0x11102200421060410c080000000222044008420c082181000000000000000000000000000000000007870f1c1f05ec17803f
  | 5 => 0x1010000000510a0800000000000000000000000000000000000000000000000000000000000000888554821083122a716
  | 6 => 0x2222444884208882111200000006664cc918c61d1863a3400000008889112210822208444800000008881100210830208604
  | 7 => 0x33226648c620c8c3151a00000006664cc918c61d1863a340000000ccc9992318c3a30c746800000019993324631874618e8d
  | 8 => 0x667cccf18c67f1863afc0000000ccc9992318c3a30c746800000019990000631874000400
  | 9 => 0x33326648c630e8c31d1a0000000000000000000000000000000000444088010841810430200000000000554800000122a316
  | 10 => 0x5454a892509132444e240000000888911242102240884480000001dddbbb6b5ac7eb1d7cf80000002aaa55492948b922a716
  | 11 => 0x5576aada52b1fa455f3e0000000aaa95524a522e48a9c580000001555000094a45c00020000000002aa8554129483122a704
  | 12 => 0x5554aa92529172454e2c0000000baa95524f532e4ca9c5800000015d5aba695a47e91d38f80000002aea55c929eab922f756
  | 13 => 0x88810105294c0530a08000000011102020a52980a6141000000001dddbbb6b5ac7eb1d7cf80000003333666d4a50cd43299b
  | 14 => 0x88810105294c0530a0800000001118a032a539a2a61c548000000222040414a53014c282000000005551a2a6d6b646d958c9
  | 15 => 0x88800005294c0020000000000011102020a52980a614100000000222040414a53014c282000000004440808294a602985040
  | 16 => 0x8b83070d2f4ccd33a09a000000111aa032a53ba6a61d5480000002223c04f4a53e74c283d80000004440808294a602985040
  | 17 => 0xbbb20005ef7ce820080000000017602cc0bdc108be608100000002c2c5851705d09742f6000000004cc89182b5ae32b8d644
  | 18 => 0xd0d1a18741d42750ee800000001998b132e739a2e69c54800000037756ae5def75ddd7bab00000005dd9b3a6f7be76f9decd
  | 19 => 0xfff7efdffffdfff7ffbe0000001bbab572ef7baeeebdd5800000037750001def75c08020000000006e80d503bd0423ba8204
  | 20 => 0xfffffff222a0000842288000001ffffffe4440a881084001142203ffffffc88215082100802280107ffffff80040810000100040020
  | 21 => 0xfffffff404890a2008202084241ffffffe6674ecd18c65d1963ab7ffffffc88a951a2108a2228454fffffff91152a344211444508a9
  | 22 => 0xfffffff444c98b21083120c4265ffffffeaab97564a526e49a9cdbffffffd113262c8420c48310997ffffffa2260001084188000000
  | 23 => 0xfffffff7732fe4ad630eacf1d1bffffffee8f9f1e5a1666598becbffffffd99bb73ea528e6a394ddfffffffb3374c594a51cd062132
  | 24 => 0xfffffff774cfeb2d68352cf466dffffffeee99fc05ad06a59e0813ffffffddcabf9ab588b2b3c556fffffffbb847f116b0121678224
  | 25 => 0xfffffff777efefad6b3facf5f7fffffffeeefc0005ad67f0001003ffffffdddc3fb0b5ac18b3d7c27ffffffbbb77f7d6b51ed67abbf
  | 26 => 0xfffffff777e664ad6b3f8c31d1bffffffeeefdfdf5ad67f59ebeffffffffdddfbfbeb5acfeb3d7dffffffffbbbf7f7d6b59fd67afbf
  | 27 => 0xfffffff777efefad6b3facf5f7fffffffeeefdfdf5ad67f59ebeffffffffd5572eac94a4dc93539b7ffffffbbbf7f7d6b59fd67afbf
  | 28 => 0xfffffff88811105294c0538a081fffffff1012204a50140a700083ffffffe02244494051814628307ffffffc040808280a202885040
  | 29 => 0xfffffff88891125294e0538a0c1fffffff3332664ad6bccaf35993ffffffe22244494a53814e28307ffffffc444000294a700100000
  | 30 => 0xfffffffaaab1125ad6e8d38a0c1fffffff5554a8db5add115422a7ffffffeaaa80016b5ba20800007ffffffd555aab6d6b746dd58e9
  | 31 => 0xfffffffaaab556dad6e8dbab1d3fffffff5152a2cb52dc0b716383ffffffe8aad55b6159a366ac74fffffffd555aab6d6b746dd58e9
  | 32 => 0xfffffffaa2b546dac2a8dba1153fffffff5412a84b58140b740083ffffffeaa8d5536b5b236eac64fffffffd511aa26d61446dd0889
  | 33 => 0xfffffffaaa15545ad6c05bab181fffffff5556aadb5add1b7563a7ffffffeaa255496b53816ea8307ffffffd544aa02d6a702dd0000
  | 34 => 0xfffffffaaab556dad6e8dbab1d3fffffff5556aadb5add1b7563a7ffffffeaaa80016b5ba20800007ffffffd555aab6d6b746dd58e9
  | 35 => 0xfffffffbb017605ee0845fb0409fffffff5556aadb5add1b7563a7ffffffeaaad55b6b5ba36eac74fffffffd55daab6d6bf56dd5ce9
  | 36 => 0xfffffff88891125294e0538a0c1fffffff7776eedbdefddbf77bb7ffffffeeee99937bdfba38c746fffffffdddd0002f7bf74100400
  | 37 => 0xfffffffcccd99b739cf173ce2e5fffffff5556aadb5add1b7563a7ffffffeaaac0416b5ba34c28207ffffffd555aab6d6b746dd58e9
  | 38 => 0xffffffff0f1e1c7c1f427d0ff81fffffffdddfbbff7bdf3f7de7effffffff333666dce73c5cf38b97ffffffe66688939ce78a9c5060
  | 39 => 0xffffffffffe0007fffff8200801fffffffffdfffffffdfbfffefffffffffffc07f81ff8211ffc1027fffffffbffffffebfbffefffff
  | 40 => 0xfffffffeeee98b7bdef9a2c4265fffffffdddc000f7bdf30400003fffffffffffffffffffffffffffffffffffff8893fffffe9c5460
  | 41 => 0xffffffffefffdfffdffbffefff7fffffffe1e3c38f83e84fa1ff03fffffffbbbf77fef7be7efbcfdffffffff777aab7def7cedd58e9
  | 42 => 0xffffffffffffffffffffffffffffffffffff9bff6fff9eafffcddbffffffffcaff9bff8ab3ffc556fffffffff80ff03ff0423ff8204
  | 43 => 0xffffffffffbffeffffeefffffdbffffffffffffffffffffffffffffffffffffc7ff1ffff19ffffe27fffffffff7fffffff7effffbff
  | 44 => 0xfffffffffff556ffffffdbab9d3ffffffffffdfdfffffff5debeffffffffffff951bfffffe2a8654fffffffffff0003fffffc100400
  | 45 => 0xfffffffc8c991a729ce0738e2c1fffffff899b336e238e2e39c5cbfffffff0306061c07101c438a07ffffffffffffffffffffffffff
  | 46 => 0xfffffffcc099827380a073c0041fffffff9903320e72980e794103fffffff3116625ce2245cf10897ffffffe666ccdb9ce78b9e7172
  | 47 => 0xfffffffcccd99b739cf173ce2e5fffffff9913324e729c0e794183fffffff313662dce22c5cf10997ffffffe626cc039c458b9e0000
  | 48 => 0xfffffffcccd99b739cf173ce2e5fffffff9998000e739e20400003fffffff333666dce73c5cf38b97ffffffe660ccc39ce6039e7140
  | 49 => 0xfffffffdd01ba077a08477d0409fffffffa1a3430e83a84ea1dd03fffffff7776eeddef7dddf7bbb7ffffffe666ccdb9ce78b9e7172
  | 50 => 0xfffffffddddbbb77bdf777deeedfffffff999b336e739e2e79c5cbfffffff7776eeddef7dddf7bbb7ffffffeeee0003bdefb8100400
  | 51 => 0xffffffff0f18187c1f42710ea81fffffffdddfbbff7bdf3f7de7effffffffbbbe66def7be7cf38b97fffffff776eefbdef78bdf79f2
  | 52 => 0xffffffffafbf5efedfeaffaffd3fffffffefffffffafefffbffffffffffffd3f7e7df47dcdf73ff97fffffff878f0e3e0fa13e87fc0
  | 53 => 0xfffffffff4dfeb7fe8b57ff466dffffffffe03fc0ffc108ffe0813ffffffffc03f81ff8210bbc1027ffffffffffffffffffffffffff
  | 54 => 0xffffffffffffffffffffffffffffffffffffdfffffffdfbfffeffffffffffffbffedfffbf7fff9bb7ffffffffffffffffffffffffff
  | 55 => 0xffffffffffffffffffffffffffffffffffffff336ffffffe79d5cbffffffffffbfbffffffebbd7dffffffffffff0003fffffc100400
  | 56 => 0xfffffffee6fdcffbcab9fbe5377fffffffdddfbbff7bdf3f7de7effffffff9bbf77fe579e7e7bcfdfffffffffffffffffffffffffff
  | 57 => 0xfffffffeeee0007bdef98200001fffffffddd7bbdf7bdd1f7de7a7fffffffbb87771ef7b01efbce07fffffff777eeffdef7cfdf79fb
  | 58 => 0xfffffffeeefddffbdef9fbef3f7fffffffdddfbbff7bdf3f7de7effffffffbbbe66def7be7cf38b97fffffff777aab7def7cedd58e9
  | 59 => 0xfffffffffffffffffffffffffffffffffffffc000ffffff0401003ffffffffc07f81ff8211ffc1027fffffff878f0e3e0fa13e87fc0
  | 60 => 0xffffffff0f1e1c7c1f427d0ff81fffffffe1e3c38f83e84fa1ff03fffffffffffffffffffffffffffffffffffffeeffffffffdf7dfb
  | 61 => 0xffffffff3f3e7cfc7f4efd3ff9bfffffffe5e7cb9f8be95fa5ff27fffffffc3c7871f07d09f43fe07fffffff878f0e3e0fa13e87fc0
  | 62 => 0xffffffff8f1e1c7e9fc27f0ff81ffffffff1e0000fd3f840401003fffffffd3d7a75f47d4df53fe97fffffff878f0e3e0fa13e87fc0
  | 63 => 0xffffffff4fde1c7d1f737d0ff81fffffffe5f7ebdf8bed5fb5ffa7fffffffcbef871f17dabf43fe07fffffff87cf8f3e0fb13ec7fe0
  | 64 => 0xffffffff7fbffefd7f6efdfffdbfffffffef57fedfaecd9fbf6bb7fffffffdbfff7ff57deff7bffdffffffffa7efcfbe8fb9bee7ff2
  | 65 => 0xffffffff8f9f1e7e9fe27f8ffc1ffffffff1f0000fd3fc40401003fffffffdfffffff5fdfff7ffffffffffffbfefffbebfbbbeffff6
  | 66 => 0xffffffffcfc0007f9ff30200801ffffffff5f7ebdfdbfd5ff5ffa7fffffffebe8001fb7faa0802007fffffffd7dfaf7f6ff57fd7fe9
  | 67 => 0xfffffffffffffffffffffffffffffffffffffc000ffffff0401003ffffffffbfff7fff7fefffbffdfffffffff7f4c5bfeffdd162532
  | 68 => 0xffffffffcfdf9f7f9ff37fcffe5ffffffff9f8000ff3fe60401003ffffffff2a7e59fe5b81ff2d707fffffffe3efc7bfc5d9bfe2fb2
  | 69 => 0xffffffffefe0007fdffb8200801fffffffffffffffffffffffffffffffffffff8001fffffe0802007ffffffff7f0003feffdc100400
  | 70 => 0xfffffffff11fe07fe1867ff0c09ffffffffe03fc0ffc108ffe0813ffffffffc07f81ff8211ffc1027ffffffff7ffefffeffdfff7ffb
  | 71 => 0xfffffffff23fe4ffe28cfff151bffffffffe67fc9ffc71dffe3a37ffffffffc07fc1ff8211ffe9227ffffffff80ff03ff0423ff8204
  | 72 => 0xfffffffff01fe07fe0847ff0409ffffffffe03fc0ffc108ffe0813ffffffffccff93ff8e3bffc746fffffffff990003ff1c74100400
  | 73 => 0xfffffffff540007fe9970200801ffffffffe8bfd2ffd12affe8c5bffffffffd17fa5ffa255ffd18b7ffffffff80ff03ff0423ff8204
  | 74 => 0xfffffffff81ff07ff4c47ffa489ffffffffeeffdbffd73fffebe7fffffffffd9ffb7ffaa77ffd5cffffffffffaaff4bff4cbbffa716
  | 75 => 0xfffffffff29fe67fe2a47ff1549ffffffffe13fc4ffc148ffe0893fffffffff57fe5fff75dfffbab7ffffffffc0ff83ffa623ffd244
  | 76 => 0xfffffffff4dfe07fe8b57ff0409ffffffffe98000ffd16a0400003ffffffffcaff9bff8ab3ffc556fffffffff95ff03ff1567ff8204
  | 77 => 0xfffffffff7bfeeffebaefff5f5bffffffffedffdfffd57bffeaeffffffffffdbffadffaaf7ffd19b7ffffffffa6ff5bff45abffa336
  | 78 => 0xfffffffff7ffefffebbffff5f7fffffffffefffdfffd77fffebeffffffffffdfff81ffaeffffc3027ffffffffbf0003ff5dfc100400
  | 79 => 0xfffffffffabff6fff6ecfffb5dbfffffffff13fe4ffe9c8fff4993ffffffffe27fc9ffd391ffe9327ffffffffa6ff5bff45abffa336
  | 80 => 0xfffffffffabfe07ff6ecfff0409fffffffff54000ffedd90400003ffffffffea7fd9ffdb91ffed727ffffffffd5ffb7ffb767ffdaed
  | 81 => 0xffffffffffffffffffffffffffffffffffff9bff6fff9eafffcddbffffffffeeffdbffdfbbffef76fffffffffd5ffb7ffb767ffdaed
  | 82 => 0xfffffffffffff6fffffffffbddbffffffffffffdfffffffffebeffffffffffff8001fffffe0802007fffffffff7fffffff7effffbff
  | 83 => 0xfffffffffcdffb7ffcf57ffe6edfffffffff9bfc0fff9eaffe0813fffffffff37fedfff3d5fff9bb7ffffffffffffffffffffffffff
  | 84 => 0xfffffffffffffffffffffffffffffffffffffc000ffffff0401003fffffffffbfffffffbf7fffdfffffffffffe6ffdbffe7abfff376
  | 85 => 0xffffffffffffffffffffffffffffffffffffdfffffffdfbfffeffffffffffffbffdbfffbf7ffed76ffffffffff7fffffff7effffbff
  | 86 => 0xffffffffffafe6ffffeeaef1d5bffffffffff4a8dffffdd15432a7fffffffffc7ff1ffff19ffffe27fffffffff80003fffe30100400
  | 87 => 0xffffffffffe0007fffff8200801ffffffffffbc38ffffeefe1ff03ffffffffff0001ffffdc0802007fffffffffdfff7ffff77ffffed
  | 88 => 0xffffffffffe0007fffff8200801ffffffffffbffeffffeefffffdbffffffffff0001ffffdc0802007ffffffffffffffffffffffffff
  | 89 => 0xffffffffffe0007fffff8200801ffffffffffc889ffffff1443227ffffffffff8001fffffe0802007ffffffffff0083fffffc105440
  | 90 => 0xffffffffffe98b7fffffa2c4a65ffffffffffca8dffffff15432a7ffffffffff8409fffffe0a02107ffffffffff444bfffffd122512
  | 91 => 0xfffffffffff556ffffffdbab9d3ffffffffffdfd6ffffff5de9cdbffffffffffbf9bfffffebbc756fffffffffff6e7ffffffd572dbb
  | 92 => 0x3ffffffffffffadffffffffd39b7ffffffffffccdbffffff9e7572
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xb64d9e8a14b1cda02a14b646602a148cc49a4a549c3d1326148cc19d49c49c3d0ea644b1a75365d4
  | 4, 0 => 0xb54c5e89933ad8e6cf4509756d9197a284bab197a27d34675b1c65429b2ead8d50a64c9515e8b054264a8b19892d54a675b1c6602df52acc586b05319d6c6f46b9f0ceb638cc0134675b1d35e87c33ad8e33006fa6963306751c0ceb639b3d142675b1cd9e89a33adb232f44d19d6c7194da68ceb639a401428a5b1cd1e8a12a2d6de8c34519d6c7367a264ceb637a36d14635b8d79868a33ad8e3301509756c7347a1f0ceb6a98bd186a15b1c65a09a33ac65fcce5a2c16c73a7a1f0c6b639a401bea55
  | 4, 1 => 0xb1d3de87833ad8de8a14e9756c7198033968b6a8cbf932675b1d51e87533ad8e52f43a99d6c7267a1f0ceb387a37d146359a4496a8a33ad8e33006fa956d9367a1d4ceb637a35934675b1b59a0a533ad61e8df4518d6c7197a284bab197527d36675b1bd13a9a33adae68f46fa956c73a7a1d4c8b636b341145d5b1c654c9930ad8e32f44d19d632f450a7cbab6398a9932675b1c65bed152ace1e8c3451916c736809d4ceb6c8cc04ea675b1c65fcce50acd1e8dc3e19d6d5197f30d42b197a370f8635
  | 4, 2 => 0x58e32fc752856c7197a38542b63ab3d0e6675b1c66029a33ad8e3300752856c7197a284c8b6398bf932675b5c6600df52ad8e68f44d19d670f46d228ceb587a36914675b1cd9e87533ad8de8da4399d6d7197a268ceb638cbd13c675ab4e1e87533ad8dd49d4d99d6c71980ba942b638037daca55b1b0d52a633ad3e70f43e19d632f46e268ceb58ab3d0ea6758cb71a0a533ad8e33036d2d16b14f7a1f0ceb638cbf1bea55
  | 5, 0 => 0xb1d3e74f43e19dac7197a2fd06676b1c65e8df3e18da33147a33914676b1c654c9933951ac7237a265146768cbd1609933951ac7367a30d146769c465e8ea3a99da32f46e26514676b1cd1e8c3338e1ac74d7a228ea6768cc49e8994519dac7197a2d1325d6b1c65e8ce3a99dac7197a37d14646b1cc5e8c35a19dac71980b0d4a676b1c65e8b85a151adb197a30d686168cbd18667238e1ad7197a37d4a676b1c65e8a55099dac7197a29534676b1ce9e8c35a185a89387a30d686768cbd170b04519da32f467228ce4d6b1d7a68c34519dac7197a3a930676b1c65e89933985ac7317a30d42546
  | 5, 1 => 0xb1c65e87c33965ac7317a30d10676b1cc5e87533965ac7197a1d4ce5d6b1c6602c35a175ac71950a6d14596b1c65e8e84c99da93197930d146768cbd186b458151ac74f98bd0ea676b1c65e8cc4519dac7197a33924676b1c65e8c32a125ac72e7a33914676b1cd1e8a53a99dac7197a35114596b1c65eac34719dac7569d3d0ea6760058e68f43e19d6d72e7a30d14676b1c65fcce5a229ac7197a37cf8596b1c65e8ea4c99dac7197a37cea5d69c4d1e8c34519dac7347a37cf8676b1cd1e8ce4519dab1197a26514676b1cd1e8c04519dac7197a36968616b1c6600df52965ac6ea6b34114676
  | 5, 2 => 0xb1ce9e8c345181ac7347a30d685469a3d186b04519dac7197a264ce1b698c49e8c34519dac7197a30d1c676b1d35e8df4519dac7197a37d4a506b1cc606c34519dac74f7a2ed14676b1c65e8974519dac7317f339146768cb0d146723915ac73a81b0d14616b1cd1bed045165a33006fb7114596b1b0d3a9b4519da32c86330d14676b1d3de8db4519dac6f461ad152546b1c65e8ea5099dad5317f30d14676b1c65e8ea4d19dac6d66830cf8676b1d65e8df4518da32f4752c0ea676b1c65e8c34d19dab5197a30d146769c465e8994519dac7197f2d1325468cbd186b42a135ac7197a328f8676
  | 5, 3 => 0xb3c65e8c44519dac74f7a20cea676b1cd9e88a3a99dac72e7a3a8ea676b1c6600c33e19da68f461a28ce476b1cd9e8c35a19dac7197a2fd4a6768cbd160994519dac7197a37d4a596b5c6600df45165ac7198028514596b1cd1e8b74519dac71f7b30d14676b1cd1e8df5299dac7347a3a8ea6768cba9b8d04519dac6f46fb5d14676b1c65e8ea3b19dac7347a32514676b1cb9e8c35a151ac71f7a30cea676b1c65e8a12c951ac7198237d14636b1b1d8cc34519dab1317a30d14676b1c8df0c34519dacb1c7a30d14676b1c659cb45319dac6f861aa114676b1d3e32f450951a32f4672d160676
  | 5, 4 => 0xb1c89e8c34519dad7347a30d4a676b1c660af475285ac7197f30cf8676b1c65e8ce338dda32f46fb7114636b1cc5fcc33a99d9e8ee76b0d146768e3d1b8c34519d9e8c34fa7514676b1c65e8a53e19dac759a7bd0f8676b4c65f8c34519dac7367a30d4a676b1c65e8ea50975a93197a2fd14676b1bd150a54c99dac7197a30d425d6b1c99e8c34519dac71f7a30d24676b1c65e8ce5a165a32f461a7cf8676b1bd1d4a14e99dac7197a36514676b1cc5fcc35a151ac7317a33914676b5cd1e88a3a99dadb197a369146769d4e1e8c345185ac6f46fb58f85968cbd1429f45165ac73a7a36914676
  | 5, 5 => 0xb6465e8c35a175ac7197a2851463698bd186b04519dac71980ba8ea676b1cc5e8ce3e19dad7197a29532676ac465e8df45165ac6f46b30d1c676b1c65e89a3a99dac7196fb41145d6ac3d1868a3398dac7197a30d56546ac511e8c33a99dac6f4672d150546b1c65fcc35999da32f461ad162546b53d186b454151ac7197ab0cf8676b1cc5e89933951a33127a37d14596b1c65e8de5299dac7197a2d134546b1d66acf43a99dac7447a30d5a6769a3d1bedc4519dac7447a30ce4676b1cd1e8994519dac7197fb7d14596b1cd5e8c34519dac7197a37d145b6b1bd1ac7c33965a32dc6830cf8676
  | 5, 6 => 0xb1bb5d8c34519dac7197a33568546b5465e8ce5a151ac7197a3c5325469c465e8bf4519da32f46fb70f85969c465e8df45165ac7197a3a8e6676b1c65e8c3509f5ac7317a30cea676b1bd1d4a84c99da32f47730cf86769c3d1868a3398dac73d7a30d14676b1ce9e8c33a985ac7197a368f8676b1c65f0c35a151a89387a30cea676b1c65e8a145165ac71968338f8676b1bd1808a3398dadf407a30d14676b1c6600c35299dad7347a37d14676b1cd1e8a14519d9b8d66830d14676b1c65e8be5299da32f861ac114676b1c65e8df2c8e1ac7197a390ea676b1cc5e8c35a151ac7367a30d685d6
  | 5, 7 => 0xb1bd1429d45165a32f46e30d1c676b1c6600c350a29ac7317a26514676b1c65e8ea50951ac7197a36968676b5c65e8df3e165ac7197a284f8596b1d3de8bc4519d9e8ee6b30d14676b1d65e8da4519dac7197a284ea5d60058e32f44d19d633006e30d146768cbd160a54c99dac73e7a30d06676b1c65e8df4d19dacb197ab0d146768cc25e8c35299dad5197a338ea676b1c65f8c35299dac7247a30d14676b1c65fcc35299dac7197a338fc676b1bd18667230e1a32ee7630d14676b1c65fcce61ad1a9f197a370f86767a30d208f4519dac7197eb3914676b1b0d68a8531519e8c35a2c150546
  | 5, 8 => 0x8cbd1d4b04c99dac71961ad14c616b1cd1e8bf4519dac7568cbd132676b6c6606c34519dac71980294ea676b1d4632f43e19dac75198bd0ea676b1c65e89933975ac7198230d58676b1cd1e8c35219dac7194519c964a68cbd186b03e99dac7197e30d428a69c46600c34519dac7347a37d146367a2c150994519dac73161ad14c676b1b0d14672612d801638cbd0ec675b1c6600c3338e1ac7197a2b0ea6768cbf9b8c34519dad7197a1f0ce596b1c659cb453151a32f4672d160546b546586b453151ac7197a2fd68546b1c657ea64519dac7488cbd0ea6768cbd17eb04519da32f46fac114596
  | 5, 9 => 0x8cc55e8df45165ac7347a37914676ac53de8df4519dac7197a228ce4a6b1cc5e8c3338ddac7568cbd142676b1cbde8c34519dac7197a284ce5d6b1c65e89a33975ac7237a30d146769c465e8c14519dac7347a228f8676b1c65e87533991ac7368cbd0ea676b1c65e8c35a175a33097a339146767a30d146723919ac7197a29542596b1d45e8bb4519dac7197a291326768cb0d68b053151ac7447a30d00676b1cc1fcc34519dad7197e30d146760058e32f4509756c7367a3a8ea676b4465f2c34519dac7197a1d4ce346b1c65e8c34099dac7267a37d14676b1c65d4a64c99daa5196830d14676
  | 5, 10 => 0xb1c65e8e23a99dac719792fd14676b1d11e8c33999dad71980228ea6760058e32f4338d1632f47527cea676b1cd200c34519dac7197e30d68546b1cd1e8be4519dac7197a37d32546b1c65e8e13a99dac7197f30d685468cc49e8c33e19dac7197a30d166768cc01868a3391dac7197f338f8676b1c65e8ea338d9ac7198037d4a676b1c6600ea3a99da330c7a30d14676a9465e8df45165ac7197a3a940676b1c65e8993e99da1cf461aa114676b1c65e8ea50941ac7257a30d14676b1ccde8df45165ac7347a37cf8596b1c75e8c34519dac7197f264ce546b1c6600c35a151801638cc01bea55
  | 5, 11 => 0xb1c66027533975ac7197a268ce546b1c65bed145165a891961ac14c676b1c65e8eb3a99da32f47730d68546b1cb9f8c34519da32ee61a99146769f4e1e8c34519dac7197a338f8676b1ce9e8c345189ad5197f30d68676b1cd1f8c34519dac7317eb0d14676b1cd1fcc34519dac7197a26932676b5c65e8a145165ac7317a33968546b1c8de8c44519dad5317a30d68546b5c6600c35299dac71c6830d14676b1cda02c34519dad91980b0d146768cc25e8ea3a99dac7197e3a8ea676b1c65e88a338e9ac72e8030d14676b1c6568a64c951ab13e7a30d14676b1c65e8e33a99dac73c7a30d14676
  | 5, 12 => 0xb1c65e8df52975ad32e7a30d14676b1bd1acc33f99da63097a30d14676b1c65e8b85299dac7197a311685468cc5de8ea3a99dac71962299146769c465e8c35299dac6c354298ce546b1c65e8df45171ac7197a3394a676b74e9e8c34518dac7197a37d685d6b1c65e8c05299dac6f46fb59145d60058e6cf43a99d6c72e7a30d14676b1d3e32d03e19dac7347a30d58676b1ce9e8c345191ab1197a30d4a676b1c71e8df45165a62f461ad160546b1cc632f44c99da32f46e30d4a6768cc19e8ea3a99dac7197a37d4a6768cbd1dcea3a99dac7197a30d5c546b1c65e8a14d19dac73a7a30d58636
  | 5, 13 => 0x8cc2de8994519da32c358298ce546ac559e8c34519da32c34fa6d14676b1cc1e8ce4519da33097a37d14596b1c65d4a14d99dac719803d1bea56a9465e8c33e19dac7367a1d4ce5d6b6465e87533975ac7567a30d0e6768cbd1bedc45175abb347a30d146769c4b1e8c34519dacd1f7a30d14676b5465e88a33929ac7547a30d14676b1cd200df4519da32f46e33914676b1c65e8993e19dac6fe61ad150546b1bd1bed65299dac7197f33514676b64d9e8c34519dab12c7a30d146768cc39e8994519dac71982bd1bea56b1c65e8bd3e19dac71a7a30d14676a7ce1e8bd4519dac7197a3c4ea5d6
  | 5, 14 => 0x232f4752853e676ac465e8ea3a99daad387a30d14676
  | 6, 0 => 0xb1b7dacd061a28cef197a371868a3e19dec7197a30d14672abc65e8c34fa28ea677b1d1232f46fa28b2f6a8cbd186b433951ec7447a30d148333bd8e32fe61ad114547b1c65e8c34519c28e00ac465e8c3338b9ac7197a37d848a2cbdae32f461a28ce5070058de8a84ca28ced638cbd186a533901ec7347a30d146710b802c7197a338ea6760058e62f461ad0ced639a3d1868a33951ec71f7a30d146710bc65e8dc61a28ce597b1c65e8df65228cef6398c15e8c34519dec7197a37d14672cbc6624f461a28ce597b1d4e32f361a28cef638cbd1d47533999ec7197a30d146717bd8e32ff61a28ce5970058e32f46199c4ad638cbd1868a33871ec7197a30d14671ebd8e32f475284ea677
  | 6, 1 => 0xb1c6600c34519c5cf63a2465e8c33f19dc00f46199c5c0f003002c7197a30d68616b1c65e8c34519caef63a9c65a0c34519dec7197a3251467153d8e63197a30d68547b1c65e8c34b228cef638cbd1868a3d99dec7197f30d147533bd8e81197a30d14677b1c65e8a5451d4cef63acd3de88a3a99deb1197a30d14672cbd8e32f461a48ce547b1cb9e8c34519ca8e00b5cd1e8c34519dad7197a37d868a2cbd8e32f461a8514597b1c65e8ce4519ca0f63a7bd186c04519dec73a8cbd1867c33bd8e7d3a7a30d14677b1c6626f46fa28b2f639a3d1868a33999c01636b341868a33b53e75387a30d14677b1c65e8c35a294cee00b1cd9e8c34519dac7448cbd17e8a33bd8e32f4672d0ce547
  | 6, 2 => 0x46624f44519c42d6398c65e8c33a99dc01388cbd18667173002c7197a338ce2e6b1d3e32f46f9f0cef63a7c65e8ce4519dc011961ac14c8a33b52632f461ad114677b1d35e8c35b228cef638cbd1328a33885e4f197a30d1467173d8e32f474b7d14677b1c65b8d061a28cef638cbd1328a33951ec7197a30cce591c380232f46e30d14406b1cd264f461a28cee008cc49e8c345101a33177a3a9868a33bd8e32f461a28ce1a7b1c65e8c345210cee00b1c65e8df3e165a33097a30d147533bd8e32f461a28ce5a7b1c65e8c355228cef638cbd1868a3386dec7347a30d148233b802c7197a3a932676b1c65e8f1619f0cee0061a28ce1007801ac7197e30d147533bd8e32f47530cf8677
  | 6, 3 => 0x58e32f43a99cbad19893d1868a33901ec7448cbd1869933bd8e32f469b0d14677b1c65e8c34a228cef638cbd188c34519de71197a30d14672cbd8e32f46f9f0ce597b1c65f2c34519c54f638cbd19c8a33965ec7197a3c5868a2eb802b1197a30d14406b1c65e8b04ca28cef638cbc5d8c34519dec7197a30d1467293d8e32f46c30d14677b1c65e8c35299cb0f6398bf9868a33951ec7197a2651467333d8e32f461ac914547b1c65e8c35a19cc2f638cbd1d4c35999dec7197a30114672cb802c71961ad14c546b1c65e8a14ca28cee00b1d3e32f43e19da71197a30d148333b80232f461ad16054600465e8dc4519c42c009c465868a33841ac7597a30d146730b802c71967228ce106
  | 6, 4 => 0x3d1868a2003c00d638cbd1868a338c5c01638cbd1d4a133b58ea3197a30d14677b1c65e8c35a228a8f638cbd1b6c34519dec71961ad14c672a3d8e32f461a28ce1d7b1c8de8c35a228cef1984bd1868a338b9e32f461ad160672a3d8e32f4529d4ce597b1c65e8c351a28cef638cc4de8de4519de32f46e30d688a33bd8e99197a30d06677b1c6622f461a28cef638f465e8c34519de33127a30d688a33bd8e33006fb0d146770058ead197a1d4ced638cbd1868a33865ec7197a30d4a8933bd8e32fe61a28ce2e7b1c65e8ce451f0cef639bc65e8c34519dc01638cbd0ea6709b002c7197a1f0ce5968cbd1b8c34519c80f638cc59e8df45165ec7448cbd186b430b80232f46fa28b2006
  | 6, 5 => 0xb1d12330061a28cef63a2465e8c35099dec7198030d848a33bd8e32fe6fb0d14677b1c65e8c34519c2af638cbd1be8a2c921ec7197a30d228a33bd8ead448cbd0ea677b1c65e8df52a28cef638cbd1d48a3a99dec759a7bd1be8a33bd8e62fe7a30d14677b0d3e32f461a28cef638cbd186a74519dec7538cbd1be8a2cbc660cf461a28ea677004e232f461a2880d638cc29e8c33e19dc01638cbd19c8a20358e32f47530d68677b1c660af46fa28b2e00b1c65e8c34719dab1197a30d688a33bd8e7f197a30d14677b1c65e8c3451b4cef638cbd186b42a141c01637a37dac8a2cb58e32f46fb0d1c677b1c65e8c35a228dcf637a3c5acc34519deb1197a30d1467203d8e32f461aed14677
  | 6, 6 => 0x9c465e8c35a228cef638cbd19cb44519dec7197a30d68592a3802c7197a37d4a596b1c65e8c34519c10f638cbd1d48a338e5ec7317a30d146710bd8e32f47530d4a677b1cc5e8c34519ca8f638cbd5bec34519dec7197a30d146701b802c7197a30d0c6768cbd186b04519cb2f639b3d1868a33975ec7197a30d14671cbce232f461a28ce407b6465e8c34519cbae00b1c65e8c32a08dac7197a30d748a33bd8e91347a30d14677b1c6592c661a28cee00b1c6586b42a041ac7197a37d868633bd8e9f3a7a30d14637b1d6686f461a28cef638cbd1d47533941ec73a8cbd186a533bd8e32f46fb71145970046586b04519c20d637a37dac8a33965e32df6e341868a33bd3e32f461ac114677
  | 6, 7 => 0xb3465e8c34519c36f6b8cbd186a54519dec7599cbd1868a33bd8e32f461a28ce3c7b1d1a32f44ca28cee00b1c65e88a3389dac72e7a30d1467283d8e32f450a28ea597b1d1232fe61a28cef638cbd170b44519dec7197a30cce541bbd8e32fe61b0914677b1bd1868a339208cf63ab465e8c34299dec7347a37d868a2cbd8e62f461a28ce4e70058e32ea3a99c20d499d465e8c34519dc01637a37d145907b58e62f461a28ce0d7b1d3e32f4751d4cef639d465e8c34419dec7197a30d067533bd8e9f3a7a2f514677b1c65e8c349228cef638cbd1868a33879ec71981b0d146730b802c7195326514676b1d3e32f464a28cef678cbd1868a3388dec7347a30d146728380232f45826514676
  | 6, 8 => 0x8cbd1dcdf61a28cee00b1c65e8da4519dac7197a30d1467163d8e9d3a7a30d1467700465e8b04519c42d638cbd1d4c34399de75197a371868a33bd8e32f461a28ce1779d46624f461a28cef638cbf99cc34519dc01208cbd1146710b58eb3197a30cf8677b1d667cf461a28cee00b1c65f2c3338b9a32f461a28ce5923b802330061a28ce0060058e68c34519c20c00b1cd1e8c3338b9ac74f9a3d1868a33b802c7267a30d14676b1c65e8cd4519ca8f638cc01e8df45165ec7347a30d146731bd8e32f4619f0ea677b5465e8ce4519ca8f638cbd1868a33981ec7197a2dd14672cbd8e32f461ad0ce1b78cbd1869248228cef448cc25e8c34519dec7197a3a8ea672cb802c7317a33914676
  | 6, 9 => 0x58e32f44519c38c00b1cd1e8c345101ac7448cbd1b48a33bd8271197a30d14677b1bd1869247a28cef6391c65e8c34519dec7198030d1467243d6232f47530d14677b1c65e8c34519ca2e00ac53de8c34519d801638ca65146708353e32f46fb71146770058e32f44c99c5cd63a7c65e8994519dec7197a30d146715bd8e32f461a28ce4a78cbd186b458228cef638cc29e8c35299dec7197a30d6854203802c7197a3a8ea406b1cae32f461a28cef638cbd1868a33805ec7196f33d868a33bd8e752c7a30d146778cbd1e2dc61a28cef197a3a9b8c34519dec7197a339148933bc6624f47530d14677b1c65e8ea61ad0baf6b8cbd1147533965c01638cbd1685410b58e32f462b0d14677
  | 6, 10 => 0x58e00c34519c1ec00b1cc5e8c33a99d8014f9c3d1868a33b465e8c861a28ce2e7b1c65e8c34519c30f52a7c65e8c34519dec71b8cbd1868a33b802c7197a19c5c216b1c65e8df619f0cef638cbd19cc34519dec7347a30d1467203d8e66f461a28ce597005ae32f46fa28b2c00b1c65e8a14516580163a7bd1808a33b58e33077a3a8ea677b1c65e8df45198b2e00b1c6600c35299d801638cbd1864017358e32f461abd14677b1c65e8ea5a1d4cee00b1cc5e8c35a151ac7197a30d146a33b802c7347a228ce216b1c65e8df4516442e00b1d01e8c34519d801638fbd1146710b58e32f4751d4ce407a652632f461a28cef638cbd1868a338c1ec7197f30d146729bd8e32f44ca28ce597
  | 6, 11 => 0xb1c65e8c34515050f638cbd1d4893a99dec7347a30d4a8a33bd8e32f461b08f8677b1c65e8994519c80f63a0c65e8c34519dec7197a30d32672a3d8ead3a7a30d14677b1c65e8c34299ca8e008cb0cce2e08001ac7348cc01868a33bd8e32f461a28ce237b1c65e8df61a28baf63a24e5e8c34519dec7197a30d146b33bd8e89287a30d14677b1c6586a14da28cef63acc65e8c35299dec7197a28514672cbd8e32f461a28ce357b1c65e8c3529d4cef19853d1b8c34519dec7197a30cf87933b802c7197a26514406b1d4e32f461a18cef6398bd186b433951ec7197a351868a33bd8e68f461ad1146779c465e8ea61a28cee00b1c65e8c33e19dac7197a3a9be7c33bd8e32d061a28ce167
  | 6, 12 => 0x8cbd1b8c3451d4cef638cbd1868a338f9e7119853d1868a33bd8e32f161a9914677b1d1274f461ad0cef638cc29e8ce4519dec7508cbd1868a33bd8e32f47537d68677b1cd1e88a3a99cb2f4c9c465e8c34519dec73a8cbd186b42a3d8e68f461a2912677b1c65e8c34519c26f63a2465e8c35999dec7197a339867c33bd8e32f461a28ce0b7b1c71e8c34519c2cf637a3a9bed64519dec7197a30d14672ebd8e32f461a94ce2e7b1c65e8c34519c86f638cbd1867533985ec7197a30d788a33bd8e32df6830d14597b1bd186b454228a8e0084bd1868a3383dac7317a30d148333bd8e32f461a28dc287b1cd1e8c34519cb0f638cc4de8c33e19dec74f98bd1868a33bd8e32f47830d14677
  | 6, 13 => 0xb1c65e8ea5ba28cee00b1c65e8c35299dac7197a3c5d47533bd8e32f461a28ce027b1d6658f461a28cee00b5c6600c34519dac7197a399868a33bd8e330061a28ce667b1c662cf4619f0cef63a3c65e8c34519dc01197a30cf86700358e32f47532514677ac465e8c3451d4cef639a3d186a533965ee1197a30d6c8a33bd8e32d061a28f867700465e8671708400d638cbd1bec345179ec73a8cbd1d47533bd8e32f461a28ce267b1c65e8e561a28cef638cc01868a33951ec7197a30d5a8a33bd6632f46e30d14677b1c65e8c34519c84f638cbd1868a3919dc011961a28801000300232f4619005c006b1c65e8f161ad0a8f638cbd1be8a2c859ec7197a3a986b42a3d8e32f461a28ce487
  | 6, 14 => 0xb1c65e8c34519c0cf638cbd1868a33849ec74f8cbd1be8a2cbd8e9ef461a29066778cc29e8c358228cef638fc65e8c34519deb1197a30d1467173d8e32f461a28ce0979c465e8c3451d4cef63a9c65e8c33e19dec7317a30d688a33bd8e32f452a64ce5970058e9ef45ea28ced4c8cbd186b04519dec74490bd1868a33bd8e32fc61a28ce547b1c660af4619f0cef638cbd1888a3388dec7197a3a1867533bd8e68f47530d14677b1c65fcc34519ca8f638cbd1328a3389de32f46e30d1467173d8e32f461a28ce117b1d4632f467228cef637a37dacc33e19dec7197a339688a2a3c65e8c350a7d146778cc49e8c34519c5ce00b1b0cce2e0803dac73a9a3d1868a33b802c6f461a28ce0e6
  | 6, 15 => 0xb1cfa32f4751d4cef197a30d68b045151c01638cbd1146725358eab197a30d146770058de8c33e19c1ed388cbd1868a338b9ec7197a3391467173d8e32f461a28ce0c70058de867170841ed638cc29e8ea3a99dde8c35a2c1508a33bd8e32f461a28f46770058e46f461a28ced63a2465e87533965ec7197a37d147c2cb802c6c345100200f68cbd1d4df6e228cee00b1bd186401703dad5317a30d14672a3d8e32f4619d4ce1b7b1cee32f461a28cef638cbd186954519dec7197a30d688a30b802c7197a30d685d6b1c65e8c35ca28cef638cbd186994519dec72e8cbd1868a33bd8e32f461a35146778cc49e8df61a28cef638cbd186963a99dec7167a359868a33bd8e32c34519c9c4b7
  | 6, 16 => 0xb1c65e8ea3a9d0cef638cc05d4c34519dec7598cbd186b42a3802c7197a228ce566b1c65e8de4519cb2f638cc21e8c33e19dec7197a3a9428a33bd7e75197a30d14677b1c65e8c35a1d4a8f63a2c65e8c34519dec7197a2d14a9933bd8e32f461a8514677b1c65e8c349a28cef638cbd1868a3719dec6f46e359868a33bd8ead197a228ea677b1c65e8c3451a0cef638cbd1868a33911ec7197530d68a633bd1233127a30d1467700465e8c35299c00d638cbd1147533975ec7568cbd186b433bd8e32f461a28ce5c7b1cd214f461a28cef63a246606c34519dec7198c3d1d47533bd8e62f461a2912677b1c65e8c34519c9ef63acd59e8c34519dec7197a30d68672ebd8e3ef461a28ce1b7
  | 6, 17 => 0x58e32f46fa2890d638cbd186b43e99dec7578cbd1868a33bd8e32f46fa9514597b1c65f8c34519ca0f63accd1e8c34519dec7197a30cf86710bd8e89197a33914677b1c65e8c345218cef198b3d1b8c34519dec719813d1868a33b80232fa7a30d14406b1cd1e8c3451d4cef638cbf986b433951ec7197a2d9147533b802c7198030cce2e60058e32f46499c54d637a30d508a3388de32f461ac11467173d8eb3197a3a8ea677b1c65eac34519c2cf638cbd186a533921e43208cbd1868a33b802c7348030d14676b1c65e8df5a228b2f63a23d186c04519dec71982bd186a533bd8e32f47230d146770058e32fe61ad0a8d197a37db8c33e19dec7197a30d4a672ebd8e330061a28ce507
  | 6, 18 => 0xb1d1274f4619d4cef6398c29e8c34519dec7197a30d146702bd8e5b197a30d14677b1c661af461a94cef1984bd1868a33965ec74b8cbd1868a33bd8e33057a30d428a7b1cd232f461a94cee00b1c6600c345101ac7197cb0d1467173802c73a7a30d146360058e32f461ad0a8d638cc01e8c35299dec6f46eb55868a33bd8e32f461a28ce5f7b1d3e32df68228cef1982bd1b8c34519dec7197a37d14892cb802c7197f30cce2e60058e32f4671f0ced637a30d429d4519dec7197a30d4aa233bd8e32f467228ce187b1c65e8ef61a28cef197d3d1868a33901c00f46e359868a33b002c6f461a94ce0f6b1c65e8ea3a99c5cf638cbd1689945151ec7197a37d14592c3d8e5cf461a28ea677
  | 6, 19 => 0x5ae32f461a94ced638cbd186a533999ec7197a30d586731bd8e33107a30d146770058e5cf461a28ced639a465e8df4519dc011984bd1146710b58e32f4619f0ce167b1c65e8c34519c3ef638cbd1d4e73a99dec74a8cbd1868a33bd8e32f46faf5146779c4660af461a28cef6b8cbd1868a33921c01639a3d1868a33b58e33137a30d68547b1c65e8c34519cc4f638cbd1868a33889c00f46e30d146707b58e32f46199c90387b1d3232f461a28c2f638cbd196c34519dec73a8cbd17e8a33bd8e32f461ab114677b1c65e8c34519ca0f638cbd18696338ddec7198030d1467203d1232f461ac114677b1c65e8c3449f4cef639d3d1868a3398dc01638cbd1bea533b002c7197a3a8ea676
  | 6, 20 => 0xb1cea330061a28cee009a3d1868a33801ac7197a30d146f33bd8e32f47030d146770058e32671708420d63a2465e8994519dec7197a309328a33b80232f4751d4ce0069c465e8c34519c14f6b9a465e8c34519dc01638cb0c802e08358e32f461a28ce647b1c65fcce4519ca8f639b465e8c34519ded719803d1868a33bdaa32fe61a28ce547b1c65e8ea3a99c6af638cbd1d4c34299dec7197a30d146719bd8e3300451d4ce597b1c6568a64ca28cef198abd1bec34519dec7197a30d147133bd8e32f475228f8677b1cd9e8ea61a28cef638cbd0ea672c951ed3197a30d1467283d8e32f461a28e66770058de8c34519c18d638cbd1be994519de32f461ac1146711bd8de8c35426514677
  | 6, 21 => 0x8cbd1dcea61a28cef637a3c5dac34519dec71980b0d14672ebd8e32f461a28ce327b1c65e8eb61a28cef638cbd1868a338edec7197a30d146720bd8e9f197a228ce397b1caa32f461a28cef638cbd1be8a2c8b9ec7197a228ea672cbd8eb9317a30d146770058de8ea3a99c1ec00b1c65e8ea338d5ac7197a30d188a33bd8e32f471b0d14677b1c65e8e261a28cef638cbd1868a338a5ec7197a33914672a3802c7197a1005c216b1c65e8e161a28cef197a30d14672411dec7197a30d147733bd8e33007530d14677b1c65e8c3451a4cef638cbd1868a33891ec7568cbd1d47533bd8e33057a3a8ea677b1c65e8ea3a99c26f6e8cbd1868a3398dc01197a241146710b58e32f4751d4ce5d7
  | 6, 22 => 0x2c7197a30d14671b3d8e32f461a8114677b2465e8c34519c14f638cbd186a145141ec7197a3c5868a33bc65e8f17730d14677
  | 7, 0 => 0x58e32f46199ccc2e7b1c65e8c34519cb2548b1d3e32f461a28ce668b1c6614f46fb0d14678b1c660af461a29126780058e99197a30d146770058e32f461a59146770058de8c35a228ce0f70058e32f4619b8ce2e7b1c661ef461ad1146780058e32c34519c421070058e32c34519ca81070058e32f46199c5c217b1d3e32f461a28ce2180058e32f46199ca82e7b1d6632f461a28ea678b1d3e32f461a28ce5480058de8c34519c800f7b1c65e8c34519c5c288b1c6626f47530d14678b1d1232f47530d14678b1c65e8ea61b091467800002c6f44519c420f6b1c65e8ea73b0d14678b1cea33137a30d146780058e32f46fa28ce5970058e87197a30d146770058e32f44519c422070058e32f47430d14677b1c65e8c3451d4e867800002c6f461a28800f6b1c6614f461a28ce2e8
  | 7, 1 => 0xb1d5a32f47530d14678b1c660af47530d14678b1c65e8ea61a28ce1380058e32f461a28cc407b1c65e8ea61a28ce5d8b1d4e75197a30d146780058e32f44519ca82170058de8c345224ce0f70058e32f461ad114547b1cea33057a30d1467800002c7198030d146760058e32f461a2880217b1d12330a7a30d146780058e32f46199c5c2a7b1c6614f461b09146780058e32f461a28a84070058de8c35a2a114677b1c65e8c35a26514678b1d3289197a30d14678b1d6632f461a28ce2e800465e8ea61a28ce007b1c65e8c3451d4ce2e8005ae32f461a28ce5970058e7d197a30d14677b1c65e8c34519ccc598004ea32f461a28ce0070058e32f461a28ce1a70058e73197a30d146770058e32c34519ccc107b1c65e8c34519cb22180058e51197a30d146770058e32f461a28ce1b7
  | 7, 2 => 0x58e9f197a30cce2e7b1d3e32f461a28ce638b1c65e8c3451d4ce358b1c65e8c34519cb2508b1c65e8c345224ce218b1c65e8c345224ce548b1cea71197a30d14678b1c6626f461a28ea6780058e32f461a49146770058de8ea61a28ce0f70058e32f461a28ce2e7b1cea32f461a28ce0a8b1d6632f461b0914678b1cea32f461af514678b1d1232f461a28ea678b1c65e8c361228ea6780058e62f461a28ce5470046614f461a28ce0070058e32f461a28ce3970000233097a30d14676b1c65e8c35a2c114678b1c65e8c35a228ce668b1c65e8c34519ccc408b1c65e8c35a228ce218b1c65e8c35a228ce5480058e32f475228ea677b1d6632f46fb0d146780058e32f461a28ea677b1c65e8c34519c80218b1c65e8c34519ca84080058e32f47530d68677b1c65e8df61a28ea678
  | 7, 3 => 0x58e32f46730d14677b1c65e8c3451b0ce2180058e32f461b011467700002c71961a2880106b1c65e8ea61a28ce668004ea71197a30d1467700002c7197a30c802e60058e9f197a30d1440700465e8c34519c5c007b1c6626f46fb0d146780058e59197a30d14677b1c65e8ea61a28ce218b1c65e8ea61a28ce548b1c660af461a28ea678b1cea32f461a28ce668b1d1232f46fb0d14678b1c65e8df61b09146780058e14f461a28ce0f7b1cea32f461a28ce218b1cea32f461a28ce548b1d3e32f461a28ce0480058e32c35a2991467700465e8c35a2c1146770056632f461a28ce007b1d3e32f461a28ce5980058e893a7a30d1467700465e8c3451d4ce007b1c6626f461a28ce2e800002c7196199c5c106b1c65eef461a28ce2180058e9f1961a28ce1070058e32f46fb0d14677
  | 7, 4 => 0x58de8c34519c5c0f70051232f461a28ce007b1d4e32f46fb0d14678b1d1285197a30d146780058ead197a30d146770058e32f461a28ce137b1c660af46fb0d14678b1c6614f461a28ce6680058e32f461a28ce5d7b1c6614f461a28ce548b1c65e8c961a28ce2e8b1c65e8c34519c421b8b1c65e8c35a228ce598b1c65e8ca61a28ce4080058e32f461a28ce23700465e8df61a28ce0070058de8c3451d4ce0f70058e32c35a228ce1070058e32f461ad0ce2e7b1d1233137a30d146780058e32f461a28ce357b1c6626f461b0914678b1c660af461a28ce2e80058e32c34519c801070058e32f46199c802e7b1d3e32f461a28ce408b1d1232f461b091467800002c7197a30cf86760058e32f46530d1440700002c7197a19c5c2160058e32f46fb0cf86770058e9f197a228ce217
  | 7, 5 => 0x58e32f47530cce2e70058e32f461a29124070058e32f461a28ce0a70058e32f461af514677b1d6632f461a28ce6680058e751961a28ce1070058e32f461a28803f70058e75197a30cce2e70058e32fe61a28ce5470058e32f461a28ce5e7b1c65e8c3451d4ce668b1c65e8c350a28ea678b1d6632f461a28ce5480058e32f461ad914677b1c65e8c3451d4ce5480058e89197a30d6867700002c7197a30d4a676b1c65e8c34519c5c2d8b1c65e8c35a228ce408b1d5a89197a30d14678b1d1233057a30d146780058e32f461add146770058eb3447a30d14677b1c65e8c345224ce5980058e32f45a228ce2170058e32f461a28ce6570058e32c345224ce107b1c65e8c34519cb25880058e32f461a24ce2e70058e32f461a28ce4870058e32f461ad114407b1c65e8c352a28ce598
  | 7, 6 => 0x58e32f461a28ce077b1c65e8ea61ad1146780000271197a30d14676b1c6614f461a28ce598b1c65e8ea61a28ce408b1cea32f461ad1146780058e330a7a30cce2e700001e8c34519c1e0060058e32f461a8514677b1cea32f461a28ce4080058e51197a30cce2e70058e32f461a28dc6770058e32f461a28ce5470058e32f47530d14407b1c65e8df61a28ce218b1d8a9f197a30d1467800002b1197a30d146760058e75197a30d144070000232f46e30d14676b1c65e8c34519ccc2e80058e32f77a228ce2170058e32f461a6514677b1c65e8c345224ce408004660af461a28ce0070058e32f46eb0d146770058e32f461a290a677b1c65e8c34519c5c218b1c65e8c34519c803f8b1c8632f461a28ce2180058e32f445224ce2170058e32ea61a28ce1070058e69197a30d14677
  | 7, 7 => 0x58e89197a30cea6770058e32f461a2880397b1c65e8c3451d4ce408b1c65e8f17530d1467800002c7347a30d14676b1c660af461a28ce6680058eb3197a30d144070058e32f461a28ce507b1cea32f47530d14678b1c65e8c34519cb22e80058e32f461a28ea40700002c7197a3a8ea676b1c660af461a28ce54800002c7197a30d68546b1d8275197a30d14678b1c65e8df61a28ce16800465e8c34519ca8007b1c6614f461a28ce408b1c65f6f461a28ce4080058eb3197a30cce2e70058e32c3451d4ce1070058e330a7a228ce2170058e32f4619d4ce2e7b1cea32f461a29126780058e330a7a30d144070058e32fb7a30d14407b1c65e8c3451d4ce5080058e0af461a28ce0f7b1d1232f461a28ce2180058e32f46199c5c287b1c65e8c361228ce218b1c65e8f161ad114678
  | 7, 8 => 0x465e8c34519c80007b1cc632f461a28ce5480058e32f4451d4ce5970000232f461a2880006b1d6632f47530d146780058e33057a30cce2e7b1c65e8c3612d114678b1d1232f461af9146780058e32f467228ce547b1cb232f461a28ce408b1c65e8ea61a28ea678b1c65e8c34519ca84e8b1cea32f461a28ea6780000232c34519c200060000232f46199c5c0060058e59197a30d14407b1c65e8df61ad1146780058e32f461a28ce407b1c6630f47530d14678b1c65fcf461a28ce54800002c7197a30d144060058e32f46f30d14677b1d3e32f461b09146780058de8c34519ccc0f70058e32f449228ce217b1c65e8c34519c803980058de8c34519ca80f7b1c660ef461a28ea67800002c7197a30cce2e6b1d6632f461a28ce4080058e32f461a28ce637b1d3e32f46fb0d14678
  | 7, 9 => 0x58e32f478b0d146770058e32f47530d14677b1c660af461a28ce408b1cfa32f461a28ea6780058e33057a30d1440700002c6c34519c200f6
  | 8, 0 => 0x1638cbd1d4c34519dec73a8cbd1868a33bd8e32f461a28ce4070058e32f461a2880c00b1c65868a33841801638cbd1866717358e32f461a28ce667b1c65e8c34519ca8e00b1bd1868a3383dac71982bd1868a33b80232f461a28ce006b1d1232f461a28cef638cbd186c24519dc01638cbd1868a33b58e32f46fb0d14677b1c65e8c34519c5cf63acc65e8c34519dec7197a30d147533bd8e330a7a30d14677
  | 9, 0 => 0x2c7197a30d14676
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xea228747b6d7e325b6a6ba7199bfb48a8be3c38049b06b550b768801090d73d4
  | 4, 0 => 0x9289a17091539e748f016f2e8e3346fc8dcf184b8c8db9868c76389d88f6f8d9886acdbc866c06a486509e5481f128887d2265467c85599a79ffe75b779f32ea75bb7aed748787e06e1e6f7e67805e7d62c5ddfc5e67c3d45e1c844a5aac8c3158698f7454f639755305fa3252d4d17e51b72673513c0fd250e6952f4d8715754511056943c1a6e843907e34428460c342246f784188708c410030153f9b3af73ec4ed853eac674f3d8a73e53c54cfaa338a247b32ce050028fe64ba285c3d1b2829836127f85aad268c4bf12162ca231dcbd2e21ccdc9bd195e46bb132bdf6711e246a91045da120dc1ef7207c4539c05fafeee04be69770047f588004309ff
  | 4, 1 => 0xff4fef9ef66b046ff65623edf4adb68bf1eb7fc4e37fa4abd9f46be3d89d905bd83ec72fcdb9d0ccc148318dbcc0077bb6c58e6cb0994d8baf8400d6abfe0799aad64d14aa4466a5a9f56b58a7629872a65521e1a1e1e4349f8c685a9d1320f299fadbc699e382a293d0767e
  | 5, 0 => 0x1704c3cd16e87b3616b2f135162dfe6814dfce9b14dd1ac514a8b3db13013834127bb70b1270365311cb22b21190734e115dca40112c7b5910ab45f01066a7570eaebee30ea5ef160dc1ef720db3c7220da0008d0d7df9230ccaca3b0ca733be0c45a08e0c0571750bff3aab0bea15d109e90b33099153e70985de5a094937bd08fd095e08d1fcc208507718080f3f820736594606c99f7606ae18cf063fb8ef061d2ecc05e5319f05bb101a056c0a63052e8ddb0486f3c104282a5c0426fe0203cf43a803cb5caf037d2dd4034809860287591b027ad13202707835023dbe7b022395e6017fd6c4015956210155fa8b005744d4002c9bcf001af737000f4598
  | 5, 1 => 0x2fd75da92fbd68332f8e918c2f30cf042d579c6d2cf849192cf631a42c62691d2c58043a2b98d2842aaff77b2aa59e7e2a6e74492a43c3742a204ad62a038e562939f36928e15eb328399f8527b73249279308192757861c270ea73d26d2079f26af60d12697cf85255c0fe523aebcce2353e3772319e5a122cbec5b22cba30022797b532265c76b2041efb8200919f71fdc478f1fce4ab41ee10f491e898cdf1e00c2db1d4022291cc9bb821c801c051c795b301c5515191bfba0631bf88e241bf638981be2c2c01be0f33d1bccb9bf1bc8c09b1baf8ac11b9606e11a8730651a3bea3a1a197df619e76854189c280d185bb5101838ef1117bc874b178d016e
  | 5, 2 => 0x482a72bd478b109d4705bdee46727db245afa01645a40b8c441066804357af68433640f1423a7bcc418bc8c44187a1eb4057b1dc405565f13fe812ad3fdad3673f84d4ad3e4b04c63d5bf7653d54de8a3d4abd203d4718933d42f8fa3cd2716b3c92faa03c714d0a3c42149a3c38fcd43ba9856c3ba1c3493a8e28813a77ec1139d7b430398df70a3966ad6f3927a3bb391bebf538de004338d5d12338c85c9c38a225ad37ee4d6a37c0e6be379a1342378ace8f37472985372e2a6835cb01aa358ee5c8357f8bdb350945e834bfcf0e342e3b0e33872d86331c77b432f46ffc32e6a8c532c308e131d55f1131862be9315dc10231075dd730d52f973061b849
  | 5, 3 => 0x640c49c163486b14630b6b486305e2d06123129460dd308b5faf82da5fa529dd5f8effdd5f7a848f5efec22d5ece64785e67c3d45de525985d5f74d05cd9f4ce5cab45d759e5251259ace7905901d70658d6e5a8585813a857427d1c570bf8bc56ee46ae5666c5c656511afc563c294b5609908e55ba7f0f55205b7554981afe53cadc0e538a728d5312aea8524c9a5d514b9c5850f81983508205bf50754b204f2516d34f18bdff4ee72e2e4eddb7104dfd68034db693704d6d103d4d134f0b4d0e4c5c4cc9511b4cb892a84ca8099f4ba0d2a84b8dc5514b7275ce4b4a63f74b400afa4b14b9904af1c0a54aea74a949f7754b494b57e3492995a1485b9b71
  | 5, 4 => 0x8633b97f861a4fe5853a6d70847799e9840c7f98840724438225159481ca340881977a4e80dc879980a91848809079837fadbbb87f1d92567e99dbe47e4fb4e87e2b7fad7dc0033e7daca9a77d0919387cf0ea7d7bc1bb4b7b38f4387a00fec979ffe75b79ee4a8879ce85de798337057913775877cd236b773ffdad76beb2f376b7bd36765dc8e57531fbe275092de374c5655d74c14e6b732e906972dcbdd172cc3da871de995370f304b670cf1c0c7071a3be706fdb22705ba9096f3ae33e6e74682d6e44771a6c0043a76b0b5c7869d1189569bf4a3469b52ce669364d8468ae35706825f4f967dda42c676bc33565d02bf965b6cd046547eb82647e54e9
  | 5, 5 => 0xac73f11fab8c627aaa7bf694a8c9e175a8932701a801ea89a6d3b91ba666534da5539464a514ce85a41a87e2a1cb31e5a1a6786da0ab12b2a0120fe19fd480319eea1c5f9ed3d38f9e6fc99d9e03424b9da3ff859cbb40679c85aba69c5482f29c5408939b7e06ab9ad513e1996f494198f10f5f98e1f52598bc9aac982f96cf97b5ea45976e2e3697216d6f95eb678c94b4b9e8944927ea9442089393e03fc093c1536a933a5b2a92991b7c924bd734922e0d339115416e910e51948ed1e1a98e5290238e3653518e1996d18e0ee5058d3ee0658d2bc86e8c71c8a08a7cb5c08a0905ff8979b77c8800ed278754fc7e86d1e93f867e38f8867bcfe6866c06a4
  | 5, 6 => 0xebc54c53eb363464e90c19cee8bf1e6ee7261f02e6b8df86e3ed48b8e26665cce2180f0edfefbdf5dfbe9541de8976adde216112dd20cc97db7795c5db1ae845d9514693d74ec9bfd705e616d5a257b0d557a874d4683b27d3d2ac2fd136bb03cfd04fc8cf05f686ce4d69aacde7344fcc95da46cc83ffaacc1378dbcbb972f1cbaeb148cb3d96e8ca752018c940488bc873d3bcc6220614c4a12635c4866ed8c3760dc9c365a55cc35a0b56c32fa7e6c26af4e9c15db967c119786ebe30a566bcc0077bbb823d6bba554405ba4774f2b79e20f2b7046e8ab33b6dd9b316889cb294e39ab0ff8a58b0929b2fb049477baf9fb174af78672baed27691accd7b08
  | 5, 7 => 0xffe55d8af9ab8f8df57db90d
  | 6, 0 => 0xc1e4dd70c1a06850beff36e0be895730bcd98860ba6c0200b93de430b87207c0b69cbfd0b196eea0b0989a30ab3c8f509a2cca6097bf92a0916d5aa090ad40608a6dc110886867408429025083837280832c961080b3e5108031be507fb7be107fab3ed07bb57f7079a99300780ba7a070a6cbe063fb8ef0613443e06034eab05de1b3305b33b0805b085c20569136e0549ada50532bd67051e488a051a614505063f4304e1bc8204cdbab504ba152a04877532045571be0429fb1704282a5c03cf43a803799b63032c916a0311f17802e3ec3c02810474025bae9b025b4db4020d952a0192e635014c9e62013f6bfe00f7a9a100f19abc00ab066d00973db8
  | 6, 1 => 0x162dfe6816117dc415d4776515bbd5a015bb15c01590dfe6158874e9154845d015464ce815420f06153924651502b90d1465985b1449608314416ccb14268cec141c70a713fa7cbd13d16c7913bef29b13b2e22013594296132bdf8e1303f78212d5c3fc12c208eb12b42b7f127bb70b124d739c12074e6011d473c211c0e87d1196cfd8117648da11535bc1110cf5de11058aee10ff542410e01fcf1073054b106215c410400f991014ac590fcb5c920f98e8fd0f8fafe50efde4750efdd4db0eca5ad50e4731170e20d7a90de9a7fb0dd0da1d0d7df9230d73f4170d39f9930cf21b490cea8c2b0ccfe3ed0ccaca3b0cc051cd0ca3e60d0c9df22f0c98d3a4
  | 6, 2 => 0x252350ef24d26dc524a75dff247e8e892477d806235ee173232a98f023233a5a2317d18c22fb150c22f0fe1022d03d3f229bf2f52265b52b2226ed9221b286b32174584c215b03f6212df2692062b5241ff99b6f1fce4ab41f8200ba1f79ad231eeffa161e9956211e1ac6a21e11ccb71d8c30f21d5d1f4c1ccd05ba1c4634b01c10eff91c057d781bc8c09b1bc19db41b5d4e211ae705c41ace442f1a7a4edd1a618a5f1a58bf991a4603b819ee1a4b19d4613919ac9e89197d1c8819145d231905e03f18feebaa18c678c418ae873b186aeea3182ab2d71820fedd17ee552517e35896178b2654176d5e8a1704c3cd16c8218816aa67bb16a0e12a164b6b7c
  | 6, 3 => 0x32ade16032857dc0327e23b532286e3531ed261b31bcc5b6318ccf7c31870fc530f3583d30f165ec30964cad3077654d3055b2d63028cb7f2fe809c92fc66df22fc53c282f868dd32f6493de2f621a582f03a7cf2ee634f32ec37aba2ebb60582eb4bf712eadc1e82de461532ce044b12cb74bc22c62ddab2c5f8ece2c58043a2bf39ff92bad3a162ba89bc62b98d2842b050ba72af6eb092aedc94d2ab3ad052a3d699929a1ef94299eb0d62997dc432984c413296f6f6929484c7c293ea4f9293e46b5292883502912b977290d81d32839da632827753d27db5e4627b21fa7268a1ccc26371d0c261df5462619166f26039d8a25e5134f25ced6df25420931
  | 6, 4 => 0x4571f63c455ab7d644df038d443e2ac4435f6764433a1274433884bd432b410142a841e542768fed4203c26c41931419414fcfcd41422e134113f9483ff73e693fefef233f75dd573f5ecbd63f3246143ef915013ec21cf73e95e2763e1f7d423d4ddaf83d265ccf3cc3cc353c6fb90b3bc81ef13b18336c3ae41dea3ae27c493a34a1de3a26b7d639bdcadb392c496a38c0463738a89de03890a5103869fcd237da014c3764eef43712773636a025c9369885c536775c21363b1d7436250ec635edadea3539bb4b352c1991350945e8349e46853478ccec3441526834390db4342682a03408c78d33b148a433a104e03395aeaa335dc2b1334662b132c308e1
  | 6, 5 => 0x5b0a00135ac81fe05a2af76459a6e95e593b190558be691a5840ca545825a08a57e0c37056b572ab569f936e569cbb685626e5325600da3a559788865554b7c9550d343c54baff2a5482df55547164fc5253e71551e88d21517ec46d5170cc58512d67e750f3e24e5096c0ce4fd9ff834f9ce0404f6a90974f5cb1274f4bb70f4f3e37284f18bdff4ee82f2c4ebc046a4e29b3624e0294ad4df6bce94db811ca4dae129a4da7dbd04d2504834d075c514cc2eba54cb892a84c8b99d14c7aacfd4bf7bd284b7275ce4a68730949f42a2f49b18dc1492995a148cc34d448aa56974866604848563e1a47acecea46fc92c1460d620b45f3d37e45e245244584e8f5
  | 6, 6 => 0x6dc5b3fb6d8569f86d824c316d29afe86cbc87266c9c8eef6c11b8636bd160726b8396646b64fb816b249a256b0e71fb6acb7b116a76450969d21b5769cc55c269721b58695edfe868c516496895545567dbf25d678fa3de67463aa0672daef4672b4e5566e5163f66d66f3666227c9765e4854665cbe48165bd071d654b78e764c696df6466388f645f10926448ee0a6427be416418aaaf63994de5632692a762bdad10618dfcb961274f5e60f091a260ed0ffe60e34b40609473056083361e606287e05ff97ea65fadafdc5f38b2975f1d0bf85efc5c775e9512645da441885d79b2145d78a8ea5d5e593f5d38e2e45cec036c5cd3e2965befe7c75b3427b4
  | 6, 7 => 0x856f0d07854a411c847799e98470c7eb843dc2878421e5d283db7fef83600392828b43ba821cfe5a820c531681245c8480dc879980d06b5b804c83347fef97987fea3a527f3ba4f97f1716437eea7f377ed573ea7ec292ba7eb71f847e99dbe47e6e42a77deab5bf7ddfc8467dbfea0e7d84f8017d69bf097c2063e37b831e847aae50607a1c8fb979687ec2793d19a7785b5fbc77b51deb77b0469377838f74773d1a5077001c3b769dcdb9768c598b7622d50a758a4be3755edd9974f413b874d2ca18742ffd6c738a191b73833fca735fab2c7329821371ab626171a78114716bdba27137774e71078c0f7105490e70f4be9d6fce9b0d6eed880b6e4fad82
  | 6, 8 => 0xa04509bda009b3899f431cf09e675c959dda07239d8a91ef9d3f8ef19ce083079c6666549c111f8f9bff43249bf05d339b2379da9a1623e19a11b5fd994fc3c698c5543298b91f5b981e34fc9762202d9698f0249652e97d954340b794420893941664b493ec6d3492eda37992cb0957924bd734912832fa90b5207290759749902a8ed18ff22f268fc459428f87e16c8f5d24408f1c60ac8e974aac8e0f39408d5d412d8cf8b3d78cf7849b8ce8ac1f8c56cda88bd17ad98b8f12978b3978b48b0942728af2d31d8ad7e89689f9c1b5893f738688fc887988a118cc88607a808845701c881e3d018810285587b45fd887a5e06f86c2aa6e8664289185c425d9
  | 6, 9 => 0xbfb6f3afbeebc532be5cc742bc0febeebb823d6bbb76651bbafad0d4baa5132aba258362b9c3115cb85428c5b7ecc514b7d6d6b4b77d029eb654fcbdb5f8160fb5a9d41cb58d3fdfb4cb4bb2b4b18c44b4517c44b441690db3f383d5b33efba8b2888b73b25d80a2b13b0cfeb1233814b12045a8b0a54f80b049477bb02c8afbaf713898af093e52ad51f715ace776d1ac3d38b7abbf4eb0aaeae30daa8698f3a9b9f82ea970c051a945e632a8db02d3a88ec410a76cd4f6a7358424a700bfffa5ac2ed3a5605343a52cf6d3a51fcb14a514ce85a43c6338a40afaa6a3d3f150a3cb97daa3baa9e0a3817e76a2589be8a1dfd39aa14a65fea128689da050ba88
  | 6, 10 => 0xf91f62e8f6aaf759f5f3a293f39b0d86f212d875f046e375ee03bd89ec9fc4d0ec987c48ec44aa8de8e6a9b5e7c401f8e4ffbcebe3517978e30ff61ce23c4c20e1359bb9e05a39bcdf4cd5f6dcbdcce3dc18ccf0dbeec543d85aa2e6d7994845d73f9d20d6daa026d59931b0d594c47cd49ba197d3fa4123d3b44275d35c4175d3039086d20f064bd10ef96ecd9b63accd50c2f7cd235cf6cca76a06cbe69489cb6481bfcae4114fca012436c92d6d2cc909e91ac89d43cac896ee17c83957d6c81ff695c7ea67d7c7dad118c6d3b58bc6654777c663d2f6c64402cdc3e7b935c36dfbfcc33cbe4ac243e4f0c19536a4c10278b7c0ae9342c089ae63c00719b2
  | 6, 11 => 0xff727ba7fe4bb3f2fbd2e51dfb28f183f9d3ba98f946e111
  | 7, 0 => 0x1f18e3241f1475f01e1b530b1cea0fb51cdbf2e91cac10541bf7f1e21becc0371b5d4e211a7ebe311a6b05381958b2d51926b8781916674518aac58818a85321181f601b176fb8851655a49f1566d733156645fd12ffbf1e11c95acf11c07b6e10fe2c5210d08e3e0de9a7fb0da6195e0d7d05c90d6ccf720cf9f6ed0cea8c2b0cc9132a0cbc6fbe0cbb71700cb1eec40c81c7c80b9d58e80b69cbfd0ad62e180ab639670a58c4dd09eba8e9093b49350937b64a092a14900887569608820bb10879b4dc082133180762f6b907158e6e0464882603e8953603a6852c0342c2d0027fd6af025bae9b01b2127501ac8fa0018a260f014a7a550056e66b0021b560
  | 7, 1 => 0x4da7dbd04baa65444b91ac584b1c65a84b1297a94b0728814a6873094a5ad14f49eb4b8f482acd6447e47ccf47813ac946d0db1546b4b000467cdfea4579c71c44fdd42c43419eb142eb830a423b235640c92e7640782f9a3fefef233f6d98223e6eedec3d71458c3d06800d3b9a94003afb691d3afad1d43aedc7633ac17b653a39d4c439416be1393fe21935a2632934ee8ca1343e2ced3314bca22eb5c87e2eb4bf712e7f6e5f2e3142012e0c693c2defe75b2dc172df2c04c2362b88cf462a3d69992a28764f29484c7c28a576fa27fd83442769576224b45c6223d7fa8223279ace22fb150c21f71097214c767f2122ff8220729fce2062b5241f8ff882
  | 7, 2 => 0x7890fafd761f49607573ddee7528e7917519e9ce74af35dd7436e21873fb433e735fab2c72e5aa9272b2d1b971b7293c70d82d3a70c2dd606e7115256decbdce6d8569f86d45ed516cd303ee6ca2ebce6c9e7e9a6c17156e6c0e4f706a3365fd6858560266b3f65c66b23f74662ed7c765fe4cd5654b78e76508b741636dcbbf630473f162f04ea76257070962511c0961eaa01760ed0ffe6029b4e65fd4c7fb5fadafdc5b930b675b131c0d5abf8a85591cd3de56f0167f569cbb68567b84f3561fa86f559bad5554e7bab6549f9718547164fc5423a42853997b8252e6b2555232bfb652251dfc51729de04f6a90974f25c9d24db811ca4dae129a4daa7010
  | 7, 3 => 0xb9363825b84e0795b81c7e45b701fda5b654fcbdb34c8e1db2b949adb2888b73b244c7bdb14b19b7b0523198b02c8afbaf0ad189a88ec410a6e61241a5fbfdf8a55ca196a53e7487a436260da2984d22a0e527aca0c3c69ba031350d9fb219959d7427da9c6bd9609757089096b964d3950b437394946ca8948f50839358bd5e9350a32693313f35926e9d3391884477907c44358e9b87768d532b4f8d0b34e08ce8ac1f8be68c768bdeb57b8bd17ad989a2980888b1f788889679bf88654e3a85fcfdf4841c3fc97ff819c27f979d3b7f7b2d547deab5bf7de9960d7da03c717d8dbff47d8aaedb7c06405b7c012ec57ad91b17796ee8217944ed9c78b28798
  | 7, 4 => 0xf9d3ba98f9ac3c6ff8b63aa9f68ef88bf0ebedfcf0e9dc7fef080ab6ec9af474e8e6a9b5e73dbe09e0e1d1a1e0caf171e03f54efe0224046df4cd5f6deb48495de7ab98cdc503b07d9e501cdd7d0b41dd71cc17ed6ea37e8d4467e2bd34e0128d18fd9c9cf5a0a54cb83b47bc7c2f10ac5916efdc2b7868cc10a194bc0185442be75c9f8bd9a9881bb62b7f0ba83965aba6a4f0db9989839
  | 8, 0 => 0xf9ac3c6ff51684b0d34e0128cb83b47bbc16aa8fbb62b7f08de4549c89a2980871512b5261e632e3583802f04736451946ba52293c7df9623ac17b652e31420123b38e94214c767f0e6e6cc1
  | 9, 0 => 0x3c7df962
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xbc39a795afc8085677e8ceb6
  | 5, 0 => 0x130b652e1303f78212c208eb12a57f0d1297ebfd12628a1e12441ba5123c10c21236a825119e11d4116a3c85111a106d10e01fcf0f577e530f5459c60f2b59280e74dade0e6093f70e1f9fca0e0ac0f40ddaa6a70d1928180d185bab0d096fd60ceaa21a0be895730be46a460b2ea9670aadf1370a783ff20a4cbb6b0a41105a0a062c0509572ec208c3fe900886867407def83607883351069282d0066783e70651641b060e903b053a984d04a2817f04877532043967ad042f356e0397a16203055b4302f684f202d2d9ea02a155ea029ba6cc025e14b2023a88f8020e3c2b01e1969801dfb49d01769d8f0156a16200eb559000a00122009ffd9e0050c177
  | 5, 1 => 0x2997dc432918196f28d57b8528d41ba828a68e9f28a576fa2819215327f2470c27cf751227c973fd26d4b118264f4d1325dcba61254197b824fa572823b3371c23a5ae68239b7dd02347cd9222406e53215d7d4f20f0de1320ca302f209a96512093dfbc204584c3200602b21fec95871fad122f1f98b2001ee18f121e6163ba1e1c88831e1ac6a21df229e61dc07fcc1db0143a1cb3c0241c1f0e521aa1be6d1a85dd451a6b053819ce414d19b2ee371929b7b318ed44971893b3d7186aeea317d9ad4417d939a617a5bc38178f18b41744bde9172928cf168a9aff1664a5cd166139f8156ce44e1518a512150707d9149c9af61493ea5b1386bef0137a432f
  | 5, 2 => 0x45f393f345d2955e454a6a7244fad13644a1f9bf43c998df432692bf42527d21415ee89b4125734a40cb3ff4406373773f3b28a53e6cdff33df469ec3d775c7a3d6945183ccb58e73cadc5e13cab138a3c7df9623c5354893c2f47313bf11fdb3bd281a53b54188b3a64a7a83a26b7d63a028e103a01d84d39bb726a39553623388fa3e7371600d1364b6d9f35b87fb93593200d3585041233dd754833cb657c336de62a3213513e3119d54a3100ddd130b731162f8567a62f2a43952e81d2e22dcc3eca2d90390e2d0da74d2ce044b12c7b4ec02c59b9bd2c4867092b5e6d912b2cd2302b10b16a2af7b82d2ab874772aa4719c2a81f0472a265eb529e53791
  | 5, 3 => 0x5e7e46ee5db01c8a5c53dfa35c15823a5c064c875bb434d55b7bb9045b60e7365aefdae759b9bd0859b010a258cbe91558b577cc57a3533556f39f4d561948b355b4086e55acc7a655361dd15501faef54e9edcb546c657d54607f9853d1b07b5310a31f5206566c51f84ea951a3f067517ce3455128db905128a1555021ff2a4f6b0e984f6a90974ef04c194ee82f2c4e5560234e3c16164dfe27774db0dd874d7e98f64d2754b74cc2eba54cc07a424c69d27f4c41cd584c3952df4c2edbae4a84ccde4a47800549c4713a49b0b292497d81eb492f651b48b8bcf948a114b648563e1a47e89627478dfe65471587be46fd60eb46d8739d46b674c7465f467c
  | 5, 4 => 0x7daf282f7d40c3757ce8bec87ccf56837befe98e7b9821ed7a7d040179d4715579bd21d478511318781fcb9b77828b6d76f1d4a976ee0285768fdee17622d50a75a640c273d25e1b727c0fe772209af8721655d7716d91e270b7e1a870401a9e6fb38c0d6f44b1e26e0475326dec211e6d8569f86cb2dbed6c9c8eef6c5592f06c36d8096c2d23d46b870eca6b1f9a8e6ac1daed6a924f7569fe4c5969f7796069e03682698e86876965d4a86881ad626863d7236828a5f766d8f6ca66be47b065376df764dcee5364b1f30e646afe736421201e63ea09ca63e9776062414e97613c7e2b6136af5560fdaebd602bd9486007fa6f60075e165fc169ae5e8f1024
  | 5, 5 => 0xa3ca6995a3b6cd76a3817e76a3172ef2a20ab0d9a007963b9fe88a209ed8fed69e8c3ecf9cb83a5e9b9be9eb9b0980649a6dbfad9a1e503e99ce8834976c632695d44f0e95452b6b953f111d94c79315949f6fac93af8d98931bc21192de4b159293819a926e9d339186f48a917be114917aaccc9162b08f910eceac9100a6ac8f93a7a68eaf83198ea0d5728e847cc48d83a9f68ce898b78bed3bd78babe7ee8b7d38e88a63a6f688d38c2c88a18360883e23ad883e12788751436c85fcfdf485f303f385dfbda285ac60348572fccc83efd77882c4522f8225ee5d818928f280f9526d8071656e805a57907ff819c27e7fb9737e2667dd7df148187dc16026
  | 5, 6 => 0xd44cc56ad3eef0eed3b5efafd2c3ec19d0fe9ae1d038b214cfe4eed3ceac8604ccd2c608cbf68d34cbc20d6ecaa230e6c9527d40c9416030c8314b15c7804214c610563ac59b9bddc541d5c3c4e67688c375720ac2dd0091c25f16a2c25eaad0c2147db5c1d4495fbfe7e478bfb6f3afbc7ac502b9e992a3b96f7a6eb90a6678b69918cab694e369b6808d1eb6733c73b654fcbdb5fd32adb5f801e7b5acb291b496ddc5b44e9099b22e1937b16a29c6b0feee99b02c8afbafbbef11afa1cdebae2516a4add4bd71adb2874dad9e8197ad03c7bcabe94e45abd7a48bababbc9daba84edfa98662a8a8db02d3a88ec410a77b1fa3a6f32cd4a56600d1a40ddd54
  | 5, 7 => 0xfc577907f2ab63fbeec5abeaeec300b1ea56ea06e7e3081be779a7dfe750be7ee6b4fe57e5636d8ee4b1d1dce337449ce1335fd2dadaf5b3dad79151d9082d06d7c1dc2a
  | 6, 0 => 0xaef9cce0ae964030aa2f2fb0a8843090a43955e0a3117010a2307200a065bde0a00b44409f6df0f09d6748409b67ab8098e316609796dfd0948d4cd09061b0408a82a720863f9f2083e01ea07fb9a9c07f861b907d3480907883351071b18da0709d0ff06e50abd06b1171f068e35330670bb57066ef7db065efca1065824bb060e903b0603b5e905bf5b300595af21055bc69804d41ac804a2817f048e70de0454d5ff0447f5580438874f03e8ef4503a6852c03589a1d0318e20502ed8bfc02881a890233839d02121842020c27d701d1e45e01d06dfc01b4350b01a09a6a018b7e7b0131ec8a00feec3a00c6946e0090f9b50056e66b002a3a4900196560
  | 6, 1 => 0x1421e25a1415b48a13e806ad13db4e8a13c7c58613862c301345c4c412e0d22d12d6d92812cac0ca12bb920112a426b212951a0b1272a97412441ba511f27b0911e4d40111c95acf11c07b6e119bc203118784a6116ddd74114befb8114994491145ba071137f23910fdd1e410f6e46e10efb72f10b005d4106d362310466a9b103c649a102ec2e00fdb0c2c0fd07ca40f74c5d70f4b49f60f42dc3c0f201cf00f0241740ee924ac0ed6a16d0e88bb8a0e6e6cc10e4834460e0cd1b40da0186e0d9441a70d9245100d869fed0d661e470d6488ee0d067be40cf9f6ed0c8b6f840c4fa3300bf6add40bd992150bb17f5c0b9d58e80b6e6d5d0b3d116a0b011fa8
  | 6, 2 => 0x1eca86b21eb346151ea7a7e51e9ec4871e9724831e6163ba1e52e0181e3fc8e51e32a2e71e0982181dd753281db53e321da201a31d9acb7a1d35a1231c7bfd381c74d5fa1c151ab61c0b94261beb01961bd289581bc433561bb8754c1b88adf11b487bd71a905a931a7cc2731a6b05381a000bbe19eb476619c966e819c681b019c55e891957bacd1943c547192efd4d1917762918e4666c18b9004d189fe9641856b2ea1820631e181f601b18023f371800af2f17f20b3b178d4423178234fd17037a2416aa5f9116841efb16398c3d162f3b5615ce3388159d5974157648a915747081156a651b15355fa414af2ac614717dc214693bd8146196bc1451c203
  | 6, 3 => 0x2a16c3f12a0d048a29dd0ae329ac251f29a40860299bcb91296c7cbc2935f23a28efe68a28d57b8528ca1f3128a68e9f2883486d28578408283485df28023e5127d4573727cf7512276e923f26eee6ef26c471cd26c23228267b80ca26684d9d265e3e6a261d598725d7eb6225ca49a825b843e8257f8adf251074a1249d30bf249067f6242da2d223ffc4ea23feb3fc23b38e9423a084ae23877a3b2368d5c12355a11c2344e0b4232db0e022c080eb2287de7a2264e8f122615d0c22531d732231d0372206795d21ed8af421b24db621a2586d214c767f2104938020b2c7c9209a9651200dd9001fd633c51f8fd2261f7d95f71f3460161ed26ba31ecca73a
  | 6, 4 => 0x33dd6d7533c12f0333a45e85335eda56331f680e32f04a7e328778dc32802a4d3274578e326f2e523269193331f7d17531e632d631e5368a31cf4ec931ce586a31a9699031848664315942c93107cffc30e6438b309892d930570da7304f70233034afcb3021d0b53015d96c2ff31b0e2fd4de042fd2c04a2edff3f42ebe4b412e8b641b2e85234b2e5a30122e3183502e3142012e2aacdb2e05f5992dbe1a3c2da37a722d189bd92cc955ff2c90bf5f2c660ef12c283c432c02780c2be75c132bca6a972b5e6d912b2d36da2b25b89d2b1fedc92b13c6d32aff19702afda0ec2af998b22adca8d22ac22dab2ab311462a9ffafe2a93aea72a84240e2a737b6e
  | 6, 5 => 0x3e40ee083e20a5763dfa88253dc3349a3d75322f3d3eb2b93d0a32183cf7e0d63ce28e6d3cc808cd3cb99de83caae7a13c7df9623c5384eb3bf33af13bf11fdb3bd4c64c3b7a2d8b3b69a6583afb691d3ac63aec3ac582a53ac17b653ab899323a07066e399782543991e29339553623394b17fe394886ae393f0cbf393af53e393090fc3908a09738f48f5b38d3dba438c0110438a6d3e138a02d9838805fe53851939d37fd0bd637d3070837bd67bb3798b82637197c8d36f5c34d36a847cf36a2a3d6365e33dd360ec8f93606620c35f8e7ed358d3759357c29c935778fb635518026354689c8351b009834d07fc6348b8e393489383e3446e700340fd74f
  | 6, 6 => 0x4dd41ae24db9bcdb4d6ace324d3744684ce23c1b4c3952df4bddc6264bd5a43d4b91fcca4b5f66114b1c65a84b0728814ae737774a4ee2b84a044dac493c79ef49187a4d48af5057488669b74834490147e47ccf474ff14047480e67473cf34847364519472930674719062746ba5229469b4d624659179446147fc3456cc182453917ad4509efef44f9a67a44d8a7e544d5db33449d30e4447315ae43f2085543b18e9c4359b7a3431ed46242f3b3a242dd7af242b1e81c425809c342064c5f416d5e16415ee89b414abf6e40f658b840e3ff5740d29b1e409e9cfd4092d9eb407c366d40782f9a404f4ea73fd33eb93eef6f5c3e95b92c3e9589423e922d38
  | 6, 7 => 0x5896ff2f583d303b5838d575583802f0581e5e525809c6bb57ed715357d4e9db576183c857525f7f570c2bfb56f8e30656f39f4d56c87c2f5689f66c5656d0a655f11f8b55d1bd6055762d205571e1cd55667f245537215055325c38553131e454bb25e454b4a41c54ac88c854aa23105468940f544c514a540cee2e53d1b07b53bac1f1539e12a053673c7753322e46532458485312450452f82ad952cc011f52b1842452534b56523d3d3251cd155651baa6b5519539d6518ec1b95128a1555106814250d2b66850cbba1c508ad0b45031dadc4f6ad84d4f5b1c1b4f131fcc4f06f8124ee352d44ec276a64eafe9364e89ee184e0db07b4df15a024de7eade
  | 6, 8 => 0x69e12ce6697ed439696130cb694832e668ffef21683f5add681ef36d6805ade367d3f13d67b068116787bfe9672b0c326728970966e7c01366b22bb76651db0166370e6c65df095164b9b55d64b626c364216fe16396bd2f63879ae36348196b63104b4a62e8515062b688e262414e9762274d9261eaa01761e632e361d8b9a161a2d12361900e49611283ea60c0f6a6609ff678609ce0a76045383a60075e165f8bb8225f3816d85efb96a65eef16055d7039735d2abf1c5d2154c85c53777a5c2532005bfedbd05ba67c0f5b9a538f5b8b2a175b8081105b3b3e7d5b1b94c15ac803395a02cfca59e6c29f599bcc425988a27b594f265a5922d3f75902f39f
  | 6, 9 => 0x78e3a03378d5c9bf78b28798789a332678610984783d19f077cf8bc877c2f8007728d68d76ee028576e181e476bd173a76656460760cfd2175fa4aad75e5184b75a640c2759671cc75766a6b7528e7917527d3e574ad7dd3747a07ac7460289d7434603873cd685b737e003673592e51731703dd73038a1072836d707257394d721631d771c9b11a71633dbc71512b52714d07a7704da5f47009a78a6fbc030e6f5735c66efe56aa6ed32dde6ec1492c6ebba1e56e5af10b6e157cb96e082bf66e01ad886e008bf26decbdce6dec211e6d9960886d3293266ceb28d26cda7ef76cc53ca46cbfbbe66c6fe3e16ba8b3696b8871c46b388dae6abfa9cd6a17a6ce
  | 6, 10 => 0x8aa20b078a50f1ce89a29808899f59fe897dcec58952a90c894bc932893ed7c788eb1bc88870ce1e864fb2ea8639ccce85d4c451858930ad856f97978534646985289ecc8451e330842bc5638421d46583e522fe83c9d43a83ab0dde83235770830aeeab8228f5e3820c4d98818228ef817dbbbb816dc0ae80edd53c8062cbb87ff819c27fdd386f7fc101df7fa94dbf7f60beeb7f4934297f08d7847eda86927eabce917e3d422b7dcd801e7dacacde7d9ea03b7d9637427d8aaedb7d2dbabf7cdddf587c8db0797c7849e37bff2edf7bc167a47bbb8bfa7b8590857b758bdf7a96a9117a7c31547a571f977a0bd23479f26a8079a43265790fbf6b78e423a3
  | 6, 11 => 0xa14e3751a0aff97ba097900ca0898f40a0147db69fd59ca19fbf80db9f5e3f269f31597b9e94c6519e90f4fb9ddf115d9c563b1d9c31765b9bd447df9aa1fc729a7e2f4b9a6585fe995df18598bcd96a9897c97a9808be2597bbc78a969b61a5966b79c49667e2d196503f2794f3577a94802f0793ebf1a993b950be9321b691927f8869926fed0a926e9d3391e80d1291d22b1291c89d8f91504d5c9129ba5f91213f4f908397668f811af18ef006168eda1e378ec0764c8eaf83198eacc9618e3db9588e28c2068e229ef98de4549c8dd1efbd8d007dc78cf3fc838caac7fd8c1948048be622d08bc1a9f18bbf9b508ba85f1b8b878a5e8b63c7168afb016c
  | 6, 12 => 0xbaa96cdfba6a4f0dba1c9a6cb9a1a404b9363825b7c0e5d9b77cac61b6ffa53ab632280cb53d9311b52a8e73b50ad266b45c7ed3b417bc9ab3f428aab2edfe75b2ac295eb2570198b185ef3fb16db950b16a29c6b0164cf1af7172feaf6d46dcaee990d9add4b958ad8cc788ad85b988ad835b22ad08b2deac8f0446ac572da8ac5661bfabe1408dababbc9dab6d1ba2ab653775aafd8c7eaaf0e0c6aaea94b2aa2a0ff6a9ea8094a8cd8da1a83e2827a7c487d0a75d47c6a74db927a70f1b9ba70dbf62a6f32cd4a663b2c3a62ebbe6a5d67233a5b25a97a5713862a53dc1f8a4db9ff1a466a27fa3ff40bfa376559da343782da3171190a2580029a239f5bd
  | 6, 13 => 0xdbde5b75db89c18adb6e4c22db303225dad4e5bad937c65ed8e1a9d6d8cc1b64d8912f11d763592ed71cc17ed6d3f8a0d6684a2bd5c47d1bd4c11583d38d256cd3639599d34e0128d2d393acd2c3ec19d2c06ba4d15e74fccfc8eb1dcdeb1a3fccdfed07cbbefbfbcb83b47bcb3e3a08ca2cce52c9e68046c9063c3bc8e0edd1c7dc0257c741cf23c740f822c6134343c60ce13ac46cc7f8c382b509c37b3f1cc33cd348c2dd0091c2ad3662c2ac8adfc1bd018dc15c6eb3c04415b2c02b0b64c0253eb4bfb05c0abfa9dcccbeeb2973beb3ee7fbe795d27be68be36be27dee9be00c2edbdeb23cabc9812e1bc200305bc16aa8fbb62b7f0bb530035bad02fe4
  | 6, 14 => 0xff3927b8fbb2c0fef9ac3c6ff8b5c9bef88f51b2f6837930f5b29f32f560451ff51684b0f4ccb92df3a7c621f37a0570f274552ef25cb7f0f20aadf4f0b4ae4ef09bf170f0232a1bee4d86f3ee1c245ced61d1aded26ad62ec698cc7ec130af2eb966837eb1f3d95e99f3928e970fe9ce89355ebe73dbe09e707bfeae53126ffe3d4f86de37dfb2fe32fa8cae2c994e7e29152afe1c35034e18c3062e149b5dfe108ac9ee015de53dfa00f43de1f2120ddcf7115ddb6f2dbdd700ed9
  | 7, 0 => 0x191b7f51187d334a1849d7ce181d835d181109b717c05cfc179526ba174ea76a16f7836516c3bd40166a790916548bba15ee86191548d46214c329fc146196bc13e806ad13b5c07413b4200f136c7039135525ba12609f4512360a7010b30b1b0f74c5d70e6e6cc10dcae7860db883b80db847da0d661e470c4609d30bc67ed60bc10a5d0bb22d520b0c7b9b0ae9d73309f5af5509def1be09c45256098e3166090c0f5d08b28aee0864ff6c072b89b506c0c6e506a7283c069b5a8b05b729a6059f298c059b4f4c0491617104709dac0420173e040a53c50409fd9e03f214da02ed8bfc02d397d502cf17590141c2b001280e7600feec3a00d32962008eba5e
  | 7, 1 => 0x31f8dfb031f23830319e7a923190d8d8311ce093311a66d330c3ac503087715e306ef0132fc8c0582f984e8e2f4ccd682efb18432ee7eeda2e6bda4b2d4299452d0c08202c12fe012ac5ff1b2ab85d6129e9b6a0290d801d28ffde6328bb2ac028b1920c2837fec7277b2c432722cf9726b855ff267d094d264a79f7257a5bb62561fecc2514142e251074a1250dc11e249067f6243372ec23e4c70a23b38e942353f6a42344e0b422c9556e22c080eb2264e8f1224d627e22421c2021cae8bb20f0de1320a86af41e730d151d4374711cde17d61cd79c7c1c7bfd381c12831d1bd7bec01bd289581b0fee131ae44b5f1a2d118e19b5bf7f19b11e9e19294c44
  | 7, 2 => 0x4736451946e5a4d746ba522946147fc345e10107456643534537e3254447f7c7442c7af643adc455433223d442c4357642b14853425129f341bf771d417bfcda40f8c95540ca7e2f4092d9eb40782794404597113fea11de3fdafa743fbf7edd3f2bd4c13e8919143e6701e43e4f15a73e31a9073e0788cd3df4f20e3deb0ef43da9b64f3d7943383d3876043cbc83143c7df9623c67f16a3b204acd3b067d283ae6fba63a00d95539b6a571392e7ca8387fe98137d307083625489135d393ba3574e8dd3563f7993533feec34dcff5834ca085b34b0aca7347b5b4b33d6a64233cb134533aeb62d332f45793329ab6e32c7418a32802a4d3279c6a03246228a
  | 7, 3 => 0x622f0ffb61e632e361b7de44615c016161409b04611283ea60db211160a80ec2609a6d086088844e60075e165feaa7ef5f0c74985e10be6d5dcdc2535d5550e95d3ae48b5d18888c5c99647d5c2532005c15823a5b1b94c159872bac595f16c4594065a45916efae5910d46458d6cbf858d4a28758bad5e55896ff2f5886c084583802f057e863ce575834a4567cd5725540274755325c3854d8af4b54c45674548c95ee5438e88e540cee2e53d7490550a3256b507255604f68bfbb4e3a33db4e0e9cee4de98b8e4d2da1be4d022fd24ce43ba74c3ebeca4c3448914bb855a14afde2c84a81efd849f295434989c3ca491bc8154909ace9476f5d4c474f72d9
  | 7, 4 => 0x7fa4c8f37fa0747a7f2051fd7dff38b07dd1b3ec7cf4534e7c78605e7c1934ee7c0977097b4852fa7ab1da467aa5a4117a9a95b97a7c31547a1a59337900358778cd8cf0789357fa7756055076bd173a76656460764f2eca759fab47754f1ae67518c901750af46b74b85c1e73eda18473592e5173066cbe72e572fb72500c8671512b527103404370c90b4d707f899a6fe7ff116f5735c66e8587776e0a92156dcadc6c6da70d946d84ce396d3293266b6a21ed6b5247526992aa5a697764f1690f839a6884e6c06805ade367e8fb646757049c673508c566e7c01366e4365b6664292365d3e07865add0926557ed886535a85d6479cbdb63ef503662c14cdd
  | 7, 5 => 0xae83c796ada8fbafabe1408daa28c18fa99e5e2aa8f0931ba716c4d0a6f32cd4a698b772a65eb86aa644cd9da3ef107fa3e79175a376559da34c3fc1a2823518a256fadea20980a5a078947a9ef193419e7a80f09d94892c9be2dcbb9bdc0a2e9ab7e86b9a5bdb8299ef51369788392196f5c845962b16e194b9444494802f0793b627429316d5bf92e2581492ccc53b91abf24b915e56c190afbdaa9088a7638f0d77048ef73eac8eaf83198ea09b808e5984658e3db9588e071dee8de4549c8d6a35b78caac7fd8c5ee5198b4ade7f8a96ebe08a058e28891b8e15874a226385991db985151167850bf3db84aa2f6383e685878228f5e380d354d3804efc91
  | 7, 6 => 0xe0b3d74fdc4c19e2dbf32e5ada811c4fda705ef6d9f2b195d900cc65d8cc1b64d84c04a0d848828dd821f585d7159ed7d5831c25d53f4cc4d4cb0d65d1497a0ed0dbc0e6d0a99505d081b7f3cfac0986cf90fb10cf4b522acf00cbe6cca308e4cb6e9395ca7ebdf3c97f2d61c9503213c8f8e566c8e0705fc80d5125c79b4a1bc691cd51c689d8d3c60d61edc5e2cb1dc44ab8a0c2b47146c1d3afb7c185e566c060bb68bfde483ebf60a63dbf2e1efdbf2a559fbefd6b25be957767be956ce6be2d2f47bc16aa8fbbe17c5ebb606fbcb632280cb57ce4ebb4efd4efb3b3c393b396230fb347675ab31e397eb2b9bc04b29374bbb218db7ab164e8dbaee1117d
  | 7, 7 => 0xff469ee9feaa3fe7fd73da1efd479bc7fcdf86d4fbf8bf2efb8f1cc9fa148828fa0457e0f9aee442f8de225ff6aa5b09f5b29f32f51684b0f44342f4f37a0570f2e7c284f155e70ef0dcf93af0b3a36cf080aa6fefae6d5aee4d86f3edd43339ed2168edec47417beb18b59be9a9141ce78cedf4e787b612e693cc3ae53126ffe51c827ce34e68eee2fcc5ebe1c35034e17ee410e139ed12e0b4727d
  | 8, 0 => 0xe1c35034b2b9bc04abe1408daa28c18f5b1b94c155325c38417bfcda4045971133aeb62d32802a4d251074a1181109b70f74c5d70bb22d52
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x4004040086080d10c1201
  | 5, 0 => 0x80202411008028840900d10c1201a61024040000000c0000001524c02000000000951100808000000180000000a8082401443048008220100d20c1201000000080000000e9a2010051081201a888040481200806a062900a148420100000006411008040064881d4480202a688040200000011024010151480200000000040043040000800825448020200000002000000040000001800000000019220600000008000000000000000a40824020000000000000002048020000000004000000021864900000000040021020085210809024010080000000a4082400852108040000001540812010021220800000002a06490080109104
  | 5, 1 => 0xa210240281200808000000000000004000000020000000c0000000104402020000000750104804008408052440201a290040285210804000000200000001000000014910080400000008000000000000004000000069a4010000000004a610240241100806a220100800c4104a6900401442048040000000800000040010020081200806a040900000000010000000750204802a24010121484200000000020000000c0000002000000028618a400812008040000002214842014090040348304802922010151081200a40824040000000400000020000000000000000000000028a4010020480200a40824040040440a922010080109103
  | 5, 2 => 0x34d1008048220100000000032088040148104806a020900000000040000000800000000000000100000004a4182402000000029a40100d20412010000000400000011024010080000000000000014910080a8a4010000000004a890040400430404008208052440201a690040350304802922010000000001a29004034520080a8840900d44802020000000344204806884090080000003a800c4020031440d024010000000004a290040144204802a060900540c1200000000080043040000000025204120000000002000000040000000000000030000000200000004822010080000003a80044000000000e9a4010151480201
  | 5, 3 => 0xa408240149100804000000180000001a2102404411008040000000d40412018618a401512008040000002000000010021a205483048000000000000000030000000200000010000000000000004a68804040000000ea02090100000001a69004000000000a8a40100a0480201000000095010480400000009044020040900405442048029a40101001001010000000285210802a02090000000003000000030431480102401015204120100000007442048040000001540c520100000002000000069a201008004010000000009442048040040881510c12010018a2074810480a9a2010000000000a48804020000000c000000000104100
  | 5, 4 => 0xa8880401452008080000000d408120140900402000000029840900534402004290840485210800006288100000002000000020000001000800808008010100000000000000110240101000000008208040000000002884090020480202a81024014d200809024010100000003a2900401442048069a4010100000004a818a4020000000c000000080000000a818a40200000002902090000000000a21024014d1008069a2010080000001a210240241100806a040900d1081201000000060031440e1a8090154081201a81924000000000d024010000000002a4182400004244129a4010052440202a290040200000004008488180000004
  | 5, 5 => 0xa608240200430402a04090080000003a2900404000000029a40101540c9201a29004000000000a88409008010c101a8102401502108029a401010000000300200208000000110a421008000000442908402000000028a6010000000002a80824020000001288409008000000400000002000000028a40100801081008208040000000008000000100000003a690040285210806884090090440200a4880402000000100000002000000010000000400000010000000000000003a210240000410400008288220480202a2102404000000100062881d2041201a608240344204800000000000000004a48804000000000e884090100000003
  | 5, 6 => 0xa810a4000000000d0a42100800000030000000800410402a2401010000000200000000000000021042900214842000000000400100404000000121484201a890040481200804000000121484200a81824000000000a8a4010100000003a8102402002004050a4210151480202a810240350304804000000254041201a608240148104806a0409000000000400100202852108040080080800811020000000000000008000000200000003a8102400852108000020080d1480201a4082400411008029020900800c4104429084020000000a922010100000004208804000043040400400809044020000200202000000008220100d1480200
  | 5, 7 => 0x40000000600000012a040900d108120242908404000000110240100a1484200000000048521080800860802148420000212208000000090a4210100000002
  | 6, 0 => 0x1022020000000c0082080800411020000000000000000000000080000004000000000001840400010800000a1020000000600000000000000180040102000000094910080882201008000a100000000080000840800000008000000200082200000000040082080800000000018a200000000100042080800000030000000400000000004208080000003000142000043040400000000000000300004200001044040000001800000010001420200028408000000000000000000000080000000c000000180002100a818240000000000004008080000003a48804014d2008040000001000000042088040000008404004088000100101
  | 6, 1 => 0x10a201501048000000000800000000000000200000005024010100000000a88804054520080a884090000006101002182000000000000000010000000300000008002004080042080d3480201000000060000000c0000000d2041202002002020000000c000000180000001000142020000000e9a40100800000040000c2040042440800000018000a10200000004000000000080080800401020000c2000032040400000010000000400000000000384080007080000021010000c204411008080084881000000030000000600210400000308080041100000000094c10480800840800000a1010008220200104408000000200040101
  | 6, 2 => 0x2088040400000012a062900d10812010010820200000010000000100000001a6900404000000090a42100000021020020820000000008004288080000004000000080010440800030810000000200000000000000128a4010000000004000000000000000c000000200000003a88804040001840000628808008010000000001452008040042880a04802010000000200038400000000200000001000000060041040000208808000000000000008411008000000000800c0101000000040020040400000009044020000000003501048028a40101000841010010820200008404000000180006101001002040000000c0000001d1480200
  | 6, 3 => 0x2002004000000002000c910300000002004044080000002001041010010020000000000008688100000001000000020000000c002088100000002000000060000000e902090100000003a81024000000000400408802148420200080200003044000003080000c9100a690040000008408000000000000003000000020000000c004008080000004000000000000000800000010000000400004200000000040000001000000040010a204000000068840901000000040000000600018404006208080000000001022020021040000000020010d1020000000800000012a062900a14842000000000000204404000000100000004
  | 6, 4 => 0x40032440c000000180000001a69004040031440288609000000000100210200000000100000001000c510100014200000000100086080d2041200000000080040040400010808008410200000006000000100000000a04802020010a2000000000e902090000000004000000080000000400000010000000300000006000000040064880800851020000c2000000000800628808000000000000006004204000000001d44802020021020200000000000000180000001a81024020000000c008408080000000000042015032480400648805108120000080200001044080000001800851000020020000000010008488200000000
  | 6, 5 => 0x200202000000129220100800021000001c20200000010000000200000003a8900400001004068a4010080012101000000000000000c00000010000000400000002000384080000000000061000000c20400204408004088000109102000000080000000800000010000000100000004000284000080080d40c1200000000014d20080692201000000000100000003481048080042080800801010000000944204800000000100000004001022020000000c0084882000c510300000000000000100000001800841000000420000000008006288180100100a21024020020040a9a2010020480202000000000000000c000000100000001
  | 6, 6 => 0x20880404001044040000001d4041200000042020000000800428810000000400000008002144040001080001001010000420400000008000000200040101a29004000000000c0040880800000010000420200000010008088100000001000000020000000c000108100000002a210240200304404000000251081201000000014c1048000000000d3440201001082020000000400000020001210000000000000000000000001000c5102000000020000001000840808000000100000000000000100080080800801010010820200424408000308080000000a290040400104400000000100000003a688040400414408008608080000004
  | 6, 7 => 0x60000000c0086881000000020000c200002044040000001800841000008220200000000000000221484200000000000021040400000008000000200102204002104080000000a1484202000822040020440000000010000000400004202000000100001080d3480202a21024014520080400000008000000100102202000000000000000d1081202000000040000000a8840900000000020000420400210402a020900800000040000c20200000010008208000000001000000080000000c0000001000c5101000142020000000c8220100000000040000000000008408000000180000003000000080000000c000000100000004
  | 6, 8 => 0x6003244050a421000008110200000002000084028840901000000040000000748104808000000080080100429084020000000c00000018010810100000009502048040003080514802010010a200000000128a40100800c510200000008003244000003081000000020010020200214404000000000000003000000080000000c0000001000000040018a20400000000000000200000001001822000001840000000020010010100000006000000129a40100000801000000000885210804000000054480202a81024000010440800000018000000100000000000000080001080800801010000c20200324400000000180084102
  | 6, 9 => 0x40040080800000040000000600314400000908090440201a8102402000000100080080800000020000000600028402a0409008010d102000000000000000aa24010080080101a488040085210808008088100000003000000060000000000420810000000100000004000000128a40100001001010008220000000000000000200000001a290040400018404000108000000004000000084110080000000018008510100000008001004040020080d1081201a818240000210404002088080000003000042020000000c0000000d404120000192200001004000000000000000000000000800200404000000080000001
  | 6, 10 => 0x100202000000100020080001001010000000800000006a2401010001210000080202004004040062881d14802020000000800200404006088080000002a21024040000000c004008010440200a68804000000000c0040880a14842020000c2040000000800000020008510100182202000000000000000000061020000000800000012922010080000000429084020000001000000018000000300200202001004000062880000000000000c2040010440000420808010c101001022020021040400000000010c101000242020041440882201010010110200000004000000100000000800000040000000600400404004288100000001
  | 6, 11 => 0x42020021040800000008000e1010000000800018404822010080000002002102020000000c8220100d40c920100000004000284040080881510812010000000800000000002008100000002000000000000000c00428800000000100182204002144000000001800000040000000000314408000000200000004000000080000001000000025348020000182200000000029a20100000c1100208804000000000d0a42100000000040000c2040004840000000010010410000000004000000000005080000000020018a2040000000400000010000000300000008000000100042080214842000000000800000010000000080000003
  | 6, 12 => 0x8020000200406a2401010010c101001082020000840400000000000000200000000004104010a421000000000400000000003044090a42101000000000010220544304804006008000100101000000060002840aa2201010000000400000008002104048220100000801010018820041100804000000180080101208804040000000000000025304120100000007481048000000000000000020018a20000028404004008080000003a2900404852108040086881000c910000000000000000010240100a148420100024205502048080000001800000020000000400000008008088100000001a290040400434408000708000000003
  | 6, 13 => 0x750304800006088051480200000000060000000400000008000000300000000000000100003081000000030010a202000184010a4210100000003001002020000840000820800000000300182202000000100000000000000020000000200100404000108000081102000822020000000c0000000a14842020000000800400404004008080100101001082020040040000090810000a1000010a20400000008000908000000003000822000000000c000000200040100000000054d2008080000001801001000000000000000010000000100040102000000060000000000000018008110100000000000184029a401000010c101
  | 6, 14 => 0x100000000800851000000000000404408004288080000000000000060000000400000020000000300000002000000080005080801051020002420400038408000000180000003000000054d200808000000200006100a8900404000000040000001d348020100108200000000000001081214842010000000800000010000508080000001000000000000000c000000080000002001822054810480400000010000e1010010a2020000000c000000200000002
  | 7, 0 => 0x1922020021040400428808000e100000000000000000800000008008410100000006000184000000000800811000000000400000010000000100000003000000020000000c000000080000000000000060021440800628810000000400000004000000000080881000c1101001022040000000c0000000000000040008220400000004000000080000000001022020021040000030800000000300004204000000000000001800c110200000008004044080086881001041010018a202000184040005081000c5101000000040004840400000020000000200000000000000080005081000021020000c2040000000800000000000a102
  | 7, 1 => 0xc204002044040003081001091020000000000304404004088080085101000802000031440000050810010810000100200001004080000000800801000018a202000000040003080000c9100000000020001840000000008000000100000000000000000086881000c5102000000080000000c0042080000000000000c202002104080000000000021020000000200018404000000080000000001022000000000400628800000000400000002004204000000002000000030000000200204404000000080002102001922040000000800000020000000200000000000000000000002000000010020a20400000004000000100000004
  | 7, 2 => 0x20001840800000010000000400108204001044000001080000121020018a204001044000000002000000030000420000000004000108100000000000042000004840000000000000000300000004002104040000001800811000000000400204408000000080081100001822000000000c000000180108101000000020000000000000008010810100000000004344080000001800411020000420000210408008008080002100000000040000000800050808008010200080202000000000000000000c1102000000040040040000000020000000000024200000000040003080000000020000000600000004000000000006100
  | 7, 3 => 0xc2000000000000000000000e1020000000600000008000000100006102000000020000000c000000080105102000000080000000800000010000000200000008000000080020081000000040000000200000004000508080081101000000000030440400000010004010100000000000000000000001800000010000000400304404000000080104100000000060000000800000018010410000000004000000000000000800000030000000600000010000908080012101000000040000000c0000002000021000001c200001044080062880000000020020a20400000008000000000002102000000000000000000000008000a102
  | 7, 4 => 0x802020000000c0001080800000030000000000414408000000100000000000000020010440800848810000a1010018220400000010000108000000004000000040000840800010808000000200000006000384000005080000000000002420400000010000000180000001000000020000000000050800000210000000002000000080001081000811020010a20400000010000000000000004001002000000000400000000000000300100202004044080000000001001000010a2000032440400000020000e1010010a2000001840400000018000000000100200000000040060881001081010008020000304400000308100000001
  | 7, 5 => 0x6000000040000000000000000000000400028404000108000000000000000040020040400010810000000200192200000000040000000000021010008020400000010004288000085102000042040001840000608800000610000004202000000040000000000841020000c2000000000c000000000000000000000020000000000000010000610100000004000000000042080000000040001c204002104000000001000401000000c20400000008000000000000002000802040000000c00000010000e1010000c2020004840800000010000a10000000000004004040000002000000000020020200000008002008080000003
  | 7, 6 => 0x4000000040000001000841000000000000000004004288000000003000042000021040400000000000210200000006002144000007081000000000000000800304400000108000104100000000000000840800000000008510200000002000084040000000000021010000000200214404008088100012100001082040010040800000008001210000000002000084040000000800021010000c200000384080020081000000020000c204000000080020880000000010010a2040000000000000010000210100000000000000000062880000c510200004202000384040000002000000000000c20200038404000308080002100
  | 7, 7 => 0x42880000851020020020000210400000000180100100001822000000000c0000001001011020021a2040000000000000008008410200000002000000040000001000851010000000000210404004288080000003000000040000000c00000008000000100000000000484080005081000811010000000800000010000000080000001000000020000000000000018000e100
  | 8, 0 => 0x100000002000000000000000000000008000000200000000000000080000000800000010000000000000000000000100000001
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
  | 3 => 8
  | 4 => 91
  | 5 => 451
  | 6 => 710
  | 7 => 294
  | 8 => 19
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 3
  | 5 => 465
  | 6 => 943
  | 7 => 487
  | 8 => 14
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 7), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 7), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 7), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 6), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 370, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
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
private theorem tagChecked_360 : ∀ i, 360 ≤ i → i < 370 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 10 360 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 370 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split (range_split tagChecked_36 tagChecked_48) (range_split tagChecked_60 tagChecked_72))) (range_split (range_split (range_split tagChecked_84 tagChecked_96) (range_split tagChecked_108 tagChecked_120)) (range_split (range_split tagChecked_132 tagChecked_144) (range_split tagChecked_156 tagChecked_168)))) (range_split (range_split (range_split (range_split tagChecked_180 tagChecked_192) (range_split tagChecked_204 tagChecked_216)) (range_split (range_split tagChecked_228 tagChecked_240) (range_split tagChecked_252 tagChecked_264))) (range_split (range_split (range_split tagChecked_276 tagChecked_288) (range_split tagChecked_300 tagChecked_312)) (range_split (range_split tagChecked_324 tagChecked_336) (range_split tagChecked_348 tagChecked_360)))))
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_84 : ∀ i, 84 ≤ i → i < 91 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 7 84 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 91 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36)) (range_split (range_split z4_48 z4_60) (range_split z4_72 z4_84)))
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
private theorem z5_444 : ∀ i, 444 ≤ i → i < 451 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 7 444 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 451 → dat.check 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 (range_split z5_84 z5_96)))) (range_split (range_split (range_split z5_108 z5_120) (range_split z5_132 (range_split z5_144 z5_156))) (range_split (range_split z5_168 z5_180) (range_split z5_192 (range_split z5_204 z5_216))))) (range_split (range_split (range_split (range_split z5_228 z5_240) (range_split z5_252 z5_264)) (range_split (range_split z5_276 z5_288) (range_split z5_300 (range_split z5_312 z5_324)))) (range_split (range_split (range_split z5_336 z5_348) (range_split z5_360 (range_split z5_372 z5_384))) (range_split (range_split z5_396 z5_408) (range_split z5_420 (range_split z5_432 z5_444))))))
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
private theorem z6_708 : ∀ i, 708 ≤ i → i < 710 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 2 708 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 710 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split (range_split z6_36 z6_48) (range_split z6_60 z6_72))) (range_split (range_split (range_split z6_84 z6_96) (range_split z6_108 z6_120)) (range_split (range_split z6_132 z6_144) (range_split z6_156 z6_168)))) (range_split (range_split (range_split z6_180 (range_split z6_192 z6_204)) (range_split (range_split z6_216 z6_228) (range_split z6_240 z6_252))) (range_split (range_split (range_split z6_264 z6_276) (range_split z6_288 z6_300)) (range_split (range_split z6_312 z6_324) (range_split z6_336 z6_348))))) (range_split (range_split (range_split (range_split z6_360 (range_split z6_372 z6_384)) (range_split (range_split z6_396 z6_408) (range_split z6_420 z6_432))) (range_split (range_split (range_split z6_444 z6_456) (range_split z6_468 z6_480)) (range_split (range_split z6_492 z6_504) (range_split z6_516 z6_528)))) (range_split (range_split (range_split z6_540 (range_split z6_552 z6_564)) (range_split (range_split z6_576 z6_588) (range_split z6_600 z6_612))) (range_split (range_split (range_split z6_624 z6_636) (range_split z6_648 z6_660)) (range_split (range_split z6_672 z6_684) (range_split z6_696 z6_708))))))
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
private theorem z7_288 : ∀ i, 288 ≤ i → i < 294 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 6 288 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 294 → dat.check 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split z7_36 (range_split z7_48 z7_60))) (range_split (range_split z7_72 (range_split z7_84 z7_96)) (range_split z7_108 (range_split z7_120 z7_132)))) (range_split (range_split (range_split z7_144 (range_split z7_156 z7_168)) (range_split z7_180 (range_split z7_192 z7_204))) (range_split (range_split z7_216 (range_split z7_228 z7_240)) (range_split (range_split z7_252 z7_264) (range_split z7_276 z7_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_12 : ∀ i, 12 ≤ i → i < 19 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 7 12 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 19 → dat.check 8 i = true := (range_split z8_0 z8_12)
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
end Restriction11
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeae8eae8eae8a8a8eae8aaa8e8e8a8a8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338958311018522360492699998064329424640, 33, 41)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (312248728422332111631409885988619069608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [6, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [14, 1]⟩, ⟨.or, [15, 2]⟩, ⟨.and, [16, 11]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115006

theorem PEqualNP.Outside.L_meta_115006 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312248728422332111631409885988619069608 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312248728422332111631409885988619069608 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312248728422332111631409885988619069608 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312248728422332111631409885988619069608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115006.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [14, 1]⟩, ⟨.or, [15, 2]⟩, ⟨.and, [16, 11]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
