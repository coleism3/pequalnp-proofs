import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115273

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
def dom : Nat := 0xf0f0
def goal : Nat := 0xe080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (5, 7), (5, 13), (6, 7), (6, 14), (12, 13), (12, 14), (4, 7), (4, 13), (4, 14), (5, 15), (6, 15), (12, 15),
  (4, 15)]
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
def dom : Nat := 0xf0f0000000000000f0f0
def goal : Nat := 0xe0c0000000000000e080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1137795174466405143674880, 6, 70)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xffff
def goal : Nat := 0xe888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def essential : List (Nat × Nat × Nat) := [(61680, 9, 13)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xff000000
def goal : Nat := 0xe8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30), (24, 27), (24, 29), (24, 30), (25, 31), (26, 31), (28, 31),
  (24, 31)]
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
end Restriction3
namespace Restriction4
def dom : Nat := 0xff000000000000000000
def goal : Nat := 0xe8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction4
namespace Restriction5
def dom : Nat := 0xffff0000000000000000
def goal : Nat := 0xe8c80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def essential : List (Nat × Nat × Nat) := [(1204203453131759529492480, 69, 77)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0xff00
def goal : Nat := 0xe800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xffff000000000000ffff
def goal : Nat := 0xe8c8000000000000e888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 3), (2, 3), (5, 7), (5, 13), (6, 7), (6, 14), (6, 70), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13),
  (12, 14), (65, 67), (66, 67), (66, 70), (68, 70), (69, 71), (69, 77), (73, 75), (73, 77), (74, 75), (74, 78), (76, 77),
  (76, 78), (0, 3), (0, 7), (0, 11), (0, 13), (0, 14), (0, 67), (0, 70), (0, 71), (0, 75), (0, 77), (0, 78),
  (1, 79), (2, 79), (5, 79), (6, 79), (9, 79), (10, 79), (12, 79), (65, 79), (66, 79), (68, 79), (69, 79), (73, 79),
  (74, 79), (76, 79), (0, 79)]
def dictW : Nat → Nat
  | 0 => 0xeeee000000000000eeeeee00000000000000ee00e0e0000000000000e0e0cccc000000000000ccccaaaa000000000000aaaa888800000000000088885555000000000000555533330000000000003333
  | 1 => 0xffff0000000000000000ff00000000000000ff00f0f0000000000000f0f0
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
  | 4, 0 => 0xa86435a95435a98725
  | 5, 0 => 0xa9843060a984150a98305a984326a984316a987436
  | 6, 0 => 0xa98435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xe9619bd3
  | 4, 0 => 0x2d0d713e1b3b208b077a018e
  | 5, 0 => 0xeb9a564fbab0fdfaa7fcc06e8df7975251c29f6739538646
  | 6, 0 => 0xe521e4bc
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xe521e4bcdb5aa342d9e847f26c4e705d6b3ad5da52ba26ce3f32a30e
  | 5, 0 => 0xf31a97dff14fd64ae521e4bce2075c7cd4659084c883a56bc2dfb4e9bcbe6e52a65fd86b9c5c0b5293d95a15939872ad924f8f478e30b795886715847ca91709771649c3722568ae515fb8934adfad23453cbfe130f078cd2c4e8cf82445057423142fb61e1d84cc108e15cd0559566b02e43f480262c210
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x6c6
  | 5, 0 => 0x3341df414c10648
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
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 5), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 80, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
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
end Restriction7
namespace Restriction8
def dom : Nat := 0xffff0000ffff
def goal : Nat := 0xe8c80000e888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction7.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0xffffffff
def goal : Nat := 0xe8c8e888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction7.lower
end Restriction9
namespace Restriction10
def dom : Nat := 0xf0f00000f0f00000f0f00000f0f0
def goal : Nat := 0xe0c00000e0c00000e0c00000e080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4886793063879824343034704439541760, 6, 38)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xf0f0f0f0f0f0f0f0
def goal : Nat := 0xe0c0e0c0e0c0e080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction11
namespace Restriction12
def dom : Nat := 0xff000000ff000000
def goal : Nat := 0xea000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18374686479671623680, 25, 57)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xff00ff00ff00ff00
def goal : Nat := 0xea00e800e800e800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18374686483949813760, 41, 57)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction12.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xffff0000ffff0000
def goal : Nat := 0xeac80000e8c80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18374686483949813760, 21, 29)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction12.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeac8e8c800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction14.lower
end Restriction15
namespace Restriction16
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeac8e8c8e8c8e888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (1, 3), (2, 3), (5, 7), (5, 13), (6, 7), (6, 14), (6, 22), (6, 38), (9, 11), (9, 13), (10, 11), (10, 14),
  (12, 13), (12, 14), (17, 19), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (25, 27), (25, 29), (25, 57), (26, 27),
  (26, 30), (28, 29), (28, 30), (33, 35), (34, 35), (34, 38), (36, 38), (37, 39), (37, 45), (41, 43), (41, 45), (41, 57),
  (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 57), (50, 51), (50, 54), (52, 54), (53, 55), (53, 61), (56, 57),
  (58, 59), (58, 62), (60, 61), (60, 62), (0, 3), (0, 7), (0, 11), (0, 13), (0, 14), (0, 19), (0, 22), (0, 23),
  (0, 27), (0, 29), (0, 30), (0, 35), (0, 38), (0, 39), (0, 43), (0, 45), (0, 46), (0, 51), (0, 54), (0, 55),
  (0, 57), (0, 59), (0, 61), (0, 62), (1, 63), (2, 63), (5, 63), (6, 63), (9, 63), (10, 63), (12, 63), (17, 63),
  (18, 63), (20, 63), (21, 63), (25, 63), (26, 63), (28, 63), (33, 63), (34, 63), (36, 63), (37, 63), (41, 63), (42, 63),
  (44, 63), (49, 63), (50, 63), (52, 63), (53, 63), (56, 63), (58, 63), (60, 63), (0, 63)]
def dictW : Nat → Nat
  | 0 => 0x33303330333033300ff00ff55ff55ff00ff00ff33ff33ff00ff00ff0fff0fff00ff00ff00ffffff00ff00ff00ff00ff0000ffff0000ffff00000000ffffffff
  | 1 => 0xf0f0f0f3f3f3f3f0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0ccc0ccc0ccc0ccc0aaa0aaa0aaa0aaa05ff05ff05ff05ff055505550555055503ff03ff03ff03ff
  | 2 => 0xfff0fff0fff0fff0fff0fff000000000fff00000fff00000ff00ff00ff00ff00f5f0f5f0f5f0f5f0f3f0f3f0f3f0f3f0f0f0fff0f0f0fff0f0f0f0f5f5f5f5f
  | 3 => 0x1515151515151515131313131313131311ff11ff11ff11ff11551155115511551133113311331133111111111111111111001100110011001010101010101010
  | 4 => 0x30003000300030002aaa2aaa2aaa2aaa2a2a2a2a2a2a2a2a22aa22aa22aa22aa2222222222222222220022002200220020202020202020201f1f1f1f1f1f1f1f
  | 5 => 0x333033303330333033223322332233223300330077007700330033003300ff003300330033003300323232323232323230f030f030f030f03030303030303030
  | 6 => 0x333333333f3f3f3f3333333333ff33ff333333333333ffff33333333333333333333333333330000333333333300330033333030333330303333222233332222
  | 7 => 0x373737373737373733ff33ff33ff33ff33ff33ff0000000033ff000033ff000033cc33cc33cc33cc3377337733773377333f333f333f333f3333333377777777
  | 8 => 0x44cc44cc44cc44cc4444444444444444440044004400440040404040404040403fff3fff3fff3fff3f3f3f3f3f3f3f3f3f003f003f003f003c3c3c3c3c3c3c3c
  | 9 => 0x55445544554455445500550055005500545454545454545450f050f050f050f0505050505050505050005000500050004ccc4ccc4ccc4ccc4c4c4c4c4c4c4c4c
  | 10 => 0x5555555555ff55ff555555555555ffff555555555555555555555555555500005555555544444444555555005555550055555050555550505550555055505550
  | 11 => 0x5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5577557755775577555f555f555f555f5555777755557777555555555f5f5f5f
  | 12 => 0x70f070f070f070f0707070707070707066666666666666665fff5fff5fff5fff5f5f5f5f5f5f5f5f5f5f5f5f000000005f5f00005f5f00005f005f005f005f00
  | 13 => 0x80008000800080007f7f7f7f7f7f7f7f7f007f007f007f0077ff77ff77ff77ff7777777777777777777777770000000077770000777700007700770077007700
  | 14 => 0x88aa88aa88aa88aa8888888888888888888888888888000088888888880088008888808088888080888088808880888088008800880088008080808080808080
  | 15 => 0xa080a080a080a080a000a000a000a00099999999999999998f8f8f8f8f8f8f8f8c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a88ff88ff88ff88ff88cc88cc88cc88cc
  | 16 => 0xa888a888a888a888a800a800a800a800a0ffa0ffa0ffa0ffa0f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000a0a0a0a0a000a000a0a0a0a080808080
  | 17 => 0xaa88aa88aa88aa88aa88aa88a888a888aa00aa00aa00aa00aa00aa00aa000000aa00aa00a000a000aa00a000aa00a000aa008800aa008800a8a8a8a8a8a8a8a8
  | 18 => 0xaaaaaaaaaaaa0000aaaaaaaaaa00aa00aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa00000000aaaa8888aaaa8888aaaa0000aaaa0000aaa0aaa0aaa0aaa0
  | 19 => 0xafffafffafffafffafafafafafafafafaf0faf0faf0faf0faf00af00af00af00aaffaaffaaffaaffaaffaaff00000000aaff0000aaff0000aaaaaaaaaaaaaaaa
  | 20 => 0xbbffbbffbbffbbffbbbbbbbbbbbbbbbbbbaabbaabbaabbaabb33bb33bb33bb33bb00bb00bb00bb00babababababababab3b3b3b3b3b3b3b3b0b0b0b0b0b0b0b0
  | 21 => 0xc0f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000c0c0c000c0c0c000c0c08080c0c08080c080c080c080c080c000c000c000c000bfbfbfbfbfbfbfbf
  | 22 => 0xcc00cc00cc000000cc00cc00c000c000cc00cc0088008800cc00c000cc00c000c8c8c8c8c8c8c8c8c888c888c888c888c800c800c800c800c0ffc0ffc0ffc0ff
  | 23 => 0xcccccccc88888888cccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc00cc00cc00cc00
  | 24 => 0xcfcfcfcfcfcfcfcfcfcfcfcf00000000cfcf0000cfcf0000cf0fcf0fcf0fcf0fcf00cf00cf00cf00ccffccffccffccffcccccccccccccccccccccccccccc0000
  | 25 => 0xddddddddddddddddddccddccddccddccdd55dd55dd55dd55dd00dd00dd00dd00dcdcdcdcdcdcdcdcd5d5d5d5d5d5d5d5d0d0d0d0d0d0d0d0cfffcfffcfffcfff
  | 26 => 0xe0f0e0f0e0f0e0f0e0e0e0e0e0e0e0e0e0e0e0e0e0c0e0c0e0c0e0c0e0c0e0c0e0a0e0a0e0a0e0a0e000e000e000e000dfdfdfdfdfdfdfdfddffddffddffddff
  | 27 => 0xeaeaeaea00000000eaea0000eaea0000eac0eac0eac0eac0eaaaeaaaeaaaeaaaea88ea88ea88ea88ea00ea00ea00ea00e8e8e8e8e8e8e8e8e8c8e8c8e8c8e8c8
  | 28 => 0xee00ea00ee00ea00ecececececececececcceccceccceccceca0eca0eca0eca0ec00ec00ec00ec00eaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaaeaeaeaeaeaaaeaaa
  | 29 => 0xeecceecc00000000eecce000eecce000eecc0000eecc0000eeaaeeaaeeaaeeaaee88ee88ee88ee88ee00ee00ee00ee00ee00ee00ec00ec00ee00ee00e000e000
  | 30 => 0xeeeeeeaaeeeeeeaaeeeeeaeaeeeeeaeaeeee8888eeee8888eeee0000eeee0000eeeceeeceeeceeeceeeaeeeaeeeaeeeaeee0eee0eee0eee0eecceecceecceecc
  | 31 => 0xeeeeeeeeee00ee00eeeeeeeeececececeeeeeeeeeaeaeaeaeeeeeeeee0e0e0e0eeeeeeeee000e000eeeeeeee88888888eeeeeeee00000000eeeeeecceeeeeecc
  | 32 => 0xefefefefefefefefef00ef00ef00ef00eeffeeffeeffeeffeeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeeeaaaaeeeeeeeeeeee0000eeeeeeeeeecceecc
  | 33 => 0xf0c0f0c0f0c0f0c0f0c0f0c0e0c0e0c0f0a0f0a0f0a0f0a0f050f050f050f050f000f000f000f000f000f000f0000000f000f000c000c000f000f000a000a000
  | 34 => 0xf0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f000000000f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0e0f0e0f0e0f0e0
  | 35 => 0xf333f333f333f333f300f300f300f300f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0e0e0e0e0
  | 36 => 0xfa00ea00fa00ea00f8f8f8f8f8f8f8f8f8f0f8f0f8f0f8f0f8c8f8c8f8c8f8c8f888f888f888f888f5f5f5f5f5f5f5f5f555f555f555f555f3f3f3f3f3f3f3f3
  | 37 => 0xfafa0000fafa0000faf8faf8faf8faf8faf0faf0faf0faf0faeafaeafaeafaeafac8fac8fac8fac8faaafaaafaaafaaafa88fa88fa88fa88fa00fa00fa00fa00
  | 38 => 0xfafafafafafa0000fafafafafaaafaaafafafafaeaeaeaeafafafafac8c8c8c8fafafafac800c800fafafaaafafafaaafafafa00fafafa00fafac8c8fafac8c8
  | 39 => 0xfcfca8a8fcfca8a8fcf0fcf0fcf0fcf0fcecfcecfcecfcecfcccfcccfcccfcccfca8fca8fca8fca8fc00fc00fc00fc00fafafafafafafafafafafafafafaaaaa
  | 40 => 0xfe00fe00fe00fe00fcfcfcfcfcfcfcfcfcfcfcfcfcfcccccfcfcfcfcfcfc0000fcfcfcfca8a8a8a8fcfcfcccfcfcfcccfcfcfc00fcfcfc00fcfcececfcfcecec
  | 41 => 0xff00cc00ff00cc00ff00aa00ff00aa00fefefefefefefefefefe0000fefe0000fef0fef0fef0fef0feeefeeefeeefeeefeccfeccfeccfeccfeaafeaafeaafeaa
  | 42 => 0xff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000000000ff00f000ff00f000ff00f000f000f000ff00ee00ff00ee00ff00e000ff00e000
  | 43 => 0xff88ff88f080f080ff80ff80ff80ff80ff55ff55ff55ff55ff33ff33ff33ff33ff11ff11ff11ff11ff0fff0fff0fff0fff00ff00ff00ff00ff00ff00ff000000
  | 44 => 0xffaaffaafaaafaaaffaaffaaf0a0f0a0ffaafaaaffaafaaaffaaeeaaffaaeeaaffaacc88ffaacc88ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff88ff88f888f888
  | 45 => 0xffccaa88ffccaa88ffcca080ffcca080ffc8ffc8ffc8ffc8ffc80000ffc80000ffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaaffaaffaaaaaaffaaffaaffaa0000
  | 46 => 0xffccffccffccccccffccffccffcc0000ffccffccff88ff88ffccffccfcccfcccffccffcceecceeccffccffcc00000000ffccfcccffccfcccffccf0c0ffccf0c0
  | 47 => 0xfff0fff0fff00000fff0ccc0fff0ccc0fff0aaa0fff0aaa0fff08880fff08880ffeeffeeffeeffeeffe0ffe0ffe0ffe0ffccffccffccffccffccffccffccff00
  | 48 => 0xffff5500ffff5500ffff3030ffff3030ffff1111ffff1111ffff0f0fffff0f0fffff00ffffff00ffffff0000ffff0000ffff000000000000fff0fff0fff0fff0
  | 49 => 0xffffa0a0ffffa0a0ffffa080ffffa080ffffa000ffffa000ffff8888ffff8888ffff8888f0f08080ffff8800ffff8800ffff8080ffff8080ffff5555ffff5555
  | 50 => 0xffffc800ffffc800ffffc0c0ffffc0c0ffffc000ffffc000ffffaaaaffffaaaaffffaaaaff00aa00ffffaaaacccc8888ffffaa88ffffaa88ffffa8a8ffffa8a8
  | 51 => 0xffffe0e0ffffe0e0ffffe000ffffe000ffffccccffffccccffffccccffff8888ffffccccf000c000ffffcccca0a08080ffffcc88ffffcc88ffffcc00ffffcc00
  | 52 => 0xfffff0f0ccccc0c0fffff0f0cc00c000fffff0f0aaaaa0a0fffff0c0fffff0c0fffff0a0fffff0a0fffff000fffff000ffffeeeeffffeeeeffffee00ffffee00
  | 53 => 0xffffff00cccccc00fffffc00fffffc00fffffa00fffffa00fffff0f0fffff0f0fffff0f0fffff000fffff0f0ffffa0a0fffff0f0ff00f000fffff0f0f0f0f0f0
  | 54 => 0xffffffff80808080ffffffff55005500ffffffff33333333ffffffff30303030ffffffff11111111ffffffff00000000ffffff00ffffff00ffffff00fffff000
  | 55 => 0xffffffffaaaaaaaaffffffffaa00aa00ffffffffa8a8a8a8ffffffffa0a0a0a0ffffffffa080a080ffffffffa000a000ffffffff88888888ffffffff88008800
  | 56 => 0xffffffffccccccccffffffffcccccc00ffffffffcc88cc88ffffffffcc00cc00ffffffffcc00c000ffffffffc8c8c8c8ffffffffc0c0c0c0ffffffffc000c000
  | 57 => 0xffffffffffff0000ffffffffff00ff00fffffffffc00fc00fffffffff0f0f0f0fffffffff0a0f0a0fffffffff000f000ffffffffeeeeeeeeffffffffe000e000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8f1e3ffffffff83f80fc07ffffc78f1e3ffffffc1fc07e03f03fe03f80fffffffe001fff0007fff0003fffffffff0000007ffffff
  | 1 => 0x9d3a74affffff87987e43f2186c78fdfbffffffc1fc07fe3ff3fe3c7dfbffffffe0fe03fcffe7ff1e3dfbfffffff07f01f9ffcfff
  | 2 => 0x93264a80000003187c43e2186dfaf5ebffffffcffcc7e63f33fed932655fffffe73860e30719e53e7cf9fffffff0ff0ff87fc3ff
  | 3 => 0xb367ffbffffff9c79f1fffff87d9b367fffffffce3cf8e7c7fffecd9b367fffffe71e7c73e39e06448912a00000030c3031818cf2
  | 4 => 0xb76edddffffff9cf9f3cf9e7f9dfbf7edffffffcffcffe7ff3c3ecdfb37ffffffe71e7ff3e39fff66cfbfbffffff38f3e3ff3fff3
  | 5 => 0xbf7efdfffffff9ff9ffcffe7ff9fbf0000000000ffcffe0000000fc03f000000007fe0003ff800078f1e3c0000003f03fc1fe0ffc
  | 6 => 0xdd9b362ffffffe79e0e7073806ea448903ffffff243011808c0014204080000001901800c0060008912240000000c10c046023000
  | 7 => 0xf6cd9b17ffffffce783bc1de016ad5ab47ffffff24f3939c9cc077e7cf9fffffff9ff83fc1fe1ffad1a34affffffc9cc07603b0f2
  | 8 => 0x93264a80000003187c43e2186801020400000000003801c00c0020408080000000c00300180019efdfbf3fffffff9ffe7ff3ff03
  | 9 => 0x408102000000060060030018000499325400000018c3e21f10c3424c992a0000000c61f10f8861a1264c950000000630f887c430d
  | 10 => 0x50a1428000000640670338198026ddbb540000031cf3f39f9cc353264c980000018e1838c1c61f89932644000000c70c1c60e300c
  | 11 => 0x5cb972a00000067867e33f19862cd9b35400000338f3e39f1cc3542870e00000019019c0fe07e00a142870000000c80ce06703f00
  | 12 => 0x5dbb740000000679e7e73f20002edda1400000033cf3f39c0cc017665d880000019e7838cfce018ba66e95000000cf30f8e7e430d
  | 13 => 0xddbbffbffffffe79e7e7ffff87eeddbf7fffffff3cf3f39ffcfff76eddffffffff9e79f9cfcffffbb76ed5ffffffcf3cfce7e730d
  | 14 => 0x52a54ad000000646671b38d9f96fdfbf7fffffff3ff3ff9ffcfff7efdfafffffff9ff9ffcffe61fbb77fffffffffcf3cfcfffffff
  | 15 => 0xffffffbfffffffffffffffff87efdfbf7fffffff3ff3ff9ffcffd7ef80000000019ff9ff0000000be02f80000000cff00067fc000
  | 16 => 0xffffffffffffffffffffffffffffffffdfffffffffffffffffc3dc3870e0000001f01fc0fe07e00ddbb766000000f7cf1f78fbc0e
  | 17 => 0x22448950000001861818c0c679112244a8000000c30c0c60633c881020400000006006003001800000000800000000000000000f0
  | 18 => 0x4489124000000608602301187820408100000003003001800c000891225400000061860630319e4448912a00000030c3031818cf2
  | 19 => 0x72c58b50000007c6781bc0de793860c180000003e03c01e00f0019b366d4000001e39e0ef0779e4993264c000000c70c1c60e30fc
  | 20 => 0x76cc8950000007ce7838c0c6793b60cd80000003e73c01e0ef001da26690000001f39808f0761e0e993268000000f90f047823cf0
  | 21 => 0xf6cdbf7fffffffce783bc7fe7ffb66cdffffffffe73c1de0effffdb366d5fffffff39e0ef0779e4ed9b300000000f9cf077838000
  | 22 => 0xffdfbf7ffffffffff8ffc7fe7ffbe7cfafffffffe7fc1fe0ff3cfdbfe6fffffffff39ffff077fffed9bbfbfffffff9cf077f3fff3
  | 23 => 0x45ab56c800000609e7273939f8fbf7efefffffffe7ff9ffcfffcfff7efdffffffffffe3ff1ff9fef3a74e5000000fe3f18f8c7c0d
  | 24 => 0xf7efdfdfffffffcfff3ff9fff9bbf70000000003e7ff9e0000001dc07700000001f3e000fe78000e1c3870000000f80fe07f03f00
  | 25 => 0x4c9932600000063860e307187e264c99300000031c3071838c3f0addbb7e0000006de7f73fb9fffffffffffffffffffffffffffff
  | 26 => 0xffffffffffffffffffffffffffbfff0000000003fffffe0000001fc07f00000001ffe000fff8000e1c3870000000f80fe07f03f00
  | 27 => 0x7fffffffffffffffffffffffffdc3870e0000001f01fc0fe07e01ffffffffffffffffffffffffff
  | 28 => 0x0
  | 29 => 0x91224280000003180c40620068000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 30 => 0x22448910000001861818c0c6010091224400000000c3821c10c063c78f1ffffffe0fe03f01f81fe040810a00000000c00300180f2
  | 31 => 0x35224481ffffff921808c04600166cd9b3ffffff38f3e39f1cf03
  | 32 => 0x81020200000003000c006000604081000000000180060030000020400000000000c0030000000010200000000000600180000000
  | 33 => 0x23c78f1ffffffe0fe03f01f81fe183060c00000007001c00e00fc
  | 34 => 0x200000000000000700000000000020000000000000001c0000000010000000000000000e00000102040400000006001800c000c
  | 35 => 0x20408000000000070038018000100000000000000380000000000810200000000001c00e0060000408000000000000e00700000
  | 36 => 0x93200000000003187c40000000480320000000018c0001f1000024019000000000c60000f880001060c140000000600f807c030c
  | 37 => 0x93264000000003187c43e20000499204000000018c3e21c00c0024c88080000000c61f1018001812640000000000630f88000000
  | 38 => 0x8f3e7cfffffff83f87fc3fe1ff879f00000000001fc3fe00000003c01f000000000fe0000ff80001264c950000000630f887c430d
  | 39 => 0xbf7efdfffffff9ff9ffcffe7ffddbb76dffffffcfbcfee7f73c3ecd9b367fffffe71e7c73e39e0660c18300000003803e01f00f00
  | 40 => 0x50a1428000000640670338198026ddbb540000031cf3f39f9cc3776eddabffffff9e79f9cfce61a9932644000000c70c1c60e300c
  | 41 => 0xdfbf7efffffffe7fe7ff3ff9ffeeddbb57ffffff3cf3f39f9cc3566cd9aa0000019c79f1cf8e61bbb76ed5ffffffcf3cfce7e730d
  | 42 => 0x1ffffff7fffffffffffffffff0f
  | 43 => 0xc1830600000003800e007007e0000002000000000000000003c00000000000000000000000000000000000000000000000000000
  | 44 => 0x40000000000000000078000000000000000000000000000000000000000000000000000011e3c78fffffff07f01f80fc0ff
  | 45 => 0x20408000000001801800c0000010200000000000c00c0000000008100000000000600600000000040010000000003000001800000
  | 46 => 0x22008800000001860000c0c000102040a0000000c00c0060033c08102040000000600600300180040810200000003003001800c00
  | 47 => 0x2244000000000186181800000011220000000000c30c0c000000089022400000006186003031800440110800000030c00018180f0
  | 48 => 0x3060c180000001c01f00f8078057af5ebffffffcdfcc7e63f33fc891225400000061860630319e4448910000000030c3031818000
  | 49 => 0xb366cddffffff9c79f1cf8e7f999b30000000000e3cf8e0000000cc0330000000071e0003e3800166cd9b3ffffff38f3e39f1cf03
  | 50 => 0x66cd9b500000078e783bc1de797b66cdabffffffe73c1de0ef3c91224490000001821808c0461e17efdfbfffffff3ff3ff9ffcfff
  | 51 => 0xf6cd9b57ffffffce783bc1de793962c5a8000003e33c0de06f3cbdb366d5fffffff39e0ef0779e4e183060000000f80f007803c00
  | 52 => 0x81020200000003000c0060006000000000000000000000000003dfbf7f7fffffff3ffcffe7ffe7ffbf7efffffffffff1ff8ffcff
  | 53 => 0xc1830600000003800e007007e0408103000000018006003003f020400100000000c003000001e0000000800000000000000000f0
  | 54 => 0x204080000000000700380180001020400000000003801c00c0020408180000000c003001801f8000000800000000000000000f0
  | 55 => 0x93200000000003187c40000000480320000000018c0001f1000000810300000000001c00e007e01264c950000000630f887c430d
  | 56 => 0x20408100000001801800c006000499327400000018c3e21f10ff424c992a0000000c61f10f8861a1264c950000000630f887c430d
  | 57 => 0x2020c080000001800700f80180152a54b8000000db0c6c63633f8891225400000061860630319e450a142400000036031818c0c0c
  | 58 => 0x2060c180000001801f00f80780103060c0000000c00f807c03c0081820400000006007c0300180040c00000000003003e00000000
  | 59 => 0x22640000000001861f1800000011006400000000c300007c6000088032000000006180003e3000052e5cb50000003633f89fc4f0d
  | 60 => 0x2a74e9f0000001b61fd8fec7ff14b972f4000000d8cfe27f13ff4a1c38780000006c07f03f81ff844c993a00000030c3e31f18ff2
  | 61 => 0x2b72eda8000001b79fc4fee78695997674000000dbc3e27f70ff4ac03b000000006de0003fb80005601d8000000036f0001fdc000
  | 62 => 0x2b760000000001b79fdc00000015bb0000000000dbcfee0000000add80000000006de7f7000000056c9dba00000036f3e31fdcff2
  | 63 => 0x2b76c180000001b79fdcf8078015bb54b8000000dbcfee63633f8add993a0000006de7f70f887fa56ec40c00000036f3fb80c00fc
  | 64 => 0x2b76ed50000001b79fdcfee67915bb7654000000dbcfee7f70c34addbb000000006de7f73fb800056ed93a00000036f3fb9f18ff2
  | 65 => 0xbb76edfffffff9f79fdcfee7ff983060c0000000e00f807c03c02bdfbf7ffffffe6fe7ff3ff9ffe56eddbf00000036f3fb9fdcfff
  | 66 => 0x40810200000006006003001800204080000000030030018000001020000000000180180000000008100000000000c00c000000000
  | 67 => 0x408102400000060060030018782040002000000300300000003c122448880000018c1830c1860188912248000000c10c0460230f0
  | 68 => 0x4c1130600000063800c307007e260098200000031c000183803c13044c080000018e0030c1c0018912244c000000c60c1860c30fc
  | 69 => 0x4c9800400000063860e0000078264c10100000031c3070030003132600000000018e183800000009902640000000c70c0060e3000
  | 70 => 0x4c9932600000063860e307187e264c98000000031c3071838000132640800000018e1838c006000993040c000000c70c1c00c00fc
  | 71 => 0xddbb76affffffe79e7e73f3986a850a1400000032033819c0cc037264c99ffffff9e1838c1c61f99f3e7cfffffffc7fc1fe0ff0ff
  | 72 => 0x408102000000060060030018007f6eddbbffffffff3c7de3ef3fbdb366d5fffffff39e0ef0779e5bb76eddffffffcf3cfce7e73fd
  | 73 => 0x40214080000006000703380180264c99300000031c3071838c3f13264c980000018e1838c1c61f88102048000000c00c0060030f0
  | 74 => 0x40a142c00000060067033819f824d9b35400000318f3e39f1cc3502850a00000018019c0ce066008142850000000c00ce06703300
  | 75 => 0x4d0174000000063980033f2000265cb9700000031c33f19f8cff132e5cb80000018e19f8cfc67f89366cdd000000c63cf8e7c73fd
  | 76 => 0x4dba000000000639e7e400000026d9bb540000031cf3e39f9cc353685da00000018e79c0cfce6009a02e88000000c7300067e40f0
  | 77 => 0x4dbb740000000639e7e73f200026ddb3540000031cf3f39f1cc3536e993a0000018e79f90f887fa9b74008000000c73cfc80000f0
  | 78 => 0x68d1a320000007b078c3c61e063060c180000003c03c01e00f00136eddba0000018e79f9cfce7fa9b76e95000000c73cfce7e430d
  | 79 => 0x6e11b820000007be00c3c7c006366cd9b0000003dc3c71e38f3f1ab56adc000001ed9e36f1b79fcc58b16a000000f0cf03781bcf2
  | 80 => 0x6edc2020000007be78f80600063762dda8000003df3c0de3ef3c9bb06ec0000001ef9e00f1f7800dcab72e000000f7c31b78f8cfe
  | 81 => 0x60e1c380000007807f03f81f80376eddb8000003df3c7de3ef3f9bb76e54000001ef9e3ef1f19e4ddbb700000000f7cf1f78f8000
  | 82 => 0x6cf9f3e0000007b87fe3ff1ffe35fbf7fc000003dbffefff7fffd8b972f4000001e19fc6fe37fe4d3e7cf5000000f63ff8ffc7f0d
  | 83 => 0x7041c100000007c01803f806003810e040000003e00381fc00c01bfffffe000001efffffffffffede03f80000000f7f0007ffc000
  | 84 => 0x7081c200000007c06003f8180038408100000003e03001800c001c187060000001f007c0fe01e00e003800000000f800007f00000
  | 85 => 0x70e10200000007c07f0300180038704080000003e03f806003001c381020000001f01fc00e00600e1c0000000000f80fe00000000
  | 86 => 0xf4e9d387ffffffc87f23f91f8079f3e7cfffffffe3ff8ffc7fc0dc3870e0000001f01fc0fe07e00e1c3800000000f80fe07f00000
  | 87 => 0x70e10200000007c07f030018003870e1c0000003e03f81fc0fc03dbb76f5fffffff39fcefe77fe5fbf7ef5ffffffff3ffcffe7f0d
  | 88 => 0x7941e500000007f19803fe26003c78f1d0000003f83fe1ff0fc31c3870e0000001f01fc0fe07e00e1c2040000000f80fe06003000
  | 89 => 0x79f366a8000007f1ffc73e3986bcf99110000003f8ffe3830c031e6cf9aa000001fc79f1ff8e61af2e7cb5000000fe33f8ffc4f0d
  | 90 => 0x70e1c3c0000007c07f03f81ff83cf9f3d4000003f8ffe3ff1fc35e7cf92a000001fc7ff1ff8861af3e7c80000000fe3ff8ffc4000
  | 91 => 0x7221c880000007c60703f8c1803900e400000003e30001fc60001c3870f0000001f01fc0fe07fe0e003800000000f800007f00000
  | 92 => 0x72e4c9d0000007c67f18f8c7f939720000000003e33f8c0000001cb172d4000001f19e06fe379e4e503948000000f8cc007f1b0f0
  | 93 => 0x72e5c950000007c67f1bf8c6793972e400000003e33f8dfc60001cb970e0000001f19fc6fe07e00e5cb16a000000f8cfe3781bcf2
  | 94 => 0x7bf7eff8000007f7ffdffeffffbc78f1f0000003f83fe1ff0fff1cb972f4000001f19fc6fe37fe4e5cb970000000f8cfe37f1bf00
  | 95 => 0x7cf9f000000007f87fe3ff00003e20f8a0000003fc0c01ff833c1f0c7c28000001fe01f0ffc0618f803e00000000ff00007fe0000
  | 96 => 0xff1ffc7fffffffff80ffffe07fbf80fe00000003ffc001fff0001fc00000000001ffe0000000000f9f3e7c000000ff0ffc7fe3ffc
  | 97 => 0x7fc1ff00000007fff803fffe003fccff10000003fff071fffc033fe27f81fffffffff808fffe001fecffb3fffffffff3e3fffcf03
  | 98 => 0x7f013000000007ff80030700003f80fe00000003ffc001fff0001fc07f00000001ffe000fff8001ff9bfeaffffffffff077fffcf2
  | 99 => 0x7f11fc20000007ff80c3ffe0063f80fe00000003ffc001fff0001fc07f00000001ffe000fff8000fe03f80000000fff0007ffc000
  | 100 => 0x7f33c080000007ff87c7f801803f994400000003ffc3e26060001fc87f20000001ffe1c0fff8600fe23f84000000fff0187ffc00c
  | 101 => 0x7f01fc00000007ff8003ffe0003f80fe20000003ffc001fff03c1fc07f00000001ffe000fff8000fe67f95000000fff0f8fffc30d
  | 102 => 0x7f450000000007ff981b0000003fa21000000003ffcc0c0300001fd07f40000001ffe600fff9800fe83fa0000000fff3007ffcc00
  | 103 => 0x7f11fc60000007ff80c3ffe07e3f80fe00000003ffc001fff0001fd17f54000001ffe606fff99e4fe8bf80000000fff3037ffc000
  | 104 => 0x7f91fe20000007ffe0c3fff8063fc0ff00000003fff001fffc001fddff7e000001ffe7f7fff9ffefec3fb0000000fff3e07ffcf00
  | 105 => 0x7f988840000007ffe0e0c0c0783fcc4000000003fff0706000001fe61908000001fff8380f88018ff03fc8000000fffc007fff0f0
  | 106 => 0x7f99fe00000007ffe0e3fff8003fccfe10000003fff071fff0031fe67080000001fff838fe06000ff3264c000000fffc1c60e30fc
  | 107 => 0x7fe08900000007ffff00c0c6003fe0ff80000003fffc01ffff001fe87fa0000001fff9c0fffe600ff33fcc000000fffc1c7fff0fc
  | 108 => 0xffff1207ffffffffffff0118003fff0000000003fffffe0000001ff87fe0000001ffffc0ffffe00ffc3fc0000000ffffe07fff000
  | 109 => 0x7ffe0000000007fffffc0000003fffc180000003ffffffe00f003fffddabffffffffffffcfce61afffe644000000ffffffe0e300c
  | 110 => 0x7ffe0000000007fffffc0000003fff0000000003fffffe0000001fff8000000001ffffff0000000fffc000000000ffffff8000000
  | 111 => 0x7ffe64a8000007fffffc3e2186bfff2040000003fffffe1c00c01fff8808000001ffffff0180018fffc404000000ffffff80c000c
  | 112 => 0x7ffe8000000007fffffcc000003fff0020000003fffffe00003c1fff8010000001ffffff00001e0fffc000000000ffffff8000000
  | 113 => 0x7ffe8950000007fffffcc0c6793fff4480000003fffffe6063001fffa040000001ffffff3001800fffd020000000ffffff9800c00
  | 114 => 0x7fff2220000007ffffff0618063fff8100000003ffffff800c001fffbb7e000001ffffff3fb9ffefffc000000000ffffff8000000
  | 115 => 0x7ffffc00000007ffffffffe0003fffe1c0000003fffffffc0fc01fffe0c0000001fffffff007800fffe64c000000ffffffe0e30fc
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x71c7f81e807c03ffff8000000038e38c0f403e01f035c000000003f03e001eff0007f7e00000000007ff0000007bfff7f
  | 1 => 0x8000004104002000000000000038f3cc0f403f41fa3dc00000001c75d607a01f45fa5be00000000e39e703d00f897c5d7
  | 2 => 0x1d34d38d38d4c6a628b8000000038e38c0f403e01f035c000000008208003000c006018000000001e38e30bf08f847c0d7
  | 3 => 0x1925968c38d0d7c6b8580000000c924fc61c686343fcfc000000064924a30e3431a18a0600000002e79e713d12f897c5d7
  | 4 => 0x1b2cb28cf8d3c69e2e180000000c9249461c686343140c000000064f24e30e35f1a18b2e0000000324d751871a1dd3ed63
  | 5 => 0x1f3cf38df8d7c6be2eb80000000f9e0006fc6be100020000000007c03c037e1001af808000000003c71c61ba1ae0d705d4
  | 6 => 0x0
  | 7 => 0x400000208200100000000000001c71c607a01f00f81ae000000004104001800600300c0
  | 8 => 0x2841042612681340904000000014208213093409a0482000000008104108808a0450241000000003249251871a18d0c503
  | 9 => 0x204104220228114090400000001ebaebd79d7e6bf35c7c0000000e5965ab8ebe35f1ae1600000005aaaab4e74d9a6cd21f
  | 10 => 0x2841042612681340904000000014208213093409a0482000000009965948f08bc45e25b800000004082084404502281208
  | 11 => 0x2841042612681340904000000014208213093409a048200000000a10c309849a0ed07450000000050821c4c24d02683f28
  | 12 => 0x2841002612681340000000000014208213093409a048200000000a104109849a04d0241000000005082084c24d02681208
  | 13 => 0x284196a6126817c6b8580000001420bad3093409bf497c0000000a1043e9849a04d07e7e00000005082084c24d02681208
  | 14 => 0x2f5d75a7fa6fd37e96f800000015249213693589ac4b200000000a5145298e9a34d1a41600000005086584c24d076b3a68
  | 15 => 0x2841042612681340904000000017aebad3fd37e9bf4b7c0000000bd70009fe9bf080010000000005e02e04ff08026fc040
  | 16 => 0x3f7df7affaffd7febef80000001cb2cb571d7c6be35c2c0000000e18618b84be05f02e10000000062cb2d545571ab8d70b
  | 17 => 0x479e79d1ed07e83f47b8000000214514286281940ca3800000001020821401400a0050400000000851450a18a0650328e0
  | 18 => 0x428a2850c503281947000000002041042802801400a08000000015efbef67b65fb2fdbee0000000a75d75b1db27d93ede3
  | 19 => 0x428a2850c503281947000000002041042802801400a08000000010a28a143140ca0651c000000008d34d2a38a0e50728f4
  | 20 => 0x428a2850c50328194700000000214114286280140ca18000000010a28a143140ca0651c00000000851450a18a0650328e0
  | 21 => 0x428a79d0c503283f47b8000000214517e86281940cfffc00000010a28a143140ca0651c00000000851440a18a0650300c0
  | 22 => 0x428a2850c5032819470000000021c71c687681f40fa38c00000010b28b1431caca0675d00000000851575a18a06593ede3
  | 23 => 0x5baebadcfdd3ee9f6f180000002545142a6aa1950ca38000000011e79e747b41fa0fd1ee00000008b2cb3a25a09d04e837
  | 24 => 0x5baebadcfdd3ee9f6f180000002dd6002e7ee9e100020000000016c0ac173e100ba780800000000b14514b82ba05d02d20
  | 25 => 0x66db6d73c72f3979d7e00000003165963963959caceba00000001ab2cb1db5daced675d00000000bf7df7bbfbafdd7edf7
  | 26 => 0x6acb2c76d76b3b59d7400000003564003b6bb5810002000000001a80c81db4100ed600800000000d18618ec2ed07683a28
  | 27 => 0xfffffff800000000000000000000000003df7df7f7ffdffefffac0000001e38e39f85fe0ff07e500000000dfbefbeffedff6ffaff
  | 28 => 0xfffffff9510d109280404a600a7ffffffca186184804a02501453ffffffe4082082002401200a01fffffff0820820200080040014
  | 29 => 0xfffffff9534d3892894c4a628bfffffffca9a69c4944a6253145fffffffe54d34024a2531298001fffffff2a69041251298900500
  | 30 => 0xfffffff9534d3892894c4a628bfffffffce9a69c69c6a6353145fffffffe5cf3ce27a25f12f8baffffffff2e79e713d12f897c5d7
  | 31 => 0xfffffffa4514523022c116090e7ffffffd0208211011408a04823ffffffe54d34e24a2531298a2ffffffff3a69a71a71a98d4c517
  | 32 => 0xfffffffa4514523022c116090e7ffffffd228a011811608b00003ffffffe9144108c08b04502411fffffff48a0824604580040014
  | 33 => 0xfffffffb575d7ab2abcd5e6b8ffffffffd830c315015c0ae05c23ffffffe9d75d68fa8bf45fa5bffffffff4cb2ca47845e22f12dc
  | 34 => 0xfffffffb861042e12f813409047ffffffdc20c21709340be04823ffffffee08608b843405f00a01fffffff6aebaf565579abcd71f
  | 35 => 0xfffffffbd75d7af3afcd7e6b8ffffffffdebaebd79d7e6bf35c7fffffffee18618b84be05f02e11fffffff70c3005c25f02f80000
  | 36 => 0xfffffffbd74002f3afcc2000007ffffffde9ae9d79c6a6bf3145fffffffef40740bce1005f98001fffffff78e38e5e25f82fc171c
  | 37 => 0xfffffffbd75d02f3afcd7e60007ffffffdebac3179d7e6be05c23ffffffef5d514bcebf34d82439fffffff7ae9a75e75f98d4c517
  | 38 => 0xfffffffbf7df7affaffd7febeffffffffdfbe0017fd7fe1000203ffffffefc07c0bfe1005ff8081fffffff7aebaf5e75f9afcd71f
  | 39 => 0xfffffffbf7df7affaffd7febeffffffffdebaebd79d7e6bf35c7fffffffee5965ab8ebe35f1ae17fffffff70c30c5c25f02f81708
  | 40 => 0xfffffffb861862e12f817c0b847ffffffdebaebd79d7e6bf35c7fffffffeb145149c49b04d82439fffffff48a28a46045822c121c
  | 41 => 0xfffffffbf7df7affaffd7febeffffffffdebaebd79d7e6bf35c7fffffffef5d75ebcebf35f9ae3ffffffff70c30c5c25f02f81708
  | 42 => 0xfffffffc6126151c004283802a7ffffffe24924a882821410a0d3fffffff020821401400a005041fffffff7aebaf5e75f9afcd71f
  | 43 => 0xfffffffc69a6951c507283947a7ffffffe34d34a8e283941ca3d3fffffff1a698147141ca0e0181fffffff8d04d0a38a005072860
  | 44 => 0xfffffffd7befbd9ed97ecbf6fbfffffffeadb6dec96ca7653b4dffffffff428a29601640b205a41fffffff8f3cf3a3da0fd07e8f7
  | 45 => 0xfffffffd0a2805805902c800007ffffffe851042c02c81400a083fffffff4282096016401200a01fffffffa10510b00a005902820
  | 46 => 0xfffffffd736f3d9e894ecbe2abfffffffeb5d75ace2cb965cb7d3fffffff56db6f64b653b29da6ffffffffa14514b00b205902d20
  | 47 => 0xfffffffd7bcd3d9ed97c4a62cbfffffffebde002cf6cbe0000203fffffff5e8be967b640b2fdac1fffffffaf35f2b3da0e597e8f4
  | 48 => 0xfffffffd8a28a5c15d02e816907ffffffebdf7decf6cbf65fb7dffffffff5efbef67b65fb2fdbeffffffffaf7de0b3db2fd97c0c0
  | 49 => 0xfffffffdfbefbddfdd7eebf6fbfffffffefde002efeebe1000203fffffff7c0bc177e100baf8081fffffffb34d35b87ba1dd0ed23
  | 50 => 0xfffffffd7befbd9ed97ecbf6fbfffffffe34d34a8e283941ca3d3fffffff1a69a547141ca0e51e9fffffffbf7df7bbfbafdd7edf7
  | 51 => 0xfffffffd7befbd9ed97ecbf6fbfffffffebdf7decf6cbf65fb7dffffffff4aaaa963164cb265bc1fffffffa14514b00b205902d20
  | 52 => 0xfffffffe4d34d73072c3961d1e7fffffff061863903941ca0e8a3fffffff7efbef77f75fbafdbeffffffffaf7df7b3db2fd97edf7
  | 53 => 0xfffffffe6db6d73c72f3979d7e7fffffff36db6b9e3979cbcebf3fffffff9b6db5cf1cbce5e75f9fffffffcdb6dae78e5e72f3afc
  | 54 => 0xffffffffdf7dfff3ffcffe7f9fffffffffc71c73f0bfc1fe0fca3fffffffdfffffefbefff7ffffffffffffeffffff7df7ffbfffff
  | 55 => 0xffffffffffc007fffffc2000407ffffffff81f83ffc201fff0103ffffffffbefbdff5ffcffe7ff9ffffffffbefbffe7ff9ffcff3f
  | 56 => 0xffffffff0e38e7a07b83dc1f947fffffffffffffffffffffffffffffffffffffdffffffffffafbffffffffffffbfffffffffcffbf
  | 57 => 0xffffffff8e38e7e17f83fc1f947fffffffbfffffdf7dffefffffffffffffdfffffefbefff7ffffffffffffe9e79ef60f787bc3f3c
  | 58 => 0xffffffffdf7dfff3ffcffe7f9fffffffffc71c73f0bfc1fe0fca3fffffffe38e39f85fe0ff07e51ffffffff1c618fc2ff07683a28
  | 59 => 0xffffffffffc007fffffc2000407ffffffffe1fe3fffb41fffe9a3ffffffffc0fc1ffe100fff8081ffffffffbefbffe7ff9ffcff3f
  | 60 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbefbdff5ffcffe7ff9ffffffffffffffffffffffffff
  | 61 => 0xffffffffff7fffffffcfffffbffffffffffffffffffffffffffffffffffffcdfcfffe353fff8aafffffffffe07e0fff0807ffc040
  | 62 => 0xfffffffffff0c7ffffffb41d547fffffffffe69ffffffe353165fffffffffff001ffffff0800101ffffffffffffffffffffffffff
  | 63 => 0xfffffffffff8e7fffffffc1fd47ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffedafffffff6f3afc
  | 64 => 0xffffffffffffbffffffffff6fbffffffffffffbffffffffff5f7ffffffffffffc1fffffffff8181ffffffffffffffffffffffffff
  | 65 => 0xffffffffffffffffffffffffffffffffffc71c73f0bfc1fe0fca3ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 66 => 0xfffffffe0c30c7207283941d147fffffff061803903941ca00003fffffff830821c81ca0a005041fffffffc18208e40e502281208
  | 67 => 0xfffffffe6db6d73c72f3979d7e7fffffff36db6b9e3979cbcebf3fffffff934d35cc1cb0e587479fffffffc59658e58e5672b3ae8
  | 68 => 0xfffffffe6db6d73c72f3979d7e7fffffff34db4b9e2839cbca3d3fffffff994d95cf08b0e5e24b9fffffffcdb6dae78e5e72f3afc
  | 69 => 0xfffffffe6da6973c72f283947a7fffffff36ca2b9e39788b04a73fffffff9b6001cf1cbc0000101fffffffcd86d8e78e5072f3a68
  | 70 => 0xfffffffe6db6d73c72f3979d7e7fffffff36db039e3979cbc0303fffffff9b6c31cf1cbce507551fffffffcdb6dae78e5e72f3afc
  | 71 => 0xfffffffe8c30c7617683b41d147fffffff461863b0bb41da0e8a3fffffff9b6db5cf1cbce5e75f9fffffffcfbefbe7de5ff2ffaff
  | 72 => 0xffffffff5f7dffb2fbcfde7f9fffffffff36db6b9e3979cbcebf3fffffff8b2cb1cb1cace5675d1fffffffddb6daefaede76f3afc
  | 73 => 0xffffffff8e38e7e17f83fc1f947fffffffbfffffdf7dffefffffffffffffdbefbdef1efcf7e7ff9fffffffeffffff7df7ffbfffff
  | 74 => 0xffffffffffffffffffffffffffffffffffefbefff9ffe7ff3fcffffffffff7df7ffcfff3ff9fe7fffffffff1c71cfc2ff07f83f28
  | 75 => 0xfffffffff03f07ff8403ffe0207ffffffffffffffffffffffffffffffffffbefbdff5ffcffe7ff9ffffffffffffffffffffffffff
  | 76 => 0xffffffffffe8a7fffffee816d07fffffffffbfffffffe7ffffdfffffffffff8ff9ffffe0ffffed1fffffffff7ff7fffbaffffedf7
  | 77 => 0xffffffffffff07ffffffffe0607ffffffffffeffffffffff3feffffffffffffffffffffffffffffffffffffffdf7ffffffdd7edf7
  | 78 => 0xffffffff5f7dffb2fbcfde7f9fffffffff871c73d03dc1ee0fca3fffffffffffffffffffffffffffffffffffffeffffffffffd7df
  | 79 => 0xffffffff777f7fbeabcfdfebafffffffffb7df7bde3df9efcfff3fffffffdfffffefbefff7ffffffffffffeffffff7df7ffbfffff
  | 80 => 0xffffffff7fdd7fbefbfd5e6bcfffffffffbfffffdf7dffefffffffffffffdf8ff9efbee0f7ffed1fffffffeffffff7df7ffbfffff
  | 81 => 0xffffffff8e38e7e17f83fc1f947fffffffbfffffdf7dffefffffffffffffdfffefefbefff7fdbeffffffffefffe0f7df7ffbfc0c0
  | 82 => 0xffffffffefbef7fd7ff3ff9ffe7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbefbffe7ff9ffcff3f
  | 83 => 0xffffffff8a38a7e15d03fc16907fffffffc31c33f097c1fe05c23ffffffffffffffffffffffffffffffffffe07e0fff0807ffc040
  | 84 => 0xffffffff8c38c7e17683fc1d147fffffffc61863f0bb41da0e8a3fffffffe38e39f85fe0ff07e51ffffffff18718fc2ed07f83a28
  | 85 => 0xffffffff8e30c7e17f83b41d147fffffffc71453f0bfc1740b483fffffffe38619f85fe05f02e11ffffffff1c000fc2ff00400000
  | 86 => 0xffffffff8e38e7e17f83fc1f947fffffffcf3cf7f1ffc7fe3fcaffffffffe38e39f85fe0ff07e51ffffffff1c700fc2ff07f80000
  | 87 => 0xffffffffdf74d7f3ffcfb61d1e7fffffffe79e7bf8bfe1ff0fcf3fffffffebaeb9fb5fecff67fd1ffffffff1c71cfc2ff07f83f28
  | 88 => 0xffffffffdb7dbff3dd4ffe769bffffffffe79e7bf8bfe1ff0fcf3ffffffff7df7ffcfff3ff9fe7fffffffffbefbffe7ff9ffcff3f
  | 89 => 0xffffffffdf7dfff3ffcffe7f9fffffffffefba6bf9ffe7db0e8f3ffffffff7df7ffcfff3ff9fe7fffffffffbefbffe7ff9ffcff3f
  | 90 => 0xffffffffefbef7fd7ff3ff9ffe7fffffffefbefff9ffe7ff3fcffffffffff7df5ffcfff3ff9ae3fffffffffbefa0fe7ff9ffcc000
  | 91 => 0xfffffffff77f7fffafcfffebaffffffffffa9fabffd361fff4973ffffffffffffffffffffffffffffffffffe07e0fff0807ffc040
  | 92 => 0xffffffffffffffffffffffffffffffffffffe003fffffe1000203fffffffffffffffffffffffffffffffffffb7fafffede7fffafc
  | 93 => 0xffffffffffffbffffffffff6fbffffffffffff83fffffffff0303fffffffffff7fffffffff9ff7fffffffffffffffffffffffffff
  | 94 => 0xfffffffffffffffffffffffffffffffffff7df7bfebff9ffcfff3ffffffffffffffffffffffffffffffffffffffcfffffffffffe8
  | 95 => 0xffffffffefbe07fd7ff3ff80607ffffffff5df5bfeaeb9ffcb7d3ffffffff9cf9dff4bf0ffe2eb9ffffffffc67c6ffa1a87ff0554
  | 96 => 0xfffffffff1ff1fff847fffe06bfffffffff81f83ffc201fff0103ffffffffc0001ffe1000800001ffffffffdf7deffaffe7ff3ffc
  | 97 => 0xfffffffff83f87ffd403fff4307ffffffffa1fa3ffd341fff4923ffffffffc0fc1ffe100fff8081ffffffffe4fe5fff1a1fffc543
  | 98 => 0xfffffffff37617ff8d4fb7802a7ffffffff91f93ffc681fff1503ffffffffc4fc5ffe110fff80a9fffffffff17f0fffa867ffe8e0
  | 99 => 0xfffffffff53f57ffa6c3ffe92e7ffffffffa9fabffd361fff4973ffffffffd0fd1ffe9a0fffa491ffffffffe6fe7fff1a9fffc557
  | 100 => 0xfffffffff77867ffafcffc0b847ffffffffbb79fffd7e775f155fffffffffddfdfffebf3fffaebfffffffffeefeffff5f9fffd75f
  | 101 => 0xfffffffffa3fa7ffdd03fff6b07ffffffffcdfcbffea39fffa3d3ffffffffe0fe1fff500fffd0c1ffffffffeefeffff5f9fffd75f
  | 102 => 0xfffffffffbf087ffdd7fb414507ffffffffdea0bffeebe9b00253ffffffffedfeffff753fffdaeffffffffff47f4fffba07ffed60
  | 103 => 0xfffffffffdbfd7fff6f3fffd7e7ffffffffe1fe3fffb41fffe9a3ffffffffeffeffff75ffffdbeffffffffff7fe7fffbaffffc5d7
  | 104 => 0xfffffffffd3fd7fff6c3fffd3e7ffffffffe1fe3fffb41fffe9a3fffffffffffffffffffffffffffffffffffc7fcfffff07ffff68
  | 105 => 0xfffffffffdaf97fff6f2ebf47a7ffffffffed443fffb79740a283fffffffff6755fffdbc5f9a539fffffffffb7fafffede7fffafc
  | 106 => 0xfffffffffdbfc7fff6f3fffd747ffffffffedfabfffb79fff4b73fffffffff6e31fffdbcff07551fffffffffb6dafffede76f3afc
  | 107 => 0xfffffffffe2fa7ffff82ebf6b07fffffffff1ff3ffffc1ffffda3fffffffff8ff9ffffe0ffffed1fffffffffb7fafffede7fffafc
  | 108 => 0xffffffffffc007fffffc2000407fffffffffe003fffffe1000203fffffffff8ff9ffffe0ffffed1fffffffffc7f8fffff07fffa68
  | 109 => 0xffffffffffc417fffffc22004a7ffffffffff043ffffff500a283ffffffffff411ffffff4d02511ffffffffffa08ffffffa681288
  | 110 => 0xffffffffffd457fffffd36094e7fffffffffe823fffffe9a04a23ffffffffff34fffffff1a98b2fffffffffff904ffffff8d00580
  | 111 => 0xffffffffffdd7ffffffd7e6bcfffffffffffec33fffffebe05e23ffffffffff75fffffff5f9af3fffffffffffa8affffffa6c129c
  | 112 => 0xffffffffffe887fffffee814507ffffffffff7dfffffff75fb7dfffffffffff9a5ffffffa8e51e9ffffffffffc10ffffffd4028a0
  | 113 => 0xffffffffffefbffffffeebf6fbfffffffffff7d3ffffff75fb783ffffffffffb6fffffffba9db6fffffffffffd14ffffffdd02da0
  | 114 => 0xfffffffffff4d7ffffffb61d5e7ffffffffff863ffffffda0eaa3ffffffffffffffffffffffffffffffffffffe18fffffff683aa8
  | 115 => 0xffffffffffff07ffffffffe0607ffffffffffc73fffffffe0fea3ffffffffffe39ffffffff07f51ffffffffffedafffffff6f3afc
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x549c2c13
  | 3, 0 => 0xd4565c2c14d9609d6d94d960a76dd4d960a56e44c1585f2d94d960a46dd4d960a46f14
  | 4, 0 => 0x8dbe5e8ea3b2f13311b60a3d7055977b50ecbb9c15864d045e260a36f03b2ecb04da572217658286acd1abb2c142d668f5c156630f93b2ecb050f751d9705598abf0ecbb2c1359708f5d9609a8b847aecb05629cb9576582b0c9a08bb2c1565ba885d960a20ea3b2ecb051b6db05705597d358ecbb2acb7966835c156686ae49aecab2d65da4576582b0c9608bb2c65664cf05e560a36f03b2ecab31159a45705548cacd30b82acbe566835d960ac346712ecb055e9cb997656c85acd30bb2accbdac765
  | 4, 1 => 0xd960a16f13b2ecb055991b89795a2acacd30bb2c15864cf05d9565bcd63b2ee704ea6b1d976582b0c99c4bb2c160278dc5c1565f2d63b2e0ab2d65f2517057285acd30bb2c14ed5c8d5dce0a4cea60aecb056a933c17658275358ecbcad146d828f5d9609d4d43b2ecab2de57221705599a2f906bb28dbb982985d960ad525782ecb053a5723d76582a3b58ecbb2c1369ac765d960ac339732e0ab2f9572217056193411f2bb2c146de0b25c1585f2d63b2ecb052b5c20d76582b5d19b8bb2c13a95c885
  | 4, 2 => 0xd960a46ae46ae06b31b70b0576582acb6130bb2c160254e55d960a36dd5caecb05238dbc16b2f97a358ecbb2c15e67cdc5d960a4d0475aecb055e9341176582bcce5c8bb2c13adac765d960a16dd3b2f13311b782617658facce5cabb9acbd1ac765d9609acb946aecb052675b0576582c048e08b82acbe5b2765d9609a8b946aecb055ea33897798facb8982b81bfc2d82985d9609d4d93b2ecb05286b1d976582b5519babbcc7d6566985c13e5d4d63b2ecab34c6b1d976582b0c11b2bb2c1585b2985
  | 4, 3 => 0x36582752cd06bb2c15e64cec5d960ab2e243aecb04da59a0d76582bcc95d8bb2c15aa5ae55
  | 5, 0 => 0xdb61eb31b60a61b6582acc6dba766dce0ac31b60a3db6582acab930406d960a36f05ea61b6582acc99e0986d956637047a9d9b65829cc2d828f6d960ab31b60899b6582a3c6e08766dee42b31b60a61b65828dba9b8c16d960aad0f60a61b6582acc6dca986cde0ab31b60a61b65828dc1982986d960a26ea60a61b6582af49982986d960a4f1b60a61b65988db05708f6d9626c31b60a61b6582adc6e08766d960a6d1b60a35b6582acc6dca8f6dce32b32660a61b7382acc9966986d960ab2e2419d9b658fbcc6d70986d960a36ea60a49b6582acbc1a8766dce0ab2c14c199b7382bcc6d70986
  | 5, 1 => 0xd960ab31d821d9b798facce582836d9656b31b6e305b7982acb5982986d960ad74654a61b6595bcc6d70986d963eb31b821d9b7982acce5ccc16d960a16f160a61b8998bcc6d70986e568a36c14c235b6582a7c6d828f6d960ad51b781d9b65a28db051a766d9662b2d660a61b7382acc6e08766d960ad51b72a35b6585acc6e08766d960ab3466e2b9b658fb0c6d82986c1565829835199b6582acacd30286e76cb051b781d9b658eacc3d82986dce0ac31b60a61b65828dbb1828d6d960ab31b4c125b9595acc6d82986e560a551b60a35b65829cc35828d6d9632b33960a0db6589acc6e08766
  | 5, 2 => 0xd965e511b60a61b6582acbe5ac766d960aa90b59a61b65829435982986e263eb31b60a61b658294c6d82986d9632b32657261b6582acb995c986d960ab346711c1b6582acc3982986d960a531b60a3db6582a9c6e08766c13e5d4d660a61b6582accf1ac986d960aff0b60a61b6582b2c6d828d6d968aab1b60a61b65988dbc182986d960ab33560a0db7782acc6d828f6d958637047a1d9b73828dba982766d960aaed660a61b6582b246d828d6dc662b31b60a61b6d82aec6d82986d960ac34657261b055989be582986d960ab30b711d9b6582acb5582986d960ab2d65fa61b65828dc11d4766
  | 5, 3 => 0xd960ac31b781d9b8982a9c6d82986d9662b31b6e305b6582acced5c986e0656b31b60a61b8982acd195c986d960ab2b348a0db65828dba9ca986d960ac35993411b6582af4e582836d965eb31b59a61b65828dba582986d960ab31b801d9b65828db695c766d960ac31b711d9b656eacc6d82986d9632b2d660a61b6582acb5966986e060ab34657261b6582acc6dc4b96006cb051b609717658facc6dca986e2e0a36c15ca35b95828db05308f6006cb056193411789828dba982986d9632c31b821d9b9baeacc6d82986e260a36f05c261b6582acd35ac766e5662b31b60a61b6582bcc6dd4766
  | 5, 4 => 0xe5632b31b60a61b051b783bd70986d960ab33c8db71b65a2accf15c986de636b31b60a61b658facc6d828f6e1e0aa71b60a61b6582acc9a08706d960aa2d660a61b6582acb955c986d960ab2d957261b7382acc6d828f6d960a36ea571d9ab31b60a607a3c6d9565dad460a61b6582b14e5827e6dd60ab33960a0db65828db051e4e6d960adb1b58a61b7182acc9582986d960ac326821d9b73828dc11d4766c146df2ea609d9b6582acb8982836dc632b31b60a61b8995acc6d82986d960b010b6e305b6582acacd307e6d960af31b72261b65828db6982986d960ab30459a0db055999c6d82986
  | 5, 5 => 0xd960ab2e659a61b6582acd19c4766d960aa71b60a3db6582afc6d82986d960b013c54a61b658285b7582986d960af3255c261b6582acc6cec656d9609c4da60a0db6582acd195c8f6d963ed51b60a35b6582acc6dfc766d960ab31b6e2cdb6582acc6dc0c16dce0ad51b60a35b6582bcc6db8c16d967ab2d660a61b65828dbc170986d960b010b821d9b65988db05302b6dc60ab32660a61b658facb995c986d960a511b6e305b65828dba9828f6d9609829834199b65828dbc1708f6dd68ab31b60a61b8b99acc6d82986d960ab3466ea61b6598acc6e08766d9637010b60a61b658cacc99828d6
  | 5, 6 => 0xd960ab31b711d9b6582acc9608766d960a36e860a61b6582c042dca986d966236ec60a35b6582bcc9970986acbe5e8d660a61b658facb8982836d960ac32560a61b6582adc7582986dce26b31b60a61b6582b55195c8d6d960ac31b59a61b658285b055c8f6d960ab310821d9b6582acd095c986d960a511b821d9b65828dc10ec686e260a9d1b60a61b89828db05308f6d960ab32460a61b65829546d828d6e2662b31b60a61b6585adc6d82986c146e08f9751d9b8182c042d82986d960ab2ae49a21b658facacd30836d960a36e760a61b6582accb9827f6d960af31b59261b658295c2d82986
  | 5, 7 => 0xd960af31b761c5b65a2acb5982986d960ab33d57261801b2cc46d828f5e260a36c1469d9b95a2acce582986dce0ac31b60a35b658f8dba982986d360ab31b60a61b6582acb6566986d960a370b781d9b6589acd195c986d960ac32660a61b73828dba982986e260a511b60a61b6582acc6de0766d961636ea60a61b65828dbad82766d960ac32660a3db6582a33695c986d9616b31d60a61b6582acc6dc2c16d960ab31b60a39b6582acca9acc16dce3eb31b60a61b6785acc6d82986c156636f0779d9b65828db05302d6d960a911b60a35b65828dba982886d960ac31b71305b6582acc6208766
  | 5, 8 => 0xdbe26b31b60a61801b2c13a9ac765d960ac2d64c1d9b6582af46dcc986d960ab2d65ca61b6582acb5926766c2d6636f960a61b65829d46d828f6d968a36f060a61b91828dba982986d960a4cea609d9b738cb0c6d82986d960a8cea57261b6582b0c9a37046d960a36e26d1d9b6582acc3e08766c151e36f960a61b65829546de0c16dcd6637047a1d9b6582a8c6e08766dce0aa71b60a61b65828dc11728d6e260ab32560a61b7382acd195c986c156e36f960a61b657cacc6d82986e2632b31b60a61b8982acc6d66986d960ab30f73261b6582b0c9a08c16d960a3aea60a61b6582acc9a08766
  | 5, 9 => 0xd960ab31b59a3db6582acce5827f6d960ab30f72a61b758dacc6d82986dce0ac32660a61b65828dbc172986dce0ab31b781d9b6f8facc6d82986d960a36c159235b65828db0530686e5e8eb31b60a61b658285ab91a766d960a511b60a3db6582b0c9a08986d960b00d260a61b95a2acc6d82986d960ab31459a61b6582bcce570836d960ab339731c1b65828dc11d6766d960ab3238dc11b6582acc6dfa766d960ab2ea6b1d9b05598ebe582986d960ac3046b1d9b798facce582986dce0ab31b711d9b65597137982836d960abd1b821d9b651b6f36982986e260ab32660a61b738cacc6e08766
  | 5, 10 => 0xd960ac31b821c5b65a2acc6e08766acc6ddeed60a61b6582b146dca986d960ab31b7e1d9b6582acc99828f6d960ab32d72a61b6582b046d82986de63eb31b60a61b65829dc6d828d6d960a36b84c0edb6582b5495828d6d960ab31b799d9b7382c042d82986d960ad51b59a35ab31b60a6932986d960a36b957235b65828db71828d6d960a4d04751d9b6582ba46d70986d960a96d260a6180182acbe5ac765d960a36f0751d9b6582b0ce582836d960ab2b346a0db6582acc6dc4bb6dce0ab326821d9b6582acc115c886d968ab31b6e305ab31b823e5e8766d960af31b71a61b6582acce5ac766
  | 5, 11 => 0xdc60af31b5c261b65828dbad828f6dce0ab32560a61b6582acce5cc766d960a20ea60a61b6589acc6dc4c16d960ad71b6e305b738cacc6d82986d960ab32a8db95b7382acc6d66986d960af33e54a61b65829e46dd4986d960ab33972a0d801b2c156530405d960ab2d44c1d9b65598db89bc766d960ac32657261b055993411f2766d960ad52660a35b73829446d82986dce0a36c14c1a1ab31b6331582986d960ab2c14197db8982acce582836d960ab2dc6b305b6582acb8966836d960af2d65c261b7582acc6dca986d960a36da59a61b65a28db05302b6dc62ab31b60a61b6582acb5982926
  | 5, 12 => 0xcd60ab31b60a61b8998bcc6d82986acc6d829831185b6582accb1827f6dce0ab32660a61b6582acce582876d960ab2e260a21ab31b6fb7982986d9672eb1b60a61b7182b0c6d82986d960ab2d760a61b65828db05528f6e568ab2c157261b6582accf15c986d963eb31b71305b6589acc9982986c156636fb60a61b6582acc11ac766dce0ab31b71305b6986acc6d82986c146d8298351a1b65a2acc6dca986d960aa0d660a61b65828dba966986e568aa71b60a61b6582acc8d5c986d960a36eb60a61b6582bcc6dd8766d960ad51b6d305b6582b0b5982986d960af30b59a61b6582acb5930766
  | 5, 13 => 0xd963ebd1b60a61b658bacc6d82986d960ac2c14c199b798facb055c986d960acf1b60a2db65828dbb1828f6dce0ab2d64c1d9b7382af46d82986d968a370b60a3db6582acc6de0886d960ab2e56b261b6582accf9b8c16e060ad71b60a61b65828dba9ac766d960a1eea60a61b6589af46d82986d960ac32660a35801b2d146d828f5dd60ad51b60a35b6582acb95a8986d963eb30f60a61b6582b1c6d828d6d960af31b6e2e1b6582acce5c8c16d960a4cea60a61b6582abc6d828e6dce0ab30f60a61b7382acc9a08c16c156620f960a61b6582acc9166986d9609d4d6609d9b7182acc6e08766
  | 5, 14 => 0xd960ab2ae46a21b6582accf166986d960a36c146971b6582acc99e07668dbe5e8ea60a61b6582acb59828f6d960ac31b821d9b65829446dd8c16d960ab31171305b6582af5195c986d960ab2d460a61b6582bcce95c986d960afd0b60a61b05598dbe5ac766d960ac31b73261b6582823a9ac766d960ab326711d9b6589acce582836d960ab2d460a3db05518dbe582986d960ae71b5c261b6582acc6de4766e568b010b60a61b6582acc4566986d9609d4d64c1d9b6582acd015c986d960ab3466a261b6582acc10ec666dce0ab3046b1d9b05597cb5982766d960ac32659a61b6582a9c3d82986
  | 5, 15 => 0xd960ab33969b05b6582adb5982986d960ab32676305b6582a4c6d62986d960ab32c60a0db65829742d828f6d968a36ea60a61b6582acb0530676d960a37045c23db6582acc11b2766d960ab31b789d9b6582b546de0716d960ae31b5a261b6582accc182836d960a16c14c051b65a2acc2d66986c156608f96b1d9b6582acc6e08876d960a931b5c261b6582acb6530766d960ad4d660a35b658facce5827e6d960a551b75305b95a2bcc6d82986006cb04c14c05176582acc95d8c16d960a72ea60a0db05597cb5930766d960ab31b762cdb6582b5351828d6acc6d8298351a5b65828dbc1728d6
  | 5, 16 => 0xd960ad51b6eb05b6582acb591a766d960ab30f59a61b65829d46de0986acc6d82980b055b6582bcc6d62986d960b012a609f9b6582acc3566986dee0ab2ae4c221b65827535982986d960af4d260a61b89988db05308d6d960ab2d4469d9b6582accad82836d960a510f60a61b65827535182986d9609e0d45c261b6582acc6db8c16d960ab2c14c199b6582accf1c4986d9616b2d660a61b65829330530686d960adb0b59a61b6582bdc6dd4766d960a36c14c0b1b6582acb895c886d960ab33f57261b6582a3b5982986d960a16b34c235b65826d35982986d960ab31b821f5b7182b546d828d6
  | 5, 17 => 0xd960ab2e26b1d9b6582af46dc4c16d960ab2d960a61b65828dba982766d960a36f05c1d9b6582acab930876d960a36ea60a99b6582acc95e0986d960ad52d609f9b958facc6d82986d960a36dc6d305b658291c6d828d6d960a36b85723db65829546d828f6d960ab30d71305b6582acce5ca986d960a36c14c1b5b6582acb599e986d960ab31b822c9b65828db6982766d960a571b5c261b6582c048d82986d960a36eb60a35b6582acc6dcc8f6
  | 6, 0 => 0x6cb05599cb04c6db2c156636c14c225f6582acc6da8c14c3ecb31598db05308d7e3ecb051b7530530fb2c15e636c154a61f7fb2c156672c141becb0570acc6d82987d960ab31b60a601efb2c156636d060a61f8982bcc6d82b84c3ecb05598dbf182987d960ab31b60a60e0fb2d0e0a36ea60a61f6598acc6dd8c14c3ecb057eacc6d82987e060ab31b85b0530fb2c154e36c14c0d1c01b2cc46d829846b6cb055987b055c987e3ecb1f598db0530fb2c156636f360a61f6582acc6dd4c13b3ecb05618dc1182767d960ab31b60a6052fb2c15668cae4c0d1f6582b554e36c14c3ecb05599546e08c17d960ab31b60a60e8fb2c1566370960a61f6582acc3582ae4c3ecb05599cb05307e7
  | 6, 1 => 0xe26b305598db0530fb2c1566370b72a61f6582abc6d829845becb05598db051e837d960a36c15c2611efc7d960ab34657261f99b2c156636c147becb05598db0558987d960ab31b6b30530fb2cc56636c15c261f7382acc6d829838b8037382b0c6d82986d960af3599cb0506e00d9565acc14c005801b2c146dd8c146b6cb05618db05300d7d960aa71b60ad130fcac156636c14c155f7982acc6d829846b8036582acc9930346d960ab31b60a610efcfd960ab32660a61f6d82acc6d8298273ecb1980acc6d82987e260ab31b85b0530fb2c156636c14c039f65a2acc6e08c14c3ecb05598db05306f7d960ab3488db0530fb2c15ae16c157261f6582acc6d82953b38036582acc6dca986
  | 6, 2 => 0xe260ab33e8db0530fb2c15e636b84c155f6582bdd6637043b3ecb0559732b930837006f3051b60a6004db2c1566431b60a61f6582acab930833b3ecb3b82acb5982987d960ab30c60a60aafb2acc6dc4de60a61c01b9c1565829806b6cb05598db0530537006cb45798db0530db2c155e36c14c235f6594c160216c14c3ecb05598db0530507e260ab31b60a60ecfb2c156636e460a61c01b9c156637043b36f32982acc6d82987dce0ac3598db0530fb2c14ea36c14c235c01b2cc46d82980136cb05598dbb1828d7d960ab31b821d81afbfd968ab31b60a61f7982acc6d82b84c3f1f6582a9c6d82987006cb055987a6068db2c157a36c157261f6582a746d82b84c3f3f6582acc3d82987
  | 6, 3 => 0xd960ab31b60a9846e00dce0ab31b60955b65a2acc6d82980bb80331598db0530006d960ab31b60a6040fb2c156636cf4c119f65829446d829846becb056a8db051a837e66cb056a8db051ae00d9609d4c14c035b6582bc46d82c04c38036559609541a016d965305578db0530e00d960abb1b60939b65a2bcc6e16c14c380365828dc11d4766d960ab3397330530fcad968ab31b60a61f6582abc6d82b84c3ef305598db0530027d960ab31b60a60fcfb2c158637044c1d9f4382acc6df2c14c3ecb05598dc2982987d960ab31b822e530fb2c1566891b60a61f6582ae46d829815becb05598db0530097006cb1f5960a601adb2c15e6731b5c261f9582acc2d82ae4c3ecb05798dae1303e7
  | 6, 4 => 0xd960ad51b60a34fcfb2c1586731b60a61f6594c14a236c14c3ecb19598db05308d7e260ab31b60a601afb2c158636c14c155c01b2c146e16c147b73b6582a746d82987d960ab31b59a611afb2c14a236c15c261c01b2acbd1acc14c36cb05578db0530027d960ab3046b30530e00c160216c14c001801b2c7d6636c12ab6db05598db0530557d960ab31b60a60acfb2c15d2b31b60a61f6582acc6e08ea3b3ecb13598db0530707d96c705599cb0506fb2c1566791b5c261f6582acc6d827611bee705618db0530767006cb0f598db04aadb2c153e370b60a61f65598db0536994c3ecb0579a346d70987d963eb33960a6106fb2c153636ea60a61f6582accba36c147becb05798dbb182987
  | 6, 5 => 0xd9626b31b60a6106fb2c15664ac15c261f6582acc6d8298123ecb058085b0530347d960a511b60a6004fb2c15868d1b60a61f65829446d82b14c3ecb055960ab930287d960adb598dacd30fb2ca60ab31b59a61f7982acc6d82981a3eff6582acb5982987d9632b31b60ae130fb2c1566711b60a61f658facc6d8298383ecb05598dae166987d960ab3398dc10ecfb2c156637043b155f6582acc6d82983e3ef3056aacc6d82987d960ad54e8db0530fb2c146d82b8469d9c01b2c1565ccae4c36cb31598db0530347d960ab31b821d834fb2c1566790f60a61f7382acc6d829838380395598db0530016d960ab32560a611afb2c8e0ab31b60a3dc01b2c146dd4c12ab00365824c0d01a026
  | 6, 6 => 0x6cb055959a6106db2c656636c14c009f6582acc6d82a64c3ecb05598dacd30027c15669b1b7cb0530fb2c156636b358a61c01829446d82980036f3658facc6d82987d960ab31b60a3cecfb2c15e6b2d660a61f6582acc6d8298333ecb0559a346e08767d968ab31b60ab930e00e560b010b60a61801b2bcc6d709800b00305598dc11f27660060ab2981a03400db2c156636c159261f6582acc6d829826b8036582a9c6d82556d960ab3468930530fb2c1566370760a61f9782acc6e1ac14c3ecb05598db0530067006cb191b60a6004c00d960a36551a009b6582acc2d5c983b380365828dacd30026e567705598db0530e00d960ab34657155b6582acc6d8298113ecb05598db0530417
  | 6, 7 => 0xd960ab31b60a6016fb2c156636e259a61f65afc156636c14c3ecb05598db0530187e76cb051b60a34ecfb2c15663704609d9f6582b54a236c14c3f1f6582c042d8298700632b31b60a6000c00c156636551a00180182acc6d66980036cb05598dc1182a67d960ab31b60a606afb2d060a36ea60a61f65828dba9acc14c3ecb05598db4982987d967705798dae130fb2c7d6636c14c20df6582acd195c98383ecb057dacc6d82987006cb31798dae130dced960a511b60a61f658cacc9a36c14c3f1f6598acc6d82987d960a36c15ea611afb2c156636e660a61f6582acc99829846bee705598db0530837006cb05599ca0c68db2c15dab31b60a61f6594c156636e260bf3f6582acce582837
  | 6, 8 => 0xd9632d5598db0530fb2c158636ae4c1d9f6582b556636b34c3ecb05599030530287d96aeb31b8cb0530fb2c156636b957261f93b2c1565acc14c3ecb05598db6982987e560aaf1b85b0530fb2c7d6636c14c1f9f6582acc6e08c1493ecb05598db7182987006cb45598da6068db2c156636c14c231c01b2c149982980136cb056a8db051a767006cac31b60a6002db2c156636c15b261f9db2c656636c14c3f3b6582acc6d66987006cb05597130506db2c146dd4c14c20df65829446d82981a3f3365828dba982987d960ac5599cb0506fb2ca60ab32660a61f8982acce636c14c3f1305598db05303e7e0ecb0559a32b930e00d960a36da60a61b6582acc9982b84c3f1305598db0530557
  | 6, 9 => 0xc156636c14c05c2ce00c15664cc14c001801b2cc565829806b6cb05596b3055c987d960ab31b7930530e00d960ab31b821adb6582acc6e10c14c3ee7658cacc6d82987d960ab2c14c1acccfb2c156636c14c075f6582acc6d8298413ecb05598db05304e7d967705618db0530f82acc6d8ec660a61f6582acc6d82982ebecb05798dc1170987d960ab3138230530fb2c156636c14c0b9f6582ab46d829846becb05599330530027d960ab33b8db0530fb2cc56636c14c1c5f658cacc6d82981a3ecb6382acb5982987d960ab31b59a6068e00d956637043b005b8982acd1a36c14c3ecb05598db051e0d7d9653055987b0530e00d960a36c14c075b65a4c15661ec14c3ecb05598db0536767
  | 6, 10 => 0xd960ab3398a30530fb2d8e0a36f060a61f6582acc6e08983b3f1f658cacc6d82987e3ecb05598dacd30fb2c156636c15aa61f658facc6e16c14c3ecb05598db05308570060ab30f60a6000db2c156636bc4c1d9f65a2acc6d82a94c3ecb13598db0530767d960ad51b60a34bafb2c14b616c14c235f6582b546d828d06becb33598db0572987d960ab31b76304e2e00d960a36ea60a61b9db2c15664cc14c3ecb055960ab930837006cb051b782e130dbfd960af31b5c261f05598dbe5acc14c3ee705598dc2d82987d960ab31b60ab530fb2c1411d4d660a61c01b2c156616b34c36cb05598db4d82987e16cb05598dacd30fb2cee0ab31b821d9f8fb2c14a236c14c3ecb056aacc6dc4c17
  | 6, 11 => 0xd960ab31b821d8d6fb2c156636c147955f65598dbc1dac14c3ee76582acc9982987006cb05596b26068c00d960b010b60955b6582c04aa16c14c3f3f6582acb5982987d960a36c154a611afcdc1566751b60a61f65aaacc6e2cc14c3f13051b60ae1308d7dd60ab31b60a611ae00d960a36981a009b7382acc6d82983b3ecb055991305304b7d960ab2c157260fcfb2c156636c14c1edf6582acc6d82a44c3ecb45599e46d82987d960a370b7530530fb2c158636c14c1adf6582acc9982981a3ee75982acc6d82987006cb31598db04aadb2c156636ea60a61f6582acc6d82903b3ecb05598dbc170987d960ac31b8230530fb2c15aab32660a61f6582acc6dcac14c3ecb05598db0528837
  | 6, 12 => 0xd960ab31b60a606efc7d960ab32660a61f65828dba9a4c14c3ecb055992b0530717d960ac31b60a34ecfb2c15e6b31b73261f6582acd1a36c147be0ab3047cb5982987d960ab31b60a6074fb2c1566551b60a35f6582acc6df0c14c3eff6582acc6e08767d96b705288db0530fb2c15661ec14c1fdf65828dba982983b3ecb05599cb051a837d960ab31b60a60a8fb2c156636c14c165f7382acc6e08c13b3ecb05598db05303e7006cb051b60ae51ac00d960a551b60a35b659cacc6d82bf4c3ecb05598db05307570071331598db0530dbfd960ac31b60a61f658facc6dccc14c3ecb055987b0530347d960ab3398db051efb2c156636c154261f658facc6d82983b3ecb05598db05301a7
  | 6, 13 => 0xe260ab31b8230530fb2c146e32c14c235f6582b356636c14c3ecb45598db05308d7d960aa71b60a60ece00d960a72c141809801b2c14a236c12ab6cb0580acb5982987e3ecb055987b0530fb2c14aa511b60a61f6582bbd6636c14c38036582acc6dc4766d960ab31b59a607efb2c15beb31b60a61f6582b54e636c146becb0579acc6e08767dce0ab31b60a601afb2c15668cae4c1d9f6582acc2d82ae4c3ecb05598db056e987d960ad51b60a34aafb2d860aaf1b60a61c01b2c1564aa3406b6cb055987b0530127d960ab31b78b0530fb2c156672c15c20df65828dc11d4c13b380365a28db05308d60060982980680800db2c156636c14c0c5f65829546e16c146becb2782acc6d82987
  | 6, 14 => 0xd960ab31b7fb0530fb2c156636c14c1e1f65828dba982980ebecb05599330530717006cb05619330530db2c1565ccc157261c01b2c156636f03b36cb45598db0570987d960ab71b60a6034e00d960ab31b59955b6582acc6d829811becb051b75305300d7d960ad5468db051afb2c156636e360a61f65828dbb1829846bf1b05598db057a987d960ab31b81b0530fb2c156636c14c085c01828db04aa020036cb05599cb0506027d960ae7598db0530e00da60ab31b4c0d1b6582acc6db8c1573ecb05598db0530387d960ab31b60a9530fb2c15e636b857261f6582bccaa36c14c3ecb05598db0530867d960ab3428db0530fb2c156636c14c205f65a28dc2d829846becb31598db0530837
  | 6, 15 => 0xd960abb1b60a609cfb2c146e08ea4c1d9f6582b556672c141becb05596a305308d7d9616b31b60a6034fb2cee0ab31b60a3df9fb2c15e636b84c3ecb05618db055c987d960ab31b732b930fb2c156636ae4c1d9f05598dc11f2c13b3ecb6382acc6e08767d960ab31b60a608afb2c146d82b84c235f6582acc6d8298053ecb05598db0530087d960b010b60a60fce00d960ab326821d9b93b2c156637043b3ecb0561acc9982987d960ab31b60a6066e00e260af31b60a61b6582bfd6636c14c3ee705598dc1130767006cb451b60a6004c00c156672c141801b658facb055c9841becb057b8dba982987006cab31b60a3c02db2c158eb31b60a61c01b2c146d82980536cb056b8db0552987
  | 6, 16 => 0xdce0ab3468db0530fb2c153a370b60a61f6582acd0636c14c3f136582bcc6d70987d960ae9578db0530e00d960af31b4c0f9b65828dc2d829847becb051b75305301a7d960ab31b60a8930fb2c159eb31b60a61f6582acc6d829831becb05799cc2d82987d960ab33d8db0530fb2c15663ac14c069f6582acd2636c14c380365828db0530046d960ab31b822ed30fb2c1565acc14c235f6582acc6dc4c1383ecb1f598db0530557d960ac32660a60ece00d960ab32660955801b2b546d828d00b6cb05598dc115c767dce0ab3398db0530fb2c1566350b60a61f6582acc6decc14c3ecb05598db05305e7dce0ab31b60a60aafb2c156672c1418d1f65b1c146d829815becb055960acd30837
  | 6, 17 => 0x6cb0559a326084db2c15668cae4c155f6582a346dd4c14c3ee305598db05308d7d964b05598db0530e00e568ab31b60a61b9fb2c156637043b3803051b7cba982986d963f05599cb0506fb2c15e69f1b60a61f6582acc6d829835b80365826b30530026e3ecb05599cb0506fb2c156636dc60aa5f8182acc6d82ae4c3ecb05798dae152987d960ab32660a60e0fb2c1562370b60a61f65a2acc6d82981a3ecb05596b30570987006cb05618da6068d82bdd6636f960a61f6582acc6de09838becb05598dc11828f7d9677056a8db051afcfd960ac31b60a61f65829cc6dd4c14c3ecb05598db0530047d960a370d60a611ae00d960ab30f60955b6582acc6da2c14c3ecb051b7530530557
  | 6, 18 => 0xd960ab31b60a991ae00d960ab31b2a8d1b6582acc6d829817becb051b7830570987d960ab31b76304ecfb2c15666f1b60a61f6582acc6d829c4c3ecb055985b0566987d960ab31b60a60d0fb2c15aa370460a35f95a2acc6e16c14c3ee305598db0570987d960ab31b60a6060fb2c156636c14c0e5f6582accb236c14c3ef31f598db0530837006cb05595726110d82acc6df2ea60a61f6582accf982a94c3ecb05598db0530487e260ab31b60ab930fb2c160216c14c1d9f6582acb598298013e0ab31b823e530767006cb051b60a60d0dbfd960ab31b60a3df6582accc236c14c3ecb05538db0530557d960ab31b60a6022fb2c156636e260a0df6582acc6d82981b38036582aca60680d6
  | 6, 19 => 0xd960ab31b60a60b0fb2c151e370460a61f65829446d82983b3ecb05596b30530347d960af31b762e130fb2c146d82983b1a1c01b28dba9829800b6cb055b8dc11829870071305598da6068db2c15aab2d660a61f6582acc6d829246becb05598db0530577d960ab31b60aa930fb2c156636c14c05df6582af46d8298383ecb05598db3d82987d960b01598dc10ecfb2c1565c4c14c20df6582acc3d829841beff6582b546d828d7e66cb055987b0530fb2c156636c14c201f65828dc2d828d3b3ee705598dab930767d960ab31b6630530fb2c156636c155a61f6582acbc1a8c14c38036582609541a026d960ab31b60a58ecfb2c156636c1469d9f6582acb89acc14c3e0ab31b7cb05301a7
  | 6, 20 => 0xd960ab33960a0ce0fb2c15663b0460a61f65598db05306330becb05598db8982767d963eb31b8230530fc4c156636c154a61f6582acc6d82ae47bee705598db05306b7d960ab2c14c20c96fb2c1566731160a61f6582b546de0c14c38036582acc6d825b6dce0ab31b8230530fb2c2d66370460a61f6582af46d829841becb05598db7182b87006cb455960a601adb2c15664ac14c1d9f6582acc6d76ae4c3ecb05758db057e987e060ab31b60aa530e00d946d303401005b658facc6d829831b8036559a32b930016d960ab31b59a60ecfb2c156628c157261f6582acc6d8298083ecb055995c6d82987d960ab31b8230510e00de63eb31b60a61b6582acc6dbac14c3ecb05598db0530447
  | 6, 21 => 0xd960aa71b8230530fb2c15a6b31b60a61f6582acc6e08b83b38036582acc6d1e346e7ecb05598db051ee00d960ab2d64c1d9b7fb2c146dd4c14c3ecb051b60ae5308d7d960ab346822b930fb2c14aa36c14c235f6582accf272c14c3ecb056a8db055c8d7dce0ab31b60a34ecfb9c15e6b31b60a61f6582acc6d829828becb05598dc119e987006e719598db0530db2c158a36c14c1f9f7582acc6d829841becb05599330530767d960ab31b78304ecfb2c160216c14c155f6582acc6d829813becb05598dc111a767d960ab32d60a60fcfb2c15e636c14c139f6982acc6d82981a3ecb055985b8982987006cb45598db04aadb2c146e08ea60a61f65a2accaa36c14c3802b31b4c0d002006
  | 6, 22 => 0x6cb05599e2b930db2c15664d1b821d9f6582acce582833f3ecb055985b05304b7006cb051e8da6068db2c156674c157261f6582acc6e0876013ecb0559a6b5982987d960ab31b60a60dcfbfd960ab34657261f6582acc5d829841becb4b82acc6d82987d960ab31b60a6038fb2c15e636b84c0d1f6582bcc6dd4c14c3ecb05598db05305a7006cb056a8db04badb2c15864d1b60a61f6582accaa36c141b8036582acc11ac766006cb04c14c03404db2c146d82b84c0adc01b2c156636981530036582acb0530126006cb051b821d804db2c156636c14c229f7582acc6d82983f3ecb055987b0530767d960ab32682304ecfb2c7de6b31b60a61f6582acce636ec60be0ab31b60a60d66a7
  | 6, 23 => 0xd960ab33c85ab930fb2c15661ec14c035f6582accca36c14c3ecb05598dacd30557d960ab3318db0530fb2d160b010b60a61f6582acc8e36c14c3ecb05598db95308d7d960ab31b60a60f4fb2c15e6a71b60a61f6582af46d82983b38036582acb5982556d9626b31b60ab930fb2c156636c150a61f6582bcd668cae4c380365828db04aa026d960ab31b65b0530fb2d156636c14c20df6582acc6d82b04c3ecb05599546d827e7006e705599330530db2c1565c4c15720df738cacc6d82983b38036582b546d1a346d968ab33985b0530e00acc6df2f460a61b9fb2c15aa36c146bee305598db0530717e060ab31b60ae130fb2c146db4c157261f65829446d82982abecb05598db8930767
  | 6, 24 => 0xdcecb05598dc10ecfb2d3e0ab31b60a61f65828dbb182b846b80365578db0530016d960ad51b60a6056e00d960a36c14c1e5b05598db05303e1ebecb057985b055c987d963eb31b60ab930fb2c156637043b0d1f6582acc9a08983b3ed305598db0530287d960ab33c8db0530e00d960ab31b6093db65b1c146dd4c14c3ee76582b0c6d82987d967f05596b30530fb2d4e0ab31b60a61f6582b556637043b3ecb05598db0530737dce0ab31b60ab930fb2d156636c14c1f9f65829cc2d829846beeb05598dc2d82987d960ab31b63a60ecfb2c158636c14c0d1c01bcacc6d829800b6cb0568acc6d82987e265305598db0530fb2c156636f04c1d9f6582acc6d8298253ecb05598db0552987
  | 6, 25 => 0xd960acf578db0530fb2c1602170460a61f6582acc3d82982ab8036582bcae1300d6d960ab31b7630530fb2c15666b1b60a61c01b2c7d6636981a36cb05599cc3582987d960ab31b60a6064e00d960ab31b4c0fdb6582acc6d82980dbecb05288db05300a7d960ab2d660a6106fb2d1566370b60a61f99b2c1565acc14c3ecb05598db0530847d960ab3397330506fb2c156636cf57261f6582acce582833b38037382acc6d30346d960ab32660a60aafb2c15e636b84c1c5f6582acc6d82a04c3ecb05598dab91a767d960ab31b64b0530fb2d8e0ab34657261f6582acc5e16c14c3ecb05598db0530797d960a36ea60ab930fb9c15664cc14c1d9f6582acb055c98443ecb05598fc6d82987
  | 6, 26 => 0xd960ab31b82b0530f828dc11f2ea60a61c01b2c160182980bb6cb05599e46e08987d960ab31b821d8e2e00d960ac31b821d9b9fb2c15668cae4c3ecb05598db3582987006cb05798dae0aadb2c156636c360a61c01b2c1565a8c14c36cb05499446d82987d960ab2d660a6040fb2c15668ce260a61f6582acd1a1ec14c38036582acc3182556d960ac31b60a60e2fb2c156636983b119f65a2acc6d82983b3ecb1f62acc6d82987d960a370b60a611afb2c156636c14c149f6582acc6dfcc14c3ecb05578db0530047d960ab31b60a60d8fb2c156636c14c015c01b2c146dd4981a36cb05598db0530427e7ecb051b7530530e00d960a36c15c23d8011b60a6004010036cb05599cc3d82987
  | 6, 27 => 0xd960ab31b60a603cfb2c156622c157261f6582acd195ca94c3ecb0559a546d82987d960ab31b7130530fb2c15668cc14c12df6582acd1a36f04c3ecb0559932b930767d960ab31b822cd30fb2c156636c14c131c01b2c158636c12ab6cb055985b5982987d960ab31b6730530fb2c15e6751b60a61f6582acd3637043b38036582acc6cec1a6d960b010b60a602efb2c160236ea60a61c01b2c1566087606b6cb057aacb5982987d960a36c14c1acd0fb2c1592b31b60a61f6582acc6d82b14c3ecb05598841182987d960ac3598dc10ece00d963eb33960a0db65829446e08c14c3ecb05598db895c767006cb05596b30530db2c1566811b60a61c01b2c154e36981a30036582b0b05300d6
  | 6, 28 => 0xd960af3598dacd30fb2c156636c14c16df6582acc6e04c14c3ecb05598db0530437d960ab3046b304ecfb2c156636c1479fdf6582acc6e0876383ecb051b85bc182987d960ab31b60a6054fb2c156636c14796df6582acce582832abecb05596b34982987d960a971b7530530fb2c156636f060a61f6582acc6d90c14c3ecb05598db2982987d960a36c14c2349cfbcd8e0ab31b60a61f7fb2c656636c14c3ecb05798dae130837d960ab2e66b30530fb2c156636c1478d1f6582b0c6d8298383ecb05598db9930707e66cb05798dae130fb2c15e6511b60a61f6582acc6de0c147becb05596b30530767d960ab31b80b0530fb2c156636c146a21c01b2c156582981030036582acb04aa0d6
  | 6, 29 => 0x6cb05598db7182db2c146dc4da60a61c01b2c156582983336cb05598db0530777d960ab2d660a601afb2c156636c151a61f6582acd1636c14c3ecb05598dc11ac767d960ab30f8230530fb2c156636c14c049f6582b0c6d829841bf336582b0c6d82987d960a36ea60a611afb2c146de0b84c235f6582a8c6e08c14c3ecb056a8db051a347d960ad51b783051afb2c156636c14c12df7182acc6d82983b3ecb05599e3055c987d960ab32660a60d6fb2c146dd8ea60a61c01b2c156582983e36cb051e8db0530347d960ab31b60a9d30fb2c156672c14c0a1f6582acc6dac983b3ecb6382abc6d82987d960ab3268230530fb2c156636c14c1fdf6582acc6d829812becb05598db0530077
  | 6, 30 => 0x6cb05465726004db2c156636c14c119f6582acc6d829838becb05598db0530727d960ab31b7bb0530fb2c1565d4d660a61f6582acc6d88c14c3ecb05598235930767d960a36ea60a6004fb2c15668cb857261f89b2cc56636c14c3ecb05598db0530197d960ab31b5d260ecfb2c1566370b6e305c01b2c13a9acc14c3002b2c14c03402006d960ab31b60a7530fb2c15664cc1469d9f6582bcd664cc14c3ecb05599643d82987d960ab31b60a6006fb2c15aa5b1b60a35f6582accfe36c14c38036582c042d30346d960ab3465726084fcfd960b010b60a61f6582acd195c9846becb05599e46d5c987d960af7596b30530fb2c146dd4c15c261f6582acc6e08833b3f336582acc6e08767
  | 6, 31 => 0xd960b013c85b0530fb2c1566370b821d9c01b2c156640981436cb056a8dba982987d960ab31b72a6106fb2c156672c14198deb31b823e5e8c14c3ecb056a8db051a717d960ab3396b30530fb2c156636c14c0fdf7b82acc6d8298443ecb05596b30530557006cb05288da6068db2c15664cb34c1d9f6582c042d82a94c3f3f65829446d82987d960ab31b60a608efb2c15e67d1b5c261f6582acb5982980d3ecb05598db0530607d960ab31b60a603efb2c15668cae4c009c01b2c156637043b36cb05598db05300c7006cb055960a3c1adb2c156636c14c0a1f6582acb053076333ecb05798dae1307670056636c12a80400db2c142d82ae4c235f8998acc6d82b84c3efb6582b546d828d7
  | 6, 32 => 0x6cb056aacd195c987d960ab33c8daa530fb2c156636e54c1f9f6582bcc6d709806becb05599cc1182837d960ab31b60a6026e00d960a36ea609d9b6582acc6d82af4c3ecb056bacd195c987d960a370b60a6056e00d960ad4c146835b6582acc6d829827becb05618db0530767d960ab31b73260ecfb2c156636c14c191f6582acc6de08d3b3ecb0559a335982987d960ab32a8db0530fb2c156636c14fa61f6582acc6d829815becb05618db051e767d960ab346712b930fb2c146dd4c14c0d1f9fb2c156636b34c3ecb051b783a982987
  | 7, 0 => 0x6cb05599cc2d82987006cab31b60a6004017d960ab31b60a60aa4b8d967705598db0570988d960ab3468db0530348006cb05598db5982987006cb31598db0570987006cb6382acc6d30347d960ad559a346d8298800003651b60a6004016006cb05598db04ec557d967705598db05308d8e76cb0559a346d82988006cb5982acc6d82557d960ab31b60a61067e8006cab31b60ae130017d960ab3398db0530348d960ab31b60a60aa348d960ad5599cc6d82988d960ad5598db0530558dfecb0580acc6d829880060ab3468db0530007006cb05598db0530707000038982acc6d82986006cb055960a79300d7006cb055960a60ec0d7006cb05598dc2d82557d960ab32a8dc2d82988e76cb05599cc6d82988006cab31b60a611a017e76cb05598db0530558d960ac3598db0530768
  | 7, 1 => 0xe76cb3b82acc6d82988006cb055982359829870073f6582acc6d30347d960ab31b85b05307e8000036582acc6d828f6006cab31b60a6068017006cb051b8230530027006cad5598db0530017dfecb05598db05308d8006cb05598db05749870067705598db0530007d965305598dc1182988e3ecb0559a346d82988006cb05598db04aa4e7d960ab31b8230570988006cb05598db04aa0d7006cb0559a7c6d829870073b65598db0530017d960ab31b60a6068238006cb05598db05307e7d960ab31b85b0530838d967705598db053002800002b31b60a6002006d960ab31b82305308d8e3ecb05599cc6d82988e3ecb05598db0530558d960ab31b60a60ec708006cb05598dab930347006cb3b828db0530027e7ecb05598db055c988d962305598db0530558006cb05598db0530837
  | 7, 2 => 0xd960ab31b8230530348006cb05598db9982987006cb05598db053c987006cb05598db0530767006cb05599cc6d82557d960ad5598dc1182988006cb05598db054c987006cb63828db05308d7006cb0580acc6d30347e7ecb0580acc6d82988d965b05598db055c988e76cb05598dc1182988000036582b546d828d6dfecb05598db0530028d96530579acc6d829880060ab31b8230530007006cb05598dc2d82987006cb055960a60aa0d7006cb05599046d30347006ff65828db0530027d967705598db0530348006cb051b60a6d30027006cb05798db0570987d9677056aacc6d82988dfecb2982acc6d82988d960ab31b8230530028dfecb05598db0570988d960ab31b60ab952988d960ab31b60a60aa468d960ab31b7330530838d960ab31b60a6106768e66cb05598db0530768
  | 7, 3 => 0xd960ab31b60ab930028006cb05598da611a347e7ecb05598db05308d8006cb3b82acb05300d7006d76582acc6d30347d960ab31b60a6106558e66cb05598db053055800003658facc6d82986006cb051b60ab930027000037382acc6d82986006cb05598db05304e7d965305598db055c988d960af3598db0530348006cb05598db05305d7d960ab31b60ae15c98800003655960a601a016e3ecb05598dc1182988006cb05598dc4982987d968705598dc1182988dfecb05598db0530348d960ab31b60ab930428d963305598db0530768d960ab31b60ab9308d8dfecb056aacc6d82988d960ab31b85b0530768006cb0559a346d825570060af3598db0530007006cb05598dc1182767006cb05598db0530927006cb1f598db0530837e3ecb3b82acc6d82988006cb055dacc6d82557
  | 7, 4 => 0x6cb0559a9c6d82987006cb05598db05303e7006cb05598db0530557d960ad5598db055c988006cb05598da6068027e7ecb05598db0530028d960ab34d8dc1182988006cb05598db05301a7d960ad7598db055c988006cb05598db0530957006cb055982305300d7000036582a9c6d82986e76cb05598db055c988d96c705598db05303480000365828da6068026006e705598db0530767000036582acd195c9860073f65828db0530027d960ab31b713055c988d960ab31b60a60ec0d8006cb3b82acc6d82557006cb2982acc6d303470060ab31b60ab930007e3ecb0579acc6d82988006cb05598dae130347006cb05598dba982987e7ecb05598db0570988006cb07828db0530027006cb05598dc11307670000365828dba982986006cb055960ab9308370000365598db04aa016
  | 7, 5 => 0xe66cb05598dc1182988006cb051b60ae1308d7006cb05598db3d82557d960ab31b8235982988d960ab3468db0530768d960ab3208db05303480060b01598db0530007d960ab31b60a6106638006cb0579acc6d82557006cb05598db0530237d960ab3398db0530768d960ab31b60a60ec558d967705598db0530838e66cb3b82acc6d82988006cb05598dc5182987e3ecb05598db055c988e7ecb05598db0530348006ff6582acc6d82557006cb056aacc6d30347e7ecb056aacc6d82988006cb0579acb05300d7006cb055985b055c987006cb05598db0576987006cab31b60a61060170073365598db0530017d960ab31b85b0530558d960ab31b60ae152988006cb05598dc11825570000305598da6068006006ff6582acb05300d7d960ab31b60ab930348e26cb05598db0570988
  | 7, 6 => 0x6cb05598db05306b7006cb05598da6068287006cb05599d46d82987006cb05598dc1182987e3ecb0580acc6d82988006cb05598db055c557006cb05598db0578987d960af3598db0530838e66cb0579acc6d82988006cb051b60ae130027006cb0559ac46d82987006cab31b60a60ec017d967705598dc2d82988006cb0559a746d82987006cb6382acc6d82557006cb05598db0530637006cb05598db05308f7dfecb05598db0530838000036582c042d82986006cb051b60a611a027006cb055960ab9300d7d960ab31b60a60aa4e8006cab31b85b0530017d960ab31b60a60aa0d8d960ab31b60ae1308d8d960b01598db0530348d968b05598dc2d82988006cb6382acb05300d70071f6582acc6d30347006cb05598dab930767d960ab31b7630570988d960ab31b8230530838
  | 7, 7 => 0x6cb05598db0530177006cb05598db3d82987d960ab31b60a60ec6b8006cb05798dc2d82987d960ab3468db0530558d960ab31b60ae130348d960ab31b8230530768dfecb05598dc2d82988006cb05598db051a767d96c705598db0530838e66cb6382acc6d82988000036582acc6caa346000036582acc6d669860073f6582acc6d82557d960abb598db0530558006cb05598da60682b7006cab31b60a601a017e76cb2982acc6d82988006cb05599446d82987d960ab31b60a611a348d960ab31b78305308d8daecb05598db0530348d960ab3398db0530558d960ab31b60ab9307080065305598db0530007006cb05598db0536987d960ab31b85c11829880000365829446d82986006cb056a8db05308d7000036582aca60680d60073f6582acb05300d7d967705598db0530768
  | 7, 8 => 0x6cb051c8db0530027006cb051b823a982987dfecb05598db05300d8d960ad5598db0530348006cb05598db055c987d960ab31b60a611a718d960af7598dc1182988006cb05598db0580987000036582acc3d82986006cb05598da6106347006cab3398db0530017007336582acc6d30347e7ecb05598db0530838006cab31b60a60aa017006cb05598db057a987d960ab31b82305300d8e3ecb2982acc6d82988d960af3598db0530768000036582acc9982986df6cb05598db05308d8006cb0580acc6d82557d960ab31b85b0530178d960ab31b60a6068028dfecb05598db0530768006cb05598db0530907d960ab31b60ab930838dfecb5982acc6d82988006cb05598db0530887006cb051b60a6068027006cb0559a33055c987d960ab32d8db05308d8d967705598db05300d8
  | 7, 9 => 0x6cb05598da9930347d96c705598db05300d80000365828db04aa026006cb05599146d82557dfecb05599cc6d82988dfecb05598db0530558d960ab3468dc1182988006cb05598dc69829870060ab31b823e582987006cb05598db0570557006cb05598dc4582987006cb05598dc2d30347006cb055960a601a027e7ecb05598dc2d82988d960ab3398dc118298800003658260a601a026d960ab31b60ab930768d960ab31b8230530558006cb05598db051a557d960ab31b82305301a8000036582acc6d30346006cb055960ae1300d7d96c705598db0530768d960af3598db05300d8006cb05599330530767d960ab31b85b055c988d960ab31b823a982988d960ab31b60ae130718006cb055960a611a0d7006cb051b6130530027d960ac5598db0530838006cb0982acb05300d7
  | 7, 10 => 0x6cb055aacb05300d7006cb055cacc6d30347006cb05598da60680d7d960b01598db0530768006cb05598db04aa347006cb05598db0566987e7ecb05598db05300d8d960ab31b60a611a7e8d960ab31b60a60682b8d960ab31b60ae130838006cb056aacc6d82557e66cb05598db0570988d960ab33c8dc2d829880000365a2acc6d82986d960af359a346d82988006cb055963b05300d7d960ab31b60a611a838e66cb05598db05308d8006cb055960a60680d7d960ab31b85b0552988006cb05599e46d82987d960ab31b67b0530558006cb056aacb05300d7d960ab31b60a6068288dfecb0559a346d82988d960af3599cc6d82988000036582acce582836d960af3598db0530558006cb05598da60ec347006cb05598db04aa027e7ecb05598db0530768006cb05598db0552987
  | 7, 11 => 0xe7ecb0559a346d82988006cb05598dc3582987006cb05598db04aa467006cb051b85b0530027d960ab31b60a611a768006cb05599cc6d30347e7ecb05599cc6d82988006cb05598da60aa347e7ecb05598db0530558d960ab31b60a6106348e66cb05598db0530348d960ab31b85b0570988006cb05598db0530977d960ad5598db0530838000036582acb5982986e66cb056aacc6d829880000365828db0530026d960ab31b85b05308d8006cb05598db0570987006cb1182acc6d82557006cb051b85b05308d7006cb05598db0530427006cb05598db04aa4b7d960ab31b60ab930558006cb05598db0530967006cb05598db05308d7d960ab31b60a6106028e66cb05598db0530028006cb05598dbb182987006cb45598dc2d82987006cb051b60a61060270073365828db0530027
  | 7, 12 => 0xd960ab3398db05308d8d960ab31b60a611a558006cb05598db0982987006cb055960a61060d7d960ab31b60a60ec348d960ab31b60a601a028d960ab31b60a9930348d960ab31b823055c988000036582bcc6d70986d960ad5598db0530768006cb051b60a601a027006cb05598db05304b7d960ab31b60ae1300d8d960ab31b85b0530348d960ab3268db0530768006cb05598da6068237d960ab31b60a611a5d8d960ab31b60a611a0d8006cb05598db1d82987d960ab31b60a60ec028006cb05598db0530347006cb05598dbc182987d960b01598db0530558d963f05598db0530838006cb051b60a60ec027d960ab33e8db0570988000036582acb04aa0d6006cb05598db8982987006cb05598dc3d82987d960ab31b60ae130768006cb0559a346d30347d960af3598dc1182988
  | 7, 13 => 0xe7ecb0579acc6d82988006cb05598db0572987000036582acc6d82556006cb05599546d82987006cb05598db05302b7006cb05468db0530027006cb055985b05300d7006cb05599cb0530837d960ab3398db0530028d960ab31b60a60aa028d960ab3468db0570988d960ab31b60a6106708006cb05398db0530027006cb051b60a60aa027000036582acb05300d6d960ab3228db0530558d960ab9598db0530348000036582acc6e08766d960ab31b60a60680d8d960ab3468db05308d8006cb05598db0530287d960ab3398db0570988d960ab31b60ae1303e8d960ab31b60ae130558d960ad5598db05300d8d960af3598db055c988006cb05598dc1130347006cb05598db0530467e7ecb05598dc1182988006cb05598db0530717000036582b0c6d82986006cb05598db0506557
  | 7, 14 => 0xd960ab3468db0530028d960b01598dc1182988d960ab31b60a60ec718006cb05618db0530767006cb0579acc6d30347
  | 8, 0 => 0xd960ab31b60955801b2c1565829806b6cb05598db0530347d960ad5598db0530fb2c156636c14c009c01b2c146d82980136cb05598db0570987d960ab31b60a611afb2c1602b31b60a61c01b2c156636981a373f6582acc6d82987d960ab31b60ab930fb2d8e0ab31b60a61f6582bcd6636c14c3eff6582acc6d82987d960ab31b8230530fb2cee0ab31b60a61c01b2acc6d829800b6cb0559a346d82987d960ab3398db0530fb2c156636c14c155f6582acc6d829806becb05598db0530767d960ab31b85b0530e00d960ab31b60a61b6582acc6d829841bf336582acc6d82987
  | 9, 0 => 0x36582acc6d82986
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x1f2d795
  | 3, 0 => 0xff3ad6c4f2f4b590ceb44f7ba8c4f88c7a499b91404941fb0ca8a769
  | 4, 0 => 0x946eb6e78fa3ca258e47504b8c37784c8aa2b7b3899dc0e885f581b980372f917eb8ea4a7cd360957c2201307b01012578f9e7fc6f95803b6dbdc6786d5996276873a5b567adaf3466fead3763ed76b8639aeb74606086a65f5bbd175e824c8a5df9191e5bc3e1cb584469f25381bd11510571284e9cf40d4dd8ec294ac8bdf94a6bd58b441b3304417ff6c740ca9a6f3c8ec6533b8d440b39ee70503833e76334c46a7e33e3e985323522b32d86efb7283ccef4257e2f2c24ea9fff1d9447801c1e0e971bf3abe31b17e4c51a73366919f8931a19b5449d18f00b3818850de41664274016062b9413cfae6b0e8969000a8351570887621403bc2e2101433bd4
  | 4, 1 => 0xfd8e452efa0c237fef89cf8aee52cb40ee118eb8edc51152ec95f3a5e2e77bcee0701ee7dcf42c79d705e674d55c5eead32f60d5d221752bd0ef83f1cf78e8f5cc9e56b3c9b08b27c80f5179c5585528c1ebdfb2bbb59152ba9f7891b90cb23bb7799e00b57ebd31b55557ceb5119a4da8c679d8a7393b0aa483995fa4348e82a24e6ecba1428e3ba117906b9aab372c9a775aff95a770e7
  | 5, 0 => 0x14d3e07b142fa3f812f3fe8812d25ad9129aa84c128384ec123e38c611e9d5f71149655d1149439510ddef9a10c37c5310bbdf67108d847a0fcd66d70fa472bd0f8d329e0ed9cff40dfac3fc0ddde4b90d79cd210d7667ff0d4cca540ccd08740b441eb00ace11740a468b7f0a44fe800a0fa65709dc28b609b773e909ad410f09691253093c6f8c0936a68f08ef112308df47c708a290b708336cfc08219fc907dd1abb07c1150d0755fb52073fb7e0073b1bef072361c806bd784d06801c630670601d064db68805badbab059d0e01054ced02052ad6a8051c528c0515e9a703ecfd9a03a9c15903481ac602ea589c02851e4a00e961420095fc0b00509293
  | 5, 1 => 0x2d5dd7782cd541862c74a9c92c095ccb2b838ce92b7663072b70f34d298207e928b23dae27f8274727e49e9a27debeea279c852a27356c17271be0e5271650f326d3eb432690af02268a525d26606e9e263bf258259d22412583181b25149b3024ea9fff24bb56eb24ab1ba12496a04c248bab832407a64223c5a9c12299f6c322632c902135699621353155210f3cf820d67143205360bc203d9c771ff4e9e61ee896a91e7b96781e45e89b1e3d09091df23ee11ded72eb1d438f9f1c1f5db11c0173661bb7f96b1b5dd1291b2ba2041a8775b61a20472819eb09a419dfb66919aa69741901dd9a187dd67d176b83ef1769d9a31663c23e16350c0f16231e6e
  | 5, 2 => 0x461b30ce45b872f74582b5fd452bc84144f8ebb444e9ffef44d14cae44bf5c83448e56264423d77e43fb2eb1437451b84337f1f4422c4f3b416168a84117d5c63faeaa123f46981b3f3fad7e3f1481293e721abc3e6eaa5f3db67fea3d68cb623d4ac9a63d391ffa3c42bae33b6405e93b5b7f473b5810573b310d1a3acc45333acc2e2d3ab18f4e3a94b5dd3a5ef0d73a4e63f53983e5ba39771450394fe551383cb7d937ba76df37303b0136ea1fb13670e605349c8adf33ab25ae339b979d334bdab432daec2232ae4dd0327785f5326c487d320318de319a16ab316b29f330b0ede0306f9d93305c46f030596e8d304f9942303ac9952eb7286e2e4f6870
  | 5, 3 => 0x600f25ef5f36690d5f160ede5ed61f9c5ed5fda25e3508b15e0360b95df003fc5d62d3b85d5681e95d226e685c1a18615bbf6d925b563df35b321ef55b11509a5a8b9b2a5a33116759b1f57159547bd2593c5d3758f1d06358dd782f58681fca5771584b5716d437567c47cd564915105632bd2955d6608d553ef01254f229ec54cf5a0754252cd8534b27d9529e96f95261a97e50cbe175500a0f4b4fe4ea6c4fc4d8cb4f8d63eb4ee060944e9b20754dbb04754db258264d46f1d74ccd86b44c99e6784c5940584c357cda4b3f3a434b134a184af5320249f048d449935364497ce86148ebd55148af82f34860fecf47fff73f47a0affd47635c6246541b79
  | 5, 4 => 0x7961057678d8b403786bb64077e45b2a779f6802779266cb76f14b0a767a2d9e75c8f46075ac656d74c650a9745c032373df936c73a23f48732fc010732eabf772b40f0a72765234725e5e707215e31d71d7244c7195ad22718564277180cf8371333096713046a170af547770aec14f709f48216f7e60f16eb7fa1c6e3e8f336de935e76dbdc6786c63467e6c38a4a36ba7d4376ba48b726b86befc6b6e293a6b20fba16ab563386a9b960a69de3b26688ff5c06828dbe067f2863a650cccc5646e04156452b25e641ae94863c761596370288e6304d08762bd655562114a0f61d7c5b061c550a660f6cd4060b390ff60a62947608f57aa6085abb1601fc19f
  | 5, 5 => 0x996fcc2b995b901199584c5d992e3abe98f8bd0d98db31f698948ae49791b4489751b2c5974e780796e3314e9529e7a195291bd99519c02b94cc9edd9412f16393f006df93798b9291dcb78a91cd05fd918c5fdd913e21fc91302e5590626adb9003432a8fc20a288f92c98e8f51e5098e91a9ca8e7d835f8e67b8a88b48a9948aeda26f8ac1128d893e0c39892f71bb886a935b87656e9386d221ce86a591048629e9e7860ea3b985f20efb85e222c38531fcef8472cd0383d84e6d83761ab88352981e82905562827e67c081ae44e77f64554b7eb8ea4a7d6ff6bb7d69de517ca6805f7c1d179f7bffbc0f7bf1a1397bddabff7b94b8cb7a2b3de079a3b8f2
  | 5, 6 => 0xb86c2dafb86b3cfbb7028879b6c0fefeb62147cab601574ab5f6ba10b5d267a6b417dd4fb2a7646fb2459333b18f68cfb1241945b0fc0259b0be97fbafdb35f8ae7eaf9bae3f21d2adaff179acfb7270acd9b253ac79508eac3a0c80ac0c4a57abd18cd5aa8eb306aa3fec4aaa22cb3ca9f3e0dfa96a2a4da9627e23a8c3ac55a70ef1f0a6270cdba5f07210a5687c42a552e124a4e0b4b5a4cbe9a6a4c544aaa49be967a4635848a44c66c9a3cdb812a3c5c10ea3625697a16c29ad9f5baf769f3590569ee6a9b89ed263a49e74c6f99e7030f39e1ffc089dedf9999dcd23b89da73cb39d9e4f4b9b6908329b3282ab9af556c89a8655ab9a3fc13a9a16bfa0
  | 5, 7 => 0xda549445d9a02d28d97a1723d81a774ad7ad1fb2d6e99bc3d672ddc3d6447a32d5ec47add5ac7c9fd59bd4fad59882abd5765569d51eadb6d5080185d5059773d24073abd1bd29b1d163f503d0dc9287d0a39fa3d0094823cfa49480cf656ffecf2f4608cd7f825ccd7bfd94cd708993cb75ae06cb597ee0cb1da61fca51a8d4c9e0f92ac9889d7fc7b2d3aac76c99ecc7468401c62c56acc610ff2bc5f43bfcc5394fccc30c1f73c2efae0ac26c607dc2205dd7c1f7262bc1aa5badc1454fd9c12aa359c1062035c0e235e9c0745061c01fe6aebf16311bbea9e128bdb5642fbc7565c1bc01b1b1bb724b30bb62dc86bac6a428ba5da1f5ba164dc7b8d88296
  | 5, 8 => 0xfff18b72ffcd3908feffa1b4fe404cb8fe10a150fd8454b0fd0d9c4ffca7fbf0fbe279c3faabd230f8043df2f7a39639f63a0f44f62877d8f27ab793f229be82f218de64effe2c27effc8273ef04d2caeedbd297ee4e6b93ee284a3bed505caeed0a0d86ecd601a9ecb6d20fecab4b5eebbe854aeb271a6aeb1194eaeaf6cbf6eaedbd87ea9874eee93ea5ede79f8c77e78be0e6e7425b02e7356005e54e542be51ea8c3e4e111bfe4b6019be41f70bae34f2674e207aebfe1c6f4a0e0fc58cce098a479dcfc82f3dcfabc05dc366b8ddbb840d6db5cfb00da82d57fda80a240
  | 6, 0 => 0xd7104e30cfc1d450cdb3f2b0cc121e10cc115400cb09b080c936db40c0dfcb40b780aae0b7223d10b55e3940b441eb00b1bb9290afadf380ace11740a2e68940a1e55b409eb551509270ac008e594290891f7440890563d086a14d8085a0d1c08356c4707ce780d079bc1030779b4ac073b18cf073ae71b0724cf01072361c806d2481d064d2852062de9eb062216be05f58eec05d991e90594b94f05885f8d057faa15055af748055a6336054541d103c96992037b832b036a0524034d7bea03495b9d02a7933e025a790f023542d20210a944020cab650207ea6701b5b6d60169b4910148b4bf01025a9a00cd77c000a4190a0089128f00753cb9004726f3
  | 6, 1 => 0x1800310a17f93be717aef40e1785ed06178522f717817e621763ecdf17386ad8170ab6ab17024bf616e27a7816665a55163a35c916288ffb1623b72616231e6e1608e93415ab2b43158fc69e156bcb711540ca3914c89e741476a6fd14205c48140d2c2d1395e86f1386afe1136512a1131d664e12b530be12a1e24b129ce0e3124943bb1229db8112253c0c11abe68611a42dc2117a180d11429fec113b53571119e57c10ed9fd91083a04510651662104afba9103fb98b100430230ff552570fde59480fbd8ce60fa472bd0f2186fe0f0bbc5f0ef282ad0e9f39c00e95af230e8ebca10e8b997e0e7717d30e0f79870dd29f4f0dc7be2e0db757d70d7d6163
  | 6, 2 => 0x24b762c4243f405223c0adbc23aa37b323a8ad90238b7911236a7c3922f4d8c222f412b322dfdb2722c78e8e22b130a92278a83d225e20b822432a0b22356bfc220910e8217dbbab216b4034212255ea206295ee2057d89f1ff4e9e61fc29a8c1fba277d1fb84da31fa964021ef322221eef333f1ebb9a8b1e77e7981e0a579e1daa9b0f1da8bcdb1d5e691d1d289b2a1d26f51e1d1d679e1d1b430f1cf380db1ce55ee91cb3f9f21cb045581c847a3c1bc1582e1b6d8a2d1a9301f01a8af3a61a53f72c1a53abdc19eabc1d19b23254199a5cb919922fe51932e17318c5c72e18b0a38218a9aff118a1dd501897ecf4184eb735181ec96e1816b9d6180d3121
  | 6, 3 => 0x30154b013000e8b22fa547bc2fa0f44b2f9401a32f692ff82f5f38092f121dfc2e8c71722e66a6862e4935312e367f8f2e1288d52de1beaa2dd6b0cf2d8d465c2d721cad2d485a7b2ce31bcf2cddf29b2c04302d2bf022f62b4b3f0b2b2a80d52b267f162b028c7a2ae9c8062aae94722a9004e82a81e3352a63c6c42a3ac6fc29e73e56296d5bdb29669577292a1f9a2919ed4028ebee4328c7c32728a66933288bcdbf2838308327f43d7c27ebcd1e27e9889a27ad46e82731a88e271e424026f10ae426d1500626c1c8ee2691d233268a340926791d8e25ee44af25e301b325a5be2c257ff34025645ec9256281eb253396412532f3b4250bf41124e24670
  | 6, 4 => 0x3c6167bb3c4d9e4e3c373ddf3c0f1fc53bf0df913b82e3973a4f9f173a0e339439f61563397db96c390914d138b001f23865a8ca3815ca293810730937f821843799435d37891c1a3769a8c9372e88b73716ff5f3709812e36c91ef836b6d4133685e2b7368588b83684059b35d4699535d14f6a35b61bbd357e62d03544da8b3523e6543516660b34e0aa1334bc802d34a1b9fc345af3c4341224183402674433bc080b33ba8ab233ae018a3398b1083386e517337b965f3366eb08330316b6322534ab31f9228a31b4d14131719500316b29f3312d4023310470ad30ff8bf630f1051530e4444430a149653088f98a30456ff6303ac9953039d5193015f428
  | 6, 5 => 0x49048c1548c3689f48a776b447cf607047ac7c42479476a84778c2d947573e56475211854717b68b47021b6346d2e2d246bd01f5467e4f2b46794050463aa43945d7df5045a9f509457ff03a456c936b454eff0044a43808448a4bd4440bebeb43acd981433de13243173671430e35ca42ebada142e5133042c8197342a2a9a042a1c77042a166a7427c17964231054141edc90041afe8af416a19584152238d413aa974410055ee409f682240820ea2407a43df404e5c88404bb28c4015a9b43f7d19933f7643833f75fe1d3f65af193f46981b3ee7f9ff3ed1d4a13ed0534f3e33216d3e1ffe4f3e08fd333e05d6d43df1ac573cc5fcd73c6c56f63c6495b0
  | 6, 6 => 0x55e43a2b55b698e455b481e7558b18f45511d69c55115bc754eeafa254e2221154df3d4354d2fbd354d209e654cf5a0754a1c54253cf950a53c606d353c2da0353c1dc2653b2f81d53876df65372351d533ab1965337b1985317f75f528ff9e85276837051e445d851c7d61951c37b45517261c35122cd8c50cded7f501a2e4d5012d9454ff2321d4febec7d4fd69daf4fa50ec74f5c36854f317a124f1b22214f1538dc4ebccfb14e58fc174e3bda294e0f64a44dd24b0a4cf7ec014c9438c54c3e2b234bf831744b492a684b43e6224b21fed14af532024af013fd4a43486d49f048d449db861c497c4cf3497756fa494ebddc491c925f49130659490d4c92
  | 6, 7 => 0x64e02f4464dabdb7648f83ef64668f5c6422a439640ba9cb638e07ac63397538633325c762c9df2d62c2f9eb62417d9361fa8f3b618dcf6a61350ae860effe3760bbff6a601fc19f5f9ccd985f870b415ef639895e9374d15e70adb25e5c12065e083bf65df80f0d5ddf6f925dd707425dcb35ac5d81ac345d6d6d395d5647075d204c115bf58d4c5bdc5f8d5bd132765bbf6d925b99a1915b11509a5adb26075a73aaed5a7021ac5a68d83e5a4087d759a8c309599931845985b0bd596a13c35909f73f58ea7b5858e7fd6558d8f97658c54da358c48f7158b662b758b0fd3e588ace5b5845e91b583451af58237c9b57db294857a05b6a579c36c25662320c
  | 6, 8 => 0x7415471773ea92fd739d9854738db2bc73648da7732eabf772e1e7d672d00d7672d0057e72cf562a7257b12a722dd321719ca2dc716c423f7145f11870fbc8a37024b2e46f93f5e06f2b9cc26f00bd326ed6d1b56ed22b146ea593276e91aea26e82f2c26e8193c96dbadc1e6db703c66d8d6b456d6195ef6d3b6a196d2f86e16d1eeca36cc924ef6c39f0546c322ad76c04e6b36bd5f27e6bd2e2586b6bf2b36aa2d3e66a8e1dd06a838aac6a2d79a06a23b1726a1cb4c06a095bf869ef661769c9d52e69b0b01f69a43564694aa1396941161068748ac968427ea36799c945673c306d671c2b1f66d8925066b8c54966b0db306634bc9365fdee65658bf601
  | 6, 9 => 0x84f6efe5849bc383836eb40b835133ed832f67db832e0deb823753ee8205851e81cf5e3f81abfb49819d597b8126f7ca80eb716080b259ce80a439668080b267806ccb918022c93c8016ee7a7ff8d0147fe93a4d7f7e97a27f69a5b77ea9d99d7e94219f7e4564817dc40fb87d994e3e7d5998037d5887e97ccc39e87c6716857c25d7807b8beeec7b42bca67aeb4fc67aa0764f7a64f6aa7a48bc6b79adb4de7974031c7908f7997907677478ddbfcf789eb812784e678077ebfe3c77e0e6877721b7217697ab25765124f2763ff351763201c276147b1175f570d075d5e18975ac656d7581871d755d8c407549717c7506564a74a965d47485a5fc7416534a
  | 6, 10 => 0x9b17b77f9ad8d82b9a8b66b29a7cd2b69a2794ca9a16bfa099eda55f99d99e1a99b8d90099acd14b997655e59956bf309938825998f5f98898dcea149863841d9791b448974cda2c96fd1d4396f48f3296b60845964c15f19579b3d8953b599f94ef8a3f94e6c5f99469471c944488199315dbb792fdcce492fa27e8922612dc91cf23a391ae8ef1908cc9b3907411b28f18e73c8ee7e14a8edf76398e37ab9a8e35bc018da31c958d968ddd8cac7e988c7f21338bb47e6a8ba969d68ba800248ba040158af9fa6b8a179cc58a035ca689fbd0a0893f5f9688fd4b2588f2600a88f0261588327fcd880597688781398c86ff43cd8629e9e786171e0285264abf
  | 6, 11 => 0xa93b1214a92a362ea929adada927c0f5a8cae7baa8c85a65a8abf1dfa89a431aa81251e7a78e8fd4a77415b4a73b72e2a6d5b71ca68dc8a4a62fb155a60d45cba5e0c169a5cb3442a5be6deda56f1b36a552e124a5407aeba5135cc6a4f41bada4f34fd9a4e7dde0a49eddc1a4751d2ca4378e85a4101a8da3a64eeba386f950a3625697a35dfd80a346844aa2577adea25466d9a1da5421a1801a50a0e254b8a0acecc0a0a8b17ba06f43b9a055245aa0071ddf9f87fd439f74a5399f0ce6cb9f03628d9efda9739efceaff9ee6a9b89e97aa299e47d7849e37b6179e09698f9db87ca19da1166a9d6f4d7a9be19a589bc4794a9b8fbf919b63666c9b1b7cb0
  | 6, 12 => 0xbc3f58a7bc1a5bf4bc193538bbfca096bbd66d1abb9cafb3bb040b50bae4845cbad6f786baa62d62ba1c0538ba0a7913b9f0cb6db9ecf31fb9c31740b96c0169b908468bb8b14bb4b89efff1b86a4547b72c2a12b6cee3e5b6cae218b5892136b5623950b4ae54e5b4910296b48683ebb34b947bb2d489a2b2c66eccb26b9edbb220f209b1f7a2c0b194ffd9b189e8a4b0f3159bb0bee63caffd8fefafbe31fdaf66aed3aedbdd6daed760e8ae980845ae6ff92bae48e4afadf348c9adc09dfcadbc5f97adb8f60aad36a4c9ad2d77dcaccce8caac3d6479aba5f93cab1edc20aaf9e617aa7b8960aa7139d9a9f0b5d9a9ce0e5aa9c8efe3a9b2bdc6a9a2cde2
  | 6, 13 => 0xd3792f3dd333d4f2d2bc801fd1b9e602d1aa087dd0a61432d06e9c36cf25287fcef606f8ceb8f71dce65c855ce128a4acdf7c1bfcd7a0311cc6cfe38cc329e1ccc2d8effcc1e96c7cb5080c0caf107eecaec7935cae8120fca950e0eca21a04dc9d89cdac99717ecc97494eec8a4aaffc839cecdc70f5445c702db93c6f02cb3c6d38dfec65796d7c654d382c652cae1c622c40fc610ff2bc54ebf28c473535bc3723c38c337cf12c2efae0ac2deca23c2a75462c293216dc28746abc2624633c1c27002c19a11dbc195e020c1650b7dc09f9c82c07f1144c04f002ebf683e9dbf1fdd64bf09a964bee8f0f8bed0e5d2be93b30cbe0975f7bca769bbbca48a75
  | 6, 14 => 0xe4e111bfe4cd34b0e4b6019be48e71d5e3041321e254911ae241ab93e224e599e1e77b3be147a570e11b20e0e0ed6cb3e0ed24d5e0bd796de0a20fcfe098d358e055cfe6dfbcfb42df9879e8df070e42deb2fa7cde35133bde2d0453ddf91e84ddc50fb9dd642065dd54fb81dd45dd7fdcfa7015dc89f692dbe65afcdb7deabadb6cdf4ddb641de1dafd3920daad8765da8b6163da7c7e71da76447dd9fd1cded9dc6dc2d956a5c0d8d69ad1d8af77c7d8532c02d7ebff10d75f766fd6dfddc1d65f4595d62d2eb4d6291bb4d62794c3d624bde5d6218a61d615f070d60fa0ffd5f9e096d5eb6d43d5de86efd5bb774bd588acfad4ee9bbed446e716d3a549ea
  | 6, 15 => 0xf9eb2e5cf99d33caf917c882f8e86ffff8da5e68f88944bdf86f6741f7dfb9faf67e6768f64ae50df5fb601bf5f3122bf55fb902f54b6f67f51e0313f50a7b16f4c18bf6f45d2b14f42f7dfdf40f1a38f40954d0f3ecf1a2f3c4784df2cecc42f2962db4f25dc3abf237aa19f1f240a1f1b5097cf136b199f0b73739f0563703f02553f3efbd2108ef75e924eebbd64fee735db2ee60129dedf1bb87ed9e4901ed31e586ecf83e04ec6cc820eb5eef8bead5e656eab9cd3cea9874eeea3f6ddae9fb4e7de9b3d13be971486ae93452b4e926fc69e86e6a1fe8085e99e8058008e7ea980fe7b0421ce7a830f1e6a09278e69a928ce63d31e8e57b74ede54dc0c0
  | 6, 16 => 0xffa37c1bff567200ff4c8e9fff3adc77fea4e0d4fe425febfe404cb8fdf3153ffdac6673fd59a49cfd0d76abfd0083f8fce5ccbefcdf7d4dfc8e217afc8831ecfc61239efbfd8da8fba4d20cfb4886cefad8549dfac3babafa8da8a3fa8bed20fa4aa531
  | 7, 0 => 0x1c1c39551bc1582e1ba7ba601b1985b61b0a25411af012ed1a932b17194ada491905e09018f8f58318f3d9861810845317be3d9c17b1a6071766152816e385cb1698922315dbc53615803d5e1540ca3914a7557f13d4c3ef12b365671216081511db816611502c29114b1210105f9bcf100d2640100a5de30faeeb520ece9a020df6b5990d944fd00d763ea00ce010510c5657530b780aae0b7223d10b07501d0ab11eaf09ccb221099ae9f50790033e0742099c072d959006f7c6d9069f9c3206739b1d05e845e004ce627904430d3c043752820419a9cd03c96992025cb0ca022acfee02254e5301f1fcf401d64925015f4d66014f8f1f00d3f82900ad6a6d
  | 7, 1 => 0x3ea8905d3e012c293dabee3d3da52a5f3d91ae963c87dd603c5a29333b915ddb3ae0f2ae38f797d238b001f2385e4bea382d64383810730937b3dcbf3764b640371e722c35a11b1934a4666b32a6645e32a636ca326c4fe83263cfac31012bba3072015d304096482ff0b6b22f692ff82ede17722d485a7b2c986d552c110c782bb68be32b028c7a2a9ec77b2a9945e02a5dda122a11533f296695772943e64b29329e1b28dd602f279c8b0c26a23e2c25816e38254aa14124875ca82379de5d22f058df225ce9332227433a218303922130870c206ed5aa20154fce1f8b4e681f005cce1e5ac8c61e55eda31d781eda1d7664661cb9891a1c5042801c228e53
  | 7, 2 => 0x62286f36618dcf6a5f82567c5eff940f5ec09ab15dcbfae55c9aa8405c3a874c5c17a32d5a68d83e58ddde7b5852893e57d01e8c57a26a5f579b6ab6576c39c3574c720b5690a35355fc775355a7396754a2078b53876df651e70378518faa6d5161f64050a99c3d5069bc474fa0cad84f6502714f1b07b14c04537a4ba01e7b4b57cbcd4b43e6224ad0e0c04a5f1ad64a45ecda49f0aeee4947acae490d4c924868052e485ac5cc482b2f3647902e1e46f005c346ac07c8467e4f2b4679405046314f9f4629113f457f597545638a34451ac60143fba86743c7a5f443954a814351393c433de13242fbfb5042d7f18e427c17963f7643833f65af193eda51e2
  | 7, 3 => 0x80b259ce8080b2677fd959a87f271ce67ef835917ef5f0e77e20cf417d67babb7d5887e97d4b9f487d1deb1b7b8beeec7b6e7d977b36b1007ac8abc17abb34437aa2f2217a8c125b79b4a93c79a5e3d47962e062793666417915795b779eba8a7763b28c767ad1567677e24075ed0b8d74390d817416534a73c1155e739aca6a7257b12a71d0712071433f0a709f26c3703f3c0f6fee926f6f23651b6eccfbb86e9f478b6dd2901b6d82d8126d5a564b6bf1dd696ab807216a9646bd6a838aac69c1c48a6945fbde6892d293688283086878f6cd6669455065b1694a659b251465556d1964d755c66325e0b16320ab1b6309964062c9df2d629d5b7f62562363
  | 7, 4 => 0xa8d942eca65ee6fca60d45cba5d5264fa5d397d9a548429ca4c67b94a481ab83a3f8f0b6a2e02fdca29cbfdba2630654a25f47d8a20dc8689ee3bf5e9e97aa299e6e96d89e586a219d9022c99c94d5f39c8a4ad79b6a943a99164b2697e0436c96f48f3296c5a9d796c56a93963cd789961a872794b71df094a247a4931ebe98930631e292fdcce49259439291a12efe90ecee5a90ecca768effea828e86e3178e5ff1da8e4147778e1d46688e13934a8dec098b8d91f12b8d773b738b696b178b08465b8a97a7968972e6b48963477f88c194bb868b154b85eaa4858510a7bc844d2d3c82a3eafa82a35357822f59b5822306d681d6074a817b7a9b80e36640
  | 7, 5 => 0xd05c61bccfde27a2cebec51dcce45d33cc102732cacee372ca79a586ca438e35c9ee5049c9e5ff22c9b84af5c9b74744c8d3b478c840c67ec839cecdc8131251c70ba1b6c4673a31c3de8bc7c0f74c09c09f9c82bed0e5d2bebe9f57bea631b8be8f8ecebe8e7eb4bc8a3c05bc5c87d8bbd66d1ab9ecf31fb8c29e56b894ea29b890f4c8b8901199b7548f2bb7419924b730a697b7133542b6ff513fb6b7ab8bb65febeeb5958867b58b6df3b567d43ab448b4a8b41437a2b13d53e9b0a8fdb7b0457b54b017c727afbb0af5af7b895fae6ff92bae39f5c5ae15d251ad7528cbabb6540fab5a97b3ab1d5773aacf4276aa0bf355a9d4e37aa9b6b569a9a2cde2
  | 7, 6 => 0xfc336ea1fc2a5a77fc194177fbfd8da8fb4886cefb32f687fa7c6152f9d4f6bcf917d800f88c82c3f805e098f5806632f5503a51f4c4e514f4a3a5d5f48cc598f434c944f3c4784df2f946d6f2b5d385f25dc3abf2232462f20ad487f197cf25f1540e32f0eb5010f011d438efbd2108efbc964cef75e924ef642440edd03e17ecd3174fec47c212eac3199ce65aa275e5b0ab00e59d83b9e47dfa97e47477bbe4709823e40b725ce1d5e60adfbcfb42dea8d01bde07bdffda32cb13d9db85b3d987545bd958c308d91cf544d854e7e3d82f0282d7ebff10d7793404d681480dd48d4a34d3cb1eb8d3a549ead1aa087dd19e2dbbd1603445d0b19fa8d09d8879
  | 7, 7 => 0xfefa9436fd477a07fcf791a2fce5ccbefc88ac8d
  | 8, 0 => 0xfc194177f4a3a5d5d82f0282d689c9decad33f65c70ba1b6c3de8bc7be8e7eb4a9bff0a69c8a4ad79c350ceb90ecee5a8b94a2a87d15ff18778eff3e709f26c3661921ec5fd8adcd513ef2334b5c35fd4ad0e0c037e1e1b62a9945e022f058df1d179d620ece9a020ea0e5d5
  | 9, 0 => 0x1d179d62
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xc4767e21ae3f21d2689c729d5ed61f9c48ed12fb4555745b33d9e99d14304ed5
  | 5, 0 => 0x116ac76410f5d1bf10dc9fb110d6fe1210c0b81c106c01cd104afba90f7e9c600efe83940eb523eb0e7586710e3d83880deced1a0de17a150ce9a5cd0cdc8b3e0cb9aa5d0c562f190b8ac7f90b3ac1ae0afa51330aca474e0ac681a00a92f58c0a1a707909d386eb096d548e0899083e08623f09080f0d2e07efbf7707e214d10794a6a0077d662907757e5f073d8bc106f87c9006c7623a06c1435805c572790594b035054bc3f4053a683a04f72bf904b70c99045aa215043c60a3042ad1e203d1b3df03b8faed0391bf5e02c29b1f02887339025cb0ca025a790f022188c0021ed5bf01d3ddf501b818ae00c0ed8c00b7d4a30071254d006367b90037279e
  | 5, 1 => 0x1fb50bea1eb6339c1eb284bd1e7e17261e4b49481e1d108e1e1143841e00caa11def92611d9f82741d7840a11d391a251d33e48b1d2d90381d1b430f1d179d621cfc5c441cd047371cbc66d31cb045581c8baca21c8843d31c7fea201c5268221c4362291b5e37641b0a25411a93b2631a2e68a51a156c2919de35a41955eba419432c1018f614f418dd141218cfe3a418bfc19b18829495185eae911827efc61815255417e8a03c17ca62161785e5a2170591a316fa052416751c741596f9cb158320f315349559141c8a8613e7d8ff13dab54713d0fd3213a96293138981aa12fb9516124fce911240586e123626da12321d31122eea961204d07211d790a4
  | 5, 2 => 0x334802693300662432b1de1832442a1a322a4deb3186921131143a2230d612fb30a88842300f775d2fe7710d2fd07dc02f4feb162eeb0d082e94892c2e8cde1c2e7dfbbd2d36d0d12c04302d2bf7cb892bf083c52ba050212a6230632a58130c29f829cd29f6b80c29e8e40129e73e5629a6da01294e1f2e28900c662889a53a287c92852871d2f92866db5828201f7027ffcd0227fab77927edf82127ad46e8275c4e93271e42402639f92a258823d025816e38255c8c1a2538b88b250635ae24d28ef32441e0802432e3f8241d40352354d66422e1b96422bdee33226c861721dce048219ece942194389820ec656b20736430206f80f4205de3f71ffd0a82
  | 5, 3 => 0x441f4d7b434fa3e34320dc6943108f22429b629d4297743d429692ed425bb0a342247663422366494219f1b341777c324166590441605c2b414f5b52411e31fa4105049840ab3d3240556c04405364e63f7643833f6f0e2a3f3868783ec26adb3e3eed323e2705903e08fd333dbcc6b13d9ce6043d74fe323d079b043ce41bde3bf8ca5c3bd86f2f3b915ddb3b4384893afe00033ae13ab63a13dd3139de992539aeff6d38feaaf638f797d238c8d637388830873841ebdf382cf50937f59fec37e191e0376145c036f7bc4a36a8f1d3368aa2783687369e367e88a535d4157635c906cc35a519f934e66e2334d058c13461bc9633831bd0334f737d33484e54
  | 5, 4 => 0x58db382b58b3dc705819458d57780f6456e2a98056d32755565ae019550d3bcc54aaae21541d28e4540deba153da7f6953512e8352d0a8a9522b9d5551c37b4551c27d2f5163896650d4cbf750ad6223507167554fed593d4f446a934f22d8ea4f21daf74f1c91cb4ec228cb4e63ef344e4a46d64dd7e5fb4d58d7dd4cd725af4cd5331a4c8bb6eb4c0fb9964b2a8a2b4b21fed14ae75dad4a759b3e4a6eec3749af872a49469af3492a41f04916bcbf4908744f48d9e58c48a5e99448895e7748587f764856bd17481cd4a747b5397247902e1e4766390f470a271146314f9f45f3749445db68e845abc7054556782d44ee805944e94c3444440d57442aa78d
  | 5, 5 => 0x71416fe17045af8f7002be336ffbe31d6fc3458f6f835a886eeb27ce6e8afd2e6df946856dd2bb6e6d53bcac6d4603ce6d25e1036cda04d26cc63bcb6c5796876c5490cf6b783fb36b6f32c66a49ec8e696af16a68defb3268ba56b16892d2936879b0c56854f78867c7b0c76791221267724e63670ff78f66d1845f65fe6fd565e50b1765849a2664f2e48b64ab1018642421df625c59e9624ef2d46240d328618304186102ec9f60ca044260ac78b860a7b6105f7e58655f1d906f5ef83f0e5e9374d15e2e649d5e16bd5e5dffc2ab5da038ee5d8624a85d2a91d55c85fcb05c7283525c5b34be5b97ab0b5b110d365a922ae25a7b92005a59663359a76427
  | 5, 6 => 0x8970cfca8811f14b8773c668870c930c86bb111686b9b955866adfd98660be8085bf8cd88574e6fb852a00338481988b83f083368370146b82f2549f82d62b6e825e2a3181d1472f81bdf822819350218156e52f812542b280b663678025b2f37f0026817e53eab77e454f017e1dea4a7d7851ed7d71ff877b6e7d977b6d32637b3a391e7b0659c57ae9f81179fc201f79e5536d798b1992794f6e4578ecd2a278e3815d78d278ad78c001da7721b72176b6ab57769a16ec75ed0b8d75af308275516ed274c767ce7456f89b74559a0c74391bf1743116417414cec073d973f572e6635372d3fb7d72d00d7672648617722149d672070bd071bbccb471a5ed87
  | 5, 7 => 0xa740488da6f46985a5c3d278a57334c3a5483fbda54620a3a4dbcacba475855ea2a5eda8a24a3caea1f0d745a1d023b2a1792b7aa0d825e3a08f3c2c9f63e3d89ed77b369d8b93da9d1635349c06a4a99bec9c869b84390c9b1fe3c39afaa53b9a54b3a09a2e32fd99f26d3699b2021d9817fe1c97e4f51597c13f1697730cce96d89116957d47a79537ecce9527fa4f936596239357eba392b7601b928601a8924a1d8c9218c9e691abf43e91a071f3916dbe92916c249390e3a3c890c27d22909b58868f09124d8ed4fbb18ec25a588ea0a40d8e5ff1da8db968758d6e0e5d8d1a866e8c8d763f8bb7e9f58aa8d2a98a80f3eb89f0b868897e996e8972e6b4
  | 5, 8 => 0xd633d68ed5e88f35d5a68282d5a4bf6dd261d26ed25a8b73d216d16ad18aac14d14ce9c1d0b7b447d0b4b40ed0a12846cabe0e4fca18995ac99717ecc839cecdc828ccd8c4954c93c3de2094c3b310ccc36dce4bc2c9ab76c2c78132c27aa094c21a9c93c1b9bbcdc1a38001be0975f7bd9f5b72bd4f1f43bd3f2618bd31d920bcccb0a7bc7e0878bc13c2bebb2f5334bab214f3ba696129ba629c38b7cdad39b77ef059b64c1358b527f47ab4778ea0b4307267b41437a2b3eb7770b3d4b812b3267a72b0a979e5afd7a026afa0c4b6af5c4307aec8478aad009880acafec32ac53cc23ac205c6fab99fefcab1d5773a9a893caa946d580a91dfdf3a7eca72d
  | 5, 9 => 0xfe53172bfd3eed1afd134f5bfcd79341fa0fb8ebf8773f34f574c411f3c4784df3b0cfc2f111d68aef642440ed83b317ed56ac1fed2a6161e866591de7c9c6e9e4709823e3efef21e360a21ee24854dfe1f21cf9e1ec268ee0071d09dea1b870de772166dbcf3222db2fd685db2ed0eed951e1fcd8f713e4d64dc018
  | 6, 0 => 0x69ead7a067612020675f00606747ebe06699c9e065d120a061c8d010602943e05fec2cd05d34c4705d2562e059422500581664105725612055cd66c055757b3052c5c6b04f2aaf704e1bbe204c4ffa104c2996904b6033e04942b4d0481bdc60478266204598a2904441f71042b0568041bbad9040b6f3303f2c59e03ea51f603bc160e0385dc2803603cc303570a8202d15be202b9f730029a2e2c02955ed1027e707702744d12025cb0ca01fdf71201ec7d3301a174fa0187f3b4018676c101716ca4016cf9b701382d71012dd55d012d8bed010ff41d00ea751600d7798f00b4fc3d00a9244b0093289a00748e59006367b90055a85c00324c560019b970
  | 6, 1 => 0xe630aca0e5900ac0e506f490e4169e00df6b5990de422fe0de2d11f0dd3d2550d2bca480cd553cd0cd445d20c6be79c0c4fcee60c294b270c1c92fc0c1866e40bf2fe8e0bef324a0bcdc8850bb0773d0b88cc750b8318890b37045d0b23595a0afe013b0af3c81c0a8fa39a0a76aa520a426d3a0a3bda310a3a60820a2fdfcf0a2ca8ba0a2bc0cd0a09b3e50a0410940a027adf09e393d109d2f87f09d1558a09ccb22109c730f0099ee688097437a8096b6e88096b27880966d52e0908f39908e68f9008cd7eb108cd5a8508bce11008760a3b0819000e0816d0db080f5bf607ba634d07873927076a25a5072bbdb90714966107141e680704233e06e7a4a2
  | 6, 2 => 0x180a8d0d180207cd17fb821217e1b4f61781b9f31772f5931715105f16f0b2be16dbc63916c4046316786aa9161b39f815a439bb159fd75c159b363e159ac9211573155015602c7a154db44a154c8cc215215bcc151d510a14d1022114cc971f1488d27b14838b1c143e1948141299581409e36813f4fc531304f53f12ff18be12faf0c312f8c3e0128fca42127ecb831266d76f122fd86112180cf811eebb1311dcec3611b4072211a81a811190e73d1186169b117b92a9117b6c351177bcf11166a916109be381108cf44c106c431210596688104de2620fcbce680fa98f5b0f9aa2600f9261550f59c0f80f2dedd70f1cc3a70ece9a020ea0e5d50e90bef7
  | 6, 3 => 0x1e696b911e2173301e1d61e81e07d7ad1de53c5f1dce97711db340d71d9529b01d9105b31d90d8541d74b0151d61df341d55b3f81d3b46671d179d621ccd14551cbc66d31cae4de71ca72cae1c8d5b451c5dd4a61c2e1ea41bfd3e441bfd3d691bdc67e81b8218411b416e7f1b2a8a9a1b0a25411b08451e1ae846ba1ac7017f1ab255d61aae4cd51a9a756d1a8743521a759cbc1a6cc9e11a2431f71a11eb571a0fa42e19eaa36019dec65d19a942a519898871198493f519709d9f196176d519483f051944673a1915814618ff717d18f8f58318e36e8918ddaf3c18cf94e418829495187c8e82187b230d1869d6e3185c32c118550252184cbeef18185335
  | 6, 4 => 0x25778a77253d1e3c24fbb60924f2648b24f195cf24eaa76a24cbefa224a630e024807e1e2468cb87244dc67b23e66a6523b2211e239f9114236e7e9423411b9d23303485232f6e262323dcc4232317682318a24922f058df22d57d2b22b27dd422a9776722913ce822852fac2265e93a2263b255225f2fab224a9752222750e622133f8f21d5d79a21a84fcb21a55d6b21a38fd3218d72bf214c121f213c4dc4211c0edb21043ec320f068a720e2e0be20c912ac2084048220168d3420154fce1fced6831fbe51cc1fa1c28c1f73d0151f7182ee1f6c53571f49b5f01f2a2d1a1f1c36911f01fc5d1ef2a86b1edebdba1ed9d58a1eb6339c1e8cf1931e7e1726
  | 6, 5 => 0x2e2f74d72de34c8e2d9ae2062d960caa2d8f372f2d8814f12d7eb3002d731abb2d43e99f2d3fd26b2d2521702d1aa64e2d1687702d0430532c7365f72c3270ef2c14eba92c0373d32bef65142bcf11372b7041802b5a29b52b5205302b33120e2b182a532b115e9b2b0802ca2b062f702a9ec77b2a9945e02a8b58782a80e0452a5b6ad52a1cb81329f338e029e901c2298a9aa82984e142298029e6294a1c0129490be72943e64b2913daa328a6b16828983594280b91ae27fd6fc827e7bf1e27912b562769b351272087ee271500b326c3bac926ab322026834240267a60fa266a1554265139cf26203b762612f9392603cf7725d7b61725d5c5ff25816e38
  | 6, 6 => 0x36de518336b3a21836a9739336844781365b256b35e832da35d0411035c49c8135935395357a890e354823a23526e03f3514242134e550f634d7d90934d058c134cda4263439f80a34386f02341c87183406c0a233f40c0133ac60d433a724cd33992bd2338a2c1b337f11f63360231433489f083331a72b332e60db3316b3d4330386503300662432fa1a953245996c32454d17322b4d9c320441e132040c7a31aaea3d3192260d312de91b3129ea45311abf4b30af52cf30714de930166969300f775d2fd6d32c2fcbcddc2f730b6a2f49f6582efaafbd2ec95e382e94adf52e83ffef2e7dfbbd2e7756ee2e4f7a0f2e41ee062e407cfd2e39fb092e372f4b
  | 6, 7 => 0x4105049840f4fcaa40bc8ae6409a8ea74024397740212e3b3f481bcd3eda51e23ea129cf3e9d6e233e9bf4393e9473e63e406d6e3e3deadc3e2705903e1fbc343df9e3233d5d087d3d529f8e3d3bb05c3d3877bb3cf4184c3c4b45373c20ab3d3c1b93dd3c0e4b683be873683b915ddb3b7861213b6953523b4f905c3b0b4a133b07f08f3ac74ed63ac1ccbe39c7cf0939aeff6d39a8634639a665813987e6c139566ab039472abe392ee028391d64243919769138f797d238f5915f38e580a538da07743853f62e38325980382cf509380d5f5637e84c3f37e1e1b637de22a237bfadc837a40b3937a406ab3764b640370c029836f92f5436f40a1036f2c917
  | 6, 8 => 0x4aaf16fd4a9305b54a7977934a397eb449a6cd36498a02d14936247e491baf334906469548f4e7a14860243e48172d1647f93ef347f1be7247d21e5647c29fef479585af47645d2c46e76f8046a5b1f44693b65c4691778c4689d65e4645e00146314f9f46118fdb45eb03f845db68e845db08ae45c6d95345a35f884581651f4518ef534505993144bb5b2644630943444a427b44159337440ba43a43e8cbea43e231f743cf0574438b0f72435e0f0a435751444320dc6942eaefaf42e5d97242d35b4042cda8b442c9d9dd428873b9427d31c4426556d3422863f542236649420f023c41faafc841e2166641dd76784183acff4178be2541500d5c413dfb82
  | 6, 9 => 0x535d1166535444ef52fa860a52ccb81552ab316e52aa64e752a48237529e050a526e66545219286851e400115172896a515eb87751448f07513ef233512d5684511995e05116cee25101172850c97f2950b5a32c50af3bae50945018508c00d550818781507167554ff2ed5d4f9f56634f8ab5284f6502714f6285f64f3e23544f300b6d4f2086314ee99c804ec228cb4e6a99434e4add614e41a31d4e11a9544db64de04d7914004d68e99b4d673a294d46d0824d0f68634ce1de384cbb3f874c5846634c3041504c1102054c0a0b1c4bf5dee04bb7c7f24b9f073d4b9823d64b92c82b4b84228c4b70295f4b5c35fd4b2ff1284b2a8a2b4b1e5af24ad0e0c0
  | 6, 10 => 0x5d3a7f2c5d287d145d234fb25d0df6d35ce0dd5e5cac75505c5b34be5c499bc45c40a68d5c38b3885c2bc61f5c0d861e5be15de95bd6c8f65bd1a3725bb1707a5b85bb6e5b4703995b04b93d5ad7c6395ac2d6365a9527645a8c5bea5a520d275a49cf335a09ac0159c9910459b1a5a759a89fbb59a89c9358adee525869062b58611e7e58580a365856aa8058559bbd58540b36582bd6f157f49e5b57bf195257977ec5576f51d8571884f056cadfad565ba22f564a22d2563a22f656249efb5613679555ea07f855bcaa0a55b8ec9b55b87fd055b611025507672254d7c5fb548cd090546f732c546f50f1545bedc754245f5353e3fbb453bd258753aa276b
  | 6, 11 => 0x6892d293687796ee6800f1a467e96cb767d5993967cd208f67a6024167a4082d678b55e26776540067687b94675542416751f302670f7cb966cc23c466bf03e4669594676676baba661921ec65ce215a654f156164ade61664742ab4645c4d35643ef72f640b0a2363da268e63ba77c46359555862d6c8b562a58ba9625b1280625a727261f5f17a61e7098a61cfd9a561bc530761b7b0e4615140f361095cdc6102ec9f610172f060eb645160848618606284656012784060100e7b60014f9b600070005fdcd2bd5fd8adcd5fbbae9e5fadbe545f9941215f1dfefd5e987e555e2c2a2d5e1900225e0c02b35dfe1bae5df30fd35de129865d9b456a5d4d2534
  | 6, 12 => 0x765b556376451bb07638955c75ed0b8d75d4c6b9756ce4b1752ecdfc7513bac5749350b674729a3174390d8174282ffe7393095a738493e3736d785d7337f17d72eff82572070bd071de1373718ee90571433f0a710136af709f26c370614bb8705f80a270148808700e5ba76ffefab66fbf89856fb8b2ac6ec86f316ddb50836dc9c9e46db9325a6db5235a6d86641e6d35b66f6d257a376cf7c60a6ce1d4bc6ccd6e346cba22406c79e78c6c5a70426c5796876c4d95ce6bd66cb16b73eb9c6b538dc26b3baba96b39658f6afd15826a8cabe46a7d88ac6a3526726a2b297f6a0c932769fe99f869e172f269d5f67669c1c48a6932adb06911c9b7689c4f2a
  | 6, 13 => 0x81d6074a81d1472f81bcb39b817a2053816541718147391480c86fbc80b75ae27ffb6c387fefc8447fa1b7f57f271ce67f26af497ef03cd07eb5fff07eb42ff87e592e2f7e2c54377e2aaab37e240e687e0363d37dd3a9b67d89b9db7d8911867d7851ed7d19a4c57d15ff187cefbd337c404cac7c0c77847bce61487bc5c70a7bb782ef7b958d817b9371b57b6e7d977b432a9b7b29e3547b20f5007b0886f77b0006277afc2f277ab726ff7a59efd77a2bc9097a0c0c0779dd6e5479c2a74479c2836279b4a93c79b241b778d9952678c9517878b153cf78a0a10b779204ec778eff3e778965437721c99676f92e5776e4f78976def618767cd55a767ad156
  | 6, 14 => 0x90e3a3c890db059290b74fe18fdceff58f878d2e8f5054888f4e2f948f4ba2318f4297f98f15a6c18f0e43548f05040e8e7d5a088e5ff1da8e35b6ab8e131dff8dd9366d8d9b66928d7833e88d3cd7a98cb1826c8cac17828c6e8c248c6de55b8c5cb9188b94a2a88b86f4fe8b6c816f8b1f4cd28a5dd3ce8a3d430389ac558689abbc0b89872a878972e6b4896f8b80894a96d98938ec128912082a89108d8d88eff2ad88d83dae87c5b5f0879fba998797d5b98778c3ca86c3305f865e4b0a8630547b86291a0c85e7797585bf8cd8858f12628498bc26844d2d3c8413ff11840d956d83c5dd5e83c4925083a3a15882f06ef9822f59b5820d7eca81dfa6a8
  | 6, 15 => 0x9fe2ff909fe250689ed77b369e10180c9df647869de4e7169dba0ae59d86ec5d9d1fc6439cfa61de9c8a4ad79c617d039c350ceb9c0974309bb3e8b29b3389639aea92899aa622789a88e09b9a5cf1479a00094e99f26d3699b2021d98f7287c98e3ed3a98a84d3598967c4f9883bfc69863d15b985766e7981b2e0f97ab6db3972d33d296d61af296474f5f9638c1eb963276a8962b12a595d7cc3495816f939568942f95590f049554282b954b55a594ccc48b9438ad5794358041939fa35a939daeb5939b78c2938d73ad937ea0a7936596239344552f933d1716931f93df92f351d892aaec4992a103909215ae5391d85b3e915da446915cb02c90ecee5a
  | 6, 16 => 0xb329e466b31ab171b2d30b9ab27fc86fb1ffaa12b1fd5cf4b1efa08fb1d9def4b1d0e57eb0f612f0b0811feeb06fc90bb05038c9afb91239af95d268aef60a1eaea55cf5ae2b9889ae0a7da6ae0947cfadacb9f6ad40fd43abd10e74ab490bf2ab1d5773aab0e09baa9bb6c0aa14605ea9bff0a6a9b851cfa9b31632a9a649cfa9795f94a93ad272a8f60839a8d650bca7fc4e32a7b27885a796ed00a77433d4a5dcff8da5c602f8a59dad4ea59d8015a59d65cba57334c3a54620a3a53bd591a4fc68d2a43d2b08a431a428a4023d8ca3f8f0b6a2eb4b04a2b495c5a2b15d20a29f18e5a24fba7fa160f490a0a6639fa0418f8ca03a7239a01fa3bb9fed1f6c
  | 6, 17 => 0xc8b242f3c8a0e47bc839b11fc7a6a7c2c7a199a8c76e6812c70ba1b6c6ec71b7c6d3823ac6ad9da7c50f3c89c4fe2995c4b33e62c49d327ec45accabc446b84dc40444c6c3de8bc7c391ee8dc378e13ac2eb1635c2278b4ac1d113a6c1a38001c1168054c107be92c0b68dcebfbc6065bf5724fcbf43bd35bf3ea95cbf288bbbbef6bbdebe8e7eb4bd9a3b85bd57b8fcbc810693bc40e524bb92b625bb657f16bb3bc731baf90dcebaaecd64ba5ff302ba1bb06cba026c52b9e9662ab9868aa6b983e93bb9314cbab85fc833b815075bb7e3f456b7da29ebb7ca9ec5b7c4cffab7b77f4fb7699ab9b7382960b7133542b5f485e1b526d434b41437a2b3c269ff
  | 6, 18 => 0xdba20d3cdb93751fdaa4d0f2da51bea1da0efbebd951e1fcd9287b16d91cf544d8679fdad8553644d847f878d831bbedd82f0282d7cef697d724c929d71e4edad6cca7c7d6a3d204d689c9ded4e16b5ed492b436d47c51bdd4388162d4188a48d3e65a59d2ee6a61d2340f7bd216d16ad1eedc85d19f926ad19e2dbbd0f3d63ad0edb239d0b4b40ed0a21db4d04c4cf9d03085b6d01ebcaacfe414cacfde27a2cfc8626dcfb479f1cf8ed6decf0eea92cf083cc2cede7bf6ce76e155cda079b9cd28ee0bccf1a6bbccb12295cc485c9dcc0575c9cb62c28ecad33f65caba5e6ccaa33ebcca17f59bc99ac18cc96f9096c955808bc953f5b7c9403a15c8c5c744
  | 6, 19 => 0xfa152feff9d4f6bcf7929578f76a9751f5c0234df5977cccf53cdfbdf4d3814bf4c506e1f4a3a5d5f477cbc4f32bc1eff11e49cef0f1569bf0b53d8af07c298af06f715ef00eb919ef9eafefef642440ef52a1faef43ce8fef07ba6fee8aa307ee5e5390ee5b9354ed56ac1febc0b5cfeac3199cea95f596ea4953a0ea2ebf1ee9cfa6e0e9c25c85e9122d8ee8a151e7e83835d2e81a1bfae7f91820e7ec662de7c9c6e9e6b4fcffe4709823e40c4d23e3590dc0e269ac95e2632002e215b717e1c28490e1421d76e1355e89e104ec55e0049949df9ce4d2df9acc22df1ad88bdee9e862de7dfbdcde3127f0dd93ac3edd19ba99dc68238bdc3953b6dc0a215e
  | 6, 20 => 0xff220f0bfdb6c0c9fd4837acfc7641d0fc2a5a77fc194177fb2c8681fa23f49f
  | 7, 0 => 0x1425ef78141fe0071410770713e5b59a13ca69a113babfe012f8c3e0122964b111a81a81118d17b11177bcf110f5808010caffd91048d9580fcbce680f74330a0f1fc34c0eea56dc0ecfd2f40ea0e5d50de422fe0da452a00d8cf9ff0d8a7f7c0d8508660d0921c70c9b499d0ab212310a2ca8ba09e42ab009be525c09119b5f08bde4ef08a6a9c7086317ae08063834074a0b5d072bbdb9071449c306d8ea4106494dc8061c8d0106124c830591d377055cd66c0543a886040c4cc1040b6f3303eddbd703dc53e6035f1721033162f402f0c35e0267141d024aaed401ec7d330174be5a0140517a012ef42b0057e27500445e29002471480019b970000ad39d
  | 7, 1 => 0x26cb1e1e26646179262ab85625f25ad725061f3624eaa76a24b0e14a243673592404bbe823dced7d23dbdfb3239f1b0c236fb413235c090b22e83e7022c544e822277df22139f5ef21074e462080f014207bf909207238df2047f69e2033a93c202a764b1ffd0a821ff8eaa61f29c2ff1ed5b3871e8ce06a1d95419e1d7537d51d179d621cd9c2571cbc6e9a1cb795e41ca72cae1c62d89c1c62056f1c5eac921b19ed2d1b1493a51b0945681ac7017f19fdf8ba19e031d819b539ee1993c4a319709d9f1968c2b91935c2ad192de5e11917df97183cf5ec180207cd17d68051179207501780d5fe174cf5f6169343dd1596f9cb14e910f014ca4f321479a152
  | 7, 2 => 0x3b7861213aabe4413a7e30143a13dd3139e40e3f395044ab39453b2b391d642438ee1fb138a9a9333832c40437e1e1b637717102375633fa3715bba336cadebd36882b943613d2043588a6fc357082ff3419f85e33d83d0b3319168132c08de5329d0956325b910d325007ce323bc50532016dec31c4b291319c8f7130c3e6762f5178d22f14051d2ee650f02e41ee062d9216a72d8639682d0b83fa2d0430532c936f952c725ed52c0f955c2be100c42bba57702b5d39a02b455bde2b2e4d712ad1a11b2a1e619429e7781e29d1ad1e29b9f8862998de56296b2a2929490be728cafaa62871ebb1287056c2280a7c3027f68bb6277dbe2f270a036c26ea0a7c
  | 7, 3 => 0x507167554f8776154f40911d4f3502a64f0fc4854ecda31e4e13c9394d3a17874d11cfd64d0f68634d0cf3bd4d04cf514c5a60264ba164b24b7238d74b5c35fd4b36d1f84b109b1b4ae75dad4adeb0fb4a0e1d6b49fadcbb491ccb1048f4e7a14883ce7348715c9647f12401470a531346cc7f9e469f8f3d4689d65e46757002467299ce464a3f0c45cf6f5245bb4b2b45690bcf4506cf2443f3233943a66a7b4335c3fa42f5eed342c83aa6427da1ec4197ba1140c6f6b93fecb31c3f615ddf3f0007bd3ed9cfee3e9d6e233e1fbc343e06536c3dbdef9d3dba9d333d5d087d3d5a29cd3d38f0303d13329d3ce57e703c5fb8483c454eed3bfda3e33bc43a35
  | 7, 4 => 0x6a40f8b669fe99f869b600296938afc1691847b1690ffd15679212476748fa00669806a366267a51662297b2661921ec65ce215a652fa3e264bdeab8645c6af5645191ea6425d0e864230d1763bf2bf563321d2262b45854629fff5061732010613fbaf160f64d0960aad6e15fd8adcd5f9a16ad5f059e3d5ef83f0e5d4d25345d2c90255c9924c05c8defeb5bb2fa7d5b96892a5afffa985a5889ea5856aa8058274cd157977ec55792f894577b92a95717adb05690ec3b5676901f566c1fe655fbb1c655076722540e457754093bba53b3f4fa538a5ef65363d64c534f13c452c1176152a482375170785d5142cddf513ef2335134f17a509ea6645086df0b
  | 7, 5 => 0x8b94a2a88b2b1af8896f8b808950541e88eff2ad888e3a9a888448d4882f0ae886a85fad85f56c65857d6b79849515d684456be182eeba95827636cd81ab2dbd814bf919809865ae807dce327f838ace7f6b08ef7ea29fa37d89b9db7d8328617d50b8437d1f7a347d1c3c727d15ff187ce6ec577c34a6717b77f3b87b0886f77ab726ff7a37b9347950f5457800ab30778eff3e7758343f7739803c7733219976ae2aff7549a52b73838108731c33507235632071e0253471a67c37719a2dca71845d4e712d7605705f80a26fd1ab766fca301e6e0a6caa6c5a70426c4a20b76c406f726c0936876bef1ecd6ba1a1186b9161a06b164bdb6aed01e66ada3db8
  | 7, 6 => 0xb59c86f3b52fe4b3b1325975b0a7c5dab082f8efaf98ac23adda1acbac34e227abd10e74abb732aeaadcbd8eaad04e28aabd983baab0e09baa793f0ca9bff0a6a9b31632a8fbbf9aa7f941d7a727ebb9a6883814a5a148c7a56a93dba431a428a3cbe1bfa2eb4b04a2b495c5a07e57aea00122a09d5b6a339cb6b9ff9c7421ac9c617d039c350ceb9c200adc9b76ed469b76c2d79b4939199aea9289999a00349989a4109977699998e3ed3a98e34b14987ebb9f97d0a163974a6e6196cdcf9196a8f6c19671a06596474f5f95b9eea395a85e9195274f36943996fd939fa35a939bbcdb91d19a0c916d5e25911ac7f690e491de90c58a0a90952c7a8dbe555e
  | 7, 7 => 0xf32bc1eff2c2b5abf01df1eeef5df852ee5e5390ee5b9354eca0479bec591026eb41d612e9122d8ee8a151e7e8917277e83835d2e7ec662de62cee48e557cddde479b24be44bfe1ee104ec55e0049949df2eae71dde74577dc62855bdbd5f6e8d8048941d689c9ded492b436d1c459c0d0abfae2d09fb404cf11e75acf083cc2ce32e14dccb12295cbab54a4cad33f65ca8aba9cca4ebe1eca055bc1c9c02640c8a737a2c7d0537ec7ab31eac7a13dfcc6d3823ac6bc3075c514432bc4ffdb0dc48a34fac1e43bf5bfbc6065bf3186f5bf182b31bf14b2c8bef6a0c4bebf66eebccfb5f2bc7a7806bb92b625bb7d27d1bb7058d2b9bfb245b9197811b656ae86
  | 7, 8 => 0xfd4cd55dfc5fdeb9fbcf30a9f89b7128f5c0234df4ea8d9df4333521f3e73998
  | 8, 0 => 0xf2c2b5ab48f4e7a13d5d087d11a81a8109119b5f040b6f33
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xa89904020032440e8062902800c5103a018a409403148128062902500c5205
  | 5, 0 => 0xa418a402852108040000002000c0105208804020000000c0064881d20412010000000b491008000000001800c9103409004020000000c00648815210d20142908400003204000084882800000030020a20800424410008288180000003a4082402000000080000000800000040021220740314810000000000000003a4082403481048029062900d10812010000000b49100802a020900800c9102000000040042440aa220100d1081201000000015020480298409008000000240900400000000100000001800c5103a4880402000000140060082000c0105a8988400000000100000000000000010000000800000008000000180109104
  | 5, 1 => 0x600000011826010000000002a4082400c82048000020080b04c0201a018a4000041440c000000080000005a68804020000000000000018000000000000008003204000000001d204120000192204411008040000000001091030018a20a000000000000001800c8101000000080041441400000020000000000000000000000000000001b14c42010000000a000000040062881d344020100000009483148058a62100d2041200a8880402003144128062900800000010000000a000000100000001000c010400000002003144129820900d00c5201a4880403481048018a6210080109102a4082400003204000000000d20c5201
  | 5, 2 => 0xa000000100000002d44802010018a206001004000000001000c0104a89904000000000000000008000000400000004c531080182601000010510300000006003004140062881800000030000000800000008006488180000004000000080031440c0040080800000020000000ac82108040000002000401010000000681200801826010000000003000000000000001400608810010910200000002411008040000000800c5103000000060032440c8220100d008520100000002c93208050240100d00c5200a80824020000000a9a20100800c11020020a206000000148220100b04c02010000000000324408000000280000000
  | 5, 3 => 0xa000000040000000104402000000000508320800000000253041200000000060000000c0064881001051040000000b483148029020900800000000000000a00000000006208080000003a6082400411008069820900000000052088040000000008000000110440200a89904020031040400000002148420100000000000000140000002000000040020a2074c1048040000000d3440200000000080000000c0000002d3041201a40824000032040000000025304120100000000003004100062881d344020100000006000000040064080800c91020008020041100806a264100000000040000000200000008006288180000003
  | 5, 4 => 0x60980402000000100000000d00c52040000000b51310802a26410080000005000000054420480400000028010910360980402004244140064881800c0104a40824020000000400000020000000100000002000000010a42100000c51050000000a000000080000002500c5201a018a4000041440e9020900544c42000000000800320401904090080000004000000060000000400640805310920100000004000000018a62100a14842000018a20b40314804008488253041200a61024000000001400000015308520000000004003204040082881800000024290840000000004000000080000001a418a40144204802906290000000000
  | 5, 5 => 0x20000000c0000002304c0200a899040348104802a240100d310920062988402000000140000002d3041201a60824004110080582601008000000200192206c93208000000001000000050000000600000000000000080000002a6880402c9320800006488180000005a89004000000000e80429008000000220880401403148028282100000c1102000000060000001680629008000000500000000000000100000002800000030018a207501048000060082000000010020a2060000001000000010000000500000004c5310806a26210080105103a608240200000002a264100544c4200a6212400003004140000002000c5105
  | 5, 6 => 0xa6212402852108040000001800c1102a6082402003004140000001800c91030000000685210800000000051081200000000040000000c0000000d44802010000000a000000040000001000c9103a6082403481048000000000d2440201a6102401442048000000002d204120000000005512008040000001000c9103a4082400003144129884900801051030000000485210806982090053440201208804014c204802806290000000002629884020000000c000000153081200a899040200000008006288180000003000000075110080400628828000000164990400000000069820900d4440201a2102402000000140000002324c8200
  | 5, 7 => 0x20a20a00000008000000100000003a6880400000000140000001d44402010000000200000000000000120480201000000054d4108000000000d108120100000005502148000000001800c810064990402000000140060082b20842006298840000000008000000180000004000000040000000c0000001520c520000000000000000040000001800c010500000006000000140000002524402000020220400000012a2201003208420100000000852108000000002800000040018020b511008029884900d3041200002022040000000ea2401005444020000000008000000000000002800000050018020b4c104802908690080000002
  | 5, 8 => 0xa8004400000000000062882d20c52010000000600000014000000280000004a408240149100804000000180105104000000020000000c006088152041200a81084014c104800000000100000000a60824034c104800000000280000002208804014831480400000010000000300000009442048050240100d3081201a48804020032440e906290053109200a2102400000000040000002530812016098040151100802a262100540c520040900400000000100000001000000010000000400320405926410080000003a610a40344204804008288190440200a0a1040140314800008088100000002208804014c2048040000000000c1102
  | 5, 9 => 0x8008088100000002208804000000000e9a2010053081201208804000000000e106410000000003629884000000000c0000001540c9200000000040000000c00000008000000300000004812008040000001000000050000000681200804000000100000003a408240200000014000000100000002
  | 6, 0 => 0x18a2020000000800000028000000100202202000000100064080800000010000c202003004040020880800000000010020200000008000000280000004000042000000000400000010008010100000008c531080400000018010d1000000000800304404000000000000003000000020000000400000015108120000000006003204040000001800c9103000000060000000c000000200000002000000060032440000000028000000300000004000000040000000800000040000000600414404000000080000002000000080031441400000008000000000004200000000100000000a04802010000000600000014000000100000004
  | 6, 1 => 0x2122000031040000070808008410000000004000000100000001800000030000000a00304408000000200000005002082020000001400000020000000200082202000000140080880800401010000c20200000012a220100800c4101000000060000000800000020010910200000004000000100000001000000040000000a000000080000001a0480201001082020030440400000008000a1000001c20000000000000000080000002a89904020000000c0000001800c01000000000a0000000800600808000000200000000000000140000001544c820000000004000000140000002800000050000000200000016806290000000003
  | 6, 2 => 0x4000000000003080800801000000000b4810480400000028000000100000006000000080000002000000020000000a000184040000000000000050000000a00000008000708053041201a60824000043440400000021044020000000002000000140000001800c91032088040200000004006008000000000a8990402000000040000000000000000018a206000000140007080d244020000000004002004000000000000000040001c2000000000982601000000000400000002000000100000001d344020000212204c5310800000000153440201a018a400000000040000001800000040000000600000008000000080080100
  | 6, 3 => 0xa00000010006288180000003a418a4020030440400000028010d100a408240200000010000000200000003000000060000001000000000000000500000006000000000000001214842010018020a0000000400000018000000042908400000384029a2010000000000000000060000000c0000002000000000000000a0031440c00000000000000100108202000484000000001304c02000000c2020004840000030800000000200000001512008040000000800000050000000600000000000108080000000000000040000001400000000000210000000002004104029020900000c51010000000600310400000000180000003
  | 6, 4 => 0x2000000140000002800c4101a88804000000001000000028000000200080202000484000000000d30812000000000800104400000000100000003000000000000000800000000000000400080202000000080064880800c81000000c20000000012a24010080041101000000020000000c0084080800061000020a208000000000000002800000020000000a000000100020080800000040000000400304400004008080000003000000080000000c0000000800000030000000600000014822010000006101000000080000000c00070800000000200000004000000080000001001091010000000400000010000000080000002
  | 6, 5 => 0xa000000140001080000000050020a2015110080000200800010110000190200000000110a42100800c1102000000080000000aa26410000000003000000060032040000000020010d100a60824000000000c0000001000c8101000000040000000000000010000000200000004001004000000002800000050008020000000008000000100002101000822000000000c000000280000003000000060000000c00000010001210000188202000000080005080800000020021a200000000069020900800000010000000a00000000002088053041201a60824020000000c0000002000061010002420148314804006408000000003
  | 6, 6 => 0x6c821080400000028000a1010000000a003204000064080d44c820100082200000000140000002800000030000000340314804004008000000004000000040000000c000000080000002a608240000210404002008000002100409004000000001000000018000000500192202000000100000001800c8100000000020000001000628800000000300000000852108000000002800000050000000a0000001400000018004010000000006000000100000001800c5100000000000000000c006288180002101001802000032040400000010000a101a62124020000000c0084080000000040000000000018402a26210000000005
  | 6, 7 => 0xa000284000064881000000030000000600038404000000180002100001902000000000c00050800000000100000004c932080000000010000000000004202000000040000001800000030000000000310404008288000000004000000060000000c00050808000000400000006000000068062900800841010000000a000284010a42100314c4201000000080041440000000008000000500000008000000080000000800000030000000400000014000000200000002000000040000000c0000002800000040020a20000000008000000100006101000000060030040400050800000a1000000000000000014000000280000001
  | 6, 8 => 0x21220600008400000000200000003001922060000000400000029044020100000000000000000000001800c010100000008002144040000001800000050008020350104806806290000000004000042000000000c000000180000000000000040000840000000018000000100000006c1300804004008080000003000000040000000e9a2010080000003000000080000001000000000000e1010000000600000008000000180002101629884020000000000000020000000000000008003244080000001800c0105000000080000001000400808000000300102202000000040000001000000000000420200000000000000080000003
  | 6, 9 => 0x802020041440c00000010000000520880402000000080000001544c42000000c200000000000000002800000056098040000018404000000100000002a210240000038404004288000000000a4082400002004040007080800c010000000002000000040000001000c11010000c20000018404000000180000002000000040000000c000000180000004a88804034d10080400408800010110100004200000000080000001000c4101000242000000000c00000018000000300000006000000040000001000000020000000a00000016a262100d308120000000000000000000003080000000020000000600000010004088000002100
  | 6, 10 => 0x800000015926410000000002a610240200000004000000000000002a8900400000000069220100800401010000000b512008040000001000841010021220200000008000000180000003a621240000000016a262100800851000000000400000010000000100000000000042020032040400000008004010100000006000484040000001800000020000000a00000008000000252041201000000020000001000000010000000000182204003204040000001000c410100100202000000000000002800000030000000400300400000000100000002649904014c21480400408800000e1010010a200000084028042900d4480200
  | 6, 11 => 0x400000000000000200000002a6212402000084040000001000000020000000a0000000a88409000010910000082202000000000000001544c8200000000088521080400000000000000200000005513208000000001000000030000000948314800000000100000003a621240000000006a22010080105103000000040000000e9840900000c910300000004000184040062080000c810100000008000000080082880000000050000000a003044069884900b04c02010020a208004044040000000530412010000000a0000000a9220100001051010000000800000010000000200000004000802020000000c000000100000004
  | 6, 12 => 0xa0000000400000020000000200000005491008000001080800401000000000a00300400000000180000003000000080010440000000010000000100000004000000140020080800c0100000000040000001000208800004110000000006000000040000000d1081200000000080030440800000020000000500208200000284040000000000c91030000000400000008000000100000002000000040000000c0020080800000020000000400000008000000000000000a6082400000284040000001000000000000000b4c20480000640808000000400212202000000000000002800c11020000000600038400000000080000002
  | 6, 13 => 0x400000004000000000000005000000040000000902401000000e1000018a2000030040400000000000000300014202000000080040880800000030008020000028404000108080000003a4880400000384000000001800c8100000000040000000c00000018000e100208804000000000c000000280000002000000040000000c000308080000002000000020000000800000018000000300000004000000080000001520c520000000006000384000000000000c41000001420200000008002088000000003000000060000000800010808000000300000002000000000000002800000010000000a00310400000000100000003
  | 6, 14 => 0xa0000000c0000001000000020000000a000000040000002800000020000420200000014000000280105103000000040000000c0000000000061000000000a0010440400000020008110100004202001004040000002800c11000000000800000000000000280000005001802080000000c000000180000000000000080000000c00000010000000200000005511008000000000204802010000000ac932080400000020008410100000008000000100062080800000020000000200314400000000180000003000000040021440400000010010d1010019020000000008008408000000000a418a40000000008000000080080100
  | 6, 15 => 0x4000000100000001520412010000000b481048000000001800000000000000600000008000308000000003000000000000000e8840900800000050000000400000008000000280000002001082000000000c0000002000000030000000600000014000000180085101000000040000000c0000000800000050000000600000004000000000000002a61024020000000c0000001000000010000000a000000040000001800021000018020a0000000c0000001000000020000000400000012a2401000000000100000006000000140003080800851010000000ac8204800004088080002101000000060000000c000000180000002
  | 6, 16 => 0xa0000000c006488000041101000000080000840000000010000000200000006000000080000002000c51010000000a00000008000000100000005a418a402000000040000002000000030000000800000014000000100000002000000040000000c00000010000000200000005491008040000001000000040000000a0000000c008088000000003000000040000000c00000020000000200190200000000080000002000c91020000c2000000000c0000002800000020000000600000008000000100000005000822020000000c000000100000005000000040000001400000015210d2000000000a0000000c000000180000005
  | 6, 17 => 0x40000000c006088100000001001802000000000000000018000000400000004000000129a2010000000003000000080000000c006288080084101000000040000000ea262100800000030000000400000014000000180000002000000080000000c0000001000000040000000600000004000000000000004000000040000000c0000001000000050000000600000000000000100000002002022020000001400000020000000262988401513108040062080000061010018a20800000004000000280000005000822020000001000000000000000300000004000000100003080800000020000000400000010000000200000004
  | 6, 18 => 0x40000000c0000001314c4201000000060000001400000018000000200000008000000100000001800841010000c20000000008000000180000004000000060000000c000000180000002000000060000000c0000001000000020001c200000000080000002800000050000000400000008000000180000005000000040000000c0000002800c01000010820000038400000308080000003000000040004840000000008008010000000004003244080000001801011000000000600310400000000100000003002022008120080400000018000000500000004000084008220100904402000000000744204800000000280000003
  | 6, 19 => 0x600000008000000280000002000000040000000800000018000000200000004000000080000001800000030000000600000006806290000000004000000060000000c0000001000000030000000800000008000000180000002000000060000000800000018000000300000006000000100000001800000040000000400000008000000100000002000000060000000800000018000000500000004000000080000001800000000020a200000000000000001800000026499040000018400000000180000002000000040030440000000028000000200000002000000140000002000000050019220200000008000000200000005
  | 6, 20 => 0x6000284000000001000000030000000600008401826010000000002
  | 7, 0 => 0x3104000000000000c01010000000200000010000000080000004000000000010040400000020000000200000000000000000000001001051000021220200320400006008000000001000000080000001000050800000000000000004000000140062880800000000000000a003204040000001800000000000000800324404000308000000002000000000000001400000008000000100000002003204040000001800000030000000a0000000c0003080000000010000000000000004004008000109100000000040030440000000018000000200000002000000080000002800000020008020000104404000000200101100
  | 7, 1 => 0x1822000000001000000000000e1010000c20000000010000000000000003000000040000000c00050800000000400202202004344000000001000c41010000000a0000000000408800000a10000004200002104040000001000121000001c20200000000004008000040100000142020000000c0000001000c0101000000000000000000000000000000200000004000384040000000000021010021a2020003840000000000000000000000002004044040000001000000020000000200210400006208080000003000000000000000c00000000000000500000002003204000007080000401000000000200028404000000000000002
  | 7, 2 => 0x600200400000000100000001000000040000000c0000001000000030000000200000004004288080000002000000040020440000030808000210000000006000000080000001800c11010000000400414400000000180000003000000000000000c00408808000000300000002000084040000001800c01000000000600200404000000080000000000000020001840400000018000000200000004000284000003080800c1101000000020000001000000018000000200000006000000100000001000000030001c202000000080000001000000030000000400000004000308000000002000042000000000c000000180085100
  | 7, 3 => 0x2000384000000000000000010000000200320400006008080000001000000060000000c00828808000000000188200001004000000002000000020000000600000010000000080040101000000080002840400000008000000000000008004244040000002000c0100000242020000000c0000001800411010000000600104400004288000002100000000040000000c000000100000000001902020000000800000010000000100000006000000000040880000021000000000000000010000000180000000000000000000000c00000010000000100000004002144000000001000000020000000600000008000000200000000
  | 7, 4 => 0x40000000000000020000000200000002003144000000000000841010010820000000008000000280000000000000040010440000000018000000100000008002004040000001800000020000000600000004000000080000003000000000000000c000308000000000000000080000000c0000000800000040000000600104400000000080000002000000060000840400070808000000300014202000000040020880800000030000000400038404002008000000002000000040000000800808808000000000000006000284040062080800000030018a200000000080001080800000030000000400000008000000100000003
  | 7, 5 => 0x40000001000000030000000a000000100003080000000000000000600000004004208000002100000000060000000c00000010000000400000004000000080000001800000020019220000000010000000180109101000000060002840000000010000000300108200000000000000000000000030000000400000008000000000000003000000020000000800000010000210100004200000000080000000000000010000c200000000000062880000000030010a20200000000000000180000002000000060000000c00000018000000300000004000000080000002800811010000000000008404000000000000002
  | 7, 6 => 0x60004840400420808000000000000000000000080003080000c11000000000400000008000000180000000000000020000000c00000010000000200000004000000080000001000000040000000600000008000000100000002000000000000000c00000010000e1000000000200314404000708000000002000000060000000000640800000000200000006000000080000001000000010018820000000014000000200006101000000060000000000400800000000300000000000000040000000000c9100000000000000000000600800000000200000006000000140000001800061000008220200000000000000200000001
  | 7, 7 => 0x60000000000000018001210100000006000000080000002000000030000000a00000008000000100000003000000060000001400000010000000200100200000000040000001800000020000000800000008000000180000000000000040000000c00000018000210000000006000000040000001000000020000000a00000008000000000000003000000020002840000648808000000300000000004044000086880000000040000000400000008000000100105101000000040000000800000020000000200000000004344000000001800121010000c202000000040000002000000040020a20200310404000000000000002
  | 7, 8 => 0x40000000c0000001000c8100000000040000000c000000100000002
  | 8, 0 => 0x200000000000000000000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 31
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def NN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 102
  | 5 => 568
  | 6 => 1049
  | 7 => 453
  | 8 => 27
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 8
  | 5 => 607
  | 6 => 1288
  | 7 => 520
  | 8 => 6
  | _ => 0
def facts : List SliceFact := [(Restriction8.dom, Restriction8.roots, Restriction8.goal, 7), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 7), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 6), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 6), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 6), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 464, 9, 64, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffff000000000000ffff0000, 16)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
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
private theorem tagChecked_456 : ∀ i, 456 ≤ i → i < 464 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 8 456 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 464 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36)) (range_split (range_split tagChecked_48 tagChecked_60) (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)))) (range_split (range_split (range_split tagChecked_108 tagChecked_120) (range_split tagChecked_132 (range_split tagChecked_144 tagChecked_156))) (range_split (range_split tagChecked_168 tagChecked_180) (range_split tagChecked_192 (range_split tagChecked_204 tagChecked_216))))) (range_split (range_split (range_split (range_split tagChecked_228 tagChecked_240) (range_split tagChecked_252 (range_split tagChecked_264 tagChecked_276))) (range_split (range_split tagChecked_288 tagChecked_300) (range_split tagChecked_312 (range_split tagChecked_324 tagChecked_336)))) (range_split (range_split (range_split tagChecked_348 tagChecked_360) (range_split tagChecked_372 (range_split tagChecked_384 tagChecked_396))) (range_split (range_split tagChecked_408 tagChecked_420) (range_split tagChecked_432 (range_split tagChecked_444 tagChecked_456))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 7 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 7 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → dat.check 3 i = true := z3_0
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 102 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 6 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 102 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36)) (range_split (range_split z4_48 z4_60) (range_split z4_72 (range_split z4_84 z4_96))))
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
private theorem z5_468 : ∀ i, 468 ≤ i → i < 480 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 492 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_492 : ∀ i, 492 ≤ i → i < 504 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_504 : ∀ i, 504 ≤ i → i < 516 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_516 : ∀ i, 516 ≤ i → i < 528 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 540 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_540 : ∀ i, 540 ≤ i → i < 552 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 540 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_552 : ∀ i, 552 ≤ i → i < 564 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_564 : ∀ i, 564 ≤ i → i < 568 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 4 564 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 568 → dat.check 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split z5_36 (range_split z5_48 z5_60))) (range_split (range_split z5_72 (range_split z5_84 z5_96)) (range_split z5_108 (range_split z5_120 z5_132)))) (range_split (range_split (range_split z5_144 (range_split z5_156 z5_168)) (range_split z5_180 (range_split z5_192 z5_204))) (range_split (range_split z5_216 (range_split z5_228 z5_240)) (range_split z5_252 (range_split z5_264 z5_276))))) (range_split (range_split (range_split (range_split z5_288 (range_split z5_300 z5_312)) (range_split z5_324 (range_split z5_336 z5_348))) (range_split (range_split z5_360 (range_split z5_372 z5_384)) (range_split z5_396 (range_split z5_408 z5_420)))) (range_split (range_split (range_split z5_432 (range_split z5_444 z5_456)) (range_split z5_468 (range_split z5_480 z5_492))) (range_split (range_split z5_504 (range_split z5_516 z5_528)) (range_split z5_540 (range_split z5_552 z5_564))))))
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
private theorem z6_792 : ∀ i, 792 ≤ i → i < 804 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_804 : ∀ i, 804 ≤ i → i < 816 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 804 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 828 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_828 : ∀ i, 828 ≤ i → i < 840 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 828 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_840 : ∀ i, 840 ≤ i → i < 852 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_852 : ∀ i, 852 ≤ i → i < 864 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 852 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 876 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_876 : ∀ i, 876 ≤ i → i < 888 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 876 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_888 : ∀ i, 888 ≤ i → i < 900 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_900 : ∀ i, 900 ≤ i → i < 912 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 900 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 924 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_924 : ∀ i, 924 ≤ i → i < 936 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 924 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_936 : ∀ i, 936 ≤ i → i < 948 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_948 : ∀ i, 948 ≤ i → i < 960 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 948 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 972 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_972 : ∀ i, 972 ≤ i → i < 984 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 972 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_984 : ∀ i, 984 ≤ i → i < 996 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_996 : ∀ i, 996 ≤ i → i < 1008 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 996 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1020 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1020 : ∀ i, 1020 ≤ i → i < 1032 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1020 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1032 : ∀ i, 1032 ≤ i → i < 1044 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1044 : ∀ i, 1044 ≤ i → i < 1049 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 5 1044 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1049 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48))) (range_split (range_split z6_60 (range_split z6_72 z6_84)) (range_split z6_96 (range_split z6_108 z6_120)))) (range_split (range_split (range_split z6_132 z6_144) (range_split z6_156 (range_split z6_168 z6_180))) (range_split (range_split z6_192 (range_split z6_204 z6_216)) (range_split z6_228 (range_split z6_240 z6_252))))) (range_split (range_split (range_split (range_split z6_264 z6_276) (range_split z6_288 (range_split z6_300 z6_312))) (range_split (range_split z6_324 (range_split z6_336 z6_348)) (range_split z6_360 (range_split z6_372 z6_384)))) (range_split (range_split (range_split z6_396 z6_408) (range_split z6_420 (range_split z6_432 z6_444))) (range_split (range_split z6_456 (range_split z6_468 z6_480)) (range_split z6_492 (range_split z6_504 z6_516)))))) (range_split (range_split (range_split (range_split (range_split z6_528 z6_540) (range_split z6_552 (range_split z6_564 z6_576))) (range_split (range_split z6_588 (range_split z6_600 z6_612)) (range_split z6_624 (range_split z6_636 z6_648)))) (range_split (range_split (range_split z6_660 z6_672) (range_split z6_684 (range_split z6_696 z6_708))) (range_split (range_split z6_720 (range_split z6_732 z6_744)) (range_split z6_756 (range_split z6_768 z6_780))))) (range_split (range_split (range_split (range_split z6_792 z6_804) (range_split z6_816 (range_split z6_828 z6_840))) (range_split (range_split z6_852 (range_split z6_864 z6_876)) (range_split z6_888 (range_split z6_900 z6_912)))) (range_split (range_split (range_split z6_924 z6_936) (range_split z6_948 (range_split z6_960 z6_972))) (range_split (range_split z6_984 (range_split z6_996 z6_1008)) (range_split z6_1020 (range_split z6_1032 z6_1044)))))))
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
private theorem z7_444 : ∀ i, 444 ≤ i → i < 453 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 9 444 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 453 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 z7_36)) (range_split (range_split z7_48 z7_60) (range_split z7_72 (range_split z7_84 z7_96)))) (range_split (range_split (range_split z7_108 z7_120) (range_split z7_132 (range_split z7_144 z7_156))) (range_split (range_split z7_168 z7_180) (range_split z7_192 (range_split z7_204 z7_216))))) (range_split (range_split (range_split (range_split z7_228 z7_240) (range_split z7_252 z7_264)) (range_split (range_split z7_276 z7_288) (range_split z7_300 (range_split z7_312 z7_324)))) (range_split (range_split (range_split z7_336 z7_348) (range_split z7_360 (range_split z7_372 z7_384))) (range_split (range_split z7_396 z7_408) (range_split z7_420 (range_split z7_432 z7_444))))))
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
private theorem z8_24 : ∀ i, 24 ≤ i → i < 27 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 3 24 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 27 → dat.check 8 i = true := (range_split z8_0 (range_split z8_12 z8_24))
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
end Restriction16
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeac8e8c8e8c8e8c8eac8e8c8e8c8e888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340282366920938463444927863358058659840, 6, 70)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (312082531822081236563368676071037266056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [13, 0]⟩, ⟨.and, [12, 2]⟩, ⟨.and, [15, 1]⟩, ⟨.or, [16, 14]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115273

theorem PEqualNP.Outside.L_meta_115273 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312082531822081236563368676071037266056 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312082531822081236563368676071037266056 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312082531822081236563368676071037266056 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312082531822081236563368676071037266056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115273.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [13, 0]⟩, ⟨.and, [12, 2]⟩, ⟨.and, [15, 1]⟩, ⟨.or, [16, 14]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
