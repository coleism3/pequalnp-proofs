import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114856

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
def dom : Nat := 0x2020202020202020202020202020202
def goal : Nat := 0x2000200020000000200000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(2658496557008018513668235278935917056, 49, 57)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xa000a000a000a000a000a000a000a00
def goal : Nat := 0xa000a000a0000000a00000008000000
def roots : List Nat := [272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(10633986228032074054672941115743668224, 25, 27)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xa0a0a0a000000000a0a0a0a00000000
def goal : Nat := 0xa080a00000000000a08000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (35, 51), (41, 57), (41, 105), (43, 59), (43, 107), (49, 51), (49, 57), (97, 105), (99, 107), (99, 115), (113, 115), (113, 121),
  (33, 51), (33, 57), (33, 59), (33, 105), (33, 107), (33, 115), (33, 121), (35, 123), (41, 123), (43, 123), (49, 123), (97, 123),
  (99, 123), (113, 123), (33, 123)]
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
end Restriction3
namespace Restriction4
def dom : Nat := 0xa0a0a0a0a0a0a0a0000000000000000
def goal : Nat := 0xa080a000a0800000000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction4
namespace Restriction5
def dom : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def goal : Nat := 0xa080a000a0800000a08000008080000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (3, 19), (11, 27), (17, 19), (25, 27), (25, 57), (25, 89), (35, 51), (41, 57), (41, 105), (43, 59), (43, 107), (49, 51),
  (49, 57), (67, 83), (73, 89), (73, 105), (75, 91), (75, 107), (81, 83), (81, 89), (97, 105), (99, 107), (99, 115), (113, 115),
  (113, 121), (1, 19), (1, 27), (1, 51), (1, 57), (1, 59), (1, 83), (1, 89), (1, 91), (1, 105), (1, 107), (1, 115),
  (1, 121), (3, 123), (11, 123), (17, 123), (25, 123), (35, 123), (41, 123), (43, 123), (49, 123), (67, 123), (73, 123), (75, 123),
  (81, 123), (97, 123), (99, 123), (113, 123), (1, 123)]
def dictW : Nat → Nat
  | 0 => 0xa0a0a0a000000000000000000000000a0a00000a0a00000a0a00000a0a0000a0a00000a0a00000000000000000000a000a000a000a000a000a000a000a008080a0a08080a0a08080a0a08080a0a80808080808080808080808080808080000a0a00000a0a00000a0a00000a0a00000000a0a0a0a000000000a0a0a0a
  | 1 => 0xa0a0a0a0a0a0a0a0000000000000000a0a0a0a000000000a0a0a0a00000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xb773fff39f3e192a980018c990eddcfffce7cf871e1fffe0fe03f
  | 1 => 0x7000000f80000244600063060f120000031800000cd400003c7ba
  | 2 => 0x1fc00003ffc000e1e0001f01fc0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffff7b77bd7a7ffffb5bb9cb93c0000c00650a0000001c60d602f
  | 1 => 0xfffff00f942807fffe7ff35ebffffff3839ac041ffff7b53bd7ba
  | 2 => 0x3fffff83ffca41ffffe39f29fd0
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x986435
  | 5, 0 => 0x9842159864216987642698654260964205
  | 6, 0 => 0x986425
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0xfac34b61
  | 5, 0 => 0xd8e1b6a59599f46c3922e2002c7bce400a61f171
  | 6, 0 => 0x1d9a2c23
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xe313d5d3912792a41d9a2c2301708410
  | 5, 0 => 0xf946e598ee0838ead5d70808c0b43ddeb60ebae8a5b271077448f57f73d70a5e6847ff2f6650b01b5ffaa79459330c66466318c936de83a7324449a1258b61671d9a2c231996ede117cec76210b7431c
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xb3
  | 5, 0 => 0x541374024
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
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 4), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 10, 4, 124, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffffffff00000000, 32)]], false⟩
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
end Restriction5
namespace Restriction6
def dom : Nat := 0x22222222222222222222222222222222
def goal : Nat := 0x22002200220020002200200020002000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(42702100946941297375796029167908167712, 9, 13)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0x22002200220022002200220022002200
def goal : Nat := 0x22002200220020002200200020002000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(42535944912128296218691764462974672896, 9, 13)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def goal : Nat := 0xaa00aa00aa00a000aa00a000a800a000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(180777765876545258929439998967642359808, 25, 27)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xaaaa000000000000aaaa00000000
def goal : Nat := 0xaa80000000000000a08000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f0, 12)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction9
namespace Restriction10
def dom : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def goal : Nat := 0xaa800000a0800000a0800000a080
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3461478420248208909649582311342080, 73, 105)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xaaaaaaaa
def goal : Nat := 0xa888a080
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (3, 7), (3, 19), (5, 7), (5, 13), (9, 13), (11, 15), (11, 27), (17, 19), (21, 23), (21, 29), (25, 27), (25, 29),
  (1, 7), (1, 13), (1, 15), (1, 19), (1, 23), (1, 27), (1, 29), (3, 31), (5, 31), (9, 31), (11, 31), (17, 31),
  (21, 31), (25, 31), (1, 31)]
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
def dom : Nat := 0xaaaaaaaa00000000aaaaaaaa
def goal : Nat := 0xaa88a08000000000a888a080
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(52818774997211729013222932480, 25, 89)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def goal : Nat := 0xaa88aa8000000000aa88a08000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(213510504684994698646310283236165550080, 35, 39)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xaaaaaaaaaaaaaaaa
def goal : Nat := 0xaa88a080a888a080
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction12.lower
end Restriction14
namespace Restriction15
def dom : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def goal : Nat := 0xaa88aa80aa88a0800000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction13.lower
end Restriction15
namespace Restriction16
def dom : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal : Nat := 0xaa88aa80aa88a080aa88a080a888a080
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (3, 7), (3, 19), (5, 7), (5, 13), (9, 13), (11, 15), (11, 27), (17, 19), (21, 23), (21, 29), (25, 27), (25, 29),
  (25, 57), (25, 89), (35, 39), (35, 51), (37, 39), (37, 45), (41, 45), (41, 57), (41, 105), (43, 47), (43, 59), (43, 107),
  (49, 51), (49, 57), (53, 55), (53, 61), (67, 71), (67, 83), (69, 71), (69, 77), (73, 77), (73, 89), (73, 105), (75, 79),
  (75, 91), (75, 107), (81, 83), (81, 89), (85, 87), (85, 93), (97, 105), (99, 103), (99, 107), (99, 115), (101, 103), (101, 109),
  (113, 115), (113, 121), (117, 119), (117, 125), (1, 7), (1, 13), (1, 15), (1, 19), (1, 23), (1, 27), (1, 29), (1, 39),
  (1, 45), (1, 47), (1, 51), (1, 55), (1, 57), (1, 59), (1, 61), (1, 71), (1, 77), (1, 79), (1, 83), (1, 87),
  (1, 89), (1, 91), (1, 93), (1, 103), (1, 105), (1, 107), (1, 109), (1, 115), (1, 119), (1, 121), (1, 125), (3, 127),
  (5, 127), (9, 127), (11, 127), (17, 127), (21, 127), (25, 127), (35, 127), (37, 127), (41, 127), (43, 127), (49, 127), (53, 127),
  (67, 127), (69, 127), (73, 127), (75, 127), (81, 127), (85, 127), (97, 127), (99, 127), (101, 127), (113, 127), (117, 127), (1, 127)]
def dictW : Nat → Nat
  | 0 => 0xaa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aa0000aaaa0000aaaa0000aaaa0000aaaa0000aa000000aa000000aa000000aa000000222200002222000022220000222200000000aaaaaaaa00000000aaaaaaaa0000000000000000aaaaaaaaaaaaaaaa0000000000000000aa00aa00aa00aa00
  | 1 => 0xaa00aa00aa000000aa00aa00aa000000aa00aa0000000000aa00aa0000000000aa008800aa008800aa008800aa008800aa000000aa000000aa000000aa000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a08888aa888888aa888888aa888888aa888888888888888888888888888888888822222222222222222222222222222222
  | 2 => 0xaa888888aa888888aa888888aa888888aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa0000000000aa00aa00aa00aa00aa00a000a000a000aa00aa00aa00aa00aa00000000000000aa00aa00aa00aa008800880088008800aa00aa00aa00aa000000000000000000aa00aa00aa00a000aa00aa00a000a000
  | 3 => 0xaaaa8888aaaa8888aaaa8888aaaa8888aaaa888888888888aaaa888888888888aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa00000000000000000000aaaa000000000000aaaa000000000000aa88aa88aa88aa88aa88aa8888888888aa88aa88aa88aa888888888888888888aa88aa8888888888aa88aa8888888888
  | 4 => 0xaaaaaaa0a0a0a0a0aaaaa0a0a0a0a0a0aaaaaa00aaaaaa00aaaa0000aaaa0000aaaaaa00aaaa0000aaaaaa00aaaa0000aaaaaa00aaaa0000aa00aa0000000000aaaaaa00aaaa00000000000000000000aaaaaa00aa00aa00aaaa000000000000aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0
  | 5 => 0xaaaaaaaaaaaa0000aaaa0000aaaa0000aaaaaaaaaaaa00000000000000000000aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa888888888888888888888888aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaa000000000000aaaaaaaa000000000000000000000000aaaaaaa0aaaaa0a0a0a0a0a0a0a0a0a0
  | 6 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaa0a0a0a0a0a0aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaa00aa0000000000aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaa00000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x9461837fffffff0c407c01f001c83f03fffffffff003fff0003fff800fffffffffff000000fffffff000326000000000000000fc3c70
  | 1 => 0xfffcfffffffffffffffff03ffffff3cd9fffffffffffc0ff03c38f9cf3c7ffffffff0fc3ff0ffc07f00c306000000000003f00fc0070
  | 2 => 0x52289100000000cc300cc03030c08d346800000000383f30fcc073089244800000000383830e0c063f76dbb7ffffffffc7c7cf1f3f9c
  | 3 => 0x320000000000000000fc3c00000300000000000000000fc0000008224000000000003800e03c60000020000000000000000003c00
  | 4 => 0xc000000000000003f0000000000c204000000000003f00e0006000c000000000000003f00000000000300000000000000000fc0000
  | 5 => 0x89264800000000383830e0fc6300c326000000000003f00fc3c7000c300000000000003f00fc000000c000000000000003f00000000
  | 6 => 0x600c0000000000f00000f00000008d344800000000383f30fcc06308d244800000000383f30e0c063089344800000000383830fcc063
  | 7 => 0x6b9e7c80000000f3bf83fe0ffe3689e4480000000f38383fe0c063630c3800000000f03c00f003f8063000000000000f03c000000000
  | 8 => 0x63000000000000f03c00000000060cc0000000000f003f0f00000073289100000000fc3c0cc03030c722c9100000000fc300cf03030c
  | 9 => 0x722c9100000000fc300cf03030c63cc3800000000f03ff0f003f80630f3800000000f03c00ffc3f8063030000000000f03c000fc0000
  | 10 => 0x7c0fc000000000ffc000fffc0007c0c0000000000ffc000f0000007c000000000000ffc000000000073289100000000fc3c0cc03030c
  | 11 => 0x7f0c3800000000fffc00f003f807f000000000000fffc0000000007c9fc480000000ffc383fffc0637c924480000000ffc3830e0c063
  | 12 => 0x7ff24480000000ffffff0e0c0637ff00000000000ffffff00000007f0ff800000000fffc00fffff807f0fc000000000fffc00fffc000
  | 13 => 0x7fffc000000000fffffffffc0007ffc9100000000fffffff03030c7ffc3800000000fffffff003f807ff30000000000ffffff0fc0000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x50101020840580160018000000007f807f003dbf0002fff00000000007fff000000f6fdfff00000000007366000000a6e1e78
  | 1 => 0x18ff8cff56bdbf501efff000000188c8c99569407501c187000000078383870dc2dd0b7403d000000070303060942d80b60038
  | 2 => 0xffffffd4cbcbd7ccb09dc274b3dffffff9fafafbf5fd7df5f7c5ffffffff9aaeaebd5797875e1c5e700000065515142a86878a1e3a18
  | 3 => 0xffffffe7707360a96b60afe3e40ffffffe7007300a94240afe1000ffffffe2727264a12ba0ae83e60ffffffe0707060a02920a483e40
  | 4 => 0xffffffe7737000a96bf8ad83000ffffffe7732224a96bf80f02460ffffffe7730000a96bf80902000ffffffe7737346a96bf8afe3a38
  | 5 => 0xfffffffafefefdf7bfa7fe9ffe7ffffffe7737366a96bf8afe3e78ffffffe7737300a96bf8afe3000ffffffe7737346a96bf8afe3a38
  | 6 => 0xfffffff8007c00f20000f489000ffffffffffffbdffffffffff5e7ffffffffffaebdffffff5f1e5e7ffffffffaeffbdffd7c7fffd5e7
  | 7 => 0xfffffffafefefdf7bfa7fe9ffe7fffffffaaefebdf79787fe9d5e7fffffff87c7c78f23d22f48bfc2fffffff87c0000f23d220002000
  | 8 => 0xffffffff7c0000fb7f620902000ffffffff737c00fb6bf8fd8b000fffffffcffcbd7febdbfc276b3dfffffffccbffd7feb09df6fdb3d
  | 9 => 0xffffffffcbffd7fff2ddfffdb3dffffffff7f7c78fb7ffafd8bfc2ffffffff7c7f78fb7f62ffebfc2ffffffff7c7300fb7f62afe3000
  | 10 => 0xffffffff807f80ffc240fffd000ffffffff807c00ffc240fd89000ffffffff800000ffc2400900000ffffffffffcbd7ffffffcb76b3d
  | 11 => 0xfffffffffc7c78ffff62fd8bfc2fffffffffc0000ffff620902000ffffffffaeffbdffd7c7fffd5e7ffffffffaeaebdffd7c75f1c5e7
  | 12 => 0xffffffffffaebdffffff5f1e5e7ffffffffff8000ffffff0902000fffffffffc7ff8ffff62fffffc2fffffffffc7f80ffff62ffff000
  | 13 => 0xffffffffffff80ffffffffff000ffffffffffffd7ffffffffffb3dfffffffffffc78fffffffd8bfc2fffffffffff300ffffffafe3000
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x9dd6564d614094
  | 4, 0 => 0xa5d6962d759162c95db1816256a75958b5a1d58e256375858b5d6158e256b81d5095
  | 5, 0 => 0xc5b5912c96ca17563896cab75a58b6ca575858b68dd58e2c96add5932c96ae27562c96cb175858b6dab81d5896032c605895def7562c96cab7562ca6b9d58e2c96a5d5952c96
  | 6, 0 => 0x2b5912c915b7add5912c9702b58b24505b2add6162c97032acb24615b2add5d62c97032ae175625b2add58d2c97c9d58e2c905c0de97562c96cf275638b25f4c9d58e2c97032add6162d807562c90816cab79d58b25c075638b241602b7562c901b2add5922c97ceb75644b25c0cab58b20560327562c91d80cb07562c96cafadd58b25c0add2c91816cab99d58b25eb75644b2457ca575638b25c0c9d58b2026d7275638b25c0c9d58e2c86cab7562c90df2add58f2c97
  | 6, 1 => 0xcab75654b25f275858e2c97032add2c819b2add58b2447cada5d58b25c0c9d61638b6cacadd58b25c0bab7562c96cb175638b25c0d6b7162c96adf75644b25eb75b5912c97
  | 7, 0 => 0xcab74b2466cab7562c915c0cab7562c86caba5d58b25f2adf7562c97cab75c58b25c0cab58b2456df2add58b25f2c6b7562c97cab75630b25c0c9d58b2426cab75644b25f2add58b2417cf2add58b25c0add5912c96
  | 8, 0 => 0xcab7562c96
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x4356c2e6119f4325
  | 4, 0 => 0xbfb8965ca2f2f52474dffbcb691a110f3a2c649d29c3d62a09ff836405eaa635
  | 5, 0 => 0xf87ebde9d058d93ab25c52cdaa1e837b8f811dad869c903565c0b09a42e72b0018f9de3717ad3f79084a7c740582327b04a4a59201e3dd43
  | 6, 0 => 0xf48799b4e6965a37d6601e94d068fda8be28f073bb6d63a8b1e97998b07eee9ea8a47283a88adb42a24333779c98a0559825b956977916d49576fd659270a3438fef65858306f5567c3322467aac69b979e0198979b2a54e77a803326b1438c06747acb4581b47c356ec0e3c539c73645235fe7951846f244ea501534973fe45488d192147feae9c3b16fe1d22631db41882620017df1a0e0fdbcafe0c1848a30acc2b470799744403ea62f80138c046
  | 7, 0 => 0xf9ef2490ecbc64f9b373bd50ac7f26f777207e626ee431186d0304416c5661bf547ebb8f46660a772fa74e9f28691e8625ba629523824c3e02257861
  | 8, 0 => 0xd702c34c
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0x45d8f3b0
  | 4, 0 => 0xa2d9faba58e82bb23e6d4814178bd84c090d9e9d
  | 5, 0 => 0xd702c34cd418f3e3c8d39269c228b81abb6d63a8b989b970b4dcb5c2b07eee9ead0d80e199684f40958b098c926a61c991a0486a83ca52e57b6c1d48721136cb6b0ccc776747acb466c9038465396f1b5ed4f0285e7891b958a79dd0519646705186030b4dc24ac44dbb3a3c4a026407497296e94389d2f941cb5f9e3e1f29dc3cafcd353c560ef83b5b66b935a0b93d35932d2834357f9e316799ee2fded2ea2cfb650c2b6bdfcc251a709724c30eaf242bcf322346343a21a5f4f3217ad9ee1d91c19a1cc897791ca3609d1b33f7cf1986c69217fb95ce151c27fd120fcbac0fecd8d90c013e690a66c8ef08ad61de05be5ab304ba8fae02257861015eb97e
  | 5, 1 => 0xfb6e6f83fa9b509e
  | 6, 0 => 0x2f04f8f12e3af12c2dfae6e12d6a93482d67d2472cdc26522973ffa128af9f86288f84a028443bfa27c00026278547b1275f5d432744178c25ba629525b66ca125a97f8a252e45fe2511d9a524f52b422492e426234d192722a076a52235cf8821ccb0ff2159c47e1f8713971f73e4dc1e1e489d1e1cee9e1d4efd401cc897791c6723c31b8f1f451a8d12941a093bbf17fd21211755eb4216ee81cc16cf8ba315a7c22a1453fe281420d1f41414901213d7461513d05006137b1dc611ef6192101429e20b8c04240b71b20f0ad028640ac8d07509bf68f40804f56207e091f304a068f80304995502c7846902bfb31f029e728b0260107701b9713d00a4ddeb
  | 6, 1 => 0x86e4edf885b9e20c853f50178535cea08455b7c1830e23b182a4d4f6805f67c07d99c9fb7d5425307c8ed57a7b3ec42a7ad7cfe0739280f072b2317771c02eee7188bf8c70aeac086fa20fb26f3882cb6e1464b96da510496b7ba2366b107faf69bdd23666db70186628850b65df6b8d62c93bdd61c88bec5d8886fa5d49dd9f595da64158ca7a16564b2f55526c73e64f4a17074ee461ec4e4b6c914ded9f874b38d16749cae3c449a89e45484859bc4794a728471a153f4544de23429627b74032bb793fcaa8763f134f9d3ecdc0123e8f4a0c3d73f51f3c296db6378f1fa336b2012634ad1f87345c68a033d32a43336ba42632e49f2a30e48c90300ac254
  | 6, 2 => 0xfb511e4ffa01c2cff95da95df80929b2f5b8b4a7efccdc68ed3f0d0fecbc64f9e9db2893e7220f60de9cb3dfd702c34cd41f355dd0fcb399d04b61a4cb507998c74eb5c7c6d375f7c6d1a539c48e2564c1b1a392c10c02a4bf77e8f2bdfc9063bb774edab82b38deb0393976af62eea6ab763fb0a8f63ecea819fefba364c172a30679df9c723dc19c29f8989b05e59a9a06e62d9778c1e993c0d6d89017b3d68adb28c78ab6bfb78a5d308e882c6cd6
  | 7, 0 => 0xde9cb3dfd7a4cf54d77bbd76d702c34cd06d2d32bfaa9912bbee72eeb3badaffaedee261a528ac8f8d4cd8327e81189870686e705fb873b25f3a7b795a1c9b0257eb6e9c469d79d92f295229242761f201b9713d
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0xc5107
  | 4, 0 => 0xc51070018a20e0031441400860818010c103
  | 5, 0 => 0x410404000000280000005000000080000001000000018000000500182204000000180000003800c110200000005414108000000003800c81000000000c000000100000002d40c920084a104000000000a828210000000006a8990400000000080000001800000040000000c003104069a8410000101102001902014131080000000030010c103000000060000001ea064900000000020000000c000000180000002000000040000000b41410800008088100000005a0988400000000080000002000000020000000600404408008088142508200000000090d43080000000030010c103a098840000000010000000100000003
  | 5, 1 => 0x24350c200
  | 6, 0 => 0x2000000100000002800811000021820000000008000708000000001000000020000000c0064080000000050000000c0000000c00000030000000700000008004204000000001000c410000000004000284000000002801041000000000c000000180000003800000060000000a0000001800000038000000200000004000000100000000800000020019020000310400000000380000005000000020000001c000000200000003000000060031040000000010000000400188200000000140060880000000060000000a004104040000001800c410100000002003104000082080000000060020820200000008000000100000004
  | 6, 1 => 0x600000018000000100000000001822000041040000030800001210000000000000000080000001000000050000c2000000000000000008000000200000004000000080000003000000040000000a00028400006208000000003000042000000000c00000028000000400218200000000000000000800000040000000c0030440800000010000e10000000004000000080064880000c410000188200000000140000001000121000010820000000008000000100104100001082000000000000000020010c1000000000800000000000108000109100000000020000000c0001080000c41000000000600000018004088000000005
  | 6, 2 => 0x60000001400000028008110000014200004204000086880000000030000000a00028400000000080000000000000020000001800820800000e100001082000000000800620800000000200000004000000040000002800000010000000a00000004000308000000003000000000000000400000000000000300014200000000080000001000000030000000c000000000000001000000000020820000000008000000100012100
  | 7, 0 => 0x100000000000000040000000000000020000000000000000000000080000000000000000000000000000000000000200000000000000080000000000000000000000000000000000000080000002
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def NN : Nat → Nat
  | 3 => 2
  | 4 => 8
  | 5 => 14
  | 6 => 44
  | 7 => 15
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 66
  | 6 => 172
  | 7 => 21
  | _ => 0
def facts : List SliceFact := [(Restriction5.dom, Restriction5.roots, Restriction5.goal, 7), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 6), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 6), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 5), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 5), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 5), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 5), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 56, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffffffff00000000, 32)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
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
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 56 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 8 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 56 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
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
private theorem z5_12 : ∀ i, 12 ≤ i → i < 14 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 2 12 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → dat.check 5 i = true := (range_split z5_0 z5_12)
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
private theorem z6_36 : ∀ i, 36 ≤ i → i < 44 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 8 36 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 44 → dat.check 6 i = true := (range_split (range_split z6_0 z6_12) (range_split z6_24 z6_36))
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
  · intro i hi; change i < 0 at hi; omega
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
end Restriction16
namespace Restriction17
def dom : Nat := 0x33003300330033003300330033003300
def goal : Nat := 0x22002200220020002200200020002000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction6.lower
end Restriction17
namespace Restriction18
def dom : Nat := 0xf000f000f000f000f000f000f000f00
def goal : Nat := 0xa000a000a0000000a00000008000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(13292482785040092568341176394679585280, 26, 27)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xff00000000000000ff000000
def goal : Nat := 0xea00000000000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcccccccccccccccc, 62), (0xf0f0f0f000000000f0f0f0f0, 28), (0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction19
namespace Restriction20
def dom : Nat := 0xff000000ff000000ff000000ff000000
def goal : Nat := 0xea000000ea000000ea000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953138925153547608845486851159490560, 25, 57)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0xff00ff0000000000ff00ff00
def goal : Nat := 0xea00e00000000000e800e000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78918677504442992529097359360, 11, 27)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Restriction21
namespace Restriction22
def dom : Nat := 0xff00ff00ff00ff00
def goal : Nat := 0xea00e000e800e000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction21.lower
end Restriction22
namespace Restriction23
def dom : Nat := 0xff000000ff000000ff000000ff00
def goal : Nat := 0xea000000e0000000e0000000e000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction23
namespace Restriction24
def dom : Nat := 0xff00000000000000ff0000000000
def goal : Nat := 0xea00000000000000e00000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xf0f00000f0f00000f0f00000f0f0, 12)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction24
namespace Restriction25
def dom : Nat := 0xff00ff0000000000ff00ff0000000000
def goal : Nat := 0xea00ea0000000000ea00e00000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953138925153547608845486851159490560, 41, 57)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction24.lower)
end Restriction25
namespace Restriction26
def dom : Nat := 0xff00ff00ff00ff000000000000000000
def goal : Nat := 0xea00ea00ea00e0000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction25.lower
end Restriction26
namespace Restriction27
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xea00ea00ea00e000ea00e000e800e000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (9, 13), (10, 14), (11, 15), (11, 27), (12, 13), (12, 14), (25, 27), (25, 29), (25, 57), (25, 89), (26, 27), (26, 30),
  (28, 29), (28, 30), (41, 45), (41, 57), (41, 105), (42, 46), (43, 47), (43, 59), (43, 107), (44, 45), (44, 46), (56, 57),
  (58, 59), (58, 62), (60, 61), (60, 62), (73, 77), (73, 89), (73, 105), (74, 78), (75, 79), (75, 91), (75, 107), (76, 77),
  (76, 78), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (8, 13), (8, 14), (8, 15), (8, 27), (8, 29), (8, 30), (8, 45), (8, 46),
  (8, 47), (8, 57), (8, 59), (8, 61), (8, 62), (8, 77), (8, 78), (8, 79), (8, 89), (8, 91), (8, 93), (8, 94),
  (8, 105), (8, 107), (8, 109), (8, 110), (8, 121), (8, 123), (8, 125), (8, 126), (9, 127), (10, 127), (11, 127), (12, 127),
  (25, 127), (26, 127), (28, 127), (41, 127), (42, 127), (43, 127), (44, 127), (56, 127), (58, 127), (60, 127), (73, 127), (74, 127),
  (75, 127), (76, 127), (88, 127), (90, 127), (92, 127), (104, 127), (106, 127), (108, 127), (120, 127), (122, 127), (124, 127), (8, 127)]
def dictW : Nat → Nat
  | 0 => 0x330033003300330033003300330033000f000f000f000f000f000f000f000f00030003000300030003000300030003000000ff000000ff000000ff000000ff0000000000ff00ff0000000000ff00ff0000000000aa00aa0000000000aa00aa000000000000000000ff00ff00ff00ff0000000000000000000f000f000f000f00
  | 1 => 0xaa00aa00aa00aa000000000000000000aa00aa00a000a000aa00aa00a000a000aa00aa0000000000aa00aa0000000000aa00a000aa00a000aa00a000aa00a000aa000000aa000000aa000000aa000000a800a800a800a800a800a800a800a8005500ff005500ff005500ff005500ff0055005500550055005500550055005500
  | 2 => 0xee00cc00ee00cc00ee00cc00ee00cc00ea00ea00e800e000ea00ea00e800e000cc00cc00cc00cc00cc00cc00cc00cc00c800c000c800c000c800c000c800c000aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa0000000000aa00aa00aa00aa00a000a000a000a000aa00aa00aa00aa008800880088008800
  | 3 => 0xfa00fa00fa00fa00f000f000f000f000fa00fa00f000f000fa00fa00f000f000fa00f000fa00f000fa00f000fa00f000f000ff00f000ff00f000ff00f000ff00f000f000f000f000f000f000f000f000ee00ee00ee00ee00ee00ee00cc00cc00ee00ee00ee00ee00ec00ec00ec00ec00ee00ee00ec00ec00ee00ee00ec00ec00
  | 4 => 0xff00ff00ff000000ff00ff00f0000000ff00ff00f000f000ff00ff00f000f000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff0000000000ff00ff0000000000ff00f000ff00f000ff00f000ff00f000ff000000ff000000ff000000ff000000ff000000f0000000ff000000f0000000fc00fc00fc00fc00fc00fc00fc00fc00
  | 5 => 0xff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00aa000000aa000000ff00ff00ff00ff000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x81fc07ffffffff003fff0003fff0014015000000000007700003cd8003ffffffffff000000fffffff8001bb7fffffff00000039fcfcf
  | 1 => 0xdb66cd9fffffffce7387ce1f3f1b6ddbb7fffffff39ce7f39fcfcf9244891fffffff084207081c3c18e3c78ffffffff07c1ff07fc03f
  | 2 => 0x10000000000000000003c00010204000000000007001c000cfffffeffffffffffffffffffc3fffebd6afffffffffff88fe23c32
  | 3 => 0x14000000000000007700000000000280000000000000001dc0000000280000000000000001dc0000000010000000000000000003c0
  | 4 => 0x14295000000000007701dc3cd0014280000000000007701dc0000014000000000000007700000000014204000000000007701c000c
  | 5 => 0x24993360000000318c7831e0fce0000280000000000000001dc00024993260000000318c7831e0c0e000000000000000000000000000
  | 6 => 0x49224480000000c63180c603030249d3a60000000318c7f31fcc0e249d3260000000318c7f31e0c0e24993a60000000318c7831fcc0e
  | 7 => 0x49364480000000c631f7c60303049226c80000000c63180c7df03049224580000000c63180c6033f0cf3e7cffffffffc7f1ffc7ff03f
  | 8 => 0x79e3c780000000fe3f80fe03ff071c38700000000f83e00f803fc071038400000000f83000f8030006dbb76e0000000f7bdf8f7e3c3e
  | 9 => 0x7fc3fc00000000fffe00ffff0007f23fc80000000fff180ffff0307e9bfa60000000ffcc78fffcc0e7e03f800000000ffc000fffc000
  | 10 => 0x7ffe4480000000ffffffc6030307ffd3260000000ffffff31e0c0e7ffc0100000000ffffff00003c07ffc0000000000ffffff0000000
  | 11 => 0x7ffff800000000fffffffffc000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfe03f003fbb0003eff0000000007a01d0016b300016dd00000000001fff000000feefdff000000000006080000001888548
  | 1 => 0x5552a514a52874a1d3910000000333060818c666199874800000001110200084206081830000000000f0e1c707c1dd0774037
  | 2 => 0xfffffff7070e1858162258897c8fffffff666ad5d5294f153c54dd00000008f8f1e7a7e9dda776837000000088850a2a52908a422822
  | 3 => 0xfffffff777a0005ad6f70110200fffffff774af555ad0d55bdd195fffffff7700f405ac0445bdc100fffffff747af5d5a16b35acd7dd
  | 4 => 0xfffffff777af5d5ad6f75bdd7ddfffffff777af405ad6f75bdc300fffffff777a9555ad6f74355295fffffff777a50c5ad6f711d064c
  | 5 => 0xffffffffafdfbefdbf7afdebfeefffffffffefffffffdfdffffdfffffffffaaad5aeb5ad78b5e2c6efffffffa8ad5aeb52d38b4e2c6e
  | 6 => 0xfffffffcccf9f7e73999e6678b7ffffffffffffeefffffffffef6efffffffffffdfffffffff7f7efffffffffffefffffffdfdffffdff
  | 7 => 0xfffffffffff9f7ffffffe777ab7fffffffffcfff7fff9ddffff9b7ffffffffcfffffff3fbbfeefffffffffffcfcf9f7e7f9dde7778b7
  | 8 => 0xffffffffcfffffff3fbbfeeffffffffffff0f1e38f83e22f88bfc8ffffffff0c1e30f83800f88b980fffffffeeefdfff7bdf9f7e7cff
  | 9 => 0xffffffffff1ff0fffe66ffffb80fffffffffcfff7fff9ddffff9b7fffffffffadfeeffed7cfffed6efffffffff01fc0ffc044fffc100
  | 10 => 0xfffffffffff9f7ffffffe777ab7fffffffffff5aeffffffb5f2e6effffffffffee18ffffff59997c8ffffffffffe000ffffff0110200
  | 11 => 0xffffffffffffc0fffffffffc300
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x287563
  | 3, 0 => 0xa1d50e4a1d60e4
  | 4, 0 => 0xa1d54e2d6889d54e5028795312b91d5515ae47544d40a1d54e4a2475545686d838b5
  | 5, 0 => 0xa2489b6936a2475b5136a246d538b602b89e5535ae489b65369a489f5536ae891d5536a226d538b60288de55350286d534c5a2489b6136a2481d553602899d5535ae789b55369226d94d16ae47554cb6ae46d544b6ae489d55360286d538b5
  | 6, 0 => 0x2689b5533da89226d54c57a2489b55329c0a248952066a2591b5532de89226d54d2702889e6d54d80a2455318460289224c71980a246d520460289226c81d80a2475b553602891b4c711a9a246d54cb7aa89a26d54de88a06d54cd70246d54cf11809226d33c769a489b5533deaa248db55370288db5533580a246d54cc6a268a16d54dc09a26d54c16ae489b55345e89206d54cb702899b5532da891b5d54cb70248db5530580a2255318360288954cd1980a226d52036
  | 6, 1 => 0xa226d54ce6a2489b5d54deca246d54cb70289154cb198091b553101602489b4c70580a246d32c7602889b55309a89226d54ce7a2489b55341e891d6d54cb7aa889b55335e892275b5537b289236d54dc0a2471b55360226d54c305809226d54c060226d54cd0580a2689b54860289236d52180a266d54c460289a26d31d80a246d54c960289236d31d8091b5532c16ae891b5532de89a26d54cb7
  | 7, 0 => 0x2892281b55370289236d54daca2489b55370289225531980a2489b548602891b5531180a2489b4c76a2489b5532dc0a226d54cd602b9226d54d809226d54c16ae89226d54dc0a246d54cb6a259226d54dc0a2489b5536
  | 8, 0 => 0xa2489b5536
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x22e05839
  | 3, 0 => 0xcb82087038d4bc2a
  | 4, 0 => 0xa4458b2090dca31d65bcba6e4ebdaa4e4864590234e243f51e16db99079dd7bd
  | 5, 0 => 0xf32564a8d33d2ecdc608ea63c3c083c8a33191f4a30cd53d99d228a85fa5beb04488a7ea42c5a4cd407071973e4c08df3d9757cb35228a812f4091922127dbb21d86c5e10dbef3af03ab5f88
  | 6, 0 => 0xf80cc432f7119046f52c3837e23c3b3fd7d0b41dd71cc17ececb9ff3caa2f2ecba6a4f0db6ffa53aac00b17da5e0ada79897c97a9332430b8d7f60ce8d0b34e08c602f018bdca90087fd46747cf2a75278903c8877dc49e9767e36b16cd1aac76ba0eaf3689b443b685ad2866250527460ed0ffe5fadafdc5dd90e555a9f2d1c5a02cfca4e9959934e6c04694db811ca4b1c65a84a6873093c9d6a523afb691d306b09fe2eb599902d50e27f256f71a824bb7f0924addd4f23aafa6e2191924916eb4b6a154e348014b194e911e82a8b0d1524720c60735e0a7a784909a6f5c703a6852c0277f94c0056e66b
  | 7, 0 => 0xf9ac3c6fedecec39e1c35034ced3533ccb83b47bbc16aa8fbb62b7f0abe1408d70229f726d24c817583802f055325c384fe6e165473645193c7df962
  | 8, 0 => 0x3c7df962
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xf061e875d7296bcba6f01ee46d87071b4fcf8366483f18fe3cac90a234f357cf34522e3d2eee3a0a263fcc47213c5eee17ee799c096c69560949515004420fc3
  | 5, 0 => 0xd1456905c56e4953c39572feb7fb57ffa97bb709a8db02d3a6f32cd498fa69618eaf83198aea59628586f1f4804adcb27f4028487ecbe4be7e99dbe47e7510437bfd589b79b6d5af75b93a777042106270229f726f7e6a3d6f4b73d96d8569f86d4439076d24c81762024196502ef6cc4fe6e1654f7564734e9959934a8ff17a47921a1f3d0742133c9d6a523c7df9623215a59c319f0a682f50d1262cd86dc529fe603228b392e728a68e9f27ea1ddd2735481b270b067a1c2974be19f54d2b1985521417d8032916eb4b6a16338cc9162dfe6813bf454b135a02f910db224c0dba27860d6480c00be895730b75ac35078cf08805232fa804379d8800084c6a
  | 5, 1 => 0xf80cc432ee85f988edecec39e686a5e0e411347cd31dbddd
  | 6, 0 => 0x2a530b24299e5a1028f0983125bd5365259f37b6251074a124549d6923b38e9422fb150c22c080eb21d754c4214c767f208d16ff2062b5242004ca1e1f1b15551ed26ba31e93baee1e730d151e6432101e5fc4dc1d0221fb1bd289581abe34571aaee2ce199efb7f18f718ec18bdfcf6183f6c04181109b717c05cfc179526ba16eef77d1567f644153a07a614c329fc148cad0d146196bc13f12022138188a812794dbe126a1ee911abee310f74c5d70e6e6cc10c8a87980bb22d520b9d58e80a05f20609a7a238098e3166087f6cb306f2a73806a9cadd06a14f0f069b5a8b068c65280660dd5a05463bdc03f4cfdd03afd7120333e42200feec3a006a3618
  | 6, 1 => 0x6413850661e632e361d5e81161b7de445ed810b65d5033645c4b34af5c15823a5a233a2c58d4a28758b51ab1583802f05798d05255b7435655325c3854f11c8f54e4e4dd548c95ee545a5d49540cee2e53b8effd51f345344fe6e1654e2a63684e0e9cee4c6dc72a4bb5afc74a5de69549e74b6148b7d86c4736451947179e3046cc89b546ba5229461c2a0146147fc345e9125043196be7421312d1419a2a04417bfcda40717a38401b948c3f5347733f153b763c7df9623c58fc073bc1ea933b118adf3ac17b653a3487ff38795ca4371c769734dc7b9434b55e8233aeb62d32802a4d325250b3311bb82330ab0b132e3142012c818c272b79f1ba2b4fc33b
  | 6, 2 => 0xc607c35fc5d08993c57df919c1bb09fcbf97d118befd6b25be8b2351bdf79dccbddc8102bd473e18bd212029bc16aa8fbb66814ebb62b7f0b9fbec84b9363825b2d0ada5b02c8afbabe1408dab1b2f46aa378938a7e9170aa685cbaca68577879dbbdfbf9d0b800b9bd8f1669888811e958ad8f394802f078d0c55ad8b4ce5358a52f7bc89a298088771eeff855c96b984bcf3ff838b877580424613803a0bdd7f8566a77e6ba39b7d8bf1717d8aaedb7c1163117adaeb297a5ef83976fee077754f1ae67520c647746dc32273ea3d21731703dd7106c3ef70ec65c670229f726e6621756decbdce6d84ce396d24c8176bac2f7b6b684a1a66a25388645584e2
  | 6, 3 => 0xfe19ecb9fbdabd72fa82764af9d3ba98f9ac3c6ff7dce9ddf6b33970edecec39ec306e3ceab104b6e96be42be7198e47e6b6e92be5e17ddce51da904e34a516de1c35034e02d208ddfa034d8deec9c7edacf9044d9e9d496d97b668bd602fc28d34e0128d300b91bd2bb6956d27895d9ced3533ccb83b47bc97f2d61c8e9f003c75acd52
  | 7, 0 => 0xe7198e47e34a516dd602fc28d34e0128bf97d1188a52f7bc89a2980861e632e349e74b6146ba5229417bfcda3ac17b6533aeb62d32802a4d2e314201251074a123b38e94214c767f181109b70f74c5d70e6e6cc10bb22d52
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x60100405053148018a42900314852008298a401403248158a42900400802026010040540324810008688430080202a2a004094930080e0a4290052500203
  | 5, 0 => 0x100202004004080040080800c9104001802040000001c000000000000002000000040021440000000000000000600180204004004100020880000c51010021220a00300410006288000085100000000000020040800428808000000200100204000000080062880000c0103000000000000001800000020008510000100204002004080042880000000000021220b4940080c0000003001051000018a2000030040800000020000000600200202003244140080081800c0104002002020000001c0000001800c5100000802020040040800828800000000600192208002144000060880000c51000000000f403248100042880000c0102
  | 5, 1 => 0x62880000c51000000000400200404000000000000001
  | 6, 0 => 0x400000008000000000105100000000060000000400000018000000300000002000000140000001800000010000000e001044000000002000c010400000004000000080000001000000070018a200000000200000003000c010100000010000000080082880800000030000000e0000000c0000002800000020018020400000010000000000000003000000000000000c0000001001001040020a2020000002000000010000000000000002000000080000002000000000000000600000000000000180000000000000000041440000000010000000700000008000000080000001801051000000000e00000008000000400000008
  | 6, 1 => 0x60080800000050020a2020000000c00000020000000200100204000000180060080800000050000000a004144040000001000c01010000000c0000000c00848818000000400000006000000080000000000000000000000000000014006008180109105000000040042440c0000000800c01040000000400000008006288080000005000000000000000000600818008010100000006000000000000004000c910500212206000000000000002800000020010a20200000000000000280000006000000060000000000400808000000400000000000000140000002800000010000000200000020000000180000002
  | 6, 2 => 0xe0000000c000000280109104000000000000001c0000002800c010200000002000000000064882000000030000000a0000000400000028000000100000006000000040000000000000020000000c000000180000002000851000010020400000000000000000085101000000000000000400800818000000200000004000000000042880000000010010a200000000000000001000000010000000c0000001c00600818000000100000004000000100060081000000050000000000000018000000400100105000000040000000800000028000000000000000003044000000000000000020000000200000008000000200109104
  | 6, 3 => 0x60000000e00200404000000000000001000000060000001800000010000000200000004000000000000000800000000000000c003244100000001000000040000000e00214404000000000109104000000060000000000000000000000000000000000000080000003000000020000000000000000000000200000004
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
def facts : List SliceFact := [(Restriction8.dom, Restriction8.roots, Restriction8.goal, 6), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 6), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 6), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 6), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 6), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 6), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 5), (Restriction25.dom, Restriction25.roots, Restriction25.goal, 5), (Restriction26.dom, Restriction26.roots, Restriction26.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 45, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffffffff00000000, 32)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction25.lower⟩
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
end Restriction27
namespace Restriction28
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal : Nat := 0xa080a000a0800000a08000008080000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(13344406545919155429936259114971302410, 18, 19)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction28
namespace Restriction29
def dom : Nat := 0x33333333333333333333333333333333
def goal : Nat := 0x22002200220020002200200020002000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(45370982256125128461783280990902428194, 12, 13)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction29
namespace Restriction30
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeac80000eac80000eac80000e8c80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953139004072225113288479380256849920, 21, 29)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Restriction30
namespace Restriction31
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeac8e0c000000000e8c8e0c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78919881707896124288626917120, 5, 13)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction21.lower)
end Restriction31
namespace Restriction32
def dom : Nat := 0xf0f0f0f000000000f0f0f0f00000000
def goal : Nat := 0xa080a00000000000a08000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(13344406542812168665394392702260346880, 50, 51)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction32
namespace Restriction33
def dom : Nat := 0xffff000000000000ffff00000000
def goal : Nat := 0xeac0000000000000e0c000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3461478420248208909649582311342080, 44, 45)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction33
namespace Restriction34
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeac8eac000000000eac8e0c000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (34, 38), (35, 39), (35, 51), (36, 38), (37, 39), (37, 45), (41, 45), (41, 57), (41, 105), (42, 46), (43, 47), (43, 59),
  (43, 107), (44, 45), (44, 46), (49, 51), (49, 57), (50, 51), (50, 54), (52, 54), (53, 55), (53, 61), (56, 57), (58, 59),
  (58, 62), (60, 61), (60, 62), (97, 105), (98, 102), (99, 103), (99, 107), (99, 115), (100, 102), (101, 103), (101, 109), (104, 105),
  (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 121), (114, 115), (114, 118), (116, 118), (117, 119), (117, 125), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (32, 38), (32, 39), (32, 45), (32, 46), (32, 47), (32, 51), (32, 54), (32, 55),
  (32, 57), (32, 59), (32, 61), (32, 62), (32, 102), (32, 103), (32, 105), (32, 107), (32, 109), (32, 110), (32, 115), (32, 118),
  (32, 119), (32, 121), (32, 123), (32, 125), (32, 126), (34, 127), (35, 127), (36, 127), (37, 127), (41, 127), (42, 127), (43, 127),
  (44, 127), (49, 127), (50, 127), (52, 127), (53, 127), (56, 127), (58, 127), (60, 127), (97, 127), (98, 127), (99, 127), (100, 127),
  (101, 127), (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (117, 127), (120, 127), (122, 127), (124, 127), (32, 127)]
def dictW : Nat → Nat
  | 0 => 0xffffffff000000000000000000000000ffff000000000000ffff000000000000ff00ff0000000000ff00ff0000000000f0f0f0f000000000f0f0f0f000000000cccccccc00000000cccccccc00000000aaaaaaaa00000000aaaaaaaa00000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x70e0e1e0000000f80f807c07fc04c989918000000c70c706386038224644c600000030c30f1861e07091512b400000006306e8319df6
  | 1 => 0x7fff0000000000ffffff80000007f00fe00000000fff0007ff8000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffffffffe3cf1cfc2fc4fe17fe0ffffffff9b3cdfe78e7373c667bffffffff5ebafbb3db3f59ede1ffffffffef5e7b65e75eeaf3bdf6
  | 1 => 0xfffffffffff000ffffff8001100fffffffffc0fe0fff0087ff8884
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 6, 0 => 0x2c6886
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 6, 0 => 0xba8fe0f3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0xfb22b802f4da8847ee348703c49aec95ba8fe0f39dfa444772ea5d7707e1c8a9
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x2314
  | _, _ => 0
def widthAt : Nat → Nat
  | 6 => 22
  | _ => 0
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 8
  | _ => 0
def facts : List SliceFact := [(Restriction13.dom, Restriction13.roots, Restriction13.goal, 5), (Restriction32.dom, Restriction32.roots, Restriction32.goal, 5), (Restriction25.dom, Restriction25.roots, Restriction25.goal, 5), (Restriction33.dom, Restriction33.roots, Restriction33.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 6, 3, 128, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction32.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction25.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction33.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 6 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 6 → dat.tagsOK i = true := tagChecked_0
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
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z6 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 2 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 7 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction34
namespace Restriction35
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeac8e0c0e8c8e0c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction31.lower
end Restriction35
namespace Restriction36
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeac8eac0eac8e0c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction34.lower
end Restriction36
namespace Restriction37
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xeac00000e0c00000e0c00000e0c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3461478421054147158229952621488810, 12, 13)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction37
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeac8eac0eac8e0c0eac8e0c0e8c8e0c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (2, 6), (3, 7), (3, 19), (4, 6), (5, 7), (5, 13), (9, 13), (10, 14), (11, 15), (11, 27), (12, 13), (12, 14),
  (17, 19), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (25, 27), (25, 29), (25, 57), (25, 89), (26, 27), (26, 30),
  (28, 29), (28, 30), (34, 38), (35, 39), (35, 51), (36, 38), (37, 39), (37, 45), (41, 45), (41, 57), (41, 105), (42, 46),
  (43, 47), (43, 59), (43, 107), (44, 45), (44, 46), (49, 51), (49, 57), (50, 51), (50, 54), (52, 54), (53, 55), (53, 61),
  (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (66, 70), (67, 71), (67, 83), (68, 70), (69, 71), (69, 77), (73, 77),
  (73, 89), (73, 105), (74, 78), (75, 79), (75, 91), (75, 107), (76, 77), (76, 78), (81, 83), (81, 89), (82, 83), (82, 86),
  (84, 86), (85, 87), (85, 93), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (97, 105), (98, 102), (99, 103), (99, 107),
  (99, 115), (100, 102), (101, 103), (101, 109), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 121), (114, 115),
  (114, 118), (116, 118), (117, 119), (117, 125), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126), (0, 6), (0, 7), (0, 13),
  (0, 14), (0, 15), (0, 19), (0, 22), (0, 23), (0, 27), (0, 29), (0, 30), (0, 38), (0, 39), (0, 45), (0, 46),
  (0, 47), (0, 51), (0, 54), (0, 55), (0, 57), (0, 59), (0, 61), (0, 62), (0, 70), (0, 71), (0, 77), (0, 78),
  (0, 79), (0, 83), (0, 86), (0, 87), (0, 89), (0, 91), (0, 93), (0, 94), (0, 102), (0, 103), (0, 105), (0, 107),
  (0, 109), (0, 110), (0, 115), (0, 118), (0, 119), (0, 121), (0, 123), (0, 125), (0, 126), (2, 127), (3, 127), (4, 127),
  (5, 127), (9, 127), (10, 127), (11, 127), (12, 127), (17, 127), (18, 127), (20, 127), (21, 127), (25, 127), (26, 127), (28, 127),
  (34, 127), (35, 127), (36, 127), (37, 127), (41, 127), (42, 127), (43, 127), (44, 127), (49, 127), (50, 127), (52, 127), (53, 127),
  (56, 127), (58, 127), (60, 127), (66, 127), (67, 127), (68, 127), (69, 127), (73, 127), (74, 127), (75, 127), (76, 127), (81, 127),
  (82, 127), (84, 127), (85, 127), (88, 127), (90, 127), (92, 127), (97, 127), (98, 127), (99, 127), (100, 127), (101, 127), (104, 127),
  (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (117, 127), (120, 127), (122, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xf0f00000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f00000000ffffffff00000000ffffffff00000000333333333333333333333333000000000f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f000000000f0f0f0f0000000000000000ffffffffffffffff00000000000000000f0f0f0f0f0f0f0f
  | 1 => 0x333300003333000033330000333300000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f03030f0f03030f0f03030f0f03030f0f030303030f0f0f0f030303030f0f0f0f030303030303030303030303030303030000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff0000ffff0000ffff00003333333333330000333333333333
  | 2 => 0xaa00aa00aa00aa00aa00aa00aa00aa0033333f3f33333f3f33333f3f33333f3f333333333333333333333333333333333333333333333333333333330000000033333333333333333030303030303030333333333333000033333333333300003333333300000000333333330000000033333030333330303333303033333030
  | 3 => 0xaaaaaaaa88888080aaaaaaaa88888080aaaaaaaa88880000aaaaaaaa88880000aaaaaaaa00000000aaaaaaaa00000000aaaaaa00aaaaaa00aaaaa000aaaaa000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0aaaa0000aaaa0000aaaa0000aaaa0000
  | 4 => 0xaaaaaaaaaaaaa0a0a0a0a0a0a0a0a0a0aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaa0a00000aaaaaaaaaaaa0000aaaaaaaa00000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaa0a0a0a0a0a0aaaaaaaaa0a0a0a0aaaa0000a0a00000aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0
  | 5 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaa0a000000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa000000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa8888808088888080aaaaaaaaaaaaaaaa8888000088880000aaaaaaaaaaaaaaaa0000000000000000
  | 6 => 0xcccccccccccccccccccccccccccccccccccccccccccccccc0000000000000000ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc00000000cccccccc00000000ccccc0c0ccccc0c0ccccc0c0ccccc0c0cccc0000cccc0000cccc0000cccc0000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 7 => 0xfafafafaf0f0f0f0fafafafaf0f0f0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0eecceac0eecceac0eecceac0eecceac0ccccffffccccffffccccffffccccffff
  | 8 => 0xfafafafafafafafafafaf0f0f0f0f0f0fafafafafafafafafafa0000fafa0000fafafafafafafafaf8f8f0f0f8f8f0f0fafafafafafafafaf0f0f0f0f0f0f0f0fafafafafafaf0f0fafafafafafaf0f0fafafafafafaf0f0fafafafaf0f0f0f0fafafafafafa0000fafafafafafa0000fafafafaf8f8f0f0fafafafaf8f8f0f0
  | 9 => 0xfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfc00000000fcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc0000fcfc0000fcfc0000fcfc0000fafafafafafafafafafafafafafafafafafafafafafafafafafafafaf0f0f0f0fafafafafafafafafafaf0f0fafaf0f0
  | 10 => 0xff00ff00f000f000f000f000f000f000ff00ff00cc00c000ff00ff00cc00c000ff00ff00cc000000ff00ff00cc000000ff00ff0000000000ff00ff0000000000ff00f000ff00f000ff00f000ff00f000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc00000000fcfcfcfcfcfcfcfcfcfc0000fcfc0000
  | 11 => 0xff00ff00ff00ff00cc000000cc000000ff00ff00ff00ff000000000000000000ff00ff00ff00f000ff00ff00f000f000ff00ff00ff000000ff00ff00f0000000ff00ff00ff000000ff00ff0000000000ff00ff00f000f000ff00ff00f000f000ff00ff00f000f000ff00f000f000f000ff00ff00f000f000ff000000f0000000
  | 12 => 0xffff000000000000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff00f00000000000ff00ff00ff00ff00ff000000f0000000ff00ff00ff00ff00ff00000000000000ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00cc00c000cc00c000
  | 13 => 0xffffccccccccccccffffccccccccccccffffccccccccccccffff000000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff000000000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000cccc0000cccc0000ffff0000ffff00000000000000000000ffff0000f0f00000ffff0000f0f00000
  | 14 => 0xfffff0f0ccccc0c0fffff0f0ccccc0c0ffffccccffffccccffffccccffffccccffffccccffffccccffffccccccccccccffffccccffffccccffffcccc00000000ffffccccffffccccfcfcccccfcfcccccffffccccffffccccccccccccccccccccffffccccfcfcccccffffccccfcfcccccffffccccf0f0c0c0ffffccccf0f0c0c0
  | 15 => 0xfffffcfcfffffcfcccccccccccccccccfffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0fffff0f0fffff0f0fffff0f000000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffff0f0fcfcf0f0fffff0f0fcfcf0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 16 => 0xffffffff00000000ffff000000000000ffffffff00000000f0f0f0f000000000ffffffff000000000000000000000000fffffff0fff0fff0fffff0f0f0f0f0f0ffffff00fffff000ffffff00fffff000ffffff00fffff000ff00ff00f000f000fffffcfcfffffcfcfffffcfcfffffcfcfffffcfcfffffcfcfcfcfcfcfcfcfcfc
  | 17 => 0xffffffffccccccccffff0000cccc0000ffffffffccccccccfcfcfcfcccccccccffffffffccccccccf0f0f0f0c0c0c0c0ffffffffccccccccccccccccccccccccffffffffccccc0c0ffffffffccccc0c0ffffffffcccc0000ffffffffcccc0000ffffffffcccc0000cccc0000cccc0000ffffffff00000000ffffffff00000000
  | 18 => 0xfffffffffcfc0000fffffffffcfc0000fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffff0f0f0f0f0f0fffffffff0f0f0f0ffff0000f0f00000fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0ccccccccc0c0c0c0fffffffff0f0f0f00000000000000000ffffffffccccccccffffffffcccccccc
  | 19 => 0xffffffffffff0000fffffffff0f00000ffffffffffff0000ffffffff00000000ffffffffffff0000f0f0f0f0f0f00000ffffffffffff0000cccccccccccc0000ffffffffffff00000000000000000000fffffffffcfcfcfcfffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfcfffffffffcfcf0f0fffffffffcfcf0f0
  | 20 => 0xffffffffffffffffccccc0c0ccccc0c0ffffffffffffffffcccc0000cccc0000ffffffffffffffff0000ffff0000ffffffffffffffffffff0000000000000000fffffffffffff0f0fffffffff0f0f0f0fffffffffffff0f0ffffffff00000000fffffffffffff0f0f0f0f0f0f0f0f0f0ffffffffffff0000ffffffffffff0000
  | 21 => 0xfffffffffffffffffffff0f0f0f0f0f0fffffffffffffffffffff0f000000000ffffffffffffffffffff0000ffff0000ffffffffffffffffffff0000f0f00000ffffffffffffffffffff000000000000fffffffffffffffffcfcf0f0fcfcf0f0fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffcccccccccccccccc
  | 22 => 0xffffffffffffffffffffffff00000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x800066e6cdcd9b9ffffffffffff8000000e3cfe39c79fc73f1cf1e00019b9800066e7fffffffffffe00000038f3f8e0000000fc73c780000001fffffffffffffffffff80000000000007ffffffffffffe0000000337366e7fffffffffffe000000000000071e7f1cfc73c7
  | 1 => 0x806700e6cdcd9b9ffffffffffff8001c7c000fe39c79fc73f1cf1e019c039807300e7fffffffffffe00071f0003f8e0007f1c0003c78000fffe0003fffffffffffffff8000003ffffff8000000ffffffe0002ece5d9cbb39fffffffffffe000000cf3c3f19e787e33f9c78
  | 2 => 0x9121222044408887fffffffffff841840420c0e004181c00f0410203fc07fb3ff67fffffffffffffe001fff000fffe71ffffcfc7fff80ff01fe03fc07fffffffffffff8007ffc003fff8007fff0003ffe02e6ece009cbb39fffffffffffe0019e1cf3c3f000187e33f9c78
  | 3 => 0x5d00ba017402e8000000000000067980033cc0006798000cfe4002cd9d9b9b37366e7fffffffffffe71e71f38f3f8e71e7f1cfc73c7916722e645cc8b9ffffffffffff8419c7c20cfe38419fc70f04f1e44859b9911066e7fffffffffffe10610138f3f8e1060700fc73c7
  | 4 => 0x5db9bb393232646000000000000679e7873cf0fc6386038c0e30e176e6e805d9cba000000000000019e79e1cf300019e787e33f90005db900017670000000000000000679e784000000679e1f800000017662ec65d8cbb180000000000019e78e0cf3c0719e780e33f9c38
  | 5 => 0xa001408280000000000000000000000ee00001dc00f00d0377feeffddffbbffffffffffffff9e7fffcf3ffff9e7ffff3f9fffddb9bb397672ece7fffffffffffe79e7873cf0fc679e1f8cfe71e176e6ece5d9c00000000000000019e79e1cf3c3f19e787e0000000
  | 6 => 0x91012102420c84000000000000031830018c01803180300fc40c02440484080810100000000000000c60c006300600c000c00300300910101024204040000000000000318300180018031803000c00c02400480090032000000000000000c600006300000c600003f1000
  | 7 => 0x9150000256800000000000000003183740000000319df600000002454000095a00000000000000000c60dd00000000c677d800000009150000256800000000000000003183740000000319df6000000024004a8090032000000000000000c60000633b800c600003f1000
  | 8 => 0x9151010256840400000000000003183741800180319df600c00c02454404090810100000000000000c60dd06000600c600c00300300915101024004000000000000000318374180018031800000c00002454404080810100000000000000c60dd06000600c000c0030030
  | 9 => 0x91512102020404000000000000031837418c018030003000c00c02454480095a32000000000000000c60dd06300000c677d83f1000091512002568400000000000000031837418c0000319df600c00002454480095a00000000000000000c60dd06300000c677d8000000
  | 10 => 0x91512b42020404000000000000031837418cefb030003000c00c024544ad000000000000000000000c60dd0633bec0000000000000091512b40000000000000000000031837418cefb0000000000000024544ad000000000000000000000c60dd0633bec0000000000000
  | 11 => 0x91512b42568000000000000000031837418cefb0319df6000000024544ad090800000000000000000c60dd0633bec0c600c0000000091512b42400c80000000000000031837418cefb03180000fc400024544ad090000000000000000000c60dd0633bec0c60000000000
  | 12 => 0x2200440088011000000000000001860000c300001860000301800088011002200440000000000000061800030c00006180000c060000004008401080210000000000000000070000e030001c060000c1824544ad095a32b40000000000000c60dd0633bec0c677d83f1376
  | 13 => 0x224644c6898d1318000000000001861878c30f039861e073018e1c89191318000000000000000000061861e30c3c0e000000000000022460000898c00000000000000018618780000001861e07000000089180002263000000000000000061861e0000000618781c000000
  | 14 => 0xcc989919fffffffffffffffffffe3863831c301c7ffffffffffffd32626464c8c99180000000000018e18e0c70c0718e180e3038c38220044a089419280000000000001860000c30ee01861dc03f18d028bfd17fa2ff45fffffffffffffe619fff30cfffe619fffcc06fff
  | 15 => 0x4d9d9919377a646000000000000639e3f71c301c639fdfec0e30e136626c64d8cbb180000000000018e78e0c73c0718e780e33f9c385d98bb197632ec6000000000000679e3833cf01c679e038cfe70e333fe67fccff99ffffffffffffff8e1fffc70ffff8e1ffff038fff
  | 16 => 0x4d9d9b19377aec6000000000000639e3f71cf01c639fdfecfe70e136766c64dde99180000000000018e78fdc73c0718e7f7fb038c384d9d9a01377ae80000000000000639e3f71cc000639fdfecfe400136766464dde99180000000000018e78fdc70c0718e7f7fb038c38
  | 17 => 0x4d9d9bbd3632646000000000000639e3f71cfeff639e038c0e30e136766ef4d00ba000000000000018e78fdc73fbfd8e600033f90004d9d9bbd3232646000000000000639e3f71cfeff6386038c0e30e136766ef4c8c99180000000000018e78fdc73fbfd8e180e3038c38
  | 18 => 0x6e00dc01b8037000000000000007be0003df00007be0000f0f800136766ef4ddebbbc0000000000018e78fdc73fbfd8e7f7fb3f9f7e4d9d9bbd377a646000000000000639e3f71cfeff639fdfec0e30e136766ef4d8cbb180000000000018e78fdc73fbfd8e780e33f9c38
  | 19 => 0x6ededdde00000000000000000007be7bfbdf3f1f80000000000001bb7a6466eef9918000000000001ef9efec70c071ef9f8ff038c386ede0001bbbc0000000000000007be7bf80000007be7e3f0000001ba637466e8cdd18000000000001ef98e0f7cc071ef980e3c3ec38
  | 20 => 0x7080e101c2038400000000000007c06003e030007c06000ff03001bb7b777eeefddde000000000001ef9efef7cfc7fef9f8ffc3efbf6ededddfbbbc0000000000000007be7bfbdf3f1ffbe7e3f0000001bb7b777ee00dc00000000000001ef9efef7cfc7fef80003c3e000
  | 21 => 0x70e0810102020400000000000007c07c030030006006000c003001c38100070f04000000000000001f01f003000001f01ff00c0000070e04001c3c10000000000000007c07c00c000007c07fc03000001c38000070f00000000000000001f01f000000001f01ff00000000
  | 22 => 0x70e0e001c3c00000000000000007c07c03e000007c07fc00000001c38204070f08100000000000001f01f00c00c001f01ff03000c0070e08101c2020400000000000007c07c030030007c06000c003001c38204070008000000000000001f01f00c00c001f000003000000
  | 23 => 0x70e0e1e080010000000000000007c07c03e03fe018000003000001c38387800000000000000000001f01f00f80ff80000000000000070e0e101c3c20400000000000007c07c03e030007c07fc0c003001c38380070f08000000000000001f01f00f800001f01ff03000000
  | 24 => 0x70e0e1e1c0020000000000000007c07c03e03fe07c00000c000001c38387870000000000000000001f01f00f80ff81f00000000000070e0e1e102020400000000000007c07c03e03fe06006000c003001c38387820004000000000000001f01f00f80ff806000000c00000
  | 25 => 0x7f000001fc000000000000000007ff80000000007ff80000000001c38387870f0e1e0000000000001f01f00f80ff81f01ff03fc0fc070e0e1e1c3c00000000000000007c07c03e03fe07c07fc00000001c38387870800000000000000001f01f00f80ff81f018000000000
  | 26 => 0x7f00fe0130026000000000000007ff8003ffc0006380000c0e0001fc03f8022004400000000000001ffe000fff00006180000c060007f00fe0000000000000000000007ff8003ffc00000000000000001fc026007f009800000000000001ffe000c700001ffe0003038000
  | 27 => 0x7f4644c7fd8d1318000000000007ff9878c30f03fff9e073018e1dfd19131ff000000000000000001ffe61e30c3c0fffe00000000007f00fe01fc03f800000000000007ff8003ffc0007ff8000fffc001fc03f807f000000000000000001ffe000fff0001ffe0000000000
  | 28 => 0x7f46fec7b98f7318000000000007ff987bffcf03fbe1e07f0f8e1dfd1bfb1a26344c6000000000001ffe61efff3c0e618781cc063877f46dcc7fd8f7318000000000007ff987bdf0f03fff9e07f0f8e1dfd1a6007f639800000000000001ffe61ec700001ffe781f038000
  | 29 => 0x7f984401fe311000000000000007ffe380c300007ffe0383018001fd1bfb1ff63fec6000000000001ffe61efff3c0fffe781ffff3877f46fec7fd8d1318000000000007ff987bffcf03fff9e073018e1dfd1bfb1ff630000000000000001ffe61efff3c0fffe781c000000
  | 30 => 0x7f98ff1932326460000000000007ffe383fff01c6386038c0e30e1fe63fc600000000000000000001fff8e0fffc07000000000000007f98dd19fe337460000000000007ffe383df301c7ffe038f0fb0e1fe626467f8c9918000000000001fff8e0c70c071fff80e3038c38
  | 31 => 0x7fdeffde898d1318000000000007fffbfbffff1f9861e073018e1dfe63fc67f8cff18000000000001fff8e0fffc071fff80e3fffc387f98ff19fe326460000000000007ffe383fff01c7ffe038c0e30e1fe63fc67f8c0000000000000001fff8e0fffc071fff80e0000000
  | 32 => 0x7fe0ff01ffc3fc00000000000007fffc03fff0007ffffc0ffff001ff83fc070f08100000000000001ffff00fffc001f01ff03000c007fdeffdfffbfff78000000000007fffbfbffff1fffffe3fffffefdff7bff7eeefddde000000000001fffefeffffc7fef9f8ffc3efbf
  | 33 => 0x7fff0001fc000000000000000007fffffc0000007ff80000000001fffc0004c8c0000000000000001ffffff00000018e180e00000007fff000000000000000000000007fffffc00000000000000000001ffe3e7e7f8c9918000000000001ffffe0ff0fff1fff80e3038c38
  | 34 => 0x7fff4401fffd1000000000000007fffffcc300007ffffff3018001fffd1007fff4400000000000001ffffff30c0001ffffffcc060007fff440088011000000000000007fffffcc3000018600003018001fffc0007fff0000000000000001ffffff0000001ffffffc000000
  | 35 => 0x7fff44c7fc011000000000000007fffffcc30f03fff80003018001fffd131eeef44c6000000000001ffffff30c3c0fef9f8fcc063877fff44c732300000000000000007fffffcc30f03e3860380000001fffd131a26344c6000000000001ffffff30c3c0e618781cc06387
  | 36 => 0x7fff991932326460000000000007ffffff1c301c6386038c0e30e1fffe64622630000000000000001ffffffc70c070618781c0000007fff991800000000000000000007ffffff1c301c00000000000001fffd131ffff44c6000000000001ffffff30c3c0fffffffcc06387
  | 37 => 0x7fffdc01ffff7000000000000007ffffffdf00007fffffff0f8001fffe6467fff9918000000000001ffffffc70c071fffffff038c387fff9919fe326460000000000007ffffff1c301c7ffe038c0e30e1fffe6467f009800000000000001ffffffc70c071ffe0003038000
  | 38 => 0x7ffffe0000000000000000000007ffffffffc00000000000000001ffff777ffffddde000000000001fffffff7cfc7ffffffffc3efbf7fffdddfbbbf7778000000000007ffffffdf3f1ffbe7e3ff0fbefdffff7467fffdd18000000000001fffffff7cc071fffffffc3ec38
  | 39 => 0x7ffffe01fffe6000000000000007ffffffffc0007ffffffc0e0001fffff807fff0000000000000001fffffffff0001ffffffc0000007ffffe0132326000000000000007ffffffffc0006386038c0e0001fffff8022634400000000000001fffffffff0000618781cc06000
  | 40 => 0x7fffff19fffe6460000000000007fffffffff01c7ffffffc0e30e1fffffc67fff0000000000000001fffffffffc071ffffffc0000007fffff1932326460000000000007fffffffff01c6386038c0e30e1fffff807ffffe00000000000001fffffffff0001ffffffffff000
  | 41 => 0x7ffffffe88011000000000000007ffffffffffff98600003018001fffffffa2004400000000000001ffffffffffffe6180000c06000fffffffe03fc07ffffffffffffffffffffffffff8007fff0003ffdfffffff80000000000000000001ffffffffffffe0000000000000
  | 42 => 0x7ffffffffc000000000000000007fffffffffffffff80000000001fffffffee8cdd18000000000001fffffffffffffef980e3c3ec387fffffff32326460000000000007ffffffffffffe386038c0e30e1fffffffa26344c6000000000001ffffffffffffe618781cc06387
  | 43 => 0x7ffffffffe326460000000000007fffffffffffffffe038c0e30e1fffffffff8c0000000000000001ffffffffffffffff80e00000007ffffffffc03f800000000000007fffffffffffffff8000fffc001fffffffff009800000000000001fffffffffffffffe0003038000
  | 44 => 0x1fffffffffff0000000000000001fffffffffffffffffffc000000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xc80c8090000000061c4420c388841d0c810000000000000000000320000240000000187110800000006432040000000000000000000003fffff80000000000007ffeefff7ffffc000000000000000000000320240000000000000030e2210543204
  | 1 => 0x30000c80900000c240008800c39984150c81000000000000000000c000000000000309000220000044000000000000000000000000003ffc003ff8000003fff77f8000000fbffffc0000000000000000005045044080000004c241c098483813a0460
  | 2 => 0x8104004000004104042080c004101800c0000000000000000000003f01f33f27e001fef000eef630ffffc543fff00000000000000000fc07c07c0f8007fbc003bbd800777b00037ec0000000000000000145040044080009814c243c000085812a0460
  | 3 => 0x280140140100261000130804026100804e8000000000000000000064c32032024030e319187330830e66107432040000000000000000830400400000410c242088c004111800c0000000000000000000020432010024010410118713081040600743204
  | 4 => 0x28514110110226126053090f022021604a81180000000000000000a145005044009849814c2030098487813a0000000000000000000285000141000261260400008026121e00400000000000000000000a105045044089848804c241c098483813a0460
  | 5 => 0xfffffffffffffffb871c51c518a2e12e25709ef02e13de05f81d80000000000000000a1c504504408984b894c263c0984c7813a046000000000000000028514114110226126053090f026121e04e81180000000000000000a145045040009849814c243c09848780300000
  | 6 => 0xfffffffffffffffbd49ed9ed9db2f3a35179d67b2f3acf65fcdddbffffffffffffffef527b649652cbce8d45e759ec8c091c92b0572fffffffffffffffbd49259ed94b2f3a3511812392f3acf646c15cbffffffffffffffef407a07a0740bce0105e71108bce22117f3204
  | 7 => 0xfffffffffffffffbd78ac9ed8d92f3af74494e8b2f3bdf6154cc5bffffffffffffffef5e2a07b6340bcebdd1253208bcef7d8553204fffffffffffffffbd78001ed8002f3af740008802f3bdf60400003ffffffffffffffef5c7b47b4768bceb995e77bc8bcef7917f3764
  | 8 => 0xfffffffffffffffbd79259ed94b2f3af75181ab92f3bdf646c15cbffffffffffffffef5e4967b652cbcebdd4606ae4bcef7d91b0572fffffffffffffffbd79259e81402f3af75181ab92f3998446c0003ffffffffffffffef5e49649652cbcebdd4606ae48c0d5c90b0572
  | 9 => 0xfffffffffffffffbd79ed92594b2f3af7579defb23035724ac15cbffffffffffffffef5e7a07b6740bcebdd5e73308bcef7d97f3204fffffffffffffffbd79e81ed9402f3af7579ccc22f3bdf64ec0003ffffffffffffffef5e7a07b6000bcebdd5e73308bcef7d8300000
  | 10 => 0xfffffffffffffffbd79ed92594b2f3af7579defb23035724ac15cbffffffffffffffef5e7b62b2364bcebdd5e77bec24a7458653316fffffffffffffffbd79ed8a80d02f3af7579defb0929904194c813ffffffffffffffef5e7b6000000bcebdd5e77bec0004400200000
  | 11 => 0xfffffffffffffffbd79ed9ed8002f3af7579defb2f3bdf60c00003ffffffffffffffef5e7b67b6000bcebdd5e77becbcef7d8300000fffffffffffffffbd79ed9e81d02f3af7579defb2f399845fcc813ffffffffffffffef5e7b67a0000bcebdd5e77becbce6610300000
  | 12 => 0xfffffffffffffffd78ebeebeefdd9ed1dacf670fd9ece1fb17ee7ffffffffffffffff5c0ae0ae0bc167a010b3d100967a2012c5f204fffffffffffffffd7aebeebeefdd9ed9facf6f0fd9ede1fb17ee7fffffffffffffffef5e7b67b676cbcebdd5e77becbcef7d97f3776
  | 13 => 0xfffffffffffffffd7aebeebeefdd9ed9facf6f0fd9ede1fb17ee7ffffffffffffffff5ebafb00000167b67eb3dbc3e0004000000000fffffffffffffffd7ae36ebee6dd9ed9fa8e2b0dd9ede1fa07266ffffffffffffffff5eb000afb00167b67e000200167b787c000000
  | 14 => 0xfffffffffffffffe6cf37fffffff3c739b9e333dfffeefff7ffffffffffffffffffff9b3cdfcdfdbfcf1ce6e78ccf7cf199ef8bcdfbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5ffaffaffbff67bfffb3dfeff67bfdfec5ffff
  | 15 => 0xfffffffffffffffffff37ffff6ffffffff9e3bbdfffffffe6f37effffffffffffffffff3ffffffffffffcf6fffddfffffbbfffffffffffffffffffffffeecf77f77f6ff7d739bbeb37df7d66fbeef37effffffffffffffff9bfcdfcdfdbfcf1fefe78eef7cf1ddef8bcdfb
  | 16 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbfffffffffffffffffffffbbcdfbffffffffffffffffffff83ffff07ffffffffccc27fffffffffc813ffffffffffffffffffefffffffffffffff7dfefffffffffdfffff
  | 17 => 0xfffffffffffffffffffffffff6fffffffffffffffffffffeef37efffffffffffffffffffffffe0fc1fffffffffffffffe6613fff204ffffffffffffffffffffffbffffffffffffffffffbeff7ffbffffffffffffffffffffffffffcdfdbffffffffffffffcf1ddefabcdfb
  | 18 => 0xffffffffffffffff703b83b83f07be8043df44027be8804f3fc813ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6fffffffffffffffffffffeef37effffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 19 => 0xffffffffffffffff7efbfc000007befbfbdf7f3f80010000000003fffffffffffffffdfbcdfeffdbfefbefee78ecf7efbf9ff8bcdfbffffffffffffffff7ec003bfc007befbf80008007befe7f0000003fffffffffffffffdf3effefffffefbcf6f7ddcffefbb9ffcfffff
  | 20 => 0xffffffffffffffff8c3c73c738e7e17203f0b7707e16ee0ff83f83fffffffffffffffdfbeffefffffefbefef7dfcffefbf9ffcfffffffffffffffffffff7efbffbfc007befbfbdf7f3ffbefe7f0000003fffffffffffffffdfbeffee0fc1efbefef7dfcffefa6013cff204
  | 21 => 0xffffffffffffffff8f30730730e7e17e27903bb07207760e283783fffffffffffffffe3ca18f1ca31f85f89b00be01f85ff82d40b80ffffffffffffffff8f2803c72807e17e26c00c807e17fe0b500803fffffffffffffffe3c000f1c001f85f890002201f85ff80100000
  | 22 => 0xffffffffffffffff8f3c03c70007e17e27f08cc07e17fe00c00003fffffffffffffffe3cc1cf1cc39f85f89e40eec1f85ff839a0de0ffffffffffffffff8f3073c730e7e17e27903bb07e17fe0e683783fffffffffffffffe3cc1cf00c01f85f89e40eec1f8466039a0000
  | 23 => 0xffffffffffffffff8f3c72802807e17e27f0bff05801900b900803fffffffffffffffe3cf1c000001f85f89fc2ffc00004400200000ffffffffffffffff8f3c73c730e7e17e27f0bff07e17fe0ee83783fffffffffffffffe3cf00f1cc01f85f89fc23301f85ff83ba0000
  | 24 => 0xffffffffffffffff8f3c73c03007e17e27f0bff07e11980ee80003fffffffffffffffe3cf1cf00001f85f89fc2ffc1f846600300000ffffffffffffffff8f3c730730e7e17e27f0bff07207760ea83783fffffffffffffffe3cf1ca18a31f85f89fc2ffc16017c02e40b80
  | 25 => 0xfffffffffffffffff00003f80007ff80400000007ff88840400003fffffffffffffffe3cf1cf1ce39f85f89fc2ffc1f85ff83fe0fe0ffffffffffffffff8f3c73c70007e17e27f0bff07e17fe00c00003fffffffffffffffe3cf1cf1c001f85f89fc2ffc1f85ff80300000
  | 26 => 0xfffffffffffffffff03f83303607ff8043ffc44273c0000eaf0003ffffffffffffffffc0fe0ae0bc1ffe010fff110967a2012e5f204fffffffffffffffff03f80000007ff8043ffc44200000000800003ffffffffffffffffc0cc0fe0d81ffe010e780001ffe22139bc000
  | 27 => 0xfffffffffffffffffaebeffeefdfffd9facf6f0ffffde9fb57ee7fffffffffffffffffebafbfe0001fff67eb3dbc3fffe6210100000fffffffffffffffff03f83f83f07ff8043ffc4427ff8884fffc813ffffffffffffffffc0fe0fe0001ffe010fff1109ffe2210300000
  | 28 => 0xfffffffffffffffffaffefbeffdfffd9fbffef4ffbede1ffbfee7fffffffffffffffffebffbafbbf7fff67efffbd3f67b787ee5fb9ffffffffffffffffffafbeffeffdfffd9fbdf6f0ffffde9ff7fee7fffffffffffffffffebcdbffbdb7fff67ee78ac37fff7a7f9bc99b
  | 29 => 0xfffffffffffffffffcebefffefdffff3dacf670ffffeeffb57ee7fffffffffffffffffebffbffbff7fff67efffbd3ffff7a7ffffb9ffffffffffffffffffaffeffeefdfffd9fbffef4ffffde9fbd7ee7fffffffffffffffffebffbffb001fff67efffbd3ffff7a7c300000
  | 30 => 0xfffffffffffffffffcffff37f6fffff3dbfff77ff3c667beaf37effffffffffffffffff3fff000001fffcf6fffddfe0000000200000fffffffffffffffffcfbfffffffffff3dbdf773ffffeefff7ffffffffffffffffffffff3cdffffdbffffcf6e78ccf7fffbbff9bcdfb
  | 31 => 0xfffffffffffffffffefffebeefdffffbfbffff7fd9ede1fb97ee7ffffffffffffffffff3ffffffffffffcf6fffddfffffbbfffffffffffffffffffffffffcfffffff6fffff3dbfff77ffffeeffeef37effffffffffffffffff3ffffff001fffcf6fffddfffffbbfc300000
  | 32 => 0xffffffffffffffffff3ff3ff3fe7fffe67fffff27ffffe4fffff93fffffffffffffffffcffcf1cc39ffff99fffffc9f85ff83ba0de0fffffffffffffffffefffffffffffffbfbffff7fffffeffffffffffffffffffffffffffbfffeffffffffefeffffdffefbf9ffefffff
  | 33 => 0xffffffffffffffffffc003f80007fffffc0008807ff99840400003ffffffffffffffffff000cdf001ffffff0002201cf1ddec000000ffffffffffffffffffc000000007fffffc00088000011000000003fffffffffffffffffffdffffdbfffffffffafff7fffffffbbcdfb
  | 34 => 0xffffffffffffffffffebefffefdffffffecf6f8ffffffffb57ee7fffffffffffffffffffae0fffbc1ffffffb3d3209ffffffed5f204ffffffffffffffffffeb82b82f07fffffecf4c8259e9904b17c813ffffffffffffffffff000fff001ffffff0002201ffffffc100000
  | 35 => 0xffffffffffffffffffebeff82f07fffffecf6f8ffff9984b57c813ffffffffffffffffffafbeffbf7ffffffb3dbe3fefbfdfec5fb9fffffffffffffffffffebef37e6dffffffecf6f8ff3c777ba07266fffffffffffffffffffafbafbbf7ffffffb3dbe3f67b7c7ec5fb9f
  | 36 => 0xfffffffffffffffffff37f37f6ffffffff9e3bbdf3c777be2f37efffffffffffffffffffcdfafb9b7ffffffe78eef767b7c7e81c99bfffffffffffffffffff37c000007ffffff9e3bbd80011000000003ffffffffffffffffffafbfffbf7ffffffb3dbe3fffffffed5fb9f
  | 37 => 0xfffffffffffffffffffb83ffff07ffffffdf4c827fffffff7fc813ffffffffffffffffffcdffffdbfffffffe78eef7fffffff9bcdfbfffffffffffffffffff37ffff6ffffffff9e3bbdfffffffe6f37efffffffffffffffffffcdffe0d81ffffffe78eef7ffe66139bc000
  | 38 => 0xffffffffffffffffffff80000007ffffffffccc200011000800003ffffffffffffffffffefffffffffffffff7dfefffffffffdffffffffffffffffffffffffbffbfffffffffffdf7fbffbeff7ff3fffffffffffffffffffffffefffffffffffffff7dfefffffffffdfffff
  | 39 => 0xffffffffffffffffffff83fff607ffffffffccc27ffffffeef0003fffffffffffffffffffe0fff001fffffffff3309ffffffc300000ffffffffffffffffffff8337f607ffffffffccc273c777beaf0003fffffffffffffffffffe0afbbc1fffffffff330967b7c7ee5f204
  | 40 => 0xfffffffffffffffffffffffff6fffffffffffffffffffffeef37efffffffffffffffffffffffff001fffffffffffffffffffc300000ffffffffffffffffffffff37f6fffffffffffffff3c777beaf37effffffffffffffffffffe0ffffc1fffffffff3309ffffffffff204
  | 41 => 0xfffffffffffffffffffffebeefdfffffffffffffd9edf1fb97ee7ffffffffffffffffffffffae0bc1fffffffffffff67a6412e5f204fffffffffffffffffffffc07c0ffffffffffffff800777b08037effffffffffffffffffffff000001ffffffffffffe0004400200000
  | 42 => 0xfffffffffffffffffffffff80007fffffffffffffff99840c00003fffffffffffffffffffffeffffffffffffffffffefbfdffefffffffffffffffffffffffffff37f6fffffffffffffff3c777beaf37effffffffffffffffffffffafbbf7fffffffffffff67b7c7ee5fb9f
  | 43 => 0xfffffffffffffffffffffffff6fffffffffffffffffffffeef37efffffffffffffffffffffffff001fffffffffffffffffffc300000fffffffffffffffffffffff83f07fffffffffffffff9984fffc813ffffffffffffffffffffffe0d81fffffffffffffffe6613bbc000
  | 44 => 0x3ffffffffffffffffffffffff001fffffffffffffffffffc300000
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x5c3a371c4887e45394
  | 4, 0 => 0xb0933e37175ac963e37175a9903e34175ab963e3717583633a37305856649371b5a48b3a391b59f663e372b5a98a3e371759e663e372b5b0663e372058b6644331b5a4663e3722590663e342b5a4784337175886647371b5a6663f371b58b6644371b5886645331b5a4943e37175887e3a392a5887b4637175a47e4037175886648371a5886645371b5906644341b58a663e372b5a4953e37175887e4533175ad887b31175
  | 5, 0 => 0x8860533a33306ab963a3718176a8663a361d1b6a48a3a371b176a4663a37241b6ab96663e37306a7663a371d1b66d635a3a37306a9673a37261766d5f5a3a37306a6663a3723186a4a0664a371968a663a37281b688663a372d1a6857c663a33306a47e6642373068a7e66443730685663a372f1b6a7883a331b176a4663a331f1b69f663a372b186a084663a37306ad7b5d3a37306966d3a3729176a98a3a37181766d625a3a37306a4663a371e1b69e663a372b186b0663a3720186a754533a33306a98a663e37306a7887e3a39306
  | 5, 1 => 0xad887b4a3717688663a372a1b6b0853a371b176a49e3a371b176a4953a3718176a4903a341b1766d5e593a373068b7e664437306887e3a332a176a495663e37306887e6645333069d883a3718176ad887b66313069d88663e37306a8663a362318688663a3727186887e3a372a176ae883a371b176887e66453730688663a372e1b6907e664434306765e5a3a32306b0933a3718176ac963a3718176b093663e37306ac96663e37306a9903a3418176a7663a331d1b6887b3a372d176a478664137306ad82663a37306a990663e34306
  | 5, 2 => 0x857e664937306856c663a33306a47866433730667663a372b266a47e3a371e1766d65573a373066d663a372b1e6a48b3a371b176a0786644373068b7e664433306
  | 6, 0 => 0x8f8869663a37307ad887b3a3730177a49e663a37301b7956d665e3a37307a4887c663a33307966d665f3a37307a4a27e3a3730177a6966d3a3730177a8a067663a36307a495663a3730187ab6d663a373023785756d663a37307a490663a34301b7b0857e663a33307a078663a3730287887e663a33302a7887e66603a33307a66d663a3730237a16d663a37301d7afa078663a373078b7e663a3330287a48b7e3a3730177a896663a36301879d88663a3730187a9886d663d37307a47b6d5d3a37307a478663a3730267ab887e3a3730177a46d66593a37307a47e66553a37307966d66623a37307a99f663a3730187
  | 6, 1 => 0xa46d663a3730217ac6d665a3a37307a48b663a33301b7a86d663a3630237886d663a3730277a4a2663a37301b7857e663a37302f7b06d66573a37307a97666543a32307946d665e3a37307b0936d3a3730177ac966d3a3730177a47e663a37301e7a8887e3a3630177a48b663a37301b7ab6d665a3a37307a67e663a37301d7a9906d3a3430177ac6d663a3730237a47e663a37301f7a66d665a3a37307a976663a32301d7ad887b664a37307856d663a37301478a7e665e3a37307b0856d663a33307887e66643a37307a688663a37301b7b085663a37301b7966d66633a37307ab966d3a3730177a48b7e3a3330177
  | 6, 2 => 0xad96693a3730177a496763a3230177a96d663a3730257936d663a37302f7a77e66543a37307a4a0663a373019785746d663a37307856d6c3a3730177ad7b66543a37307a47e66563a37307946d663a3730287a47e665b3a37307a87e663a36301d7a48a7e3a3730177857d6d663a37307966d663a3730297a98a663a3730187a47e663a3730247a86d665a3a36307907e665e3a34307a77e663a37301d7a067663a37302b7857e6c663a373078876663a32302b7a4956d3a3730177a06766613a37307887666613a32307a46d66583a37307a48b66533a333079d886d3a3730177857e66653a373079669663a37302d7
  | 6, 3 => 0xb0857e3a3730177b093663a3730187b06d663a3730207a4886c663a33307857c6d663a37307936d6c663a37307966d663a37302c7b08576663a32307ab96663a3730187857e7c663a37307a77e66543a33307936d66653a37307b0896d663a37307aa986d663a37307887e663a37302e7
  | 7, 0 => 0xa890856d663a37308ad8869663a3730058a48876663a3230058a49e6d663a3730158a4887e77663a37308a4887e72663a37308a4876d66523a3730800a48b7e663a37307a48876664b3a37308a494886d663a3730800a488663c3a3015700a48a663a3730097008a6d663a3730017a496926d663a3730800a067663a373001700a4887e663a30107008876663a323001700ab887e663a3730700a47e663a3330057a4887e6a663a3730800886d663a3015007a48d886d663a37308ab886d66523a3730800a46d6630150e057a9886d663a37300f8a496716d663a37308a4886d663a3730138009b886d6637300e7a99d886d663a3730800a6887e663a3730700b0857e663a37307a488766a663a37308
  | 7, 1 => 0xa8887e6d663a36308a489886d663a3730800a48b7e663a33307a4a37b6d663a3730800ad887b663a37307a4a067663a3736308a4966d6a663a37308a49c886d663a37308a4966d663a38373080088663c3a373001700a4a27e663a3730700a6966d663a3730700a8886d6636300e7aa886d664c3a37308a488756d663a37308b0a4887e663a33308a490887e663a33308a888857e663a3730800a47e663a3015057a488806d663a3730800a4886d663a301070088663a37300900700a46d663a333005700a46637300e09057b0856d663a373015888866d6b663a37308006d6637300e05017a4886d663a37300c8a488736d663a37308a8a0886d663a36308ad968869663a37308a4968876663a32308
  | 7, 2 => 0xa4966f6d663a37308006d663b3a3730057a4887e663a333005800a490663a3430097a99f6d6b663a3730800906d663a3430017b0856d663a3730098006d663a37300201700b0856d663a3015700b0936d663a3730700ac966d663a37307a896856d663a37308a48a6d663a373001800a49e6d663a30157a896916d663a3730800a4886630150e09700a8887e663a3630700a9906d663a34307a98e886d663a37308a4906d663a3430098a4886d663a3730148a496726d663a37308a9886d663a3730138a4888576663a32308b0a4886d663a33308007e663a373005017a4876d663a3730158a9a48a6d663a3730888856d6b663a37308a4976d66523a3730800ab966d663a37307a488776d663a37308
  | 7, 3 => 0xa496663a3015097a4887d6d663a3730800a4663a301509057006d663a301505017a4887e6c663a3730800a488663a3015067a496706d663a37308a9a4906d663a34308ad886966523a3730800886d663b3a30157a48881664b3a37308a48b887e663a33308a488857e663a3330800a4956d663a3730700a96d663a3015057a488706d663a37308a4886e6d663a37308a893886d663a37308a4886d663a3330058009d886d663a3730700b085663a373009700a4876d663a3015700a48a6d6637300e700ad88696637300e700a488766632300e7a48c887e663a37308a4886d663a373007888856d6a663a3730800a49e663a3730097a49a6d664d3a37308a4887f7e663a3730800a4663a373006057
  | 7, 4 => 0xb0a48876663a32308b085766d663a3730800b0856d6637300e7a4886d663d3a37308a4887e7c663a3730800a49e6d6637300e7a4886d663a3730128a4887e663a3730108a499886d663a37308a4886d66513a3730800a4887e663a30167b0856d663a373230800ad9669663a3730700a49676663a32307a4886d663a373003800663a37300905017ad8869663a3730158a8886d67663a36308a4886d663a37300d8a488796d663a37308a8a4a067663a37308a4886d66503a37308a488746d663a373080088663b3a3730097a4886d663a3730088a488856d663a3330800856d6c663a37307a4906d663a3430018a9886d663a37300a8a4887e663a37300f800a9663a373009057a4968c6d663a37308
  | 7, 5 => 0xb0856d66523a37308a4886d663a3730048a4887c6d663a3730800ad8869663a30157a4886d663a3730108b0857e6d663a37308
  | 8, 0 => 0xa488663c3a3730098a4886d66523a37300990000a49e6d663a3730700a4886d66523a301580000a4886d663a33307a488816d66523a373090000a4886637300e0970088766d663a37300180000886d6637300e01700a4966d663a373530800b0a4887e663a3730800a4966d663a373015800a490887e663a3730800a46d663a37301505800a48869663a3730098a496886d663a3732309a4886d663a37323005900a4966d663a3734308b0a4886d66523a3730900a8a4966d663a373080000a4906d663a3430700a8a46d663a3730058a490886d66523a37309ada4886d66523a3730900a4886d676637300e80000a46d663a373002700a4887e7a663a3730800a0886d663a3730018a496886d663a3730019a4886d663a37300501900a4887e6d663a3015800a4886d663a30150f8
  | 8, 1 => 0xa4886d66524f3a373090000a4876d663a3730700a4886d663736300e800a488726d663a3730800ada4966d663a3730800a8a4886d663a3015800a9886d6b663a373080000887e663a3730017a488856d663a3732309a9a4a0886d663a3730900a4887b6d663a3730800a48866523a373009800886d66523a3730018b0a4886d663a3730159a4887e6d663a3730059ada4886d663a3730159a8a490886d663a37309ada4886d663a373430900a4887e67663a3730800a4886d6a663a37308a49688766d663a37309a488766d663a373005900a4886d6637300e058a4886d6766523a3730900a4886d663a38373080000a6886d663a373070000b0856d663a3730700887e6d663a3730018a4886d66524b3a37309a496886d69663a37309a4886d69663a37300590000a4887e663a30157
  | 8, 2 => 0x6d663a37300501700a4886d664c3a3730800a4886d664e3a3730800a4887e663a37363080000a488663a3730067ada490886d663a3730900a488663a373015098a488857e6d663a3730900a488663a3734300980000886d663b3a3730700a4966d67663a3730800a8a488663a373009800886d663a373430018a48885766d663a3730900a488856d6637300e80000a96d663a3730057a4886d67663a373015900a4966d663a373009800a46d663a373009058a4a0886d663a373001900a888856d663a3730800a4887e663a37300580000a4966d663a301570000a46d663a3015057a8a4886d67663a37309a4887e6d663a3736309a4886d66523a3730059a4886d663a37301509900a9886d663a3734308a4886d663a37343009900a4886d664b3a37308a8a4886d663a3730099
  | 8, 3 => 0xa4886d663a301505800886d67663a373001800a496856d663a3730800a4886d68663a37308a488766d66523a37309a4886d663a37343001900a496916d663a37308a488856d663a373015900a9a46d663a373005800a48c886d663a373080000a488663a301509700a9886d67663a3730800b0a488663a373009800a4887e663a3732308a9a4886d663a373430900a4886d67663a3015800a488663a38373009800a488766d6637300e800a4886d663a301509800a488857e663a37308b0a4886d663a3730099a488856d66523a3730900a4a0886d6637300e8a496886d663a373015900b0a4886d663a30158a4886d663a37301505900ada4886d663a30158a8a496886d663a37309a8a4886d663a37300590000a496663a37300970000a4663a37300905700a4886d663732300e8
  | 8, 4 => 0xa488663c3a37307b0a4886d663a3732309a488856d663a373009900a496766d663a3730800a4886d663a37300b800a488856d663a30158a4887e6d663a373015900a493886d663a37308a8a4887e6d663a3730900a4886d663a37300f800a4887e663a373330800a5a488663a373009800a4886d663730150e800a4886d663c3a3730800a49688663a373009800a488663a373009058a8a488766d663a3730900a8a4886d6637300e800a4886d6c663a373080000ad8869663a373070000a48876663a32307a4886d69663a373430900a4966d663a373230800a46d663a373230058a4886d66523a37300b9a49a886d66523a3730900a46d663a37300501800a9886d663a3730058a496886d663a3730099a4886d663a37300905900a496886d663a3015800a4886d663a3015118
  | 8, 5 => 0xa4886d6637300e09800a488663a3732300980000a4887e663a3330700a488766d663a301580000a4886d6630150e7b0a4887e6d663a37309b0a488766d663a3730900b0a4886d6637300e800a48885663a373009800a4887e663a3730158
  | 9, 0 => 0xa4886d663a373015800a4887e663a37307a4886d66523a37308a4887e6d663a37308a488766d663a3730800a4886d6637300e7a4886d663a3732308a488856d663a37308a4886d663a3736308a496886d663a37308a4886d663a373005800a488663a3730097a4886d67663a37308a4886d663a373009800a4886d663a30157b0a4886d663a37308a490886d663a37308ada4886d663a3730800a4966d663a3730700a46d663a3730057
  | 10, 0 => 0xa4886d663a37307
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xe206bcd2aa53ee9e
  | 4, 0 => 0xdc15233bdbc56a02cedbd0acba625b29a0e8d5ef90922b7e83521a1782e84e957c3d733e75f335177525f7966926a778681d5dbc6776291550f052e94b65e8794af880aa4a95e8de43a020783d48aada356201f2339c0a7b32b3339931858e59250f61de1f18fda114d7cba70f078fc30be619a002bb73d4
  | 5, 0 => 0xb76f48f2b01d7532af996839a953a7449e9b61339ad69b429a11b28d99ca54ce96f42cf495f6028b92d48c688a5384e289a9e69c81ae263a7df9e99578d7c4a378636e5a747c25a27443cdce71dd0ebb6e4d69916dd686766ba8f4ab6b593b726303960362b3dcca5e6fa21c5e0398865df8a7125b343a2058cf76a655ca43745232d95b49f62c9948987fff48383dd4437b9bad4150cdf13f72d9ec3e82d9aa3bf879163639e5af301d48422bfa435e2b87976525ae2134229f51bb1c38152e1baf0c2314c478ee13be52bc13884041127c200511c526ce0d928f8c0d81f25a0bd144ae095f998b065ef0100587068704b9c9060420dd96032be606016093aa
  | 5, 1 => 0xdfc6976edfbef77fd7dec5b1d492d17fcea4e938c9d9155bc6ec6318c653867fc01b331db85b1368
  | 6, 0 => 0x713190726d105d356bd2b7e16942702264204b30640394e863f8e4de62d5d0da5edee3ad5d3e4a6456f17b3856a1c1ff55935c004d87a6254d41f9474bad4e5c49f04a9c49b828a9465fcf3e442bed9742165cc63e5dd2c93e5dbbba3cf674c53c85f1513bb19e033ad5ba3537650baa3687db01362dc307353eb3263418b10933625e3032cfc9e230421a0c2efd2f4d2e907dc62de4cf0c2c498e102ba7c190299a76592589d3fb24fcc06521e54a0421c50e0a20862eb61f282a4f1de29fbc1bcb111f1b65cecf17fea8f11784ae8117680a9a1587f26f152a4f1e1141f7aa0b64977a0a358b8109e3ffae0941f6680311ef93016fa36f010a82e800d03a64
  | 6, 1 => 0xfecdd429f2976773f0024f93ebb0238aeb49a391e5618117e0558141da1d746ed0e49f61d01e3444cdb9155acc0e444cca2976b1c79cc0cdc1117aabc071febbc0682846be4446e2bc1c8bedaf2856c0a75ac44ea585951da541ad629d9620909c18120e9b745c6899ef221897ccebef976ca9c494ac00879470652292bfb77692b0079d8ff2fe198f244ebf8ea745dc8d7615578d3dda088cb2e56889e3e7c0861a21068556f1177f747cc87899fdd8759c0b6f73ea9d3d72894eb3
  | 7, 0 => 0x37ea528837b405a737404cfc36a411df35f765d5358f67c6353e9eb73299fea0320f416e2ff23ec12f712a032ecf5d832e01c2cb2df18bbf2dd6760f2c775ac12b7bbc6a2b6329a429bcb62c29806f7f27e3821e2601180224c8532d23ef806b23a98c4e2338d3fe22478b5820a95d032048dc8c1e7316ab1e586ace1e4e94591e24542b1dfcd02d1df2f9b81d63cb591d1b82121c938ddd1a112e0918af8e6216d84464160b6eea14b9ea4811508f760fa89a630e0c6d720d6a8c160cb812d10ca75c270c69925b099ce3e00941e1f90920ce7607f9da4e07ae85d0070f36df06180863046c193b03e4bce6038aa1290361421302d2a0c501f5701c002fc6ba
  | 7, 1 => 0xa0d49a8ca09d2c92a078ffeb9ed10ad8992f061398caf5879897fe8d92fbad2392e1d16592c5046b920b3ed991ff1d1c8e10bdac8d0b83b38969d7a387c6b11c85593efb8386d0b37f87234d78c3a76278b1b9db78a83ac777e6c66a74ef5ea374e5882e74e3733c73b8b7de733af55b726bf8e66c42a2136b99e1016a90177165511fd4648a2655645bb40063eeece46390d4ee6246f7d15fecca4b5ea889635bd1704f5a19172b59c95df2575fe66255c482ea558baf5a54782adf522a5e8150af42184cdfc49c4b6472524b29fd5448e7a0d048904a9b48666f1047a8036447a2ca0e44f50aa5408056c6405d4fb53fce70aa3df565d738664f193846f15f
  | 7, 2 => 0xfd3a6391f82798eff73acf9cf178de23efbb9e1de930808ce60ea079e01e654ddf47f0cfddfe2288dc0f604fd9022fdad4b42ad0d4902ed0d4623ca5d0d7d2c5c8974153c6331af9c3999aaec38fc439bfb9aae3bbb15464b950fa22b8fbf1a3b6556e73b6055374b580b9d0b44383f7b176c128afa54df7ae1b4f76a93c2cf9a8694955a862e058a74f165aa66ae6eca64a212fa0e02ffa
  | 8, 0 => 0x3a50f01e39f7a9e139f6b43837befd2a37472c36367185c235827ebf347f57d533bda9ef32f7e1ba329a61ca316c405d2fc44b4a2f9ab8592d0605d62cfe8baa2a1580362954703927b7b2b4246d5146244f853823f3ea97231d761922fca629213df3fd1dfe10121d20df691bba68451b2f53181afb66c31a9fcc221947035c18d5444418a750cd16db1e74148bf6d11452a05d140be6441379cd9b12a84d0611d1d88810e44f990de69c270d1bdc190ceafdd00cc041780afc23a40a643ae40a08a0430971c0a8092b8f9c0892424d085e12720836a7ac082ff145068f62ed050a336704bfa4040308bac002432c680156cd3a00fb3299008213cc0046e71f
  | 8, 1 => 0x9fa6f5999ccc07609b7cbbd0990e1f1698d8ebcf98a5411d9895004d91341b4490d52f44900ee28990034d1b8764d42b84a2e5e683a8ae06833e0de88193b2e77ccece6f7ae6790d773e5d8b6f7fff126bddf6566ac4f2876a81586f67daac3967c29c5a677f119865266fab6351126d62f577cc622409a661c86f0560fb2eb9602079f2601d656c5dfa4c645ca433855a1a64a158ca6a1f57db691a56bb0f8254314da95414738553b46f725351cf4e528958964da8f4434cd27fc54ab946bd496bcee6495f1a1649037f75485f14ef468e98f145caf5664543c01a44e8257944e2351a43df43f5410fe8db3f16798a3d2225613b6c5e193b15cef03a8cdfbe
  | 8, 2 => 0xfab4de0bfa64f7c5f9273110f76ff88df699840ff521ac97ec0f9158eb391cdae63c48d1e11f1f5bd6095962d2244704cd775941c990b518c9657a82c95bff45c85a2fcbc7a3a621c3d095ffc1965639c0ff4d0fbfe5cb00be71a00ebd4469d2bce2d9c6bc873f25babe7ac0b9e80642b45a7560b2c84d3db2be76c8b249daa6afa56ac4af49d023a97efeaaa69993e6a63c6279a57816dda41dea36a3c24f95a002903a9fb5a306
  | 9, 0 => 0xfc4a8ea8da967276d5db65ebc1d182e6b8bf67a7b7e8f3299ed41d538aab6e5f77cfa2d26151ff5460f664b35152bc3542e32201388dcca5347272a929120b7428166d1d2675dec506932f3406379493
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xf2394710b764811d
  | 5, 0 => 0xff02e6a5f353db3be5fffe36cf76597abec16b6cbc228c69bae398e6b9f926d5b2319c2dae134aa1aab674e09ff808079fb829998f625b2c7ce737006e36d02d64e363a65e8d62e64f6ae1173667f8a8249fa65e1be4592511debda41056551d0452d042
  | 6, 0 => 0x3e4d44023e4a4ca43c4017703c322be23a84cb4f39f7a9e13809309637404cfc36836c5634d1d6eb33dafdaf32e6a7d531b4554f3090d2692fabbcc42f712a032ef225322eda1db22ecf5d832e76e8402cd822fd2a2c55102a1ba47b283cd25527d5853027114c4726a3d82a2408e20b23d32bc623d037f221635f5f1dfe10121deadb491de104d41d3adfcc1d20df691abcc1a11a5627c81a406dc11a2f583b18beb06718af8e6218595914181532ed17bb388816ef711216db1e74166ef82914f85f8f1452a05d13a3ee36133b1ca6113bb1480efe13070ecc2bec0e82cd880e1f10bb0df5d75c0c69925b085e12720811766305fb9dd802d2a0c50099029b
  | 6, 1 => 0x8c05e8878a5ab46a8994f4d38926999489209e1e8675b6ab859df11081cded85818e03b580929d1b800ed2f37f44f10f7e95b18a7a2d2df378e0dac078c3a76278c0aa0876eba81075fd4d6475abe27274084d1673f2dc2d729ddc0771e01466719aba3f6dfb2a476df150006a4074756a36eb70683c7b5c67d95452658fc5836254055561bee7125ddbe1af5d9838155c61bec15b79261d59c95df2585ae976575d9b2f56083f5b53873c3251e7f000515500f35059629c4e01e89d4a9c99504a69426b48f6e86848eeae4548ab7df54861d33047515d2746c8b34646741552466ecab3455540974288472b40e7999d3fc858b33eeda7de3ea766903e9deea5
  | 6, 2 => 0xff25d444fce9c3a0f9fa0a67f9273110f8ec0463f8e2db95f80fad59f76654e6f68fc25af5c1e1c3f3a0bc9fe8fc2064e86288e3e859c259e3e6db31e2c43127e2b3f0a9da967276d7fda785d7cf61ccd18d35ddce462393cbc425adc6fb5763c61ed156c3960816c21ccfbdc1e64a1cc0e9759ebcf5700db9682333b762ed9eb73dfc33b31ab446b2c84d3db2be76c8ac2c029ea86a98c9a79003a8a658cddaa433768ba3f2879ea31fa3faa279e958a1d663589fc9701098fb971792760f408d0b83b3
  | 7, 0 => 0x536767f051c3bd505166f8f0513529d04d7cd0204be48cd04ac323c04950ee4046213a9046115a7045901ad0432d5330415b5400400208b03e2c7c803c11a9e03bfd0eb03ba1a9f037cf5c6036efed30358ff120351f10e0328197503232343031dbb2c03139df402d656e4028f15690258fdeb022d0d77022bb788020f1106020c5a78020adbbd01ebba5801d21a0601c61bfc01c4b46b01b616a1019a5ee601980811017332ef0165b19b01237f140119d9a70104da6200f849e000f17dbd00e93db500e6b9c400d7504600d635dc00d38e6d00c4bf4d00acd9d100aacc3a009faeb40096f14e008d8490008d79170035ffa90023e009001c2d1600130228
  | 7, 1 => 0xcf4160c0cef29b80ce058230cce92f80c6fa0170c340a860c34074c0c25584b0c227f350bf1624f0b9132ac0b3095410b2646f40b1e17670b01c1e80add9d480accd8320abf00340a81af780a71b9000a5d258b0a5acce30a1a724a09f87e8109f6ab5f09f4402609d6befe09c361dd09b5833509b1f09d09aca3cc09923aa50977c7dd094847d208d70c9c08b4001008a03cfe088ca477083ccb45081cf6e607f72f9b07df705207c14899078083df076ad180075f9a9c070c295e070aecf807069d5106e1df1406b911b106932f340690830f064a24b5063794930635bc09061284b006074b0405aba15a059025210580ff390579ba2c056aa65a05678333
  | 7, 2 => 0x13165e291310d67012ed546412e39a2512c21f6812823b451272bd621248bdf3123f9757122dbdf212188ae81216a27b12076ecf11f6db6411f5b44011ba142c118de7671186f8d51172751b1171aaac11448ad5112b046a1127f07410a4ef94109c756e10832459107e8524105f47a4105480ab105231a81048f0e110285f1f0fdac8bf0fbff7980f9df6710f98ad100f2ee5f60f2529e10f0a3ab80f0565c10efe715d0efe4c790ef476040ed34b550ecc2bec0ec14ff80eaa3c950e6f72b60e66e1490e2d1fc70e1bd4710e1267420e03822b0de72cac0dda20310dbcb3a60db72b5c0d77cdc10d5c0bb40d314a2a0d1da0280d1c33200d1bdc190d16d198
  | 7, 3 => 0x1a570f721a3cebb41a363e981a30f85f1a1f677f1a1995431a103cc619f9437619ca619519b9afe81936b38e190da06018f94afd18f91cbb18da318d18d59c6418bc1b7718ad13f018a8c42d1898448218875e17182385851814e4f41808da5c17e6bac817be0692179404e3176ef27d176ee9d4176b84e41742bd22173e6d02173131d116fbaba016f9cf2016db1e74169c1549169488631676464a1651b376164aca60163b84eb163b2a21161f6769161a968815d6a44215b18a40158dcf17157b9c501506380d14d3efc114d16dfc14b7e09b14a49a1d14853ddb14620c1a1452a05d145278e014233e7f141700cb13da083113b382811339f87f1326724b
  | 7, 4 => 0x21f4e6bc2199795a217b8c6c2179291f214fd2952145b553213f7498213df3fd212c6ee4211f408b21168d9e20f437f420dca18620d772dc20cc93d6207729e32062db5c1ffd232b1fea5fa31fe324731f9e902b1f6ad7351f0f22c41ecc3a941eb7e9981eb298461ea56b211e59a4e41e342a0d1e16580a1e0e4f2e1dfe10121de00b151dd4ae571dbc4b411d3276451d2703391d19fa711cd790a11cc26c1c1cb8bfeb1c9b12bc1c9601451c8cebf61c7e4fee1c635de21c4cd0e11c48812c1c4176071c1ced0a1c1bbce91bf9301b1bea1d481bd941901b6763d11b3d8c8e1afa54271adb4d421ad6741f1a8dd73e1a8b0b8c1a71652f1a6707f81a5d3183
  | 7, 5 => 0x275a55e527500a6a272fd90f2715fb6826f2168526d9a8502675dec52633b312262a05c425f8477f25f2b30425ddce7f25c85cbf25aa34b325a17fa625a0d185259a59a02596d74e256b7db8255d789a255204012523edce250fe317250963ff25022e4b24f8fa1624f3036c24eb2c1624e3248d24c7e0922492adc1249016c12486bcf7247b6d60246d51462464b97c2450279f244b1b0c243665142434cb10242b4edc242af49b23f00fb723eb368423e1f5b323e19baf23e0bb8423dd9d8223d037f223b32f66239c4cc823723e9a233c44a222e9d85922d60f2c22ac4f4a228ef53c226143fb225d6d84225711a5224e7248222c28df2215d84621f6b614
  | 7, 6 => 0x2e3ded9e2e383c402e33aac92e25d14a2df336692df2769e2de9fe032db99bf52dae84d82d6d59d32cad684c2c8a7e982c8a35d52c209cc72c193e112c001bf12bf6dc8c2bd5c6002bc7e4bb2b70af232b5c0ca82b5640c62b4f03712b472ad52b452b7d2b2b83f72ad6662e2a929bdd2a73931c2a7379542a58174d2a1850cd2a03608a29ff4dcc29fc7cac29dfb9e429b383bb299fe568299414c12986d7b42968841f295d97d8294e11bf293510f42925b7c229120b7429040fdf28c82cc728b3289628a7ecf2289e07ca289af65e2899f5722891f036288e3f15288d32d12880040628548799283cc93228166d1d2807a18e27dfa58f27ca5551278aac62
  | 7, 7 => 0x3511c07134ebd31f34e75b9e34c4993734b625d034a7900134976137348f131f3482fb003479248b347272a9343d7c9a341f9043340ebf0c33fb0c1833f9cf4833f2621c33dc2d1033d4337a33c5ffe1338edf0233316ab733202c45331f83d732b4543c329a61ca328aa992325ae2cc323564fd320ef84b32008e2331f4f8b531da0f4f31d7df6d319540ff318d4a64318c6f5e318770e7316d76ef3157bbe2311350953104353d30fd9efa30f29e3630d97c8d30d074753092c8323091d889306290b12feda95c2feab8302f8dd7702f72c5d72f4f21612f4ea9182f4260dc2f3d84572eff9d632efbce5d2eedf6b92ed837492ecc4b9b2ec368c52e740494
  | 7, 8 => 0x3d0e296b3cefd4583cd63b553ccc57673cb397573ca272863c9f0dc83c99322c3c5efc853c513d693c160ac33bf6bcfa3bdfdae03b9ab32f3b3125093b15cef03b00b7af3affcab03aead3533ae3513d3ae14be13aa4e9f63a9646823a918f153a80e1ec3a79b9273a6091883a42223f3a250ea339fa896e39ef659f39d9d41139c9cbd739c5009d391ea2fc3914cc8738f1090f38eef43038e9043838c94f0838b145c1388dcca538890025381e766c380ab47837ee32fd37befd2a3757b61d3757b16937207e8c36da5a0636d00dee36cbdb4436c994f036bc3f9836b67617365cb1913631857f3611fc8c360cd0863600a2b635827ebf357915bc35685b01
  | 7, 9 => 0x44c3af8d44bac45e445ec3a844573b6d444d9773444a03b2444221374434404a441a655943f15d0e43cb279c43c6372543b1639f43a6dd6e43a681474366fcfe4362a2dc42e3220142cedd1742a359734279070c4268e73742670511425dbccf424bc7444237e6df421c24274204150341f02ca341c1f68e41c0898641b9342c413d27ef4123613a40c42bc640ae4c02407c1e89404ae0be4045230a4044dae74013bd893ff538cd3fde42773f4380923f4197653f27ec9e3f00a7ac3ec3664d3eb2da7b3e9009083e867fea3e220a023e135f393e09105e3df667253db72de63daf35ae3da8141d3da3ece03d89b98b3d7fa32f3d4da4993d3afd0f3d1ec499
  | 7, 10 => 0x4be71c614bdfe6ef4bd118214b6107f94b1918a94b0381514af48a384ad59c3c4aab21824aa9bb094aa941a04aa737cf4a9549d34a8e2b794a4487994a3569324a2b48254a2664974a1966064a0b0bec4a07067a49f8bd5549eea56649d16b15498b9cf6495f1a164941562e492706a148ee894c48bdda1648bd04fe4849d5f848413aa34823bb0c481158a3480a40534807801a47f1734547e5bcc547b0e9f3479fe4ad4791aaca478f1b76478a6cea4700abb746ed9af74653cc304648714e4643b87246377e2346352bff4614153745f6978b45d9a2d345caf566459b9c3145686bee455b36a5453f3d3e453a1bd5451d00034513bea545069d5f44f1f61f
  | 7, 11 => 0x550445fe5500374e54e8147354cfa54454a89ae454a4c73454a10f6e549af0bf547ab3ee5465838f545adfd4541473855408a7a754002fe953a716c7538d6a2b536c3dfe536ae0f15312b82652e9b96352dc31de528f808e528dd2c452857ae2526bbc495234dd34522ac29d51d9429351c4117251ad1cb0519d8e4351716a27516caffa5152bc35514e39c3514512d65124f1d650ecd79250c49d50508cd37f50529b6c4fbf97464fa7bcb04f8427ec4f4137c84eb20d144e5293eb4e3e054c4e33a2c74df372d24ddfc3894dd96e414d7721c54d13f4774d1285df4cfca4db4cd8c5a84cb8b9b14c98e63c4c8304bd4c7604c04c04ebda4c02f0494bf4358d
  | 7, 12 => 0x5e383eca5ddbe1af5db3b6785d8cde895d6cb9085d6a33ad5d43e8ae5d01cb345cf8ddff5cf5c9795caea0f85c96971e5c5120395c4a1d995b8bb6175b704a345b4b65d65b4339b45af310c25ad2b0715ac2fdfa5aab344b5a9777725a52fb2c5a376bf65a14a68159ee72f759a70956598ad299597c979259793cfe597399e0594435ac5930662b591a322658ef825f58e3be4458daa4fb58cfb996586a92ab5848feaa58375ac257f7c6b457e3724d57df06a457ca7d1557c37aa157b1609e57ab2853576b86bd571e8b3f56f2c8ae56a16dbe569c42d75664296656196c9855c63cff55c2ba1a5586f8bd556601c3556540dd555d304c555a5496550dd841
  | 7, 13 => 0x64c492f664b74ea1649fdcff649411ae648dff5c645eb79c6458719a6454f08e643eeee863d06ba463938a9e6382b4b9637d8118637b7199636d4a06636cf262632239b46300b0fc62f103e662ee8dd862e382e862cd6430627ccc74624a9768622e423d62160260620f056061fe827561e3caca61e26f3061c700d661b80142619713436175ecca6173e09b6151ff54614a4f2c6138d1b76105122060f664b360dcf64160c9faf460c6afea60c5ebcb6098bc21607841d16068ee2e6064ad33603b5006603aa607603a9a8e602c0dea6021f669601d656c5fbe853e5f9716e05f82aaba5f3516eb5f2463485efc6db35ef7014a5ed1f0945ea0d3125e613359
  | 7, 14 => 0x704cff857036a027702b0ab96fea10e96fe37acf6f8de9936f4b17e86f1c15eb6f04c7eb6ef53d666eeb66f16ed55c8b6ecb99d56eb2ab7f6ea1b0e26e47f1bd6e3e1b486e15d1b36de513aa6ddb3d356db0ea2f6db0131d6d39e4ad6cfd5b806cb0633a6ca843a66c8143346c7082236c6cfcee6c5c1e9c6c58631f6c3964de6bf5bb216b4810466b403d506b1f50506b13e66e6aebb2126ae4a2af6aaba6e36aa7757b6a8abebf6a7452966a5051936a28ddae69c2e3b9698cf8b468ef037068c8ade16883bb5167146e4466fb6eb566e6ce1e66e03843663c115565e486f265c1bd5b65c0314d654e46006520a070651bb9e964fd563564e5c0f664dfd48c
  | 7, 15 => 0x78ab233b789069c57803b24077cfa2d2779ff02577939f847789770b774a5a06771c13f477085f2176a3cf857676c441766244f9763aaa36763225f07631a0807616f3297612600375d607e475ab2cb3758556e27537618f75263dff7525d818751c01a374df514c74b641e67489b88b74831df8746f5df37468986074352a297410ea9073dfdad873c313d6736e5e82735a6429731d352573111db072fabd5672d57d9c72caa26672c7aa7c72bc4a09729cf943728875897278164f7277e042725dc3357238cdbd71eca52d71d9160b71d65f91716c97a27153ea99713f59847136d89370eeb2dd70d8d3f770becb4d70bcb64470967d1370889f9970539395
  | 7, 16 => 0x819abbbc80e5be1780d9404580811213805f370480514c83800283407fe2bdee7fdbc9487fbfb8df7fb7ca367fb3d6997fafda1a7fa3d3857f7d86cf7f66af847f24542b7f04ecbf7efc88f07ebccc847eae24067e8f08127e8237a07e2e1fd87e0f9c2f7df3c2ab7de2afc97dda26a77da9d96e7d8be64a7d6f86997d6e26e57d6991007d4e3ecd7d2bd44e7cc394c37ca028967c8675c07c473d2b7c134e5c7c11669a7bf15b187bc8de607b9d01ac7b9532677b34f21f7b1888567afc5ae47af2846f7ac2d9267a93aeb67a8fc3f67a5d604b7a58a7a07a2622fa7a086b7e79ec565279b80ba17956dea5791e28e8791b3e9178c88bf378bd3ae878bcbdeb
  | 7, 17 => 0x8c6b4ba48c21acef8c0a9bdb8c00c5668b9426978b7b6eae8b6f4d218b67e0388b57e1f68b4545b48b25acad8afdbd4d8aeb10008aab6e5f8a56ebe48a4ca7908a2ce6a889d9f5fe89c5724489a9a885892699948915a5968911ef1588e9ccc088e5ab4b88dcaeb888389d418817732a87e9eaa9878129aa872170008718ea1f86bfbab8868ca13f8686999c864b67708646a3a88629347b85ee438485e46d0f859fc1e3859a8e8f855a497b85544cfb8532075b84cc765484aeea27843d383883f3515983cf600883ae9ab78395b5ac837b062c836d8159832f941e831f6011831ebdf682b4e41d82a0b251826b3c05823fdd91820fa16481f2dc4c81cf5627
  | 7, 18 => 0x9675ddd3963183ba962da91d96259a6c95f2090995f0c3de95e6832395dcf8a095d9392c95b338e395add79695888453956d645a952763609517c59f948232fe9479fb77943d6c42940c011593fbd71a93a9645593251f39931a7bf792e6346692d7faf092c9849892b3d64792a44b3792807df5920919b691986cd1910f0eca9105df069092b3a0906f5d5290621808900ee2898fef697a8fea80c98f8647d88f768e7b8f6a8de58f68bf158f33bc638f17d4578f160c8a8f0203a28ed9d5d28eb468318e84d0018e5ea80c8de0cc408dc1646f8dc0d0138dbf19908d9ad3d38d807e908d1a1a828cfdd0e08ce746968cdbb1288c974ef68c7a8cd98c7a04ec
  | 7, 19 => 0xa4c70d26a49420eca413377da41269f7a3c1dd5ca3773528a353a2bea32fcedca3292f8ca3220752a2e1f3f2a2bda857a2b489aba2507aeaa2396ca0a218fa85a19a5ce3a19787f9a125e5afa1065728a07e5fb8a06c35f9a0645441a06070bda034ffb29fe546799fc4d5f49f5db7e59f0f09e29ed41d539ec24b3a9e749d009e5f7e1f9e5b036b9e4a2d439e3d67099e33a1619dcd49259d3174339d0708709cfd31fb9cddb4b69cda40219c7cb4289bf12b2f9be7ef869b50f2079b2fce9c9aa8f61c9a8a22fa9a2e885999e83bd1998d4a179970549d992c9ffe990e1f1699022d6c98bbd9a39886934698551fdd98306ac897c03b4c978cccec96947f2c
  | 7, 20 => 0xb3b5c91eb34032edb32294a3b2f85b3cb2747ddcb2658009b25239a7b1e6b24db132d96db12ec419b0d946e3b0d2a192b012d621aff810b7afd51da8afcc1cc6afa0b14aaf96dad5af596ebcaf44ce43af2c50dcaf001becae6545cbae3a0b35addb76eaadc78f63ad9e6e2dad3336acad2a8c69acf3ad54acd0f0a5acc633f2ac9812b3ac7dced1ac7836d4ab54a071aad4ab1eaacad4a9aa83ede7aa4fbe0ca9caa666a97bce9aa9024a7ea8d6a2b8a8ac7b85a898b4fba86afb8da7dd48eea7b4a191a79e94bca6b0ea4aa6a5bbd0a6959f91a6359b34a5e91310a59a2c61a5946c5ca587c772a586c44aa57816dda52c2cd1a52877bba50f67b9a4c9eda1
  | 7, 21 => 0xc368d14ec328edb5c266363bc1d182e6c1b91f5cc1965639c15b3eb7c04dffa0bfed673dbfed5a04bfda8a09becd91b6be6eba46bdd7b11cbd64dbedbd4469d2bd266bcabd23a7fabd01d2a5bceba18ebc76c345bc412d2cbc1e8d1ebbfe41b0bba2d28ebba17a8ebb84bbebbb4e4276bac4a592ba9299eaba88c375ba72fed1ba1ccddfb9bd8cd1b9bc4445b9b10a99b8bf67a7b89ae7abb89ab1cfb85a3a57b857ac13b83b18ebb7e8f329b7bf8c30b76de02fb74e8a29b7420272b6d89ecbb6d3d2dcb6b58fa9b6a32bddb649644eb5ffca51b59f2fb1b5542139b51a9165b4e6897eb4bd89e1b4a6d590b493756eb46db73ab4409e57b43da69ab3e42f22
  | 7, 22 => 0xd600965fd5db65ebd573b211d51671b9d4dcb424d41c7f6ad3e189eed3941f38d3080e9dd2e1bd6fd275fa29d2697faed25ac2f4d249e05ad24009e5d1c72f41d1288a33d0e45f54d0d06f2cd0baf99ad0a8980fd0967558d07f9086d0605fd0d03d4d72cfd244ddcf992687cf497608cf42821bcee1367dce966204ce462393ce30f119cdd549cdcc6c1c9acc4d2757cc49bb15ca2b8b39c9a95e4ec869666fc83978e0c7ae841cc7a8e80cc6800fbec6691925c65efce0c63dde8fc5ff0d70c5ba0111c5a372cfc5654338c53e0e37c52bc2d1c5025ee2c4cafd94c4b41366c4a73de7c4a1e8edc47c0a2ec471b46dc43ee45cc4138ee5c3e349bbc3960816
  | 7, 23 => 0xed644c55ec551359eb2e6691eb24901ceab03de3ea0114bbe9f28c83e9f1c244e987a9afe855bc22e82681c1e7b2e4aee7978be7e77896a4e6d9d113e6678466e62b225ae5e18de1e554ed10e5144da5e4ae398ae3c2b0a0e365ec43e3379705e309e571e2eabf97e2bd4759e239fb17e2306309e1de881ae1dd6373e17b1103e11f1f5be0a76348e092df8ee07738fce072e359e0624180dffe6dfadf0f2c1bdf0ce939ddf78368ddf143ccdcea9345dc86ae04dc2abc5cdbbd2625dbb97306dbaddb42db98e110db6e14c2db5d999bdb0f6ca0da967276d9d8a458d94dcf92d94bbf09d940b538d8a083e9d6b453b6d6b02b38d679b1c3d63efd48d6095962
  | 7, 24 => 0xffafddf5ff486ebfff2ec739ff124a7efe915b90fe2be781fd5d6f50fcfd6bc4fc929745fc4a8ea8fc0481b6fb81e55cf9d6c24cf9c93d18f9c324a7f98005c9f94bcc4cf9273110f89eca3af89bb5b4f700c8a9f6fe155bf664873df6632e07f64029f5f6249a0af5ff951df5c98d3cf5c1e1c3f591b7f4f5774e61f453b4eef44aee64f4271ceef40045a1f371e81cf3584e0ff29d4314f0eef721f051fc56f046d5b0ef587c7bef02a3c7ee29f0eaed94eefb
  | 8, 0 => 0x89539ba087082ca083e2abb079868f00793278c0763cfa207332d7c06b5d233069d9c630681a6150672d80e0653351006198fcc05e9753405e0a7e505bf690505bdf1830551042705495f9e0540acdc0511463204cbdecd04bf360b049e3ca7049d6dc8049046450454a63104237fd40414db5503eb217b03e47f3b03bc12b003812b6f036b93410351f10e0343aaee033be0eb032e794b032b33c2030ff8a002f66af402e8104d02d2deaa028c0c570277a194026d3d8302545a120238056b01b0605f01a337ca018666100158bbbb01045c7a00de6d8100da189b00c1da4c00b899dd00b084d1007a2d7a006abfe40018dd2c00130228001054b40002033f
  | 8, 1 => 0x120851fd11d01b4311a2a764118ff68a11448ad5111f9f951101c41e10b499f8108c2617107e8524104df31a10409b261024013e0ff901c40f28dd5b0f2134290ef2c3240e99d7590e92f28b0e8372e60e7644990e73140f0e5d7be10e417f3f0e4076d70e01e1400db4c1470d7fac5e0d74b0da0d698a340d6516340d2c34290d1870810d08577a0cfa1c960cf4bbe50ce3a1940cd260b50cb92f6e0c9921440c859f6e0c0ccf680bd7b74b0bb3c2ec0ba1486e0b7b83700b65a85a0b4a6f780b2d3c0f0b2a6ba20b1be5f90b172fa80a64cf170a1d138c09ebdb2b0978f91909542e91095001250939c912092fa0fc0916260708ef2cbd08ee97cf08c9408a
  | 8, 2 => 0x1bbb5a841bb8f3dd1bb8e8641b8328391b4f4f561b28d11a1ac888a61a83070a1a73de0c1a68275a1a5d18151a5a36861a39254319f3583919da2e7719c6c4dc19c14e6c19ac1cc91986c9dc19853ff8195342a3193d86ec18ddccbc18c6f2cf18b58a43182206541814e4f417e28e5a17ded4c917d9827217d470b8179cf8941742bd22174287f91722cc2d170a03ed16e7228116e6f0031609184815d238ea158010611567d7e415490910154661ab151e44ce14f566e314b9c6cf149a3047145042191420dcfa13ea649a13e3525113b0471013aa1fef13936c0b138ec9f91385e28b137204e11350c6a713104e3e12fc8bca12d6d081126fdcc212552850
  | 8, 3 => 0x24f86f2524eed12a24824f202478b27c2471a8ce2440730023d7257f23c969c623af8a2f237910ba23725f632353ef8e234e42d22342f58f2329bea7230adf9f2300b10122e9eb6b22d0bd6922cc87d8228e34cd226b37b72251280e223bf66b2239d34321d7fc3b21cbe98421b41c4d21b34858216ebe1820e1de6220d7c705209b60c6208ecb162083192e20644a5a205e22621f995d341f87ade41f1824a01eeb40381eb12ddc1eae64c41e8d7e0b1e342a0d1e0e4f2e1e0782221e049b011dcbe20e1d90ce5d1d7eef7d1d7e0a4a1d625d581d5483d91d2354dc1cf90fc21cd1a3d41c8006ca1c7609331c25709f1c1d05681c10c6ce1c00d07b1bcc21c5
  | 8, 4 => 0x30dc582130270e303020a33c2fe0b9ca2f4270182f24a9ea2eb09cc82e9f1a022e44fff12e402b722d90117c2d7f03112d61a0772d4211c82d3476db2d21dd342ce940be2ce5cc8a2cd6d5592c9d19f92c91b97a2c89ff622c87e8562c7b3ab82c536ffa2c34a3f12c2ea6ad2c0239052bf09ce82bc7e4bb2b8df1b82b6aadbc2b57d1a32b4356032b111e8d2af4fe912af0b6222ac965be2ab77d3a2ab03c452a950ad32a2be57a29b7434b29b4e674299086d829860cfb29703da1292a725a291416d328ed15c028ebf9f62874f1de2813a7c127738537275e4f8b266c645f262a05c42625bb482614c25126090c9525ea6f8125b927b025998c78252a7312
  | 8, 5 => 0x3bd8e72a3b9177683b38d1943acd28b63a944df23a5fe96c3a38b3513a3529f23a2d2dad3a27b2b73a17dd903a08e3e339e9825539e358e539c199623987be4438e7ba8e38c5fb0b388dcca5388c1fed3878c85f38432ef537b85b4337a329a037a253e137526d9b3751041d372c3fc836cc71b23690d19e364e2af035c19ef135976d0c356630b234b0a7fc34a00cf7349c76be34831c413477f59b341c5afa340a3bd033fc92fb33f2621c33d7e4a333b2cd64338d7836334f475233449007333e00b93316b08e32a2a9f7328b6f773211652732102d4f31e092cf31d5c51331bc25c331b3a4e7317a79d331790a413166996e31608b22314ad6b631068c8b
  | 8, 6 => 0x48a9effc48939e914827d8a547e9997a474cb6fe4747e3be46d85e88462e98eb462b12df46269007462486874607535145f771e245ae304e4522009744e0203b4493f36c448907254479810c4454d5ce44407dce440db4fa4399162f437bd12c4368387f42d1e15342bd074f42a55cae4279d6044243f38c42416ab542352d3141934a81418ae39e4179bcf2416b837c41696c3a41557511411e225140f323c340d8975140d1e0f140b0974a406280f64058195240233f1b4003b0793ff34fdf3fc26b603fbe1d0e3fbb860e3f1d96c23f15bd663ef948883eb2da7b3e9dade73e7b4a083d84f8733d7a20a63d43d3a53cb865853c3cbf563c184fef3c0c633c
  | 8, 7 => 0x54f06fea54d67273549ad25f543b020353f6f41853f405c653bb5404537264d152f7f6c352ec2ba852df7c06519ed554517b26a4516c8299515cf4cc5147c329513fcb92513db7ef5111f17050674371504dc2385022823a4fc6e7994f82f0914f82b7604f7777b04f7017184f55b1994f253e954ee695ca4eac42e24e5a13424e476e524e2b20424e0880db4d64fc874d08f93a4c9d8e9c4c98e63c4c8dec6b4c58ec8d4c58b0ad4c02f0494bbe377f4b9c8d104b90ba874b351fe64b1918a94b14e15e4b11b40a4af599194af321db4aad6eae4aab21824a7a18654a76d9e44a4f86e14a4bf2a34a36c1004a0b0bec49af714b4940e835493d5a934903f8d4
  | 8, 8 => 0x631ce29262d8b2b462cdb43562c92e70628d8e5c626d93cf6264b51e6231f3bb620e5e056204c1d16203ae7862024a2361d1a337617824c86131a82e6105122060f664b360ecc83560d8ddd86097cf7060873a1260658b22605a55106027d20a5fdd36f35f9b69385f5faf975edbf8195ed1f0945ed172ca5e2a63615dd164a65dcec8c05c8d32bd5c68973c5c547b085c31bbaa5b7769fd5b010d7c5ab618ce5a9be19e5a6eefdf5a583a115a53eb145a53c1d35a4fd32e5a376bf659ffe03c59dfa24f59c6087659c56d2059b1ef37591d08e258dd22bd5894d29f58808de4587d84c25844edd05827217e580f5fc257e926fa56e980875594c6a3550dd841
  | 8, 9 => 0x708e54b06f8de9936f3416f46f1918b96f07e27d6ed286146e59b6336e15d1b36e0c18906db0ea2f6d93889c6d743f776d29fdc26cd88bfd6c9eb5a46c9cd9746c89e82c6bfda4656ba31fb96b98395b6b6efd486b57cced6b122f7b6af790ef6aeaedb26ae3be766ad32bfd6aaba6e36a8f7eed6a8dd1136a8d91556a27a2076a0cf10a69edbb7d6941c9a769371e0d691c4c0168f6bca168c0b160678dbf0567624c80670c5de267082afa66ee380766a025b86669df0d6560d87f6552dbfb651ddc1d64b99d7b64873732646224386454f08e6409dedf63edbcfd63e9496363d9eb8963b8310f63b6c33463adfcdd638bafba636ca9f0633cc7f06332ef67
  | 8, 10 => 0x801d00d07ff002437f90ca977f0e61307efc41e87efbdaf17ef6c8f67eeda17b7e69425a7e584fb77e174a9b7dfe730f7d5127667d0dde7d7ca5bef37c7bb2c47c05a95d7c03ef607b8c35067b803d507b493b557b1cf2827b1107587aae34467a9692c77a467e0479f3cd2a797bf1457961b94579061ea478e924f978be927e788a64f77859d3ef783cda6a78166bf177ea4f6177b7dfe27796625a777c8f86777a559476334bb275ee6d477537ad5b74ec57d074ea299274b641e674a806df7469e82c743f0c277415e35273fb28e373dc2e14733dda0672985292721f221d72018d4271fa139a71c7b22471aaed0c7159c22f714f526b70f3e5f970d44f52
  | 8, 11 => 0x914f98b99130c9e5910f0a6290f3fe1890b0c62f90a9c77790a871e5906cd1d19067db2a903f45248fb527d88f9acd408f8fdc3b8e8444958e0f950e8da4a0398da34f8f8ce984f38caa81788c8dea528c7af5e38c1f5b428be55dee8bdcf9e08b1580368b0ee9708aafdb068a05908d8a00cbd889b8d5898912d886889f072c87acb2818783d26c877f784a876698928706f82d86fb144f865afeb9864c8fec86392f0785f0f54b85af0ce385544cfb85480ab0850c6a9c84fd79cf84cf08ca842f0dc18427055183f8944c8339980b82a0e467827d5e61825e8f8d819c95a7817e227c81613dc480f3754e80d392718077f7d0805ec42480494b6a80349195
  | 8, 12 => 0x9f8a30819f161c089f117f7c9efacf559eb5e4db9e5b036b9e0f73929db0f2129d93f85a9d5b89a39d567eed9cfae44c9cf3fd519cd4a2cb9cbd83dc9c112d649be095859bac81609b5afc4d9b29c0c89b21212f9b13d1849b0738959a921ed19a7ced2e9a305c0c9a035dad99f9873899b818a8998160d8995c7e079913df4a98e725459838f0c6982265519810b0c79802775197e25c9897233a1f9716d8b896c870f996c3629f961616f695df9cd9958416ed956aae83951e0f4d9517c59f94f7792d94ca98ed94c8def094c3cbe194a2290594882bcd94468e649429c94c934af00d930dde619309a8f89275bb0c9233ce6e920856149201b645915b0a6b
  | 8, 13 => 0xb5d464eeb597cbb4b4c15736b44f9fd4b42bd361b3ede505b3d8c114b3ce74f9b340995cb2f024d0b0d946e3b0a205ccb08dea2eb06e6befafaa3173af74ec45af686133af43c322af1db489adbc68bdad88bb71ad4d1b5dac103e19ab9bab8fab5c56b6aa2d017caa242e2ca9015c32a8ec3f60a8cb6c2ca8839fd4a83ca4a7a83a5d7fa829402da7ed4b39a78fea8da740fcbaa720db70a6d4849ea6b9760fa69e6a00a6763d97a670b501a569f1a2a55cca38a50e5701a4c9dc0ca4b08e36a46e416ba4153c0da3a58a7da36c5929a2fe22daa2ca801da227ae5ca2197813a1eb070ea1e24ea8a1a112a1a0d3306ca0926301a06fd39ba05d76a8a02c8760
  | 8, 14 => 0xcb3e456ecb35c262cae6eb23c9fd13e2c99bcf93c98a3057c966f55cc8f2feb0c8ba409ac888a0d0c867ef50c85258bcc81f031ec7cc73b7c7b25522c74d3fa8c6800fbec4f615b3c4d52da9c4abe8d1c47e9c4fc42bfcb4c4214646c404dde1c3dcf01bc34a362ac31187b3c2c01f5dc2738eeec25cb579c22b9e64c212d3b4c1905bbcc089b454c053e708c02a8012c01a211ebff50283bfd55b2dbfb33fd6bf48148cbf2edc2ebeed4ca9bee42264bed74ce8bec66fd8bea9e6f3bea81983be833bb1be65a9e7be55b070be0d633fbdfb9810bd87fe90bd4c5e7cbd2c63efbcf0c3dbbc6a7a0dbac8c868baaff69eb8f176f0b8777ed1b8472d5db7ca3328
  | 8, 15 => 0xe7aa9f11e79cd046e7978be7e7752a62e6e16d9be6a5cd87e68949dbe5e6507ee53efb9de500759de491aff4e3e85e36e311e9b8e2ec0fa1e260bf23e24bfa0be1a00835e1531603e0624180e01f4634dfce88fddf63a501de69b789de545d02dda5b298dd84ae39dc6412d0dc2abc5cdc0f25badb387e7edb21a509d90e440bd8f342b7d8ce4479d840fac4d7fc9dc4d7a911f4d76ed683d73a36a7d6cce9dbd5aeef57d59e6e1ed58cdd46d5624fd3d556ae6ad537e7d6d4208965d3b929aed2b3c9f8d279f976d1ab700dd16b6754d154f218d10c1cedcfb65063cf7084efcf511c5ecf3ad4e5cf043061cec360adce576246ce234b17ccf0c2f1cc69bd2c
  | 8, 16 => 0xfec75f9ffd79f870fd5bd256fcd759f5fca68050fc8c8970fc4a8ea8fc432861fc3801bbfc37445ffb9e52a6fb8b5289fb0a1c8fface7c7bfa379c3afa180593f922f2b5f75eae62f6efe800f663edcbf5c32c37f5c1e1c3f55cf908f4babccef4547f45f40d7125f3a410b9f353d06df1b83247f191ebe5f146191bf12580fbf09f62d2f04f0c7deff21729efc77d4aeece37fceea0c355eea04ff0edfdd747edfcd766ecfa7975ecf29e8eebef9a05eb1b118ee8160beee7ffc475e7b2ef8f
  | 9, 0 => 0xfd8c2e70f5c1e1c3f29a45d0e49264a9e0009cf6cf043061c8e7d80ac1fff3ebbdf5ef6ab81f6c9eb1eed1ecb1418643a1649e548e40320b8c85317c807e4b487c183782757b427b68906bd460d99f9b5d609c7e51f7e0ff51bc40eb3cdf8b9a39d9d4113939be7b2e27fb1720ead8521c0587e8154374e006716fb1
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xa888200151104
  | 5, 0 => 0x151104c021240a005444132a8490260109205002a220800544412a06010480109106002a220800544412a26010200151104caa124095130081000a808480151104caa124080054441000a888200000006002a0212005244180000003e0109205
  | 6, 0 => 0x29220c00524418008488280151104002922080000001000a8082800c5103002922080054441800000018000000882a0840400000018008488200151104a8aa040400424410008288180109105002a02120000001c00a808480105103000000120031440c008488300149106002a220800000018006288180000003a6a98404c531080b2a86101000000050029220a0051441000a8882415042020029220c0031440c00828818015110400212210004244100000003000c5103002a020a0000000f2a62101000000040021220c00524418000000400149108002a02120042441400a8882000000036298840400000008006288180109104
  | 6, 1 => 0x29220a0054441000a488300000006ca98840551540808000000154550201002122080051440c00a888200149106c829a40400524410000000100149104002a220d953108080000001000000080021220b915308080000003001091040000000c0042441800a2882001501090018a2060000002000a888200149108a6a98405515408080000003001491040028a2099153080800a8883654c4202002a2208005244180084882801501050029220c0052441800a888200000006a2a884040000002000a488400149104002a220c005444129aa6101415042020029220800524414008488280150109002a22095154080800a88826550c202
  | 6, 2 => 0x5002a22080052441800000020000000300000006000000129aa6101314c4202000000000042442000a8082800000060000000c00544410000000100150105000000040054441000628818014910800000010000000232a621010014910600000010005144100000003801511040000000990534808000000300145103002122100000001000000018000000600212210000000080000001000c51030000000800544413226210100109106002122080000000800a288180000005
  | 7, 0 => 0x80a004000000001a8a8090000000000000000060053040800a488263141200c281c4000000001282a0100001451078481c4020000000000000018000000600192202120388040000004515402000028a200000000140000003000000040000000d8504880034a290000145100c21924020000000b20a6900e24c4201000000034540480000000040014c1020001c204000000000084883000000070d20a40000544413020710000000003c8a984000000002708a4900e00c52000002c2040000001b2a86101000000080000000a120188031884900800000060021220a0000001c0084882800c91010000000c0031440318a290000000003
  | 7, 1 => 0x2122100000000c0009081001451040020a2000000001a9262900801501020029220f5154080000a488380000008a481c402004144080082881000c5103000000095131480000000020010410200000006005244230aa8100800c410200188205050088000062081404c52000029220e000000200000003001451020000000e0000000c0000001e30022000029220a000000172a60100600c5200000000090c3148000000000800000070000c205515408000000002d24062010000000c0000000c0000003800000020000000905400800000000280000008000000080000001000a8882631052010018820580314802828290000109107
  | 7, 2 => 0xc0000000a92091008010c1020000000f450388000084880800c51030000000a000000080000004800c51038018a4000000001f2260100000000090d28a401855008028a011000010910700000009803148028262900000000090021220a1a104800000000180000006a29924020e018800000000240500200000000080000001c0064880801091010b20a4019530080000a4883800000080b01c4034d53080182601000581220000000010000000142c031006140e200a2804401050088000003081000c51020000c2040001840800a4883e0105200a0a804010901880400a488080000005c829a40212018804000308100149105
  | 7, 3 => 0x2982040042441400a488286885201c829a4000041440c0000004d45502000000000c000000180000002415042020000000c000000240000003800000070000000a000000200062081000000040018a206000000080000002000121020000000e0000001708649008014c102a6a0a4000000000c000000100000002000000060051440c00a288180000006c482c402000000140000001800000030029220a000584080062881b14022000000000e005244118a011005140e200a4a184020000001c0000000001051000028a20790314800000000300000008000000060041440c0000002800c9101002982059153080320a690100000004
  | 7, 4 => 0xa0000001000000025250d2010000000d8c5048032a62100800000040000000b40414800000000180000006000000060000000c0000003000000068480c4020000000c00620815150c2000918a40180314800000000480000004002a22040000002322a6100000000060000000981038800000000100000003a6a9840200000008008288100149104c281c4000000000e8a861000000000984a08403913108040005080801091070028a206000000100084882624162010001c2058031480000a688163151201c28244014542480400a4882e30412000000000e0000000f2a601000014c1020001c2040000000a9aa6100b14c4201
  | 7, 5 => 0xa2a88402000000080084882d04c520000000010160088000000002000000040000000800000010246290000000009ca98040000000018000000200006102649884034d5308060a011006241220100000002003104082401100000000050018820400000018000000454550200c481c402000000100084882c30c520000000006005444180000004424c42010018a2060003840b20a69005354c202c2212402c531080a92a2100d240e2010018a2040041440c0000003535052000000000d413148000000003048c5200000000098c42480400a28818001210200000010000000180000001801451040d19240200000024000000300104102
  | 7, 6 => 0x29220d455108040007081000000020000000e0031440c0003081600c52000000001200000018000308100000004002122020041440000a288180000005a480c40200000008000000280000005002922080000001400000025140e20000188204004144000000002801491070000000b4530080212071008000610200000008004144002407100800000050000000c0000001c00000044140e200000000040000001000848846300620100208204000000140000002000000040000000a0000000b0864900800000010000000e000000180000001e05502000028a208160488058a0110000000003a0a8040101400800000000400000007
  | 7, 7 => 0x8281c4000000000c0009081001491060901c4018143080302a6100000000040000000e0000000c0000001e154c201a6a0a40145510806a08290000000002000000090c414800006208100000004a4824402000000140000002000000080018a2060000001c000000363145200000000041a52480400000038380620100000011805148000000001e00c520000000012000000180062881858c5200ca20a4001a2148040000002000000060018a206000000140064880800000050000000800424418000000300012102c2a9840000000018008488280000005c2a80400060088000000003000000040000000780514800000000400000004
  | 7, 8 => 0xb004400000000200000002800000040020a2095154080000620810000000500000007454248072262100800000080000000600424404000000380000009c2a984018c4248068a09100001511020020820550414807006290000000004c2192402000000200003081068c520000000007454008000000004000000020028a206003144029aa6100b14c42010028a20a00000018000b0810000000900292208000000100086081631452000000000b8c104800000000380000006000000080000001c00000036414d2000029220a0000001b0a8610000104102c8a984000042441c0000001800000090000000a00000020000000480000005
  | 7, 9 => 0x18a204000000128a6090000000004000242040000001c0000003514c92010000000e00314400000000263101200000000120000001c0062881d41412000000000e000000100082081048c5200a898a4000051441c0000002e31052008281c4000041440e0a011006454c2000901c40190534800240110000000005002122100000001e0280100641492010020a2090c4148030a60100600c5200002122020000001c0000001800c91010000000e0000001a8aa21008000000800000008000000080084883615002000000000a000000128a0910001802200002a220989038804000000400000006ca98040000000020000000200000007
  | 7, 10 => 0x1882040e0188031884900800000090000000c0052441e926210080012102000000040000001c0000003000000080000000b4d4248040000003800c91010000000d94314800000000180000002000000100000000c000000200000002a6a984000003840800090810000000300212210c90188040000002545502000021220b053008000084883e41452000000000400424414000b081001091050020a2074504880000000038014c102000000100000002000a6081000000040000c205050388000000004000000030000000e004244140009081000000040029220c00000020000000200000002a2a88404004244140000002000c4102
  | 7, 11 => 0xa898a40000524418000000451540200000000074d5308000000002b04c0200a4a1a402000000102405100800000078098a40000000000000000100000007c081c4000052441e828290000145103000000080000000c0000001001091080000000600000018000000480000006a2a80400c50088000003081000000040020a204000000100000004000c51030000000b850588000084882431052000000000600000018008488380149107c8a98400000000200000001e44c020000000010004104080000001b140220000000006005144082c8290000000003000000138031480000000018000000382a084040000000c000000100000003
  | 7, 12 => 0x500c402000000180000002e15502000000000a00000016a0a4900d05402000b024401853008000000001801491040018a2070c31480298a4900e00c52000000000a000000040000004e15002000021220f415008001c031006454c2020000000e000000242c07100000000090021220b4031480320a6900000000080000000c0000001c0000004058062000000001000000018006288000000004000000100e0188040000002001091070000000c0000000c0000004644c42010900c400000000140000002068c52000000000a0004840b2a60100505402000029220800000026a2a8100001041020000000400310408008288180000008
  | 7, 13 => 0x20a2080031040aa0a2900405002000018a2000052441e0a8210080000004c2192402c53008030a09100000c41020000000e000000240000001801491010000c2040000001c1c01100069452000028a204000000240000003000000020029220e000000260a60900000000010d082400004244140000001d354c200000000060000000c00000020000000200000007515408080000001800000050900c400000000240000003e10c9201a8aa040400000014000000231402200000000100000002000a4880800c5103c2aa04000000000c000000400000009000000080000000e1a861004140e200002982040000000c2407100304c0200
  | 7, 14 => 0x80000001c1c01100544c5200000000080000001000a4880d1544201000000074d53080182601000010910500208204000000140000004d354c20162988402000000140000002000000040000000a0054440800a488400000001000000080051440c0062880000000030000000a0000000aa0629000010c1020018a206000000100084880800000090029a20400038408000908080000004ca1924020051440c00000020480a2010000c2040041440c0000002000000080029220f8530080000000024310920100000007854308000000001800000050020a2000054441000a48836414d200ca98040000000010000b081524c5201
  | 7, 15 => 0x8003144080000002000000030000000a0000001000000040000000400298204123248040007081000000030028a20000000018008488080000009000000100000001800000006050c200a89924034041480000a48845354c20162988402000000200000002c14c92010020a2060000001000a4880801051030000000c0000001c2c84900801091060020a2000000001b22a61000000000700000012000000040009081000000030000000e00018408000000300109107c829a400000000132260100000000050000000b493108040062881e44c420100000004003104080000003644c0200000000080000000c00620816250c201
  | 7, 16 => 0xcc90188040000003b14c020000212208005404080007081000c4102a89924030d4308040000003000c410200000010000000080062081410c9201a8aa0400000584098a62100800c5103000000060000001800a4884001441020000000991310804008608106841200828044000000001b20a690100109104002a020412008800000708100000004c628a40000000018000000100000007002122098432480400a6881058c52000000000a0031440c1c05100d354c201629884020000001800a2881800000090918a4001231480000a8083800000020021220d85530802a2a810000145103a8aa040345300800000000180149107
  | 7, 17 => 0xa628a400000000169aa6101314c42020000000c00000018000000400105103a498a402000000080000004000000040019220200000014000000180012102000000120051040800030816454c2010000000c0000000b0864900800c9101c898840385038806a2a8100c0500200a2804400004304080000003800000040029220e0000001c000000262544201000000120000001e9aa6100b14c420100000009850388028a86900000000030018a2060041440000000025150c2000021220800424420000000200000001000000060000000c0084882d1412200c018a40185038804000000200000006000000080000001b22a610080105104
  | 7, 18 => 0xc620a4000000001720a690000006102000000080003840b1882900000c91010000000600000010008488400000004ca20a40000000024000000363151200001882040000000000000020000000586a18400000000160a82100b04c020000000006000000168a60900069492010d18a4018953080400a68815414120000212202120288040062881800000020000000b515408070062900000000050000000795310808000708100000005030044015154080722621010014910582a084020000001000000038000e1020000000c0032440400a8880800000000000000e000000242464900e0550200070044000005840b0a0b10000000003
  | 7, 19 => 0x21220e0000000f1262100d40c5200a018a4015154080400a288180000009000000040000001400628806240e201c610a403450488000000002000000040020a2000054441000a208100000005000000100000002000a4883800000000000000e005244200000001e154c201000000080000000c000000200149107c281c400000000140000001e240e2010000000f9131080722a6100d354c200609804018503880aa2a8100001501020029220d444248040000001800000050018820505038800240710000000003000000100042440400000048000000600000006000000142c09100541052000001c20400000014000000300000009
  | 7, 20 => 0xa2a02400123248040000004505402000000000c00000014000000400000005c62a24000041440c0000004000000040021220a00000008000000480149108a6a98400c130080322a6100000161020000000a0031440c006288100006102c8a984000054440b22a610000012102000000060000001b00629006414d2010000000d0530080000a80810010510200212208004244128a84900c15042010021220b84324807288690080000008000000120000001a9203100d455020100000004005244160a609000000e1020000000200000024000000341402200000242040000001400a4882800121020000000a0031440320a6900e00c5200
  | 7, 21 => 0x2a02040031440c0000003000000020d1924020000000f0864900e414d2010000000e000000272a6010002806201c600440180314800000000180000004c6212402000000100000003000000090000000c000000200000002800000070000000c0000000b0864900800c4102000000014d5308018260100000c5103c281c40000424404000000480000004000000060000000c00000030000000800000006c530080000000015150d2000000000a0031440c0000001000000040020a200003104080000002800121020001c2035154080300629006454c201002122020000000c0062081000c9101c219240200000014008288054550200
  | 7, 22 => 0x200000008000000300000009c498840200524410000000380000009c8a984018503880320a6900000c4102c8a984034d530801826010000109106c628a400120188040000001e414d200c0aa040000514413006290062550201c0a98400003104080000001801501020000000c000000140000002000000080000000f853008000062881e10c92016480c4020000000e1864900838022000000000400000004000000080000006829824018c5148043420900001091010000000a000484070864900800000080000000cc9310804008688100000004000000060000000f0aa8100001491060b212402005244102c0910080000008
  | 7, 23 => 0x2000000169aa6100304c02000028a201915308040000002800000000000000a0031440c00848828000000600000007843248042403100838062000000000000000022a2a810080000003a481c4020000000f00629005141220000000008005444100000002058c9201628044000000000c0084883b24062010000c205895108069203100e01452000018a2000000001000a80816454c201a8282400c50088029aa6100640c5200c21924020000000c00000018000000607014402000000200003081000000000018a2060000000800a888254550200000000060031040aa2a810080000007c21924020031040a8a011000000e102
  | 7, 24 => 0xc5103001882040031440000a8882600c52000000000c0000000c0000003001091050000000600000008000000180000009000000080000002000000000000000500000008160488030a60100000000060000000800000012a2a81015354c202c829a40180314800000000200000000c018a4019053480400000030000000600188204005404080c01100000000090000000a00000010000000354550201002a0202000000140000002000c4102
  | 8, 0 => 0x2c2020000001c0080880000061010000000400000014000b081000000020029a2000000002000620808000000200000008000000080000002000c510000000004000000200000001000000050000000c0003840400000000000000600000008004344000000002000000070000420000000010000000180000005000000060041440000000028010910100000008000000140064880800121000000000800048404000000280144101002922020000001c00a8881000000020000000800000010000000280105102000000060005840400628800000e1010000000c000184040082880801001000028a2000000000c000000200000004
  | 8, 1 => 0x2c20200038408000000180000004000000080000001c00a80808014d100000000100000001800a0080000c41020020a2020043440400628800010c101000000080000001c000000180000007002922020000000c0082880000411000000000a0004840000030810000e1000000001000524404000000200000003000000060000000800030810010510000000000000384040000003800121000000000200000020000b0800000e10100298200000000100000004800000040000000a0005840400a48808010c101002a0200000000180000001800000060000000e0041040800a8880000000030000000a00314400000000300000003
  | 8, 2 => 0x800000014000000080000005000000000043440400000020014c10100000006000384000000001000000000000000c000000080084880800000050000000e00500400000708080000005000000040000001800a2880000000040001c200004004000000002001511000002c2020000001400000038014d100000000040050440000a28800014c10100024204004044000086080801451000002c200005404040000003800000040000000800304400000000200002100000000080000001000000030000a1010001c20200000020006208080000005000000040043440400a8880000000030018a2000000000c000000200101100
  | 8, 3 => 0xa0040440000a28800000e10100000004000384000062880800000030000000a000000080000003800000050029a2000000840000a80800010c100000142020000000c000b0808000e100000042000000000c00a488080145100002982020000000c0000001000c51000000000e0054040000000018014c1020001c2020000000c000b080800000070018a2020000001400050808000000200000002000084000000001000000090000000e0000000800000010000000700000008000384040082880000000060000000800000008000908000041100000000040001840400090808010c1020002c20200000018000000200002100
  | 8, 4 => 0x2a22000050440000000018010110000000002000000240086880800000030002c20000534400008488080000008000000040000000c00090808010c100001922020000001000828800000000700000006000584000000002800121000000000c000000100000002800000080000000a000000140000001801451000000000c0000001c00000040000000300218202000000040005080800000070001c2040031440800a68808000e10000000008004244040064880800121010028a20000058408000000400000008000000080000000c0000002000000080000000800018404000000100000003002a2200000484000001080000c4101
  | 8, 5 => 0x28a20400038400000000180000003000000040000000800090810000000700288202000000100000002000000070002c200000000180000003800000060000000c00414408000000200000006000000080000001c0000003800161000000c20000300400000000180000001000000040032440400000038014c10100000006000384000001080000c910100000006000000180084880800121010000000a00500400000000200000002000000060000001000a208080000005000000040000001000000038000000400000004000000180000000000851010020a200000000100007080000000070000000600048400000108000100100
  | 8, 6 => 0x60054440000000010014c1000000000e0000000800a80800014c100002a0202000000080000002800000070029a20000324404000308100000006000000040000000c000000400000007000000100000001c000000300000004000042000000000c00a48808000a1010001c2000000001000a0880000c910100000008000000100082880000000020000000e000000100009080000851010021a200000584000060080000061020001c2000000001000a208080000004000000060000001400860800010d1000018a202004144000000003800121000002c200005244040042880800000050020820400008400000000180002100
  | 8, 7 => 0x400400008208080151100002822000000840000a288080000008002922020005840400a80808014d100000000040000001000000038014c1000000000c0030440000a2081000061000000000c00414400000908000000003001822000000000c000000380000007000000040000001800030800010110000000008000384000000002000c91010000000a0000002000000018000000400000008000000080000001000000010000000800414400000908000000006000000040000000c00a20808000000200218200000000080000002800c010000024204004344040000002800000020002420400000020000708100012101
  | 8, 8 => 0xa005144040000002000000020021220200048400008608000012101002802000000001c00000020000e10200000006005444000062080800000050000000a000000080000001800851010028a200000000080000003800000050000000e0000000c00a28808014d100000000060003840000828800015010100024200000000140000004000000020000000400000014006008000002100001822000000000400070808014510000188202003144000000003800000030000000a000000200003080000000060001c20000000010006288000002100000000120001840400000028000e100000000060000001c002088000000008
  | 8, 9 => 0x21a202000000100080880000000030000001000000008002088000000005002182000000002000a6880000c5100002a220400008400002088000000004002a22040053440400000030014c1000000000600000010006208080000008002982020000001000000038000000400000006000000100000001000000060000000a005344080000002000000020020a2000050040000090800000000300000006000000100062080800000030028020000000010000000080000004000000080000000c0086880000c1100000000100000001000a8081000061010021a2020000000c0007080000c51000000c20000000014000000380000002
  | 8, 10 => 0x14202000000180000001000000060000000c003004000082080800000030000000c0000000c00a2880800c5100000000040000001400000020000e1000001c2040000840000000018010d101002182000031440400a208080000003000000060002840400000010015010000212202000484040000002800000070000c204004004000000002800c41020000000600104400000708000000003002822000000001400000038000000500182200005404000000002801401000000000800314404000308000000000000000080043440000000028000000200000004003104040000003001091010018a2000004840400070800000e100
  | 8, 11 => 0x21220200000008000000100012101002a22020000000c0001080000061010021a2020050440000828808000000400000008005044000064880800000040000000e000000080000003800121010020a20000048400006288080000003002a2200000284040000002000c91010000000a0003840000600800000000100000000005404000000003800000030000c202000000240086081001051000018a20000048400000000200000003002a22000054440400628808000000400192202000284040000001000000030000c2020051440400000040010d10200082200005144000062880800000020002420000000020000000200000001
  | 8, 12 => 0xc20200018408008288000000008000242000000001400428808000000400000008000000080082880000121000019220200000008000000100006101002a2202003004000000003800000080000000a0000000800a8880801041010000000a0000001c0000002000000040020a20000000018000908000000008001822000021440400000028000610000000004005344080000004000000080002c200003144000000001000c11000002420000038408000000180000006001922020003840800010800000e1000000000c000000100000002801511010000000a0000000c0042880801501000002420200104400006288100000002
  | 8, 13 => 0x2a02000030440000030800000000500004200005044000000001001511010028a202002144040000004000000040000000a00000018000000100000003002a2202000000140000001000c91010001c200000384040062880000000060001c20200540400000000180085101000000020054440000000038000000400000008000484040001080000000040000000600000010006488080006100001802000000001c0000001000000020000000600048408000000100000003000242040000000400070808000000000182200003244040003080000851010000000400524404000000280000003002982000000002000000018000e101
  | 8, 14 => 0xa0000840000a2880800000030018a20000000020000000200000006000000040001840400000030014d10000000006002144040062880800000040000000c000000140062880000411000000c20200000014000708080000003000000080000001000a8080001051000000000800000010000000280000002002a220000304400000000000000004000822000051440400a888000006100000000060001840400a00800000e101000000000000001400628800000610100082200000000180060080000000000000000a0000000800848808001210000024202000384040003080800000020001c20200008400000000200006101
  | 8, 15 => 0xc0000000c000000180006101002a020000540404000108000000008002a22000000002000a8880800000030000c2000000002400628800000000300000008000000080000002000000040000000e00000014002088000000003000822000000000c0000001800000030000000800314400000000200000004000000080000000c0060880000000030001c202003144000060080000000020000000e0000000c0003081000000070000000600000008008488080101100000822000000000c002088000000007000000080003840000a2880000061010001c200000000100000001001501020000000c00540408000108000109101
  | 8, 16 => 0x2005404040001080000000040000c20200000024000000180000006002a22020000000c000000000000004001802000000002400628800000000200004200000000180000002000c5100002a02020000000000000010000e1000020a20200038404000000300000006000000080000000000a8880800c11000000420000018400000308080000005000000040042440400000028000000300000004003144000000003000000020000420000038400006488080000001
  | 9, 0 => 0x100000001000000020000000400000008000000000000002000000000000000000000000000000200000004000000000000001000000020000000400000000000000100000000000000080000001000000000000000000000000000000000000002
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def NN : Nat → Nat
  | 3 => 2
  | 4 => 30
  | 5 => 74
  | 6 => 111
  | 7 => 166
  | 8 => 170
  | 9 => 20
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 2
  | 5 => 25
  | 6 => 177
  | 7 => 1581
  | 8 => 1072
  | 9 => 31
  | _ => 0
def facts : List SliceFact := [(Restriction16.dom, Restriction16.roots, Restriction16.goal, 9), (Restriction27.dom, Restriction27.roots, Restriction27.goal, 9), (Restriction28.dom, Restriction28.roots, Restriction28.goal, 8), (Restriction29.dom, Restriction29.roots, Restriction29.goal, 7), (Restriction30.dom, Restriction30.roots, Restriction30.goal, 7), (Restriction31.dom, Restriction31.roots, Restriction31.goal, 7), (Restriction34.dom, Restriction34.roots, Restriction34.goal, 7), (Restriction35.dom, Restriction35.roots, Restriction35.goal, 7), (Restriction36.dom, Restriction36.roots, Restriction36.goal, 7), (Restriction37.dom, Restriction37.roots, Restriction37.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 177, 8, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffffffff00000000, 32)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction27.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction28.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction29.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction30.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction31.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction34.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction35.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction36.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction37.lower⟩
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
private theorem tagChecked_168 : ∀ i, 168 ≤ i → i < 177 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 9 168 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 177 → dat.tagsOK i = true := (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split (range_split tagChecked_36 tagChecked_48) (range_split tagChecked_60 tagChecked_72))) (range_split (range_split (range_split tagChecked_84 tagChecked_96) (range_split tagChecked_108 tagChecked_120)) (range_split (range_split tagChecked_132 tagChecked_144) (range_split tagChecked_156 tagChecked_168))))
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 30 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 6 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 30 → dat.check 4 i = true := (range_split z4_0 (range_split z4_12 z4_24))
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
private theorem z5_72 : ∀ i, 72 ≤ i → i < 74 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 2 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 74 → dat.check 5 i = true := (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split (range_split z5_36 z5_48) (range_split z5_60 z5_72)))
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
private theorem z6_108 : ∀ i, 108 ≤ i → i < 111 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 3 108 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 111 → dat.check 6 i = true := (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48))) (range_split (range_split z6_60 z6_72) (range_split z6_84 (range_split z6_96 z6_108))))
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
private theorem z7_156 : ∀ i, 156 ≤ i → i < 166 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 10 156 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 166 → dat.check 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split (range_split z7_36 z7_48) (range_split z7_60 z7_72))) (range_split (range_split z7_84 (range_split z7_96 z7_108)) (range_split (range_split z7_120 z7_132) (range_split z7_144 z7_156))))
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
private theorem z8_168 : ∀ i, 168 ≤ i → i < 170 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 2 168 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 170 → dat.check 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_12 z8_24)) (range_split (range_split z8_36 z8_48) (range_split z8_60 z8_72))) (range_split (range_split (range_split z8_84 z8_96) (range_split z8_108 z8_120)) (range_split (range_split z8_132 z8_144) (range_split z8_156 z8_168))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_12 : ∀ i, 12 ≤ i → i < 20 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 8 12 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 20 → dat.check 9 i = true := (range_split z9_0 z9_12)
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
def target (x : Fin 7 → Bool) : Bool := (312082571753694075845731688977346912448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [14, 3]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [16, 13]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114856

theorem PEqualNP.Outside.L_meta_114856 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312082571753694075845731688977346912448 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312082571753694075845731688977346912448 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312082571753694075845731688977346912448 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312082571753694075845731688977346912448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114856.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [14, 3]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [16, 13]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
