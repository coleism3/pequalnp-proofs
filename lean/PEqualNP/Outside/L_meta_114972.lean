import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114972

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
def dom : Nat := 0x2020202020202020
def goal : Nat := 0x2020200020000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (13, 29), (13, 45), (21, 29), (21, 53), (37, 45), (37, 53), (5, 29), (5, 45), (5, 53), (13, 61), (21, 61), (37, 61),
  (5, 61)]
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
def dom : Nat := 0x2222222222222222
def goal : Nat := 0x2220220022000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(2314885530818453536, 49, 53)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xa0a0a0a0a0a0a0a0
def goal : Nat := 0xa0a0a080a0808080
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(9259542123273814144, 5, 7)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xa0a00000a0a00000a0a00000a0a
def goal : Nat := 0xa080000080800000a0000000800
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (3, 11), (3, 67), (9, 11), (9, 41), (33, 41), (35, 43), (35, 99), (65, 67), (73, 75), (73, 105), (97, 99), (97, 105),
  (1, 11), (1, 41), (1, 43), (1, 67), (1, 75), (1, 99), (1, 105), (3, 107), (9, 107), (33, 107), (35, 107), (65, 107),
  (73, 107), (97, 107), (1, 107)]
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
def dom : Nat := 0xaaaa0000aaaa
def goal : Nat := 0xaa8000008880
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction4
namespace Restriction5
def dom : Nat := 0xaaaaaaaa
def goal : Nat := 0xaa808880
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f0f0f000000000f0f0f0f0, 28), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction5
namespace Restriction6
def dom : Nat := 0xaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaa0aa80aa808880
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (3, 7), (3, 11), (5, 7), (9, 11), (9, 25), (9, 41), (13, 15), (13, 29), (13, 45), (17, 25), (19, 23), (19, 27),
  (21, 23), (21, 29), (21, 53), (33, 41), (35, 39), (35, 43), (37, 39), (37, 45), (37, 53), (49, 53), (49, 57), (51, 55),
  (51, 59), (1, 7), (1, 11), (1, 15), (1, 23), (1, 25), (1, 27), (1, 29), (1, 39), (1, 41), (1, 43), (1, 45),
  (1, 53), (1, 55), (1, 57), (1, 59), (3, 63), (5, 63), (9, 63), (13, 63), (17, 63), (19, 63), (21, 63), (33, 63),
  (35, 63), (37, 63), (49, 63), (51, 63), (1, 63)]
def dictW : Nat → Nat
  | 0 => 0xaaaaaaaa00000000aaaa0000aaaa0000aa00aa00aa00aa00a0a0a0a0a0a0a0a0888888888888888800aa00aa00aa00aa00a000a000a000a000000000aaaaaaaa
  | 1 => 0xaaaaaaaaaaaa0000aaaaaaaaaa00aa00
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x4908000c18601ffcffffffff81c484000038e00907ffffe007fff
  | 1 => 0x7c00000ffc00031c0000781f80001800000003f024a00001c71c4
  | 2 => 0x1fe00003fffc00f8c0001ff81f8
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffd2afc38e278000c44ad5501400062256aa80a00000fe003edf
  | 1 => 0xfffff80ffe0907fffc3c7c1fa43fff9dda9557f5fff399abd75c5
  | 2 => 0x3fffffe3ffff61fffffedffebfa
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x765315
  | 5, 0 => 0x97654368765436076432506543057654326
  | 6, 0 => 0x765435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0xf6df778d
  | 5, 0 => 0xbcf25ce1b2ae37379145353a49f8d9b832bc168c
  | 6, 0 => 0x113645cb
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xb05167e95d03e4d42b71cc2d113645cb
  | 5, 0 => 0xf7e811fbe394918d86b4d905786bd5a5764e021e737c89976a3e44d36835cd235de06cf359ecc9c34e8780a74bb6272e4105d8293c796e35323e649d22fcbfdb2260966f21ce8d19113645cb095f72a2
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xac
  | 5, 0 => 0x50d131061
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
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 4), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 10, 4, 64, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffff000000000000ffff0000, 16)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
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
end Restriction6
namespace Restriction7
def dom : Nat := 0x20202020202020200000000000000000
def goal : Nat := 0x20202000200000000000000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (77, 93), (77, 109), (85, 93), (85, 117), (101, 109), (101, 117), (69, 93), (69, 109), (69, 117), (77, 125), (85, 125), (101, 125),
  (69, 125)]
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
end Restriction7
namespace Restriction8
def dom : Nat := 0x22222222222222220000000000000000
def goal : Nat := 0x22202200220000000000000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(42702100946941297373481143637089714176, 113, 117)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def goal : Nat := 0xaaa8aa88aa8888880000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(181483929024500513837294860457631285248, 65, 67)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def goal : Nat := 0xa080a080a0808080a000a000a000800
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(13344202929541446362456363235405332480, 9, 25)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xaa000000aa000000aa000000aa0000
def goal : Nat := 0xa800000088000000a0000000800000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (19, 23), (19, 83), (21, 23), (21, 53), (49, 53), (51, 55), (51, 115), (81, 83), (85, 87), (85, 117), (113, 115), (113, 117),
  (17, 23), (17, 53), (17, 55), (17, 83), (17, 87), (17, 115), (17, 117), (19, 119), (21, 119), (49, 119), (51, 119), (81, 119),
  (85, 119), (113, 119), (17, 119)]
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
def dom : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def goal : Nat := 0xa800880088008800a0008000800080
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(882690466156438086232522081719418880, 37, 53)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def goal : Nat := 0xaa88000088880000aa8000008880
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction13
namespace Restriction14
def dom : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def goal : Nat := 0xaaa80000aa880000aaa00000aa800000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(225968759336048150075525652920171233280, 17, 25)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xaaaaaaaa00000000aaaaaaaa
def goal : Nat := 0xaa88888800000000aa808880
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f0f0f000000000f0f0f0f0, 28), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction15
namespace Restriction16
def dom : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def goal : Nat := 0xaaa8aa8800000000aaa0aa8000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction14.lower
end Restriction16
namespace Restriction17
def dom : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaa8aa88aa888888aaa0aa80aa808880
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (3, 7), (3, 11), (3, 67), (5, 7), (9, 11), (9, 25), (9, 41), (13, 15), (13, 29), (13, 45), (17, 25), (19, 23),
  (19, 27), (19, 83), (21, 23), (21, 29), (21, 53), (33, 41), (35, 39), (35, 43), (35, 99), (37, 39), (37, 45), (37, 53),
  (49, 53), (49, 57), (51, 55), (51, 59), (51, 115), (65, 67), (69, 71), (73, 75), (73, 89), (73, 105), (77, 79), (77, 93),
  (77, 109), (81, 83), (81, 89), (85, 87), (85, 93), (85, 117), (97, 99), (97, 105), (101, 103), (101, 109), (101, 117), (113, 115),
  (113, 117), (113, 121), (1, 7), (1, 11), (1, 15), (1, 23), (1, 25), (1, 27), (1, 29), (1, 39), (1, 41), (1, 43),
  (1, 45), (1, 53), (1, 55), (1, 57), (1, 59), (1, 67), (1, 71), (1, 75), (1, 79), (1, 83), (1, 87), (1, 89),
  (1, 93), (1, 99), (1, 103), (1, 105), (1, 109), (1, 115), (1, 117), (1, 121), (3, 127), (5, 127), (9, 127), (13, 127),
  (17, 127), (19, 127), (21, 127), (33, 127), (35, 127), (37, 127), (49, 127), (51, 127), (65, 127), (69, 127), (73, 127), (77, 127),
  (81, 127), (85, 127), (97, 127), (101, 127), (113, 127), (1, 127)]
def dictW : Nat → Nat
  | 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00a000a000a000a000a000a000a000a000a000a000a000a0002200220022002200220022002200220000aaaa0000aaaa0000aaaa0000aaaa0000222200002222000022220000222200000000aaaaaaaa00000000aaaaaaaa
  | 1 => 0xa0a0a0a000000000a0a0a0a000000000a0a08080a0a08080a0a08080a0a08080a0a00000a0a00000a0a00000a0a00000a000a000a000a000a000a000a000a00088888888aaaaaaaa88888888aaaaaaaa888888888888888888888888888888888888888888888888000000000000000022222222222222222222222222222222
  | 2 => 0xaa008800aa008800aa008800aa008800aa000000aa000000aa000000aa000000a8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0a8a8a8a888888888a8a8a8a888888888a8a88888a8a88888a8a88888a8a88888a888a888a888a888a888a888a888a888a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a080808080a0a0a0a080808080
  | 3 => 0xaa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa00aa00aa00aa00aa88aa88aa88aa88a080a080a080a080aa888888aa888888aa888888aa888888aa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa00aa00aa00aa00aa00aa00aa00aa00aa00aa0088008800aa00aa0088008800aa00aa0000000000aa00aa0000000000
  | 4 => 0xaaaa0000aa000000aaaa0000aa000000aaaa000000000000aaaa000000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa80aa80aaa0aaa0aa80aa80aaa0aaa088808880aaa0aaa088808880aaa0aa80aaa0aa80aaa0aa80aaa0aa80aaa0aa00aaa0aa00aaa0aa00aaa0aa00aaa08880aaa08880aaa08880aaa08880
  | 5 => 0xaaaaaa0088888800aaaaaa0088888800aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aa008800aa008800aaaa8888aa888888aaaa8888aa888888aaaa8888aa008800aaaa8888aa008800aaaa888888888888aaaa888888888888aaaa888800000000aaaa888800000000aaaa0000aaaa0000aaaa0000aaaa0000
  | 6 => 0xaaaaaaaa88888888aa00aa0088008800aaaaaaaa88888888a0a0a0a080808080aaaaaaaa00000000aaaaaaaa00000000aaaaaa8888888888aaaaaa8888888888aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaa8800aaaaaa00aaaa8800aaaaaa00aaaa0000aaaaaa00aaaa0000aaaaaa00aa00aa00aaaaaa00aa00aa00
  | 7 => 0xaaaaaaaaaaaaaaaaa0a08080a0a08080aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaa888888aaaaaaaaaa888888aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa008800aaaaaaaaaa008800aaaaaaaaaa000000aaaaaaaaaa000000aaaaaaaa88888888aaaaaaaa88888888
  | 8 => 0xaaaaaaaaaaaaaaaaaaa08880aaa08880aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xfcdb4bffffffffff818f8f1022cf38ffffffffc7c1fe0fe03ffb3ca3bfffffff1f07f83880fe23f07ffffffffc03ffe001ffff
  | 1 => 0xd576d7fffffffe318efc78f1dff3ff3ffffffffffe07ffffc0f7cc9080000000fff8183870020a224200000000738040e1c008
  | 2 => 0x8fe5fffffffff00ffff077fffc009210000000000001c1c380700000000000000000000000003ff6deffffffffffffe3e3c7f8
  | 3 => 0x20080000000001c00003800000200400000000003800001c000080100000000000e00000700000800800000000001c00000380
  | 4 => 0x82584000000000e007077e01c0892900000000001c1c1c3b872a892800000001ce7103870e208020000000000700000e00000
  | 5 => 0x2a892800000001ce7103870e2080b210000000070001cfc3807
  | 6 => 0xd776f7fffffffe31fefc78ffdc0c00c00000000001f800003f0000000000000000000000000000000000000000000000000000
  | 7 => 0x324b400000000007e7070efdc0c00c00000000001f800003f003002000000000007e00000e00009210000000000001c1c3807
  | 8 => 0x20080000000001c000038000002c04c00000000039f8001c3f00b0130000000000e7e00070fc0200400000000003800001c000
  | 9 => 0x4030000000000e00007c00000100c000000000380001f0000002b893800000001ce7f03870fe08c20c00000000701f80e003f0
  | 10 => 0x4034000000000e00007c70000100d210000000380001f1c38074034000000000e00007c70000130c700000000383e01f01fc00
  | 11 => 0x4030800000000e00007c00e00130d710000000383e01f1dfc074c00000000000e0f800000000100d210000000380001f1c3807
  | 12 => 0x4f31f00000000e0ffe7c07ffc130c700000000383e01f01fc004c31c00000000e0f807c07f0010cc0c00000003801f9f0003f0
  | 13 => 0x7000000000000ff00000000001c020000000003fc0000e00000703e000000000ff0007ff8000100d210000000380001f1c3807
  | 14 => 0x733e300000000ff07e7ff80fc1c0f8000000003fc001ffe0000703e000000000ff0007ff80001c0fa100000003fc001ffe3807
  | 15 => 0x7fc1000000000fffff80070001ff00000000003ffffe00000007c3fc00000000fff807ffff001c0fa100000003fc001ffe3807
  | 16 => 0x1ff04000000003ffffe001c0007fc0300000000fffff80000fc1ff24a00000003ffffe0e1c388
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x100008005080006040000000001e1e1e1c3c16e07e02df00000060005000a048010809000000001fe01fc01ede000fdbf
  | 1 => 0x2aaae332a318ee868d1d80000066666225d6a075b5680d000001999988975a81d6d5a0340000044446225528045a54809
  | 2 => 0xfffffc9ffd2ff257b7f0f3f6fffffff267f4abc94a4fc3c789ffffffc99f800025293c040801000000d980b5436b5b03c38760
  | 3 => 0xfffffd5001c805c84017940803fffff45546335538c45a5c989fffffd050184850e2016072403fffff11101110211c00408380
  | 4 => 0xfffffd9dfdaef75eb3f6f7e67ffffff377f5bbcb5bcfc7cfb9ffffffd5551ccd5ce7117972e27fffff54547235729445e54a89
  | 5 => 0xfffffe066627680536282256cbfffff818181c201490a009520fffffdddf9ccd7def3d7d7ae37fffff767f7abdf6b4fdfd7a9f
  | 6 => 0xfffffeeeee776ab5fee96adfdbfffff99999dda295f8a4a97f2fffffe60667268a05a29284b4bfffff98019c0228120a4a0240
  | 7 => 0xfffffeffff7ffaf7fff9fbfffffffffbfff9ddabdfffa5ab7f6fffffefff94cdaf7ffd1d3ae37fffffa7ffcbfe95edfe3cfdbf
  | 8 => 0xffffff7177fafdea5b3fbd6b6ffffffddddffff7bdfcfefdffbffffff6767f7edaf7e3f2f7fcbfffffc5ddebff53cdcfadddbb
  | 9 => 0xffffff8607870f0d247e065483fffffe001e003c2001f810000ffffff7777fffdef7f3fbf7feffffffddddffff7bdfcfefdffb
  | 10 => 0xffffff9e67af6f5d367ef656cbfffffe67feabfd6a4ffbd789fffffff9807a80f58007ef40003fffffe1e1e1e3c3e91f81fd20
  | 11 => 0xffffffe1e7f2efaada7f2deb4bfffffe7ffebffd7edffbdfdbfffffff9ffe276f5fb7e862d6dbfffffe7ffebffd7edffbdfdbf
  | 12 => 0xffffffe7e7f7efaffe7f2fffcbffffff9f9fdfbebff9fcbfff2ffffffe787f78fafec7f2ffd83ffffff999fddbeb5f9fcb97f2
  | 13 => 0xfffffff9fe726ffadbe968cb5bffffffe7e7237feb6f5f56a8dfffffff807f80ff8487ffc0903ffffffe7ffebffeb6ffff7adf
  | 14 => 0xfffffffe67ff6ffd7e7ffe5fcbfffffff99ffdbff5f9fff97f2fffffffe07ff0ffd6c7ffe5d83ffffffe7ffebffeb6ffff7adf
  | 15 => 0xfffffffff98cdfffffd6d7a637ffffffffe0003fffff0102004ffffffff87ff8fffec7ffffd83fffffffffffffffffffffffff
  | 16 => 0x3fffffffffebffffffffbdfdbffffffffffe776fffffe96adfdbffffffffe7337fffff5f5eb8d
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x7aa8f1146ab4f8e47ce910a47ce510a482a119f468a0f1147cd511c484d501f47aa8d1546ab0d154
  | 4, 0 => 0x7cf582514addaa83e455f35508cfac070a0d13570a0e9a22b09aa0342960b55c7c72bd546888957cc4d1014af9aa22c295f355c88fabe646880a57cacc1114b05c284a7d5f35386872b4506888957ca119f34a01f28467d1f353e5c72c16a80d0a57ca121914ad572d3e455f355c80fab55a6870a5
  | 5, 0 => 0x7cd57284a7da0b55094f8a680d571a1c299f38626888a680f5a9a1a299f38646888a670d941a2229a035665888a682f531a22299f354e94d0a680d571a1e29a035626888a66cd541a2229a038506878a682e141f34459f35345870a680d539a22299f355c7cd0e60105c283e455fb55c6870a67ce141a26459f355080d0a67ced71822299c37506888a67ce142434299f38508cd0a67cf141c3445a0b8506880a680d541a28299bb5506888a67cd54243429a0355084d0a6
  | 5, 1 => 0x7cf581a22299aa8344450567cf532534299f38506891167cbd41a22299f385094f9a66aa0e9a2229a03d4c6888a600f9c284a7d5f3d546888a680e141f3445a0b55ca0f9167ce141a1411a0b5506870a682d539a22299f3560a128a67cd571c3445a0b85094d0a67ce141c34459f34506888a67ce141f3245803e508cd0a57cd4d171c29a0355070d116
  | 6, 0 => 0xf9aa838688b3e6aa941a2229c03e6ab8d0e14c01f282228300600f971a222803407ad541a2229c03e6accb1114cf9aae507cd11782d541a222803c16aa0f9a2229c03e5094d0a00d01aa8345888a700f9aa834203b007cd589a222980416aa0f9114cf9aa8344c88a700f9aa83438533e6ab949a2229c040506888a00c01f354e6888a60105aa8344443416aa0d111a29e0bb6aa0d1114e01f28344458a60101aa8343c533e70a0d111419c03e6aa128a0cc01f283444400600f9c28222833007cd572534299f35506888a06ef9aa84a685027
  | 6, 1 => 0xf941a141c03007ce141f34459f355c6888e14e0203550688886010541a2228033e6ab8d111e29c03e6aa0d0a08cf9c28346488a77ce141a223c53807cd541b34299f3560a0d1114ef9aae5094d0a77cd54264a6853807cd4d1114059f385098d1114ef9aa8386888a700f9aa8141c333e6acd4253429c03e70a0d0a0ed01aae506888a77ce19a83444538082d541114199f38506888c14f01aa84c6888a77cd5421344453be7ad54253429df355c68b1114e020b55094d0a60105c283444533e7aa0d111e29e03566a0d1114ef9c28345888a7
  | 6, 2 => 0x2035506888a0cef9aa8344888a70101aa82228333e6ab8d111401e0b55ca0d1114f05aa84c6888a77cd54253e68538080e141a2229803e6aa129f14c01f35504440660105aa834283b007cf531a2229a035506888a00f01aa83e6888a782f5aa8344453807cd54253421803e344450200c01f3550283046
  | 7, 0 => 0x3e6aa088a0cc01f355094d0a600f9c283444533e6aa0d111401c0406aa0d1114cf9aa83e6888a700f9aa83444433e6aa0d111e29df355ca0d1114ef9aa84c6888a700f9aa834283b3e6acd41a2229df35506888c14ef9eb5506888a70105aa83444533e6aa0d162229c03e506888a00cf9aa834445067
  | 8, 0 => 0x1f35506888a6
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xd1500bf9c87b5babaab73464a853f6b7941c1cbd7f8bb64958438bb15821bc513eab32742714a0c5
  | 4, 0 => 0xf4c73a61cf06616dc2d691b5bc27ec08ade4b52191aa95a78ddf3aa17eb3fb9747ea625846cb976145c77ea33e0f511b395ade8335aa6fc235038f5d2cefa5e728c4646b20fa17be1e4920f90edc66010cf413550bba2573024f42c202043501
  | 5, 0 => 0xe92ccfbde0d017ece0c0c025de687070d28ca388ca52b770c763e234c728b9d6c2886ac3b2d22bd0b0bab121b0b9aa0bad66a67ca703b9999c4c28e598e11ccd784259256f3349186987c843610dd6205fa2237b5a82f11457d1fa4f51aaafc950fc5c5d4f299cd54e12bffa4da67cce4a382bb243cb6b9140ecf76840e6c641407e0dd33c8edb373c7c24bc35c964542f432dec2dc193da2a10051e238b9b0d22f6d4e82287824f2245b87120ceb8e11e913a421b73c1ba1afa1e281a39043f17c6336c0e0934870b610cc30998bac408a14f48088f3ac3061c69f005824ff9
  | 6, 0 => 0xb85cff05b6ee001fb07c0e34ad406e52a2c9539e9ee572f69bbcdd00992afcd1902ae2148e0f9cc48d46b2298a8535b384daa29184310240831fb4bc8306f55682a4d4f6729f32ca71623d2e70ed2f6470e444f56d11298f6bc6647e6b429c4267eb9e3367e372e066ca64d55d897f9c5bce91c75a2096e459072c7b580fd3f357ddfec756ec0e3c54460ef85293afe3500ba8fd4e4b6c91471a153f4561f1b944a5cd95438f3231430c05f04032bb793c296db63bfcb3523bc4e5843810675533e1b49a30da6fff2973ffa1292a23e62695c24f2200e760215c5e822000ddd61c17ca5e13633ab90d53dbe10c1848a30b98ee0c0acbd4fb01d7c6cb00211c4a
  | 6, 1 => 0xfb86223ff7e79d83f3bbd592f1e822f4ea428361e497f03fe3d1e483e2793dcadc0797d6d6601e94d2da78b1cd5c08d4cb507998ca39de34c7a0c08ec6d874a1c5a78f94bea93e44
  | 7, 0 => 0xf9ef2490ea677a9de8ac8cc8d183c896d0cf744ed06d2d32b373bd507e81189877207e627175eb405fb873b25f3a7b795a1c9b02547ebb8f4a24c84b46660a772fa74e9f01b9713d
  | 8, 0 => 0xd702c34c
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xe06e0bb9b97f1fc559a3e1984f72bc3c450d72cb38aacda22ae0cb3920fa17be
  | 4, 0 => 0xea02db14e56dc5dde330f1b6d6bc4553d4d3a115d401efbad2fe4cd8cd355ee9bc551bc5b9965fafafe6158aa313f0db9da7d9f09094ce4b8e1c87c78b37ae5085b0782f8373a4087e964c217ae74b7276e543a473230eab718b0c2c6a595ab46533380363808c535a82f114518db76a4c230e4d49de7f2c3f3985863edc37953a46c645340e515533364fb51b7f97ba14a6f64a0a8039cf09e8fc7c067711b60094d6d7
  | 5, 0 => 0x4b50d54e4afa8ef34a24c84b48895e964781db4d46b39374458b7e16446020f141adc203412390633f14691d3e5a07243e24db953dedc60c3c1f7a9a3ad3ed623754fc1f33e1b49a330779a831a44c252f9ead232dae659c2bc79af92aec7af0292a23e62873e6b1279be51123697bca22cdde0320a99a042052a2e02034ea3c1fd198641ebe69ff1c759e771c1843cd1b106ecc1a1403ea1805bbc01779b32a170668a814ad98ad143ddc25114d26d3110f360510451ea90edee1ff0e7ad5aa0dfa7b1b0cd32aea0bc3024a0b55178f07bd1c0507ac65550705bc06054b5863049885fd047221de0382082702dd98280254a52301d69b51006a5e830011282a
  | 5, 1 => 0xc5bb5e53c466cf2abc5af61fba0f4528b9374388b4ec9d08b316be2ab2f6b121b06e1cfaafe6158aaa90f422a55c33cfa4b6db63a39144b3a2c2efd09ec4537e9d0965a99bbcdd0095898e0292c7a3569071eb58906470b78adaad328469516983675882830c900b7f9d43ac7ed75acd7d39a0307cffb9667c32ec257a160d8b786510eb77d939647760cf2275264bef7157cf92714f41556eeb14546db7c8c96ce988096cbf290b6c9078986b42b6186b043b3665efd874605c563c5fdf98bd5fde5ab15dc08d9b5b75f9df5a7b16b659bf58a657f1f17d57ddfec754a31b5d54460ef84fcb37f94f9e46d34f616aa34ee8c51d4d6eaf004cbd24644c1c8788
  | 5, 2 => 0xfe033fedfc480fb8fa206f02edb16152ed5ff84aed2942f7ea677a9de8ac8cc8e53b57f1e46b399edb844664db0f0c19d8c41568d702c34cd5d448d8d475ef35d3125e2cd0cf744ecff66cb1cb21daafcb0003c6
  | 6, 0 => 0x378c194337642c1136e7038f35d12b6e352c15ba34ad1f8732cc9e1130e48c902fc78db12f1077ed2f04f8f12e3af12c2df627922c43fc902bd7b9362a0bcce828f6032b28af9f86288f84a0278547b126dcdffe26b214f524c54751244ebd5623240d7d22631db420cecc681fe8a4f01e1e489d1df412f41d35cda01985f846184ab18e17fd21211755eb421751b0f816ee81cc15c77f2b151e288e13d74615137b1dc612db73c1112085ec109c3ca5107615a10fe8ef950d20bf570cbfe7d50b8c04240b0772d90969c27f0910e72608bce3ef0804f56207b5e71805faf94304df781b03ea62f802bfb31f0260107701b9713d0138c0460061ba1d0011cdad
  | 6, 1 => 0x758bdeee7566576675015f4f74db763c7405f0e9738d0dbb7317d19a71711e906e2b44b86e1464b96d8152536baa990c6880b19666e13e6a6628850b65b705a6632dfdd56302fe2462088ba961c88bec611fd1b35d49dd9f5d414ad85cfd13045c6cfa595b8fea235ac1ef1759cac1c8598524b4595a71ba58474355581b47c356eea79f56c33a08564541cf556c6ecf53e94c04534aef2d5287a2b551beb8de512761584fc946844f8dac874f69c3094dbb02e94d641c474d15698c4d0d555d4b8981e54ac6d45349cae3c44544de23425b708341a6a44340d31ba5406a2adb4026f9363f134f9d3d70d0cd3bcdd5d73a12e802391f19e638532fbc383d9712
  | 6, 2 => 0xc507f9a3c1ed04e2c1b1a392bdea4454bc3560ecbbee72eebb1fec06b9bf7ed8b9774a14b6d2760bb5bb23f0b41194d7b3a9afefaf9833a2af62eea6af5dd446ad878c01ab6ff354a8f63ecea8d0a99ba4bfc9a0a417103d9fb206d99ef55d919ec4537e9e88c8d49d596ebd9c723dc19b05e59a991c70bf9778c1e9974966f19647bd8095adc3c19345559191e5cfe99017b3d68f7c58258f488b768cbabc1d8b5f9c2d88ca47de882c6cd686e4edf88535cea084bc37de83cd25c182bbf11a8248e869821237ec808dfa947fbb19107f9ed5d77e002b3b7de8fa477d99c9fb7d5425307cb3a7907c99c8107c16bce27b3ec42a7aac69b9784dc99a7592d6c2
  | 6, 3 => 0xfa01c2cff975a11ff8c43793f7f2dc3cf79bdb33f6e0fde0f2c01cdef268d549f21441d3f2016b30f1d0f9ddf0f9eae6f0467d5bed5df211ea9e889cea06ad30e97599c4e49c15dce4342b9fe360ba39e216f6aee17240f3dfb7531ede9cb3dfdc7c0cfadc011924dbe7b674da553afcd86964e1d702c34cd6c294c3d41f355dd3b88f8fd3918e75d37a693ed244ede8d183c896d154628ecd9d8b66cd983c6acd3ea001c965429dc88e8eecc777f388c71f9250c71a4becc6738af1c5f5acfec564a47bc51d86cc
  | 7, 0 => 0xff76bc70f7131a73f4512fc7dfad734fde9cb3dfd702c34cce0d89a2bfaa9912bbee72eeb3badaffa528ac8f70686e706ee431186c5661bf469d79d92f29522928691e8625ba6295242761f223824c3e
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x19020ac11048100000001000801028608240400304412102090143041202
  | 4, 0 => 0x304412040019020a003204140020881000c810500000000001044100064881b0441204608824080000000800400810010510660882408003204140020881000c81050019020a0030441218209013044120400000004000000100082884000c01028090240200304410006088243041202408824080030441202409008008010200000008001044080040081001051080020a21000300408006488180000002
  | 5, 0 => 0x100204000000080000000000000020000000e00000010004008100041102000000060000001400808808000000264990400004044040082883000000090000000c0000000e9a84100000000070000000c0000000c0040882000801020000000c00000000000000100000007a0a18400000000000000001d310920000000004c11048100020881000000020000000a0000000800000028000000900000006003004080000002d04c820000182202001044080000002800000040000000a00000014004088200081104000000040000000c00000020000000900102208000000100020882000000020020220200104408000000180000006
  | 5, 1 => 0x2022030d430800002088100000000000000040000001000000020000000000182208000000080000001800000010008220400000020000000100000004002022020000000c0000001d100a2000000000000104410000000280000007001022080000000400000010000000300000002002044040000001000c810500202202003204140060882000000060000000a0000000c0000001000000050000001000104408000000280000005000000040020040800000028004110200000010000000080000002800000040000000e000000080000002800411040000000e00000018000000200000005a099040000000008000000480000009
  | 5, 2 => 0x500000000000000000020881000000040000000e000000100000001000c1104000000040020441000000010000000200000000001044100060880800411020000000000000008000000100000005
  | 6, 0 => 0xa00000008000000200000002000000040000001800000020000000400000006000000100000001000000000000000200000004000000400000008000000080000000800000010000000500000004000484000000000800000070000000400028400000000180000003000000000000000800000048000000100000004000000100000002000000050000000200000008000000280000001000000100000001000000010000000100000010000000080000003800000020000000e000000240000000800000020000000400000014000000200000002000000080000001c0000000000000050000000a00000014000000480000002
  | 6, 1 => 0x800000018000000200000005000000020000001c000000100000002000000040000001c000000200000001002182000000000400000048000000400000008000000100000001000000030000000c00000014000000200000007000000040000000c000000280000005000000080000000800608820001210000000012000000100064880000000040000000600000010000000080000002000000080000001000408820000000200000002000000140000003000000020021a20000000010000000480000009000000080000001c0000004800000040000000a000000100064080000000040000000400000010000000480041104
  | 6, 2 => 0x80000000c000000380000004000000080000000c000000200000004000000080000000800000018000000100000004000000180000003000000030000000400000004000000100000004000000020000000c000000000000002000000080000001800000028000000800000000000000080000000000000020000000200000004000000080000004000000060000000c0000001000000020000000200000008000000200000005000000060000000000000020000000300000008000000080000001000000040000000e0000000800000020000000000000002000000080000001000000070000000800000014000000180000001
  | 6, 3 => 0x80000001000142000000000c00000008000000100000002000000080000001000411020000000a000284000000001000000000000000400028400000000080000004000000080000001000000010000000400000004000000080000000000000090000000400000004000000100000000000000000000000800000018000000400000006000000040000004000000020000000a0030441000000028000000200024200000000080020881000000000000000a00000000000000100000002
  | 7, 0 => 0x400000000000000000000004000000080000000800000010000000000000000000000000000002000000040000000000000000000000100000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def NN : Nat → Nat
  | 3 => 10
  | 4 => 24
  | 5 => 56
  | 6 => 82
  | 7 => 18
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 8
  | 4 => 41
  | 5 => 149
  | 6 => 242
  | 7 => 20
  | _ => 0
def facts : List SliceFact := [(Restriction6.dom, Restriction6.roots, Restriction6.goal, 7), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 6), (Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 5), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 5), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 5), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 5), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 5), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 67, 7, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffff000000000000ffff0000, 16)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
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
private theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 48 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 60 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_60 : ∀ i, 60 ≤ i → i < 67 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 7 60 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 67 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split tagChecked_36 (range_split tagChecked_48 tagChecked_60)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 10 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 10 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 10 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 12 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 24 → dat.check 4 i = true := (range_split z4_0 z4_12)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 56 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 8 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 56 → dat.check 5 i = true := (range_split (range_split z5_0 z5_12) (range_split z5_24 (range_split z5_36 z5_48)))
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
private theorem z6_72 : ∀ i, 72 ≤ i → i < 82 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 10 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 82 → dat.check 6 i = true := (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split (range_split z6_36 z6_48) (range_split z6_60 z6_72)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_12 : ∀ i, 12 ≤ i → i < 18 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 6 12 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → dat.check 7 i = true := (range_split z7_0 z7_12)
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
end Restriction17
namespace Restriction18
def dom : Nat := 0x3333333333333333
def goal : Nat := 0x2220220022000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(2459565876494606882, 24, 25)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xf0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0e0c0e0c0c0c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(11574427654092267680, 28, 29)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0xff00ff00ff00ff00
def goal : Nat := 0xea00ea00ea00c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xf0f0f0f0f0f0f0f0, 60)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction20
namespace Restriction21
def dom : Nat := 0xffff0000ffff
def goal : Nat := 0xeac00000c8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(187647121205930, 10, 11)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction21
namespace Restriction22
def dom : Nat := 0xffff000000000000000000000000
def goal : Nat := 0xeac8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xaaaaaaaa00000000aaaaaaaa, 31), (0xcccccccc00000000cccccccc, 30), (0xf0f0f0f000000000f0f0f0f0, 28), (0xff000000ff000000ff000000ff00, 8), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction11.lower
end Restriction22
namespace Restriction23
def dom : Nat := 0xffff000000000000ffff00000000
def goal : Nat := 0xeac8000000000000eac000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5192217630372313364192902785269760, 35, 99)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction22.lower)
end Restriction23
namespace Restriction24
def dom : Nat := 0xffff0000ffff0000
def goal : Nat := 0xeae00000eac00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction23.lower
end Restriction24
namespace Restriction25
def dom : Nat := 0xffffffff
def goal : Nat := 0xeac0c8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction21.lower
end Restriction25
namespace Restriction26
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeae0eac000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction23.lower
end Restriction26
namespace Restriction27
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeae0eac0eac0c8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (2, 6), (3, 7), (3, 11), (4, 6), (5, 7), (9, 11), (9, 25), (9, 41), (10, 11), (10, 14), (12, 14), (13, 15),
  (13, 29), (13, 45), (17, 25), (18, 22), (19, 23), (19, 27), (20, 22), (21, 23), (21, 29), (21, 53), (24, 25), (26, 27),
  (26, 30), (28, 29), (28, 30), (33, 41), (34, 38), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (37, 53), (40, 41),
  (42, 43), (42, 46), (44, 45), (44, 46), (49, 53), (49, 57), (50, 54), (51, 55), (51, 59), (52, 53), (52, 54), (56, 57),
  (58, 59), (58, 62), (60, 61), (60, 62), (0, 6), (0, 7), (0, 11), (0, 14), (0, 15), (0, 22), (0, 23), (0, 25),
  (0, 27), (0, 29), (0, 30), (0, 38), (0, 39), (0, 41), (0, 43), (0, 45), (0, 46), (0, 53), (0, 54), (0, 55),
  (0, 57), (0, 59), (0, 61), (0, 62), (2, 63), (3, 63), (4, 63), (5, 63), (9, 63), (10, 63), (12, 63), (13, 63),
  (17, 63), (18, 63), (19, 63), (20, 63), (21, 63), (24, 63), (26, 63), (28, 63), (33, 63), (34, 63), (35, 63), (36, 63),
  (37, 63), (40, 63), (42, 63), (44, 63), (49, 63), (50, 63), (51, 63), (52, 63), (56, 63), (58, 63), (60, 63), (0, 63)]
def dictW : Nat → Nat
  | 0 => 0xaaaa0000aa00000033333333333333330fff0fff0fff0fff0f0f0f0f0f0f0f0f00ff00ff00ff00ff0000ffff0000ffff000033330000333300000000ffffffff
  | 1 => 0xccccccccccccccccc0f0c0f0c0f0c0f0aaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aaaaaaaaaa008800aaaaaa00aaaaaa00aaaaaa00aaaa8800aaaaaa0000000000
  | 2 => 0xf0f0c0c0c0c0c0c0f0f00000f0f00000f0c0f0c0f0c0f0c0f000f000f000f000eeeeeecccccccccceeeecccceeccccccccffccffccffccffccccffffccccffff
  | 3 => 0xfcfcfcfcccccccccfcccfcccfcccfcccf0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0c0c0c0c0f0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0
  | 4 => 0xffff000000000000ffccffccffccffccffccccccffccccccff00ff00ff00ff00ff00ff00ff000000ff00ff0000000000ff00cc00ff00cc00ff000000ff000000
  | 5 => 0xffffff00ffff0000ffffccccffffccccffffccccffccccccffffccccff00cc00ffffccccccccccccffffcccc00000000ffff0000ffff0000ffff0000ff000000
  | 6 => 0xffffffffffff0000ffffffffff00ff00ffffffffff00cc00ffffffffccccccccffffffff00000000ffffff00ffffff00ffffff00ffffcc00
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8f1f1f0fffffff07f07f83fc01f80ff00ffffffff000fff8003fff80b900dcffffff000cf88003cf88000ffffffffff0000007ffffff
  | 1 => 0x500000000000001b0000000000d9b9b9dcffffffce3cf8e7c7cf8bf7f7f3fffffff3ff3ff9ffc3ffb7676733ffffff39f3879c3c3e7
  | 2 => 0x515000000000001b07680000000500159000000001b00003b78e00500150000000001b00003b40000500000000000001b0000000000
  | 3 => 0x2646462300000031c30718383070818180c00000006007803c00180515159a00000001b07683b78f60515009000000001b07680038e0
  | 4 => 0x2746462300000031f30718383072746462300000031f3071838307af5f5f2fffffff37f37f9bfc31fa6ff46ffffffff31cfff983bfff
  | 5 => 0x48000000000000c60000000000048009800000000c6000063c0000408080c0000000c00c006003c00408080c0000000c00c006003c00
  | 6 => 0x48980000000000c60c78000000048980000000000c60c780000000488098c0000000c60c0063c3c0048009800000000c6000063c0000
  | 7 => 0x6ede4623000000f7cf7f183830766c6c6e3000000f1cf07783bf07489898cc000000c60c7863c3c1848989800000000c60c7863c0000
  | 8 => 0x70e0e000000000f80f807c0000070e00000000000f80f8000000007040e020000000f803007c003007000e000000000f800007c00000
  | 9 => 0x7f000000000000fff000000000076e6e6f3000000f9cf877c3bfe77646e623000000f9c3077c3830770e0e0f0000000f80f807c03fe0
  | 10 => 0x7f464623000000fff30718383077f460000000000fff30700000007f00ff00000000fff0007ffc0007f00e000000000fff0007c00000
  | 11 => 0x7fe0ff00000000ffff807ffc0007f46ff23000000fff3077ffc3077f46e623000000fff3077c383077f46e020000000fff3077c00300
  | 12 => 0x7fff4623000000ffffff98383077fff0000000000ffffff80000007fe0fff0000000ffff807ffffe07fe0ff20000000ffff807ffc300
  | 13 => 0x7fffff00000000fffffffffc0007fffe0f0000000fffffffc03fe07fffe020000000fffffffc00300
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xe186306d05b02d801b0000000001f81f000fbf8002fbf0000000000a0000004a08002080000000000007ff0000007dfdf7f
  | 1 => 0xffffffff7a03805bb0402f250400000000052a2804a34e0a7070c0000000003e79e71ff1df8efc1ff000000003061841921848c241e4
  | 2 => 0xffffffff7af3945bb5f6af279e4ffffffff7ae3d45bb5e4afb79e4ffffffff7ae3d45bb5e4afb79e4ffffffff7ae0005bb5e48202080
  | 3 => 0xffffffffad5d7fb5cb1f58f8f3fffffffff8f1c7ba6da5b52d8e1bffffffff7af3d65bb5f6afb79f6ffffffff7af3945bb5f6af279e4
  | 4 => 0xfffffffffffd7fffffffdafafbfffffffffff5ffffffb5f7ffdf7fffffffffaf5d7fb7db5f5af8f3fffffffffadfd7fb5cfbfd8fafbf
  | 5 => 0xffffffffcf1c7be6da5b52d8e1bffffffffce0660e6d04073d9000ffffffffcd9e7be4ce3b71dbe1bffffffffc18618e00e207103e00
  | 6 => 0xffffffffcf9c7be6de7b52dae1bffffffffcf9800e6de7b0202000ffffffffcf8678e6de6073dbe00ffffffffcf1e7be6da5b73d9e1b
  | 7 => 0xffffffffefdd7ff7df7f5afaf3fffffffffeddf7ff5cf3f79fbf3fffffffffcf9e7be6de7b73dbe1bffffffffcf9e60e6de7b73db000
  | 8 => 0xfffffffff1e780f92fa4fd270c0fffffffff1e000f92fa48002080fffffffff1479cf92b047d25f64fffffffff00780f920007d25040
  | 9 => 0xfffffffffe0000fff0400200000fffffffffdfffffdefbffdffffffffffffffd5ffffdeb1f7dfdf7ffffffffff1e79cf92fa4fd27fe4
  | 10 => 0xffffffffff5d7ffffb5f5af8f3fffffffffff5800fffb5f0200000fffffffffe07e0fff0407ffd040fffffffffe0780fff0407f25040
  | 11 => 0xffffffffffe7e0ffffe4ffff0c0ffffffffff5ffffffb5f7ffdf7fffffffffff5ffffffb5f7ffdf7fffffffffff5f9cfffb5f7f25f64
  | 12 => 0xfffffffffffd7fffffffdafafbffffffffffff800ffffff8202080ffffffffffe7fcffffe4fffffe4ffffffffffe7fcffffe4fffffe4
  | 13 => 0xffffffffffffe0ffffffffff0c0ffffffffffff9cffffffff27fe4ffffffffffff9cffffffff27fe4
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x91b3c9489d48c4
  | 4, 0 => 0xa64753297091b3cd581d3ca21769173cd5ba274f316c89d3cd5ba474f2d6f91b3cd5
  | 5, 0 => 0x9e48dd3cd6ca48183cd6ca990f38d6ca474f3076cf181d3cd6ca99173cd6cad91d3cd603281d3ca5d2e91d3cd6ca48583cd6cef91d3cd6dab91d3cd6cae91d3cc6cac91d3cd6
  | 6, 0 => 0xca991d3cd15c0ca990d1846d72ba474f35c0ca991d3cc602e91d3cd01b2a648dd3cd7cae91d3cd0dc0cae74f3436ca991d64f35c0ca47503cd602991d34601b2ba475a3cd7ce991d50f35c0ca974d1836ca996474f35c0ca43cd1026ca991d60f35f3a6489d3cd7ca991f74f35c0da791d3cd603291d3cd05b6ca47563cd7033a643cd11b3a6791d3cd7ca992174f35c0caf91d3cd6ce991d6cf35c0d6989d3cd602474f34201b2ba474f340703274f34309b2ae991d3cd7
  | 6, 1 => 0xca991d44f35f2baa91d3cd7ca991d54f35f3a6475a3cd7cae92174f35c0ca991b3cd6ca991e74f35c0ca891d3cd6ca991d70f35f2ba489d3cd7032a4f3440d80cae9183cd6
  | 7, 0 => 0xca990f3446ca99e474f35f2a6474f3437032a5d3cd0d80ca991d3466db2a6474f35f2c6991d3cd7ca99a474f35f2ba991d3cd703291d3cd09b2a647563cd7033a6474f35b2a647543cd7ca991d3cd09f2a6489d3cd7
  | 8, 0 => 0xca991d3cd6
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x3a82bfb5289b999f
  | 4, 0 => 0xc794d2e8ba62a9b8aec40837a44bf09250503b5343f1ca5132bd8f07052efa0e
  | 5, 0 => 0xf778837dd1a5c605bab4d95eb5fb78518b12b7e370e3ede76cd7f92964b93e5d4903df9e42aae6673a0d9bc0343f7c3a0fa0867d0342157b
  | 6, 0 => 0xeac3199cd872402bd19e2dbbd09fb404b661291baeb84719ae6ff92ba607a38ba481ab83a3d4062b9e97aa29922b763080b259ce7416534a72e34bc36fd7ef856fbaebf46d82d8126a9bd65d66d438ae579b6ab654ccf8bc4f6502714c657edf46f324fc467e4f2b440ba43a3764b64035a11b19280e3b50271500b3262ab85621804dc41ed9699818a671f216c581c816989223160acfa315f94f1713ca69a112b3656712376b4009ccb22100d7798f
  | 7, 0 => 0xf4a3a5d5f2c2b5abcad33f65c70ba1b69c8a4ad79c350ceb8b94a2a87d15ff18661921ec5fd8adcd48f4e7a1411a697f22f058df09119b5f040b6f33
  | 8, 0 => 0x1d179d62
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xaa661f65
  | 4, 0 => 0xc32ac979b232ca8880b9356954f707190413b3ed
  | 5, 0 => 0xce227945c5921170c3d9fbf9c35ff8d7c2079a97bad2d04fb3ba1346b370dda6aee08ad0aeb84719a9795f94a93b48a693d3bb72922b76308b59375689baa5c18770d9a183e5a902794b02cc76f41e537283aa2e6880dc0c668abbc4633b262e6117e75b5af06bb658340c2555c0adc7543e45bf52c95fe350c97f29504d3dce4c78dfc24c678abc49b20bd043b6e72e4157dc4b411a697f30465bed2fdab9d32eff52172e8308912e63f6b32e15606e2c8132e8299167c029068c3723d08f5a20254e391d179d621ce881271c075e1f1740a76f1665ab55160acfa30ff461ff0df22bef0d8733280cbd9be20aebac830a8e4c82085b698b03139adc025cb0ca
  | 5, 1 => 0xdfd98e58d0cb1687
  | 6, 0 => 0x3c5fb8483c52e1cf3bfda3e33b7861213b6463c23ad5d0743aa920293a398e7a39e4508e38a9a93338267b8037e1e1b6373a083032d1661f32a3b1f2329d095630b585522f0f476b2ede17722e41ee062e30d3f72dafe4b02b5d39a02a65d3b62943e64b2837ce6e280a7c302774a0b125ef495025db06ee241e65c623857271235c5d90216983a0201c0d9420154fce1d179d621cde96101bc782181bc6ed7b1ac542bb1a5336a619fdf8ba19773af617920750175796361540ca39149cf87912f8c3e01177bcf110caffd91067bdbb1048d958101e17eb0fcbce680d21889a095d8e7709119b5f06d8ea4105f6b4ad03c8658f01ec7d330174be5a01382d71
  | 6, 1 => 0x86a85fad85cd4c6885a529e0835f7fc380e574027d89b9db7b8beeec798bfcb8794b02cc77f7997a76fabbaa767ad156765260d6761f9c6a7541be50726c91a4708ba17a6f5f021a6ed3acdd6da1989f6c5a70426a81d24e69fe99f869c1c48a6892d293688283086867be0c67921247670f7cb9645c6af5645191ea63a722bf6179249f5f84f75d5e5715ac5d4d25345be4add35a8f77fd5856aa8057977ec55652a3165408d6f653a54e9552e74e26529a175052544c82509ea6644f92fd004f40911d4f3502a64ef6359a4e9c11fd4c9bd86f4c2ebd984a4c2b8a4988879e489c2b344883ce734689d65e44d48d854342b564409f550c3eda51e23e9d6e23
  | 6, 2 => 0xfc138ce0fbfd8da8e9122d8ee83835d2e4709823e0e30077d82f0282d656cf2cd3a549eacad33f65c8d3b478c8a737a2c3a61866c19368cdc09f9c82bfbc6065bf43bd35be8f8eceb01a020dae2b9889abd10e74aad04e28aab0e09ba9a2cde2a60d45cba0b944aea00122a09d86ec5d9c617d0398e3ed3a9671a06596474f5f95d41f0895590f049252e97891d19a0c915bbdbf9071f94e8e86e3178d773b738bc46c958a9f4f7989ac558688eff2ad
  | 7, 0 => 0xfc194177d82f0282d689c9dec3de8bc7be8e7eb4bac6e105a9bff0a69ae0893190ecee5a778eff3e709f26c3513ef2334b5c35fd4ad0e0c03d5d087d37e1e1b62a9945e01d179d6211a81a810ece9a020ea0e5d5
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0xc0106
  | 4, 0 => 0x10d10300180208003004100086881800c0106
  | 5, 0 => 0x2004104061a861000000000300000009094208029a84100324c82000000000e0000001c0000003800000070000000c000000140000003800000040021a20600000014000000080000001002082020000000c00000018000000400000009443048000062881511012000000000b0d4308000000002544c82000000000f444048000000002d310920000208202000000040064880510c12000000000a00000014000000380000003a22024000043440c0000002d31092000000000e0000000000000038010410100000006003104040000002d10c12000000000a004244000000003001041010000000200314408000000300000001
  | 5, 1 => 0x280000001
  | 6, 0 => 0x6000000040000002800000000000000a000284000060880000021000021a200000000180000000800000020000000c004044000000003800c91000000000200038400006088000000004000000000000001000000028000000600192200000000100000001000000060000000e0000000c0040880000000010019020000000014008088000000001000000000000000400000008000000100102200000084000086880000121000000000600304400004208000000005000000020000000000000010000000100000008000484000000001000c110000192200000000100000000800000030018220000000008000000300000000
  | 6, 1 => 0x6000000100060880000000010000000a0000000c0001080000c41010000000200000004000908000000000001822000000001c0000000800061000000000c004044000080880000121000000000400000014000000080081100000000040002840000000030000000200000000000000040000002800000010000000a000000140060880000000050020a20400304400000000080000006000000080000000c0082080000000050000000600000008000000100000005000000080000000c00000020000000100000008004144080082080000c5102000142000000001400000018000a100001902000000000c000708000000003
  | 6, 2 => 0xc0000000000000010000000100000002000000040000000800000050000c2000000000c00868800000000600202200000000100042080000000050000000a00424400000000200000005000000040000000800000000000000100014200002104000000000800000000000000600000014000000380000004000000020000000c00030800000000700202200004304000000000800000010000000400404400000000100000000
  | 7, 0 => 0x2000000000000000800000000000000000000008000000000000001000000000000000000000010000000000000000000000000000001000000000000000000000004000000000000002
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
def facts : List SliceFact := [(Restriction6.dom, Restriction6.roots, Restriction6.goal, 7), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 6), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 6), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 5), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 5), (Restriction24.dom, Restriction24.roots, Restriction24.goal, 5), (Restriction25.dom, Restriction25.roots, Restriction25.goal, 5), (Restriction26.dom, Restriction26.roots, Restriction26.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 55, 6, 64, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffff000000000000ffff0000, 16)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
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
private theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 48 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 55 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 7 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 55 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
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
end Restriction27
namespace Restriction28
def dom : Nat := 0x33333333333333330000000000000000
def goal : Nat := 0x22202200220000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(45370982256125128459323715114407821312, 88, 89)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction28
namespace Restriction29
def dom : Nat := 0xa0a0a0a0a0a0a0a00000000000000000
def goal : Nat := 0xa0a0a080a08080800000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(170808403787765189493924574548358856704, 69, 71)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction29
namespace Restriction30
def dom : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def goal : Nat := 0xe0e0e0c0e0c0c0c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(213510504734706486867405718185448570880, 92, 93)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction29.lower)
end Restriction30
namespace Restriction31
def dom : Nat := 0xff000000ff00000000000000000000
def goal : Nat := 0xe8000000c800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa, 15), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f0f0f000000000f0f0f0f0, 28)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction8.lower
end Restriction31
namespace Restriction32
def dom : Nat := 0xff00ff00ff00ff0000000000000000
def goal : Nat := 0xe800c800c800c80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(1324035699234657129277007003501199360, 101, 117)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction31.lower)
end Restriction32
namespace Restriction33
def dom : Nat := 0xff00000000000000ff000000000000
def goal : Nat := 0xe800000000000000e0000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa, 15), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f0f0f0f0f0f0f0, 60), (0xff00ff00ff00ff00, 56), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction8.lower
end Restriction33
namespace Restriction34
def dom : Nat := 0xffff000000000000ffff000000000000
def goal : Nat := 0xeae8000000000000eae0000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953138925153547608845486851159490560, 49, 57)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction33.lower)
end Restriction34
namespace Restriction35
def dom : Nat := 0xffff0000ffff00000000000000000000
def goal : Nat := 0xeae80000eac800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction34.lower
end Restriction35
namespace Restriction36
def dom : Nat := 0xffffffff000000000000000000000000
def goal : Nat := 0xeae8eac8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction34.lower
end Restriction36
namespace Restriction37
def dom : Nat := 0xff000000ff000000000000000000
def goal : Nat := 0xea000000c8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf000f000f000f000f000f000f000f0, 4), (0xff000000ff000000ff000000ff00, 8), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction11.lower
end Restriction37
namespace Restriction38
def dom : Nat := 0xff00ff00ff00ff000000000000000000
def goal : Nat := 0xea00ea00ea00c8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338953139004072225094913792896307036160, 73, 89)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction37.lower)
end Restriction38
namespace Restriction39
def dom : Nat := 0xffff0000ffff0000000000000000
def goal : Nat := 0xeac80000c8c80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xaaaaaaaaaaaaaaaa, 63), (0xf0f0f0f0f0f0f0f0, 60), (0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction12.lower
end Restriction39
namespace Restriction40
def dom : Nat := 0xffffffff0000000000000000
def goal : Nat := 0xeac8c8c80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xaaaaaaaaaaaaaaaa, 63), (0xf0f0f0f0f0f0f0f0, 60), (0xff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction12.lower
end Restriction40
namespace Restriction41
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeae8eac8eac8c8c80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (65, 67), (66, 67), (66, 70), (68, 70), (69, 71), (73, 75), (73, 89), (73, 105), (74, 75), (74, 78), (76, 78), (77, 79),
  (77, 93), (77, 109), (81, 83), (81, 89), (82, 83), (82, 86), (84, 86), (85, 87), (85, 93), (85, 117), (88, 89), (90, 91),
  (90, 94), (92, 93), (92, 94), (97, 99), (97, 105), (98, 99), (98, 102), (100, 102), (101, 103), (101, 109), (101, 117), (104, 105),
  (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (64, 67), (64, 70), (64, 71), (64, 75), (64, 78), (64, 79), (64, 83), (64, 86),
  (64, 87), (64, 89), (64, 91), (64, 93), (64, 94), (64, 99), (64, 102), (64, 103), (64, 105), (64, 107), (64, 109), (64, 110),
  (64, 115), (64, 117), (64, 118), (64, 121), (64, 123), (64, 125), (64, 126), (65, 127), (66, 127), (68, 127), (69, 127), (73, 127),
  (74, 127), (76, 127), (77, 127), (81, 127), (82, 127), (84, 127), (85, 127), (88, 127), (90, 127), (92, 127), (97, 127), (98, 127),
  (100, 127), (101, 127), (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127), (64, 127)]
def dictW : Nat → Nat
  | 0 => 0x55555555555555550000000000000000333333333333333300000000000000000f0f0f0f0f0f0f0f000000000000000000ff00ff00ff00ff000000000000000000aa00aa00aa00aa0000000000000000003300330033003300000000000000000000ffff0000ffff000000000000000000000000ffffffff0000000000000000
  | 1 => 0xaaaaaaaa000000000000000000000000aaaa8888aaaa88880000000000000000aaaa0000aaaa00000000000000000000aa88aa88aa88aa880000000000000000aa00aa00aa00aa000000000000000000a0a0a0a0a0a0a0a000000000000000005f5f5f5f5f5f5f5f000000000000000055555555ffffffff0000000000000000
  | 2 => 0xecececececececec0000000000000000eae8c8c8eae8c8c80000000000000000e0e0e0e0c0c0c0c00000000000000000e0e0c0c0e0e0c0c00000000000000000ccccffffccccffff0000000000000000cccccccccccccccc0000000000000000aaaaaaaaaaaaaaaa0000000000000000aaaaaaaa888888880000000000000000
  | 3 => 0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0000000000000000000000000f0f0c0c0c0c0c0c00000000000000000f0f00000f0f000000000000000000000f0c0f0c0f0c0f0c00000000000000000eeeeeeeecccccccc0000000000000000eeeecccceeeecccc0000000000000000eecceecceecceecc0000000000000000
  | 4 => 0xffff0000000000000000000000000000ffccffccffccffcc0000000000000000ffccffcc000000000000000000000000ffaaffaaff00ff000000000000000000ffaa0000ff0000000000000000000000ff00ff00ff00ff000000000000000000fcfcfcfccccccccc0000000000000000faf8faf8faf8faf80000000000000000
  | 5 => 0xffffffffcccccccc0000000000000000ffffffff000000000000000000000000ffffccccffffcccc0000000000000000ffffcccccccccccc0000000000000000ffff0000ffff00000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x2244848000000007071838c0118a34686fffffff06707983cc01981fc07ffffffff000fff8003fff8003ffffffffff0000007ffffff
  | 1 => 0xfddbb337ffffffff8f8e7c7070edb76eeefffffffce7cf9e7cfcf9b6cd999fffffff39f3879c3c3e78e3c787fffffff07f07f83fc01f
  | 2 => 0x48000000000000000038e0002044400000000000700383810ffdfbbbfffffffffff8ffc7c7effddbffffffffffff8f8e7ffffff
  | 3 => 0x2240000000000007071800000002004800000000007000038c00002004800000000007000038c0000000048000000000000000038e0
  | 4 => 0xa5fd17ffffffff318fff9833fff24891110000000318306183030602244cc8000000007071838f8f1022400000000000070718000000
  | 5 => 0x24a955500000003183761bb3b16000040000000000000000380000002000000000000000700000000000040000000000000000380000
  | 6 => 0x41020600000000c00c006003c0026ad111000000031f37798303062689591000000031f3061bbc306248915900000003183061833be6
  | 7 => 0x49326660000000c60c7863c3c1849300000000000c60c78000000048000000000000c60000000000048026000000000c6000063c0000
  | 8 => 0x72038000000000f870007c0000071c38780000000f80f807c03fe06db91110000000f78f7e1830306493266e0000000c60c7863c3cf8
  | 9 => 0x7e000000000000fff000000000075cb9790000000f98f867c33fe675c80000000000f98f86000000073e78780000000f87ff1fc03fe0
  | 10 => 0x7ffc0000000000ffffff80000007e8bf910000000fff3067ffc3067e891110000000fff30618303067e03f800000000fff0007ffc000
  | 11 => 0x7ffd1110000000ffffff9830306
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x30a14502b0528294013000000002000000220400200000000000000fe03f000fbf8002fbf00000000001fff0000007dfdf7f
  | 1 => 0x4485092a50a0c506060c00000002a50a004a64e1270b0c00000000193264918d1838c1c1e30000000070e1c707b05e82f401f
  | 2 => 0xfffffffb870e285845a12d0b9e0fffffffa248924422470238381000000005db76dbbddb8fdc7c7ef00000004485fffa50a0c7dfdf7f
  | 3 => 0xfffffffbb7a0005af5f38202080fffffffbb2af6d5af152af9d973fffffffbb00f405af0402f9d040fffffffb97af6d58d5b3ad9f9f3
  | 4 => 0xfffffffd5ff5ffb59fbfd8f6fbffffffffd5af5ffb59b1ed8f4f3ffffffffbb7af6d5af5f3af9f9f3fffffffbb7a56d5af5f38a969b3
  | 5 => 0xffffffff7efdfff7bf7efbf7f3ffffffffffafffffffb5efffdf7ffffffffe6cd1b6e72e7c52e2e1cfffffffe68d9b6e72a5c73e1e1c
  | 6 => 0xfffffffe4cd9b6e50e3c71e3e1cfffffffffff5ffffffffdaf6fbffffffffffafffffffb5efffdf7fffffffffdffffffddfbffdfffff
  | 7 => 0xfffffffe6cd9b6e72e7c73e3e1cfffffffe6cc000e72e7c0202000fffffffe68d1b6e72a5c52e0e1cfffffffe601980e7204073e1000
  | 8 => 0xffffffffb01e00faf0407f09040ffffffff8f1e38f84fa17d0bfe0ffffffff7ef5fff7bf7edaf6f3ffffffffffffffffffffffffffff
  | 9 => 0xfffffffff00000fff0400200000ffffffffdffffffddfbffdfffffffffffffdfe000fddfbf8002080ffffffffbfbe38fafff3ff0bfe0
  | 10 => 0xffffffffffe000ffffff8202080fffffffffafffffffb5efffdf7ffffffffffaf5fffffb5edaf4f3ffffffffff01fc0fff0407ffd040
  | 11 => 0xfffffffffff5ffffffffdaf6fbf
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x2b58c3
  | 3, 0 => 0xa1a54c4ae064c4
  | 4, 0 => 0xa1f68f316899a5515a267da3140adf64c4a2048f316b89f64c502b7d8392ba1f64c5
  | 5, 0 => 0xae87d230a68e27d244f602b7d238b5ae889d4916ae27d234c6ae88944916a2689f6916ae251244d6ae87d234c6a267da44f602ba9f61150227d240d5ae67d234c6a226954916ae899f6916ae881244c602b99f6515ae27d23ce60287d23cc5
  | 6, 0 => 0x2889f6924580a267d2440602b89f4913980adf49134460288924450180ae27d11816ae689f49135c0b227d244d602ba1f6124580a227d13c660287d24440180aa27d24406ae27de49135eba227d74917a227da4913dc0ae89924456ae899f49135c0a227d21c060287d244b0180ae84911446ae889f49125eba2695f491702baa24911580ae87d24436b2889f49135eba267db491702ba9f49111aba267de491702889f491218089f4910406a2489f4913dc0ae899f4876
  | 6, 1 => 0xae88921c5602ba1244b1580ae87d244c602ba1f48711aba2799f491702baa27d21d80aea7d244b6ae889f49131eca227dc491702ba224461580ae27d34916ae89df4912deba1f71244b702ba1f4910980ae87d11846ae889f65245eba267d244a7aea89f49129eba267d244c702ba227c719aba2285f491702ba1f44b198089f4913c1602b99f4913580ae24913456ae9a227d245eba227db4917
  | 7, 0 => 0x2ba227d244a702ba227d24580ae899f491602ba2249115aba227d244d702ba1f49111aba2689f491702baa27d24580ae889f487602ba1f4912daba2789f4917ae889f71245c0ae27d2441602889f4913d80ae889f4466
  | 8, 0 => 0xae889f4916
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xe6b28c6d
  | 3, 0 => 0x9591933e7538c26c
  | 4, 0 => 0x9c521ffe5dd01d6157c38a034b0838323b068e033315cc531e16303b04b19fa1
  | 5, 0 => 0xd8eddcbdc1a45815a4ca26a6a1726b499688c7389210339d7721da97704839fa68249a866490aa21618ddf455d03521c3f6900c736fda4e123fdd31220b75d191346c25510edc33810d603c9
  | 6, 0 => 0xfe74ba7afaef54a5f686d2dfef8e932fed39ed7febc73b85e841d5b0de946700ce9949bcb5580abaae3d6ea5adb27b09a7cc5610a75f4473a671e36fa61db144a12c66e08793be9a8774a08f8041276a7e8260917cbbc1957c3c91ce76b9bd3a6fce93e96dbf76636afe0f5a6841cdf6678837b561b505b260e86c9e609d0e645f6b37ed5ec7515b5dff3e7054540f0b53f5d18b51b6e7194def8f6f46ea27fc45eef3ef3dbe31a13a76c71b306324a92b862b142800c53f24a5767f23c4502722fca55420de1ed51def17f217a8a5df13de48e911f7f78a11925b2e0d6f96010ab03b9705c12750055fe3cb
  | 7, 0 => 0xf84c2d51efa17d4e9881b6dd91968d8c8782eb1a82b06641808f4afe7ee90e975c7faa3c58fa44674459b3f03e738ef73ba9babf3034545d1362fa7c
  | 8, 0 => 0xefa17d4e
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xe49d0dc5a023f14a8d2271557b9e1846714bde576f7c8b756ade0081670728f35b528e2953d9996448e37d624459d66040a40f1e3ea0eddc34efe16b05e38bab
  | 5, 0 => 0xe39ba054d0e010e3d09a205fc2b24117bdf13f52b74c9449b2f43a7fb0ea18dfaa32d7ff9881b6dd98042e72967598158cd7bac78967da5d85ce64288346f8418212997d7ee90e977c9a049a786790756ba853d46841cdf66672ebab61b505b25b50549b59361f38590bd08058fa446755e1761655cd10ee54540f0b4cda43654991b566456d1b733c48cdd03c4157893bd516dd39c28c0b3719a9ee355398bb3456832d3352de8b328c156830648ffb3034545d2d0720e42cb29ca92b779e7828d4acbf20a2b2961db43cec1b3746b419d20788112207850e67b8fd0d335a390a953f4109d873a008bd609f06df77ff05e5a8fd0382796201a261c2006669e4
  | 5, 1 => 0xfaa40325f686d2dff5b4367df0dd1d85efa17d4eef94ba77
  | 6, 0 => 0x38df0460384d122337324ac4353257d533e6ddf7328b127b324f0dde31c9911f318dacc3311f69793034545d2e76a8122dd9bf4f2d22eade2cd8dda72c9e2d262ba389f02a8387f62a3f4d642984a37c281bb13327c948262721ad5324b84cd4238edebe2291ba4d1f3fdee51d3f22fa1cab95541c6de3081bdc97a61a4e35b11a3c64a0196c44521813c598176c148516ca7c631687be0f14db623014b0c4af139e33f11362fa7c120ae1aa115cc9ef10eadfb00fd6dc470f0ec95c0e6c5aba0d8553f30d1cbd9d0cfe4fee0cefe9c90c9c484b0b9ee2930b10e40409f6367809c6dd9405f2c4810559b3b004a7d0c103a35d590353c50301ef936e0181e5d6
  | 6, 1 => 0x78a17d0578751890781bac517648b0e273a8c1e873122a0e70df00496d6bb4b66abdfa626a9151e06a6a11ab6960e114693eaac56814ce7e67b5eacd673a418f65ca661c6282211b61a4f46a60fb56be5f971a325f612d875eabe9475da97fe25d128af25c7faa3c5aa64b755a9eb7ce58fa446758e6ab8c58a69ca756364953551ad82e550dad075417078153918ac2531e2050527c3eb852021d044f94316e4e6626c94e1d42874d82c0d84c23bac14b26550948f600bf48e978d548d2d7174863c79544a287b04459b3f044363468431d4bc241e4390441528f164107d8883e738ef73e50f51a3ba9babf3b51cf553b4a914f3ab7b0993a70ad243a229407
  | 6, 2 => 0xbdb0ca75bd92b21cbd90fe3ebd6fce9abc43340bb9a1e78cb8d83150b5d02358b3a49f9cb0177bebad013c87aaa5fe6aa91d1ed4a5ba6a45a3f855f8a355e756a320f671a2be0fa4a2aa8bc5a259229da2461b7aa20e1cde9e335bbd9c377b129b350ead9a3d123398e8bdc19881b6dd97d9ede9963883fd9570bb8b942461d1921495bd91dca5f991d9f1bd91968d8c907a746c8f6cd8948ef8fdd88cfb37ff8b06a46889c82b008925675e88392fd38784566c8782eb1a876c823d8578dcf38429fa2682c3506182b06641816c8cb1815f13d5808f4afe807e21d77ee90e977ea45b447e3429497e098bc87ce380927ccd4dae7aaea52f7a1c6bc579254d15
  | 6, 3 => 0xffed2374ff914b16fec982a4fcf74110fa058babf9ddd615f84c2d51efa17d4eec5a1c3bec1c177aeab7daeee9e81217e43208e4e4076c48e35e98cadc736415dbbe23a5db49c097d3a14539d344e2acd2d78723d0fbeac2d04f69d1cf3b72c2cdbb2040cc9173a6c66b520bc5d87155c2362576c15cbc5fc10f8ab3c07a617dbed5b13e
  | 7, 0 => 0xf9ddd615db49c097bed5b13eb9a1e78ca2461b7a9a3d12339570bb8b8b06a46882c35061815f13d57aaea52f6abdfa625d128af25417078153918ac24e6626c94107d8882cd8dda72721ad531813c59814b0c4af0cefe9c9
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xa420a408c02008068062901c00c0201609024014031480e8a60102514c020400218210c12048020040100b048120080902400c02008058040100c00c0201
  | 5, 0 => 0x100202000000000062881800851020000000c002044000062881801051040020020a00000004000000380000000a018a406000000040040080801011000020020a000000040060080800801010000000c00404400004088000000004001022000041040400000008000000000102200003044000000001800c11000018a208002144080060880000000060000000a000000180040880000c010500200202003004080040880000c5104000000000030440000828810000000000182200001004040000004514c020400000004004004040080880000c010500180202004044000000003000c01010010020400404400008008080000007
  | 5, 1 => 0x20880000811000000000200300410000000000081100
  | 6, 0 => 0x180000000001001030000000c003044000060081001001050018a20400000014000000000000000000000060000001800000000010010500102200002144080062882000000010000000000000004000000080000001000000020000001c0000000000000010000000e000000100000000000c11000000000200000008000000100000000000000080000001000000018000000100000006000000040060880000000080018a20400000004000000080000000000000080000001800000008000000000000000002004080000000000000010000000a000000040060080800000080000000400000000008008200000001
  | 6, 1 => 0x600300404000000300000000001802020000002000000018000000000000006003044000000000800000060000000000000004000000180000003000000040000001800000000000000000000008000000140060082000000040000000200000000000000100000006000000000000000000800810000000200000004001004040000000800000050000000800000000000000180000007000000060031440c0000000000811000010a2040030040c0062881000000070000000a00000000000000200100102000000020041441000000018000000000000004000000040000002000000020018020200000000008008180000000
  | 6, 2 => 0x8008010200000002000000080000002800000010000000e0000001c000000000000004000000020000000c0000000800000000000000e0000000c00000008000000800000004000000140062882000000010018820200000004000000200000001001802040000000c000000080000005000000060000001c0000002000000020010020200000018000000280000003000000000000001c006288180000004000000080000000000000040010510400102200000000000000001800801020000000800000004006008100000001000000100000000c0060082800000060000000200000000000000400100104
  | 6, 3 => 0x6002004040000000800c510300000004000000000000000000000010000000000300410000000180000006000000000000000400000018000000100000000000000100000000000000070000000c0031440c0000002800000040000000e002004040000000000000050000000800000004000000200000003
  | 7, 0 => 0x18000000000000006000000080000001000000010000000200000000000000000000004000000000000000c0000000800000020000000a000000140000001800000000000000200000008000000280000001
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
def facts : List SliceFact := [(Restriction9.dom, Restriction9.roots, Restriction9.goal, 6), (Restriction28.dom, Restriction28.roots, Restriction28.goal, 6), (Restriction30.dom, Restriction30.roots, Restriction30.goal, 6), (Restriction32.dom, Restriction32.roots, Restriction32.goal, 6), (Restriction35.dom, Restriction35.roots, Restriction35.goal, 6), (Restriction36.dom, Restriction36.roots, Restriction36.goal, 6), (Restriction38.dom, Restriction38.roots, Restriction38.goal, 5), (Restriction39.dom, Restriction39.roots, Restriction39.goal, 5), (Restriction40.dom, Restriction40.roots, Restriction40.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 45, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffff000000000000ffff0000, 16)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction28.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction30.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction32.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction35.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction36.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction38.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction39.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction40.lower⟩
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
end Restriction41
namespace Restriction42
def dom : Nat := 0xff000000ff000000ff000000ff0000
def goal : Nat := 0xe8000000c8000000e0000000c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1324035698926381045347052683012341760, 21, 53)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction33.lower)
end Restriction42
namespace Restriction43
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal : Nat := 0xe800c800c800c800e000c000c000c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1324035699234657129348783122579128320, 37, 53)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction42.lower)
end Restriction43
namespace Restriction44
def dom : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal : Nat := 0xa080000080800000a0000000800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(203616377709067479895879565969930, 10, 11)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction44
namespace Restriction45
def dom : Nat := 0xff000000ff00
def goal : Nat := 0xea000000c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction45
namespace Restriction46
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xeac80000c8c80000eac00000c8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (2, 6), (3, 7), (3, 11), (3, 67), (4, 6), (5, 7), (9, 11), (9, 41), (10, 11), (10, 14), (12, 14), (13, 15),
  (13, 45), (33, 41), (34, 38), (35, 39), (35, 43), (35, 99), (36, 38), (37, 39), (37, 45), (40, 41), (42, 43), (42, 46),
  (44, 45), (44, 46), (65, 67), (66, 67), (66, 70), (68, 70), (69, 71), (73, 75), (73, 105), (74, 75), (74, 78), (76, 78),
  (77, 79), (77, 109), (97, 99), (97, 105), (98, 99), (98, 102), (100, 102), (101, 103), (101, 109), (104, 105), (106, 107), (106, 110),
  (108, 109), (108, 110), (0, 6), (0, 7), (0, 11), (0, 14), (0, 15), (0, 38), (0, 39), (0, 41), (0, 43), (0, 45),
  (0, 46), (0, 67), (0, 70), (0, 71), (0, 75), (0, 78), (0, 79), (0, 99), (0, 102), (0, 103), (0, 105), (0, 107),
  (0, 109), (0, 110), (2, 111), (3, 111), (4, 111), (5, 111), (9, 111), (10, 111), (12, 111), (13, 111), (33, 111), (34, 111),
  (35, 111), (36, 111), (37, 111), (40, 111), (42, 111), (44, 111), (65, 111), (66, 111), (68, 111), (69, 111), (73, 111), (74, 111),
  (76, 111), (77, 111), (97, 111), (98, 111), (100, 111), (101, 111), (104, 111), (106, 111), (108, 111), (0, 111)]
def dictW : Nat → Nat
  | 0 => 0xffff0000ffff0000000000000000ffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaa
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x70f0e0f0000000f80fe0f807f01333263300000031c38631c1c302222462300000030c18630f0c3c2664566800000018f1c41bb8ee
  | 1 => 0x7fff0000000000ffffff0000001fc03fc00000003ffc003ffe000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffffffff1c79cfc2fe0fc4ff13ffffffff36d9ef9e3c739cde33ffffffffaffd7fb3d7bfb3f3dfffffffffdedaf5979f3cd7bb9ee
  | 1 => 0xfffffffffff800ffffff0080023fffffffff81f83ffe103fff080
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 6, 0 => 0x2c6886
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 6, 0 => 0x2d709a06
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0x83a0d1047811289a58c90b5750e32c884b43c40d34f090262d709a06262ca6fa1083fb82081bf54d
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x3302068
  | _, _ => 0
def widthAt : Nat → Nat
  | 6 => 22
  | _ => 0
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 10
  | _ => 0
def facts : List SliceFact := [(Restriction13.dom, Restriction13.roots, Restriction13.goal, 5), (Restriction44.dom, Restriction44.roots, Restriction44.goal, 5), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 5), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 5), (Restriction39.dom, Restriction39.roots, Restriction39.goal, 5), (Restriction45.dom, Restriction45.roots, Restriction45.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 6, 3, 112, widthAt, 3, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction44.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction39.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction45.lower⟩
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
end Restriction46
namespace Restriction47
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeae80000eac80000eae00000eac00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953139004072225113288479380256849920, 17, 25)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction42.lower)
end Restriction47
namespace Restriction48
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeac8c8c800000000eac0c8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction46.lower
end Restriction48
namespace Restriction49
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeae8eac800000000eae0eac000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction47.lower
end Restriction49
namespace Restriction50
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal : Nat := 0xa080a080a0808080a000a000a000800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(13344406545919155429936259114971302410, 10, 11)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction50
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeae8eac8eac8c8c8eae0eac0eac0c8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (2, 6), (3, 7), (3, 11), (3, 67), (4, 6), (5, 7), (9, 11), (9, 25), (9, 41), (10, 11), (10, 14), (12, 14),
  (13, 15), (13, 29), (13, 45), (17, 25), (18, 22), (19, 23), (19, 27), (19, 83), (20, 22), (21, 23), (21, 29), (21, 53),
  (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 41), (34, 38), (35, 39), (35, 43), (35, 99), (36, 38), (37, 39),
  (37, 45), (37, 53), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (49, 53), (49, 57), (50, 54), (51, 55), (51, 59),
  (51, 115), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (65, 67), (66, 67), (66, 70), (68, 70),
  (69, 71), (73, 75), (73, 89), (73, 105), (74, 75), (74, 78), (76, 78), (77, 79), (77, 93), (77, 109), (81, 83), (81, 89),
  (82, 83), (82, 86), (84, 86), (85, 87), (85, 93), (85, 117), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (97, 99),
  (97, 105), (98, 99), (98, 102), (100, 102), (101, 103), (101, 109), (101, 117), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110),
  (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126),
  (0, 6), (0, 7), (0, 11), (0, 14), (0, 15), (0, 22), (0, 23), (0, 25), (0, 27), (0, 29), (0, 30), (0, 38),
  (0, 39), (0, 41), (0, 43), (0, 45), (0, 46), (0, 53), (0, 54), (0, 55), (0, 57), (0, 59), (0, 61), (0, 62),
  (0, 67), (0, 70), (0, 71), (0, 75), (0, 78), (0, 79), (0, 83), (0, 86), (0, 87), (0, 89), (0, 91), (0, 93),
  (0, 94), (0, 99), (0, 102), (0, 103), (0, 105), (0, 107), (0, 109), (0, 110), (0, 115), (0, 117), (0, 118), (0, 121),
  (0, 123), (0, 125), (0, 126), (2, 127), (3, 127), (4, 127), (5, 127), (9, 127), (10, 127), (12, 127), (13, 127), (17, 127),
  (18, 127), (19, 127), (20, 127), (21, 127), (24, 127), (26, 127), (28, 127), (33, 127), (34, 127), (35, 127), (36, 127), (37, 127),
  (40, 127), (42, 127), (44, 127), (49, 127), (50, 127), (51, 127), (52, 127), (56, 127), (58, 127), (60, 127), (65, 127), (66, 127),
  (68, 127), (69, 127), (73, 127), (74, 127), (76, 127), (77, 127), (81, 127), (82, 127), (84, 127), (85, 127), (88, 127), (90, 127),
  (92, 127), (97, 127), (98, 127), (100, 127), (101, 127), (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (120, 127),
  (122, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xcc00cc00cc00cc00cc00cc00cc00cc003f003f003f003f003f003f003f003f00333333003333330033333300333333003300330033003300330033003300330000ffff0000ffff0000ffff0000ffff000033333333333300003333333333330000333300003333000033330000333300000000ffffffff00000000ffffffff
  | 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c033303330333033303330333033303330303030333333333030303033333333300ff00ff00ff00ff00ff00ff00ff00ff00ff00cc00ff00cc00ff00cc00ff00cc00ff000000ff000000ff000000ff000000f000f000f000f000f000f000f000f0
  | 2 => 0x333333333030303033333333303030303333333300000000333333330000000033333300333300003333330033330000333300003333000033330000333300003330333033303330333033303330333033003300330033003300330033003300303030303030303030303030303030300f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f
  | 3 => 0xaaa88888aaa88888aaa88888aaa88888aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa088808880aaa0aaa088808880aa00aa00aa00aa00aa00aa00aa00aa00a8a88888a8a88888a8a88888a8a88888333333333333333333333333333333333333333333330000333333333333000033333333330033003333333333003300
  | 4 => 0xaaaaaa00aa00aa00aaaaaa00aa00aa00aaaaaa0088888800aaaaaa0088888800aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aa888888aaaa8888aa888888aaaa8888aa008800aaaa8888aa008800aaaa888888888888aaaa888888888888aaaa0000aaaa0000aaaa0000aaaa0000aaa8aaa888888888aaa8aaa888888888
  | 5 => 0xaaaaaaaaaa000000aaaaaaaaaa000000aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa00000000aaaaaaaa00000000aaaaaa88aaaa8888aaaaaa88aaaa8888aaaaaa8888888888aaaaaa8888888888aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaa8800aaaaaa00aaaa8800aaaaaa00aaaa0000aaaaaa00aaaa0000
  | 6 => 0xcc33cc33cc33cc33cc33cc33cc33cc33cc00cc00cc00cc00cc00cc00cc00cc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa008800aaaaaaaaaa008800
  | 7 => 0xccccffffccccffffccccffffccccffffccccccccffffffffccccccccffffffffcccccccccccccccccccccccccccccccccccccccccccccccccc00cc00cc00cc00ccccccccccccccccc0c0c0c0c0c0c0c0cccccccccccccccc0000000000000000cccccccc00000000cccccccc00000000cccc0000cccc0000cccc0000cccc0000
  | 8 => 0xf000f000f000f000f000f000f000f000f000f000c000c000f000f000c000c000eeeeeeeecccccccceeeeeeeecccccccceeeecccceeeecccceeeecccceeeecccceecceecceecceecceecceecceecceecceac0eac0eac0eac0eac0eac0eac0eac0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfccfcccfcccfcccfcccfcccfcccfcccfc
  | 9 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f000000000f0f0f0f000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0c0c0c0f0f0c0c0f0c0c0c0f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0f0f0c0c000000000f0f0c0c000000000f0f00000f0f00000f0f00000f0f00000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
  | 10 => 0xfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccf000f000fcccfcccf000f000faf0faf0faf0faf0faf0faf0faf0faf0faf0eac0eac0eac0faf0eac0eac0eac0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0f000f000
  | 11 => 0xfcfcfcfcfcfcccccfcfcfcfcfcfcccccfcfcfcfcfcfc0000fcfcfcfcfcfc0000fcfcfcfcfc00fc00fcfcfcfcfc00fc00fcfcfcfcccccccccfcfcfcfcccccccccfcfcfcccfcfcfcccfcfcfcccfcfcfcccfcfcccccfcfcccccfcfcccccfcfcccccfcfcccccf0f00000fcfcccccf0f00000fcf0fcf0cc00cc00fcf0fcf0cc00cc00
  | 12 => 0xff0fff0fff0fff0fff0fff0fff0fff0fff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff000000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff0000000000ff00ff0000000000ff00cc00ff00cc00ff00cc00ff00cc00ff000000ff000000ff000000ff000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 13 => 0xffccccccff000000ffccccccff000000ffcc0000ffcc0000ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0c0c0c0c0ffc0ffc0c0c0c0c0ffc0ffc000000000ffc0ffc000000000ffaaff00eeaacc00ffaaff00eeaacc00ffaaff00aaaa0000ffaaff00aaaa0000ff333333ff000000ff333333ff000000
  | 14 => 0xffccffccccccccccffccffccccccccccffccffccccccccccff00ff0000000000ffccffcccccccccc0000000000000000ffccffcc00000000ffccffcc00000000ffccf0c0ffccf0c0ffccf0c0ffccf0c0ffccccccffccccccffccccccffccccccffccccccffccccccff00cc00ff00cc00ffccccccffccccccff000000ff000000
  | 15 => 0xfff0c0c0fff0c0c0fff0c0c0fff0c0c0fff00000fff00000fff00000fff00000fff00000ffc00000fff00000ffc00000ffccffccffccffccffccffccffccffccffccffccffccffccff00ff00ff00ff00ffccffccffccffcc0000000000000000ffccffccffcc0000ffccffccffcc0000ffccffccff00ff00ffccffccff00ff00
  | 16 => 0xfff0ffc0fff0ffc0fff0ffc0fff0ffc0fff0ffc000000000fff0ffc000000000fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00ffc0ff00fff0ff00ffc0ff00fff0ff00f0f00000fff0ff00f0f00000fff0ccc0fff0ccc0fff0ccc0fff0ccc0fff0ccc0fff00000fff0ccc0fff00000fff0ccc0ff00cc00fff0ccc0ff00cc00
  | 17 => 0xfffcfff0cccc0000fffcfff0cccc0000fffcccccfffcccccfffcccccfffcccccfff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00000fff0fff0fff00000fff0fff0ffc0ffc0fff0fff0ffc0ffc0fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0ccc0ccc0fff0fff0ccc0ccc0fff0fff000000000fff0fff000000000
  | 18 => 0xffffc0c0ff00c000ffffc0c0ff00c000ffffc0c0c0c0c0c0ffffc0c0c0c0c0c0ffff0f0fffff0f0fffff0f0fffff0f0fffff0000ffff0000ffff0000ffff0000ffff0000ff000000ffff0000ff000000ffff0000cccc0000ffff0000cccc0000ffff000000000000ffff000000000000fffcfffcccccccccfffcfffccccccccc
  | 19 => 0xffffccccccccccccffffccccccccccccffffccccccccccccf0f0c0c0c0c0c0c0ffffcccccccccccc0000000000000000ffffcccc00000000ffffcccc00000000ffffcc00ffffcc00ffffcc00ffffcc00ffffcc00cc00cc00ffffcc00cc00cc00ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffc0c0c0ffffc0c0ffc0c0c0
  | 20 => 0xfffff000f000f000fffff000f000f000ffffccccffffccccffffccccffffccccffffccccffffccccff00cc00ff00cc00ffffccccffffccccf0f0c0c0f0f0c0c0ffffccccffffcccc0000000000000000ffffccccffff0000ffffccccffff0000ffffccccffccccccffffccccffccccccffffccccff00cc00ffffccccff00cc00
  | 21 => 0xffffff00ffffcc00ffffff00ffffcc00ffffff00ffff0000ffffff00ffff0000ffffff00ff00ff00ffffff00ff00ff00ffffff00f0f0f000ffffff00f0f0f000ffffff00cccccc00ffffff00cccccc00fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ccccc0c0fffff0f0ccccc0c0fffff000ffffc000fffff000ffffc000
  | 22 => 0xffffffff00000000ffffffff00000000ffffffccffffccccffffffccffffccccffffffccffff0000ffffffccffff0000ffffffccff00ff00ffffffccff00ff00ffffffccccccccccffffffccccccccccffffffcccccccccc0000000000000000ffffffc0ffff0000ffffffc0ffff0000ffffff00ffffff00ffffff00ffffff00
  | 23 => 0xffffffffccccccccffffffffccccccccffffffffccccccccff00ff00cc00cc00ffffffffccccccccf0f0f0f0c0c0c0c0ffffffffcccccccc0000000000000000ffffffffcccc0000ffffffffcccc0000ffffffffcc00cc00ffffffffcc00cc00ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffff00cc00ccffffffff00cc00cc
  | 24 => 0xffffffffffffffff0000000000000000ffffffffffff0000ffffffffffff0000ffffffffffccccccffffffffffccccccffffffffff00ff00ffffffffff00ff00ffffffffff00cc00ffffffffff00cc00ffffffffff000000ffffffffff000000fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0c0c0fffffffff0f0c0c0
  | 25 => 0xfffffffffffffffffff0fff0ccc0ccc0ffffffffffffffffff00ff00ff00ff00fffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0c0c0c0c0fffffffffffffffff0f0c0c0f0f0c0c0
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x81fc07f80ff00ffffffffffffffe001fff0007ffe000fffc000ffff02edddd017373b9ffffffffffffc0033e79f3f3e40019f0e7c3e7c205d01ba02e40373ffffffffffff80067cc001e7c80033e10003cf84001fffc0007ffffffffffffffff0000007ffffff0000001fffffff
  | 1 => 0x40810106060603000000000000003000c006000c03c007801e001f1c78f0f1e3e3e1fffffffffffffc1fc1fe0ff007c1fe0ff83fe00fe2dd1bba26e46773ffffffffffff833e7cc1e7e7c830f3e10787cf8451a343448c8c867ffffffffffff06707983cc01906183c20f08030
  | 2 => 0x8e3c7878f1f1f0fffffffffffffe0fe0ff07f803e0ff07fc1ff007e1c10f021e0c3e0600000000000001fc0180ff00181fe00f03fe003c3801e003c007c0000000000000003f80001fe00003fc00007fc0000418303040c0c06000000000000006007803c001806003c00f00030
  | 3 => 0xb6cd999b7676733ffffffffffffe73e70f38787ce73f387ce1f0f9e6d133226e8cce460000000000000e7cc1870f0c18e7e60f1c3e183e69d3a3a64e4e473ffffffffffff87387cc3e607c870c3e10f840f849237774890dcee7ffffffffffff087081e7cfcf908184039f0f9f0
  | 4 => 0x5972e6e58b8b8dc00000000000019c19f0cf879f19c0cf833e0f3e0a2850d0a14141a00000000000003203201900f3832019006401e70124c99992262633000000000000063063c31e1e0c63031e0c783c185bfecffdbffb3fffffffffffffff39ffff9c3ffff39ffffe70fffff
  | 5 => 0x5b7666659b998cc00000000000019cf9f3c7878319c3cf871e0f060b6e8000b3720000000000000000339f3e600000033879f0800000016d0ba016682e400000000000000673e4033e6000670f200cf840002d017402c805c800000000000000ce700067cc000ce180019f08000
  | 6 => 0x400040414020000000000000000000070000003800701dc001db6eddddb37373b9fffffffffffff39f3e79f3f3e73879f0e7c3e7c16ddba0166e6e400000000000000673e7cf3e6000670f3e1cf840002dbb4342cdcd0680000000000000ce7cf9e403ce0ce1e7c390079c0
  | 7 => 0x400040414020000000000000000000070000003800701dc001c00408980020213000000000000000001c00e0e3c00000e00381c780008000000400000000000000000000038000000000001c00000000000002400000048000000000000000000000038e0000000000071c0
  | 8 => 0x20000005040000000000000000000e000000000003b0070000000004000000a080804000000000000001c000000000007600e0038003808012001400540000000000000000380001c600000ec00007740000010000020a02010000000000000000070000000001c03b800e000e
  | 9 => 0x20004805000090000000000000000e00000071c003b0000000e38004000000a000800000000000000001c00000000000760000038000008012001410540800000000000000380001c600000ec01c07740070100000028202010000000000000007000000000001d803800e000e
  | 10 => 0x20000005040402000000000000000e000000000003b007001c001c04009900a002b20000000000000001c0000e3e38007600003bbc70008012001400540000000000000000380001c600000ec0000774000010024002800a800000000000000007000038c00001d80000ee8000
  | 11 => 0x22400005150000000000000000000e0e3000000003b0774000000004480000a2a0804000000000000001c1c600000000760ee80380038089000014540000000000000000003838c00000000ec1dd0000000010024002820a810000000000000007000038c00001d80380ee800e
  | 12 => 0x2244cc80000000000000000000000e0e3071f1e20000000000000004489000a2a2a00000000000000001c1c60e300000760ee83ba0000089012014540240000000000000003838c001c7000ec1dd00038e00112000028a80000000000000000007071800000001d83ba0000000
  | 13 => 0xaab5696a959592cffffffffffffe6ce6f337986326c33784de10c604102020408080400000000000000c00c006000c00c00600180018000000000000000000000000000000000000000000000000000000000112266428a8acd0000000000000007071838f8f101d83ba0eef1ee
  | 14 => 0x248911100000000000000000000063060c306060c000000000000004912222000000000000000000000c60c1860c0c180000000000000092200009918000000000000000018c183000000018f0c1e00000001200880130023000000000000000318000183000031e000060f0000
  | 15 => 0xa5fd17fa6ff46ffffffffffffffe631fff3067ffe63cfffcc1effff4917fff4c8dffffffffffffffffcc60c19ffffffcc7860f7ffffffc92244449919188c00000000000018c1830c1818318f0c1e30783079244888902020100000000000000318306183030630018006000600
  | 16 => 0x2489159264646b3000000000000063060c30677cc63c3078c1eef9e0000090000001200000000000000000000000e3800000000001c702db36666dd9d9ccfffffffffffff9cf9c3ce1e1f39cfce1f387c3e7965cb8b972f2f17800000000000037837e1bf031e37e1bfc6ff063f
  | 17 => 0x4102060408080c00000000000001801800c007801800c003000f00082000008100000000000000000030030000000003001800000000009ab44449d5d188c00000000000018f9bbcc1818318fcddf30783079344ac893a32b91800000000000031f3061bbc30631f983c6ef860f
  | 18 => 0x48000004800000000000000000018c000000000018c000000000000900000090000000000000000000318000000000031800000000000120098012002600000000000000063000031e00006300000c7800002081030204040600000000000000c00c006003c00c0060018007800
  | 19 => 0x49300004898000000000000000018c18f000000018c0c780000000092600009130000000000000000031831e000000031818f00000000120098012002600000000000000063000031e00006300000c7800002401000240040000000000000000c600006000000c6000018000000
  | 20 => 0x5972e6e58b8b8dc00000000000019c19f0cf879f19c0cf833e0f3e09264ccc9131319800000000000031831e18f0f0631818f063c1e0c124c98012262600000000000000063063c31e000063031e0c7800002499030244c40600000000000000c60c786003c00c6063c18007800
  | 21 => 0x658b17166c6c6e30000000000001e31e0cf067e0de3cf07bc1efc1ecb140c0cd8d01800000000000003c63c19800f003c79e0f6001e00124c99b92262637000000000000063063c31e1e7c63031e0c783cf82400024240000480000000000000c6000000038e0c60000000071c0
  | 22 => 0x6d8b7716ec6dee30000000000001ef1e0cf7e7e0defcf07bdfefc1ed916e22dc8dbc460000000000003de0c19efc0c1bdf860f7bfc183db229801b91a60000000000000007bc18331e00007bf0c1ec78000034d8808346c20100000000000000f60f781800300f607bc06000600
  | 23 => 0x6dbb7116edede230000000000001ef1efcf7e060defcf7fbdfe0c1edb76e00ddbdbc000000000000003de3df9efc0003df9eff7bfc0001b6ec1c1bb7b03800000000000007bc7bf3c01f807bf3dfef003f0036dc888b76f23118000000000000f78f7e1830306f7e7bfc60f060f
  | 24 => 0x71c000070e000000000000000001f01f000000001f00f8000000000e107020e081c0400000000000003e00c01f000c03e006007c001801c00e001c00380000000000000007c00003e000007c00000f80000036ddbbbb76f6f778000000000000f78f7e7bf3f1ef7e7bfdeff7e3f
  | 25 => 0xf7cf9f9f7e7e7f3ffffffffffffff3ff0ff87ffcff3ff87fe1fff9ee3870f0e1c1c1e00000000000003e03e01f00ff83e01f007c01ff01c70e001c38380000000000000007c07c03e000007c03e00f80000038e0808387020100000000000000f80f801800300f807c006000600
  | 26 => 0x71c000070e000000000000000001f01f000000001f00f8000000000e782920ebc0aa400000000000003e1fe006e30c03e77f001bba1801cf01201d78054000000000000007c3fc001c60007cefe0007740003dbbc003cdcf0000000000000000fe7cf9fc00000fe1e7c3f000000
  | 27 => 0x748b8007646e0000000000000001f3060cf800001f3c307be000000e807200ec01cc000000000000003e60001f0c0003e780007c3c0001c70e1e1c38383c00000000000007c07c03e01ff07c03e00f803fe038e0000387000000000000000000f80f800000000f807c000000000
  | 28 => 0x75039607680e6c00000000000001f31800f867801f3cc003e1ef000e917222ec8dcc460000000000003e60c19f0c0c1be7860f7c3c183dd22e445c10380800000000000007cc1833e181837c00c00f8003003a45c88b80070000000000000000f983067c30306f800001f000000
  | 29 => 0x75c911176e646230000000000001f31f0c306060df3cf878c1e0c1eeb92222e1c000000000000000003e63e1860c0c1be01f0000000001d724444000000000000000000007cc7c30c18183000000000000003ae40003b7300000000000000000f98f860000000f9e7c3c0000000
  | 30 => 0x75cb97970e0e0f00000000000001f31f0cf867fcdf00f803e00ff80eb972f2000000000000000000003e63e19f0cff9800000000000001d72e401db9b98000000000000007cc7c33e180007cf3e1ef8780003ae5c3c3b7370780000000000000f98f867c03fe0f9e7c3df007fc0
  | 31 => 0x7803e007800f8000000000000001fc0000ff80001fc00003fe00000f007c00f001f0000000000000003f80001ff00003f800007fc00001e00e001e00380000000000000007f00003e000007f00000f8000003ae5cbcbb7373798000000000000f98f867c33fe6f9e7c3df0f7fcf
  | 32 => 0x79c260078e098000000000000001fc1f00c780001fc0f8031e00000f107c20f081f0400000000000003f80c01ff00c03f806007fc01801e20f801e103e0000000000000007f01803fe00007f00c00ff800003c41c083c2070100000000000000fe03007c00300fe01801f000600
  | 33 => 0x79c3e7878e0f8f00000000000001fc1f00ff87fc1fc0f803fe0ff80f380000f1c000000000000000003f83e000000003f81f0000000001e70f9e1e383e3c00000000000007f07c03fe1ff07f03e00ff83fe03ce1c3c3c7070780000000000000fe0f807c03fe0fe07c01f007fc0
  | 34 => 0x79f387878f8e0f00000000000001fc1ff0f807fc1fc0ff83e00ff80f3e70f0f1f1c1e00000000000003f83fe1f00ff83f81ff07c01ff01e7c4041e3e100800000000000007f07fc0c001807f03fe030003003cf80003c7c00000000000000000fe0ff80000000fe07fc00000000
  | 35 => 0x7df11007ef846000000000000001ff1ff03060001ffcff80c1e0000f917e22fc8dfc460000000000003fe0c19ffc0c1bff860f7ffc183de7cf9f9e3e3e3f00000000000007f07fc3fe1ffc7f03fe0ff83ff83cf9f003c7c7c000000000000000fe0ff87fc0000fe07fc1ff00000
  | 36 => 0x7e038007f00e0000000000000001ffe000f800001fff0003e000000fc02200fe008c000000000000003ffc00060c0003ffe000183c0001f800001fc0000000000000000007ff80000000007ffc00000000003efc888bf7f23118000000000000ff8ffe1830306ffe7ffc60f060f
  | 37 => 0x7e038007f00e0000000000000001ffe000f800001fff0003e000000fc00000fe0000000000000000003ffc0000000003ffe00000000003fb3fe67fd9ffccffffffffffffffff9c3fffe1f3fffce1ffffc3e7bf01fc03f807f800000000000000fff0007ffc000fff8001fff8000
  | 38 => 0x7e83f907f40ff200000000000001ffe600fff8601fff3003fff0c00fd02020fe8080400000000000003ffcc006000c03ffe60018001801f80fe01fc03fc000000000000007ff8003ffe0007ffc000fffc0003f01c003f8070000000000000000fff0007c00000fff8001f000000
  | 39 => 0x7e891117f4646230000000000001ffe60c306060dfff3078c1e0c1efd12222900000000000000000003ffcc1860c0c1b18000000000001fa24444000000000000000000007ff9830c18183000000000000003f440003fa300000000000000000fff3060000000fff983c0000000
  | 40 => 0x7e8bf91000000000000000000001ffe60cfff860c00000000000000fd17f00fe8dfe000000000000003ffcc19fff0003ffe60f7ffe0001fa2e445fd1b988c0000000000007ff9833e181837ffcc1ef878307bf45c083fa370100000000000000fff3067c00300fff983df000600
  | 41 => 0x7f020607f8080c00000000000001fff800c007801fffc003000f000fd17f22fe8dfe460000000000003ffcc19fff0c1bffe60f7ffe183dfa2fe45c10380800000000000007ff9833ffe1837c00c00f8003003f45fc8a4004c000000000000000fff3067ffc306c6000018f00000
  | 42 => 0x7fc11107fe046200000000000001ffff003060601ffff800c1e0c00fe67fccff31ff980000000000003fff1e1ffff063fff8f07fffe0c1fcc4401fe6118000000000000007ffe3c0c180007fff1e030780003f81fc03fc07f800000000000000fffc007ffc000fffe001fff8000
  | 43 => 0x7fc3f907fe0ff200000000000001ffff00fff8601ffff803fff0c00ff87f00ffc1fe000000000000003fffe01fff0003ffff007ffe0001ff0e1e1ff8383c00000000000007fffc03e01ff07fffe00f803fe03fe13303ff04c600000000000000ffff8063c3c00ffffc018f07800
  | 44 => 0x7fc91117fe646230000000000001ffff0c306060dffff878c1e0c1eff92222000000000000000000003fffe1860c0c1800000000000001ff0fe01ff83fc000000000000007fffc03ffe0007fffe00fffc0003fe1ffc3ff07ff80000000000000ffff807ffffe0ffffc01fffffc0
  | 45 => 0x7ffc0007fff00000000000000001ffffff0000001ffffffc0000000ff97f22ffcdfe460000000000003fffe19fff0c1bffff0f7ffe183dff2fe01ff9bfc000000000000007fffc33ffe0007fffe1efffc0003fe5c3c3ff370780000000000000ffff867c03fe0ffffc3df007fc0
  | 46 => 0x7ffd1007fff46000000000000001ffffff3060001ffffffcc1e0000fffa020fffe80400000000000003fffffe6000c03ffffff98001801fff0001fffc00000000000000007fffffc0000007ffffff00000003ffe080bfff83018000000000000ffffff8030006ffffffe00f000f
  | 47 => 0x7ffd1117fff46230000000000001ffffff306060dffffffcc1e0c1efffa222e1c080400000000000003fffffe60c0c1be01f0018001801fff4445226000000000000000007fffffcc1818363031e000000003ffe888800000000000000000000ffffff983030600000000000000
  | 48 => 0x7fff8107fffe0200000000000001fffffff800601fffffffe000c00ffff000ffffc0000000000000003fffffff000003fffffffc000001fff9999fffe63300000000000007ffffff1e1e0c7ffffffc783c183fff3003fffcc000000000000000ffffffe3c0000fffffff8f00000
  | 49 => 0x7ffffff800000000000000000001ffffffffffffe00000000000000fffff00fffffe000000000000003fffffffff0003fffffffffe0001fffe445ffff988c0000000000007ffffffe181837fffffff878307bfffc3c3ffff0780000000000000fffffffc03fe0ffffffff007fc0
  | 50 => 0x7fffffff0e0e0f00000000000001ffffffffffffff00f803e00ff80fffffff913131980000000000003fffffffffffff1818f063c1e0c1fffffff226000000000000000007ffffffffffffe3031e000000003ffffffe4004c000000000000000fffffffffffffc6000018f00000
  | 51 => 0x3fffffffc7c20100000000000000ffffffffffffffe07fc06000600
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x1fc07e03f03e001f7f0005f7e000fbfc000befe0000000000000000142800028a00001284942c300000940a50386000000000000000000280000050000002508001040000128100020800000000000000000001fff0007ff0000007dfdf7f0000001f7fbeff
  | 1 => 0xa1c38e1830c60b203d01e803e0ac01d807600760000000000000000c081040800000ac10a085000c0c2088022000200000000000000001280000150000112708101040010538104020800000000000000000200000020000022040020000002082000800000
  | 2 => 0xe1c38e1c30c60f60bd05e803e0ed05d817600760000000000000001c3871c38618c1ec17a0bd007c1da0bb02ec00ec0000000000000003800e007003003d820017a00003b410005d8000000000000000000060c1860e186307205c02e001c06682cc0b30033
  | 3 => 0x3264c9260c30831a30718383c6332186461907980000000000000006489924c1061063440a307058c66420c0c320b300000000000000005081000910400530608304060050c3010c040c00000000000000000810a0010228008408125090c00810402940a180
  | 4 => 0x54a1400a5450094c9c24e161809434e05381c300000000000000000a142801428a01211284942c301204940a5038600000000000000001120400214100211230118180021051804603000000000000000000197264930e18418d5a38c1e1e31992d3230cc3cc
  | 5 => 0x54a1000a5440094c9c246061009434e05180c200000000000000000a9400014a800129938408082012869c0820104000000000000000015285002951402532709385860250d3814e070c00000000000000002a00a005202804a604027090404a182009c0a080
  | 6 => 0xfffffffffffffff6655adad4a6aca562a5572b266a7915715dc64dc000000000000000a9428014a8a012993849c2c3012869c0a70386000000000000000015285002951402532709385860250d3814e070c00000000000000002a50a0052a2804a64e1270b0c04a1a7029c0e180
  | 7 => 0xfffffffffffffff7655edaf4a7acb5e2a55f3b2e6b7b15717dd65ddffffffffffffffee9e3cb1ebcf596997c4be2e7c16b6be6af9bcf9bffffffffffffffdd3c2963d78ab2d32f885414d82d6d7cd15329b37ffffffffffffffb870e2870e3945845a12d0b9e05892d12b44f3c4
  | 8 => 0xfffffffffffffff7655c50f4a728b5e2a55e132c0b7b15717896589ffffffffffffffeeca95b5e945596bc54a2a524cd6f62ae0ab849bbffffffffffffffdd807a03d01e02d782017ce8202dec1005f750407ffffffffffffffbb7a56d7af1565af5f38a969b35bdafba2ae536e
  | 9 => 0xfffffffffffffff76e1c50f5c728b5ebc25e173c0b7b5e25789e789ffffffffffffffeedc15a1eb85516bd7842a5a6816f6bc48ab94d13ffffffffffffffdd957b6bd29eb2d78a957cecb9adec55c5f759777ffffffffffffffbb2af6d7a53d65af152af9d9735bd8ab8beeb2ee
  | 10 => 0xfffffffffffffff76f4adaf5e2acb5ebe7152d366b7b5f7455ca6ddffffffffffffffeedc3da1eb8f516bd784be7e7816f6bc4afbbcf13ffffffffffffffddb87b43d71ea2d7af097cfcf02ded7895f779e27ffffffffffffffbb70f407ae3c05af5e12f9f0c05bdaf12beee180
  | 11 => 0xfffffffffffffff76f5c00f5e700b5ebe75e16180b7b5f75789c301ffffffffffffffeede95b5ebc5596bd7ce2a5a6cd6f6bee8ab94dbbffffffffffffffddbd0003d78002d7af9c1010402ded7dd04020807ffffffffffffffbb7af6d7af3d65af5f3af9f9f35bdafbabeef3ee
  | 12 => 0xfffffffffffffff76f5eda000000b5ebe75f3f3e602000400100011ffffffffffffffeedebd01ebcf016bd7cebe7c3016f6beeafbb8603ffffffffffffffddbd7143d79ca2d7af9d785cf02ded7dd5e279e27ffffffffffffffbb7ae287af3945af5f3af0b9e05bdafbabc4f3c4
  | 13 => 0xfffffffffffffffa542871468a39645680b401e41651b422d083c89fffffffffffffff42850e2851472c02c016003c82c2160458107913ffffffffffffffe2468db468e3dd2850e287070e5232866a198e19fffffffffffffffbb7af6d7af3d65af5f3af9f9f35bdafbabeef3ee
  | 14 => 0xfffffffffffffffab5ebff1a38f76b363db1e9e7f4aca1da8763877fffffffffffffff56bd7fc000002d66c7b63d3cfc04000800200023ffffffffffffffead700056ac005acd8f40000005af2c7e00000007ffffffffffffffd5015c0ac0560b5900058f4000b5e000163f0000
  | 15 => 0xfffffffffffffffabfebff5bfaff6b3f7fb1edf7f6bcfbfec7ebefffffffffffffffff56bfffeb57ffed66c7bf7f7dfed7963f7dfefbffffffffffffffffead7affd6aebfdacd8f6c7a79fdaf2c7eb1f8f3ffffffffffffffffd5af5ffa1451cb59b1ed8f4f3fb18583160c1e4c
  | 16 => 0xffffffffffffffffbffffffbfffffbbf7ffbffffffbefbffeffffffffffffffffffffff3f7efbf7fffff53ef5f7afff3f3df77fddfffdfffffffffffffffeedfbffdebeffdeedcfee7e7ffdefae7fb9fcffffffffffffffffffd7af5ffaf5d7fb7bb5edaf4f3fb7edafd6bf1e7f
  | 17 => 0xfffffffffffffffc183061830c31c01c40e207c01c00e203880f801fffffffffffffff83040c3061063803881400b803801c4050017003ffffffffffffffffffafffffebfffffffed7b7dffffffffb5fafbffffffffffffffffffaffffff5ffffffb5efffdf7ffffdafdfffbeff
  | 18 => 0xfffffffffffffffcd1a36d9e38f7ce54b8a5c1c39ccda59a9663867fffffffffffffff9a300033c60039ca970080000399b4b302000003fffffffffffffff300cc067033073902039f08007334100e7990007ffffffffffffffe4cd9b6cd9e7be50e3c71e3e1ce4671cdc737c33
  | 19 => 0xfffffffffffffffcd9a36d9f38f7ce5cf8a5c5c39ccde79a966b867fffffffffffffff9b300033e60039cb9f0080800399bcf302010003fffffffffffffff346cdb678f3df3952e39f0f0e7336966e799e19fffffffffffffffe68d9b6cf1e7be72a5c73e1e1ce66d2cdcf33c33
  | 20 => 0xfffffffffffffffddbb76dbf7df7deddfaefd7db9dcfef9fbe7fb67fffffffffffffff9b366db3e79ef9cb9f1cf8f87399bcf373cdf0cffffffffffffffff366cc067cf3073973e39f180073379e6e79b0007ffffffffffffffe6cd830cf9e18e72e7c7303e00e66f3cdcc07c00
  | 21 => 0xfffffffffffffffebdfbffdbbeffeb3e7df3efe7febcf3fbcfefcfffffffffffffffffd7be0c3b77863d67cfbc40f803d79e7f7101f003ffffffffffffffff7efdf7fffffffb7febff5ffe7f7ffefffbfffbffffffffffffffffefdfbeffffffff6ffd7febffcfefffdfff7fff7
  | 22 => 0xfffffffffffffffefdfbffdfbeffef7efdf7efe7fefdf7fbdfefcfffffffffffffffffdebf7ffbd7dffdeed7befd7cffdfb6bf7bfcf9fffffffffffffffffbd7cc077af307bddaf79f08007bf6d7ee7990007fffffffffffffff6ed438efdd1cf72f7c5a02f20f6efbdd6845e44
  | 23 => 0xfffffffffffffffefdfbffdfbeffef7efdf7efe7fefdf7fbdfefcfffffffffffffffffdfbf703bf7d83defdfbefdc003dfbeff7bfd8003fffffffffffffffbf7e1c77ef8e7bdfbf7d81f907bf7dfef623f227fffffffffffffff7ef5ffefdd7ff7bf7edaf6f3ff7efbfd6bf5e7f
  | 24 => 0xffffffffffffffff1e0001e3c001f09f420004101f12fa240008201fffffffffffffffe2878e3c51e73e12c01f427d83e256047d12fb13fffffffffffffffc00f007803c07c20003e848207c48000fa250407fffffffffffffff7efdffefdf7ff7bf7efbf7f3ff7efbfdeff7e7f
  | 25 => 0xffffffffffffffff3e7cf3e3cf39f1bf47fa3ffc7f32fa67e99ff99fffffffffffffffe3c78e3c79e73e13e85f42ff83e25f44fd13ff13fffffffffffffffc78f0078f3c07c27d0be858607c4be89fa270c07fffffffffffffff8f1438f1e51cf84fa15802fa0f897d136045f44
  | 26 => 0xffffffffffffffff9f8001fbf001fa9f7a0004101f9efbbc0008201fffffffffffffffefc7de3ef9f73ebff85fe7ff83ef7fc4ffbbff13fffffffffffffffdf87a07df1e07d7ff097cf8607deff895f770c07fffffffffffffffa51e00f2a780fa64e17f0b0c0fa9a703fc4e180
  | 27 => 0xffffffffffffffffb5fc01fabf01fbb63dfa12081fbeb1fbe894101ffffffffffffffff407f03f01f83f74001f7f4103f7c0007dfe8203fffffffffffffffe7efdf7efffffea7debef5ffe7e7beeffbbfffbffffffffffffffffcfd1b6fdfc7bfd4fbd50e2e9cfcf7ddf4335d33
  | 28 => 0xffffffffffffffffb9bfedfb3ff7fbbc78fbffcb9fbee39befff967ffffffffffffffff6bfffff57ffff76c7bf7f7dfff7d63f7dfefbfffffffffffffffffed7ffff8a3ce7eed8f7efefbffccac18fa65f667fffffffffffffffdafffff00780fddb1efdfdf7ff990021f4ca088
  | 29 => 0xffffffffffffffffbfebfffbfafffbbf7fb1edf7ffbefbfec7ebeffffffffffffffffff7fd7ffc78003f77eff63dbeffe65f4c80210423fffffffffffffffeffaff8000007eefdfec7b7df808001000400047fffffffffffffffdfe000fdf800fddfbf8002080fdf7dfe0004100
  | 30 => 0xffffffffffffffffbfffffe3cf39fbbf7ffbffffff32fa67e99ff99ffffffffffffffff7ffffc000003f77efff7ffffc04000800200023fffffffffffffffefffe07efff07eefdffeff8607efbefffbff0c07fffffffffffffffdffe38fdff9cfddfbffd0bfe0fdf7dfff44ffc4
  | 31 => 0xffffffffffffffffd1bf6dfe3ff7fed4b8ffd3cb9fdfa59bfef7967ffffffffffffffff807e03f81f83fd8101ffa4103fbe0807fde8203ffffffffffffffff00fc07f03f07fb0203ff48207f7c100ffbd0407fffffffffffffffdffffffdfffffddfbffdffffffdf7dfff7fffff
  | 32 => 0xffffffffffffffffde3301ffccc1fedfc2e7c6101fdffe279e6c201ffffffffffffffffab7efbfd7ffffdad71ffa7df3fbf6b77fdefbdfffffffffffffffff56fc07faff07fb5ae3ff48207f7ed6effbd0407fffffffffffffffeade38ff5f9cff6b5c7f09f60fefdaddfc4bec4
  | 33 => 0xffffffffffffffffdfbf7dfffffffedffaffd7ff9fdfffbffefffefffffffffffffffffbf0003ffe003fdbff40808203fbfff782010403ffffffffffffffff78fdc7ff3fe7fb7f0bff5ff07f7ff89ffbffe27fffffffffffffffef1fb8ffe7fcff6fe17febfe0fefff13ff7ffc4
  | 34 => 0xffffffffffffffffdfbf7dfffffffedffaffd7ff9fdfffbffefffefffffffffffffffffbf78e3fffe73fdbff5fc2ff83fbfff7ff13ff13ffffffffffffffff7eadf7ffebfffb7fead717de7f7ffefb5bafbbffffffffffffffffefc000fff800ff6ffd0202080fefffde0804100
  | 35 => 0xffffffffffffffffffab81fffac1fffffab5ec101fffffbed7e8201ffffffffffffffffebfffffd7fffffed7bfff7dfffff6bf7ffefbffffffffffffffffff7efdf7fffffffb7febff5ffe7f7ffefffbfffbffffffffffffffffefdf80ffffe0ff6ffd7feb0c0fefffdfff7e180
  | 36 => 0xffffffffffffffffe03c01fc0f01ffe080fe12081fff0403f894101ffffffffffffffffc05703f81583ffc1016bd0003ffe0805afc0003ffffffffffffffff800007f00007ff82001000007ffc10004000007ffffffffffffffffff5fffffd7fffffffdaf6fbffffffff6bf5f7f
  | 37 => 0xfffffffffffffffff1bc61fe3f31fff4b8fe13c81fffa59bf897901ffffffffffffffffe346dbfc71efffe9714b83873fff4b352cc70cfffffffffffffffff99fe4ff33f27ff8e1fffe8f1fffc719fffd1e67ffffffffffffffff01fc0fe07e0fff0407ffd040fff8201fffa080
  | 38 => 0xfffffffffffffffff43ff1fe8ff9fff680fffbec1fffb423fff7d89ffffffffffffffffe850e3fd1473ffed016803c83fff6845a107913ffffffffffffffffc6ffb7f8ffdfffd2e3ffef2e7ffe966fffde59fffffffffffffffff8dfb6ff1ffbfffa5c7fe9e5cfffd2cdff7bcb3
  | 39 => 0xfffffffffffffffff5ebfffebafffff6bdb5e9e7ffffb5fad7e3cffffffffffffffffffebd7ff3c71efffed7b6bd3cff9db4bb52ec70efffffffffffffffffd7aff8000007ffdaf6d7a79f808001000400047ffffffffffffffffae000ff5800fffb5e8200000fffdafc0800000
  | 40 => 0xfffffffffffffffff5fffe000001fff6bdfffbefe02000400100011ffffffffffffffffebff03fd7f83ffed7bfff4103fff6bf7ffe8203ffffffffffffffffd7fffffaffffffdaf7ffefbffffed7efffdf7ffffffffffffffffffafe38ff5f9cfffb5eff09f60fffdafdfc4bec4
  | 41 => 0xfffffffffffffffff83061ff0c31fffcc0e607c01fffe603980f801ffffffffffffffffebfffffd7fffffed7bfff7dfffff6bf7ffefbffffffffffffffffffd7ffff8a3ce7ffdaf7ffefbffccac18fa65f667ffffffffffffffffaffffcf1e7bfffb5efffdf7fe76d2edcfb3c3b
  | 42 => 0xfffffffffffffffffe2bf1ffcaf9ffffc2b5edf41ffffe26d7ebe89fffffffffffffffff37fdbfe7feffff9f1ffff973fffcf37ffff2cfffffffffffffffffe6afb7fcebdffff3e2d7b70e7fff9e6b5fae19fffffffffffffffffc1ff0ff87f8fffe607fffe40ffff301ffffc80
  | 43 => 0xfffffffffffffffffe3ff1ffcff9ffffc2fffffc1ffffe27fffff89fffffffffffffffffc7f03ff9f83ffff85fffc303ffffc4ffff8603fffffffffffffffff8f1c7ff3ce7ffff0bf85ff07ffff89fe27fe27fffffffffffffffff19b0ffe678ffffe173e3e80fffff13cf37d00
  | 44 => 0xffffffffffffffffffebfffffaffffffffb5edf7fffffffed7ebeffffffffffffffffffffd7fc000003ffffff6bdbefc04000800200023fffffffffffffffffefe07ffff07ffffebfff8607ffffefffff0c07fffffffffffffffff1ff8ffe7fcffffe17ffffe0fffff13fffffc4
  | 45 => 0xffffffffffffffffffc001fff001ffffff0404101ffffffc1008201ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe07ffff07fffffffff8607ffffffffff0c07ffffffffffffffffffe38ffff9cffffffff0bfe0ffffffffc4ffc4
  | 46 => 0xffffffffffffffffffeb81fffac1ffffffb5ec101ffffffed7e8201ffffffffffffffffffd0e3fff473ffffff680be83ffffffda117d13ffffffffffffffffff8db7ffe3dffffffe97174e7ffffffa59ae99ffffffffffffffffffe1c7fff863ffffff82f609fffffffe0bb413b
  | 47 => 0xffffffffffffffffffebfffffaffffffffb5edf7fffffffed7ebeffffffffffffffffffffd7ffc79473ffffff6bdbeffe65f4cd8317d33ffffffffffffffffffaffe7ce3dffffffed7b7dff3b79f6a5dae1dfffffffffffffffffff5ff000000ffffffdaf6fbf01000200080008
  | 48 => 0xfffffffffffffffffffc71ffff39fffffffe17fc1ffffffff89ff89fffffffffffffffffff803fffe03fffffffc2c303ffffffff138603ffffffffffffffffffcdb7fff3dfffffff9f1f4e7ffffffe79be99fffffffffffffffffff9b6fffe7bfffffff3e3e9cfffffffcf37d33
  | 49 => 0xfffffffffffffffffffffe000001ffffffffffffe02000400100011ffffffffffffffffffff03ffff83fffffffffc303ffffffffff8603fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe38ffff9cffffffff0bfe0ffffffffc4ffc4
  | 50 => 0xffffffffffffffffffffffe3cf39ffffffffffffff32fa67e99ff99ffffffffffffffffffffff3e79effffffffffffff9dbcfb73edf0effffffffffffffffffffffe7ce3dffffffffffffff3b79f6a5dae1dffffffffffffffffffffffcf1e7bfffffffffffffe76d2edcfb3c3b
  | 51 => 0x7ffffffffffffffffffffffffd7fffffffffffffffffffff6bf5f7f
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xc7b7421f4
  | 4, 0 => 0xa063523b345664f3d33295c7c6543d345cb654b3d345ab70523d345c766352d1f5c37b4d3d345c7665244205ae7b4f3d345c7b794421b5c7949042345c67b4b3d345c7b7351f1c5af664f3b345
  | 5, 0 => 0xb7a17b523d346c766523d2f256cac3664d3d346c794523d2b1c6c2a67b523d346c3664d3d3a346c7664f3d2d256c7b794351c1b6c7949035341c6caae664f3d346c769664f3d346c766523d32226ae664f3d3a346c7b794543d346c7944d3d2e1c6b7a57c4d3d346bf66523d33296bf61523d332a6c76a664f3d346c69f66523b346c766523d2d246bfb061523b346c78e665245346c6664b3d3a346c7b77e423d346c69d664b3d346b77b614d3d346c766654b3d346c69f7b523d346c7b7825243346c763523d34236c7c3874d3d346
  | 5, 1 => 0xc7c14e3d251c6c7b76635341f6b766624d3b346c78d473d2e216b77b624d3d346c78e6635342d6b7b57c523c346c2664d3d34336bfaf66523b346c766523d21206bfaf7b523d346bea6664f3d346b7a066523b346bcab61523d346c7c6523d221c6c763523d31256c7664f3d34286c7af8b523d346cbc6664b3d346c7ae8b4f3d346c7bf4d3d251c6c9af664f3d346b7a07b523d346c7664f3d34296b7aa7c493c346b7a166523b346a063523d34336c8c2664d3d346c2a666523b346c7664f3d2e256c7ab614f3d346c766523d30256
  | 5, 2 => 0xc6917c523c346cb9179523d346c77d644f3d346c7c64b3d341c6c7bf4f3d251c6cb94906635346c69e66523d346bdaf66523d346c788523d251c6c6664b3d34336caa063523d346c4a676523d346b77566523d2c6a063523d3a346b771664d3d346b7947b4b3d346c7b7523d1f1c6c7664b3d34326c7c6ad553d3469476664f3d346c7b7945c42346af664f3d34336c2a466523d346
  | 6, 0 => 0xc7948b64523d347cc948966523d347c7b7aa7c4936347c7c4a6635238347c7baaa66493d347c9bfa6664f3d347cbb7b57c523d347c4a663523d34337c7b7a0523d341c7c7b79766523d347c99466644f3d347c7c463523d34257c766614d3d342d7c7c6ad523d341c7cab766614d3d347cac69f66523d347c7bf7d664f3d347b39466523d34337c7b77366493d347cabfb061523d347c7b77766523d2c7c7a663523d34317c78966523d34217c7ae66524f3d347c7b7945a35341c7c766644f3d342179466634f3d34337b766614d3d3a347c7bfa64d3d341c7bfaf66523d34337c7b77f664d3d347c69f66523d3a347
  | 6, 1 => 0xc7b78e664d3d347c7c6a766523d347c7bf94844f3d347c7b7b0616035347c7c4946c523d347c7b766523d341f7cbb794665c3534700c7b7945237346c7bf948d4739347c7bf944d3d341c7c7948d473d34167c7b7b462523d347c7b782523d341c7c7b394523d341c7b3b29466523d347cbb7a6664f3d347b766624d3d34337c7c666523d34277c79466523d341d7c79486664d3d347c78e66523d342d7c7bfaa664939347c7c49483523d347c7c1664e3d34257c7bfa6664b3d347c7b7a1664c3d347c7aa66493d34167b7a3a066523d347c7bf66624d3d347c7b77e3d35341c7cbb7a67c4d3d347c7c366524d3d347
  | 6, 2 => 0xcbbf7e66523d347c7a68966523d347cbc1947c4e3d347c7a166523d342d7b794664b3d34337c7a688665238347cab7a166523d347c7948d483d342d7c7c366523d34257c78866523d34257c7b787624d3d347cac2a666523d347c7bf94664b3d347c7b7665c3534217b7a166523d3a347c9b7a6664f3d347c7c463523d34147bfae66523d34337cb9488663d35347c7c1a64e3d341c7c7a68d473d342d7c79466523d34267cbb7947c4d3d34700c794906635346c7b7b57c5236347c2a666523d3a347c7c69f664b3d347c4a6a363523d347c7b78166523d347c7a6a063523d347c7b7ae6d523d347c79489664f3d347
  | 6, 3 => 0xc7917966523d347c7b7a28d473d347b7b57a66523d347c7b7664f3d3425700c7a063523d346c7b7a0664d3d347c7948d473d342e7cabf94664d3d347c7c0a6664a3d347c4a663523d3a347c78866523d34147cabfaf66523d347cbbfaa66493d347b7b67566523d347c7c6916d523d347c7c294666035347c7b7944b3d341c7c7a688523d341c7bfaf66523d3a347c7a066523d342d7cb949066523d347cab7a066523d347c7a09463523d347c7c1b0614e3d347cac6ad66523d347c7b766523d34247b7a066523d3a347c7b772664d3d347c788663d3534217c7bf664f3d34257cbc69f66523d347cabfa6664d3d347
  | 6, 4 => 0xc7b7946635341b7c7b7b16d523d34700c7af664f3d346c7b77e664f3d347c7b7b0614f3d347c7b793666035347cbb78266523d347c7bf8e66523d347c7bfa8664f3d347c69f66523d34337b794664b3d3a347c7bf66614d3d347b79d94664b3d347c7b77c624d3d347cbc6917c523d347c7946866523d347cbb7a066523d347c7b9b061523d34700c7c2664d3d346c7948b634f3d347c79f66523d34327cbbfa6664d3d347c7b766523d34157c7bf7e664f3d347c7bfb0614f3d347c7b7827c523d347cbb7a166523d347c7b79866523d347cab766624d3d347c8b766614d3d347c7b7a687473d347b766624d3d3a347
  | 6, 5 => 0xc7c69a66523d347c69f9d66523d347c7c69666523d347c7c691666035347b7a066523d34337c7918c66523d347cbb794664b3d347cbb79479523d347c7c666523d34227c7b794483d341e7c7bf664d3d34257c79166523d34197c7ad66523d34327c7c266523d3425700c7c6664b3d346c7c6918d473d347c7c6b7665a35347c7bf948d483d347c79490523d341c7c7bf66523d34287c7bfa68d473d347c7948f66523d347c7b78066523d347c7bf664d3d34217c7c69f523d341c7c7bf66523d34297c7c6917c5236347c7bf948b463d347
  | 7, 0 => 0xc7bfa99466523d34800c7b894523d340b7c7bfa69c66523d348c7b7aa66493d341a8c7b7a666604d3d348c7b7948266523d348c7b794666035340b800c79452341a160b700c79452341a0b007c7bf948b664f3d348c7c0b7a6664d3d348c7b7946658523d348c7c4b7aa66493d348c7b7996663523d348c7c194664e3d3834800c7b799663d340f700c766523e3d34037c7bfa69f66523d34800c7b794665a35347c7b7a6664d3d340f800c79466341a160f700c79466341a0f00700c7bfa6664d3d347c7bfa66661523d348c7b794665c4f3d348c7b7a67c62523d34800c7b7946035340b7c7b7946d6b523d34800c7b7523f3d340b7c7b7946d61523d34800c7b76d523d34037c7b7a6664d3d340b8
  | 7, 1 => 0xc7a66652341a007c7c6917c66523d348c7c1b7a6665238348c7bfb094664f3d348c7b7a666523834008c7bfb77e66523d348c7bfa666524d3d348c7b7948d473d341a800c7b7a2663d340f7c7b79966523d340b8c7bfa666524e3d348c7b7a6665c523d34800c7b7944d3d340b7c7bf948d664f3d348c7c4a69463523d348c7b7a666523d340a8c7b7948d473d3934800c7aa66493d3400700c7c494633d340f700c7b77e663d3534700c7b7664f3d34037c7bf94665c523d348c7b79466634d3d348c7b7a26652473d348c794926664523d34800c7b7a066523d347c7b79b66523d340f800c7bf66523f3d34700c7947c523634007c7b7946d523d3400800c7c6ad66523d34700c7b799523d340b7
  | 7, 2 => 0xc7b7b061523d3534800c7b793663d340f7c7bf94664f463d348c7bf9f9466523d348c7b7a266523d340b800c7523d340b03007c7b9b09466523d34800c7b77e6652341a700c7bf94664d3d34700c76652341a14007c7b79466523d34058c7b79466523d3418800c7c1944e3d340b700c7b7b06152341a7c7b7947c664f3d34800c7b78266523d34700c7b39466523d347c7c69166523d3634800c7948d473d34007c7b7a68a66523d348c7b794664d3d340b8c7c29466523d341a8c7b7a666524e3834800c7663d340f03007c7c1a694664e3d34800c79466634f3d347c7b7a66652503d348c7c4aa9463523d348c7b7b4a666523d348c7bf948a66523d34800c7bfaf66523d34700c7b7a2523d340b7
  | 7, 3 => 0xc7b7ae663d340f7c7b79366523d340f8c7b7947c523634038c7ba9466523d34038c7b7948d664f3d348c7bf9466524d3d34800c7a6664d3d34007c7c4b79466603534800c7b766624d3d34700c7c1a6664e3d347c7bb948d66523d348c7946663524f3d348c7c6918d66523d348c7b7a68d665238348c7b794665d523d348c7b7a99466523d348c7bf946657523d348c7c5947266523d348c7c4946360523d348c7b7948b664f3d348c7c194664e3d340b800c7b793523d340b7c7b79466604d3d348c7b7a266523d340f8c7b794665f523d348c7c6b766493d3534800c7c4a663523d347c7948866523d38348c7c0b794664d3d348c7bfa68d66523d348c7c49463523d340f800c7b7a6663d34107
  | 7, 4 => 0xc7c6b7946d523d348c7bf947766523d34800c7bf943d340f0b7c7b77e66523d34008c7bfa694664f3d348c7b7b061523d34008c7b7947266523534800c7b7948d47341a7c7b76662524d3d34800c7b794663d3410700c7b7523d340b01700c79488523d340b7c7bf94664f473d348c7b794917c5236348c7bfab9466523d348c7bf9466523d34088c7b7936660523d34800c7946660353400700c7b7663d340f017c7946652493d34168c7b7946656523d34800c79b66523d34007c7bfb7948d473d348c7bf948b66523d348c7b7b094664f3d34800c7b7aa6649341a7c7c1b766523d34148c7b766523d3414008c7b7a666523d34108c7b7947c524936348c7b7946659523d348c7ba946652493d348
  | 7, 5 => 0xc7bfa6663d340f7c7b79466523d34138c7c6b78566523d34800c7b7946d3d340f7c7b7947c6e523634800c7b794664b3d347c7b79466523d34178c7bfa66652473d348c7bf946661523934800c7bf6652393403700c7a68866523d347c7b794918d473d348c7b7ae6660523d348c7946661523d3416800c766523d3416037c7c29466523d35348c7b78d66523d3414800c7bf66523d34017c7bfaa94664f3d348c7b7946660483d34800c7b7946653341a7c7b7ac9466523d348c7b7a6664d4a3d34800c7c2946652341a7c7c49463523d341a8c7b7a67766523d348c7b7b061524e3d348c7b7ae66523d340f800c7bf944f3d340b700c7bfae66523d347c7b7948d473d3403800c79966523d34007
  | 7, 6 => 0xc7bf946652413d348c7b79491666035348c7c69166523d340b8c7b7a6665238340b8c7bfa666523d340f800c7b7a6663d340e7c7b7a694664f3d348c7b79466603534038c7b7948366523d348c7bfa666523d340b800c7c691523d340b7c7bfa66662523d34800c7b7a65238340b7c7b7aa66493d3634800c7b766523f341a7c7bfad9466523d348c7b7948a663d3534800c7c691663d340f700c7b7a66638340f7c7b7ab9466523d348c7b7aa66493d34008c7b7aa7c66493d348c7b79366523d341a800c7bfa6523d340b7c7c6916652473d34800c794663e3d340f7c7c6b7665a523d348c7b7a666524738348c7bf946652483d348c7b7947966523d34800c7b7a6664d341a7c7c1b7947c5236348
  | 7, 7 => 0xc7c1b79b66523d34800c7a6663d340f00700c7b7523d34140b7c7b794665b523d348c7b7a6664d3d34108c7b7947c52483634800c76652341a03007c7b7a6664e4d3d348c7b79466523d340c8c7bf948966523d34800c7b7663d34140f7c7b79466523d340d8c7b7946652403d34800c7b794523d34067c7b7a6664d3d34008c7b7a67c664d3d34800c766523d3401007c7b7b57c66523d348c7b79466616035348c7b76652473d34148c7c6916660523d348c7bfb094665239348c7b09466523d3416800c7b794664d341a700c7943d340f0b007c7b79a9466523d348c7b7946c66523d348c7948866523d341a8c7c69166523d340f8c7b7a6665238340f8c7b7969466523d348c7b7aa94664f3d348
  | 7, 8 => 0xc7b7a6665a4d3d348c7b7947c5236340f8c7b79466523d3419800c7bf9452341a0b7c7b7946f66523d34800c7949066523d34700c7bf9466341a0f7c7c6b7948d473d34800c7b76652341a01700c7c69f66523d347c7b79f94664b3d34800c7b7947c36340f700c7ba94663d340f7c7b794665e523d348c7b7947366523d348c7b7a79466523d34800c7b794341a0f0b7c7b794664d3d34008c7c19466614e3d348c7c69166523d341a8c7bf948d7c523d348c7b766523d34140f8c7c6b7947c5236348c7b79966523d34008c7bf946766523d34800c7c463523d34037c7b79366523d35348c7b79466523d3402800c7b794523634047c7b766523d34140b800c7a6523d340b00700c7b7936652341a7
  | 7, 9 => 0xc7b7948d483d347c7c69166523d35348c7bfa69166523d348c7b794916d523d34800c7c6916652341a7c7bf9466614f3d348c7b7b061523d3934800c7bf948d473d347c7c6b794666035348c7bf9466523d3404800c78866523d34037c7b7948c66523d348
  | 8, 0 => 0xc7bf946652493d348c7b79466524e3d3834900c7bf9466523d3403800c7b7946652341a0f800c7b79466523d34048c7b7946652493d340b900c7b76652473d3403800c79466523d341a008c7b79466523d35340b90000c7bf946652341a7c7b79466523d340b03900c7b79491523d340b8c7c1b79466523d38349c7b79466523d38340090000c7bf94665239347c7bfb7946660523d34900c7b7946652341a0b80000c7b7aa66493d3470000c79466523d3416700c7c6b76652493d34800c7b79491663d340f800c7bfb7a666523d34800c7b79452493d340b800c7b794523d35340b8c7bfb79466523d340f9c7b7947c6652483d3490000c7b7947c52363470000c7ba9466523d34700c7b794523d340b03800c7b7aa946652341a800c7b794523d340b09800c7b7946652341a148
  | 8, 1 => 0xc7b7a69466524e3d34900c7c1b794523d340b800c7b794664e3d340f800c7bf946661523d34800c7b7947c523d340b80000c7bf66523d3403700c7b7946652341a128c7b7948d66523d3834900c7b766523d340b038c7c1b7a69466523d349c7b7a69466523d34009c7b7a6947c66523d34900c7b794663d340f00800c7b7947c663d340f8c7b794916660523d3490000c7c29466523d347c7b7946652473d34009c7b7949166523d340f9c7c6b79466523d3634900c7bf949166523d3480000c7b7523d340b0370000c7b76652341a147c7b7946660523d34039c7b7949166523d340b900c7b7a66652493d3480000c7b7948d473d34700c7b794666052341a800c7b79466613d340f800c7b76663523d340380000c7b7663d340f037c7c6b7947c66523d349c7b79466523d340f039
  | 8, 2 => 0xc7b7948d523d340b800c7b7b094663d340f8c7b79466523d36340f9c7b7947c6660523d349c7b7946652493d341a9c7b79466523d341a039c7b7a6948d66523d34900c7b794665c523d348c7c4b7946652493d34900c7c1b7a666523d348c7c4b79466523d3534900c7b794523d340b088c7c4b79466523d340390000c7b794666035347c7b7947c66523d340f90000c7b766523f3d34700c7bf947c66523d34800c7c4b7946652341a800c7b7a69c66523d348c7b7aa9466523d36349c7c1b79466523d340b9c7b794666160523d34900c7b76660523d34038c7c6b7948d66523d3490000c7b7a6664d3d34700c7b7a66661523d348c7b7aa9466523d34009c7b7aa947c66523d349c7b7946661523d340f900c7b7947866523d34800c7b794663d36340f800c7b766523d340f038
  | 8, 3 => 0xc7bfb7946652341a800c7b79466493d35348c7c6b7946652473d3490000c766523d340300700c7b794663d38340f8c7b7b0946660523d34900c7b79466523d3411800c7b7946657523d34800c7b79594663d340f8c7b7946652473d38349c7b7b09466523d340f90000c7b7a266523d347c7b7946661523d341a900c7bfb09466523d348c7b7947c7466523d3490000c7c49463523d347c7b7946661523d3934900c7c4b766523d3403800c7b79f9466523d34800c7b766523d393403800c7bf948d66523d3480000c7b794664d3d34700c7946652493d3400800c7b7948a66523d34800c79466523d3534008c7b7949166523d341a900c79466523d340300800c7b7b094523d340b80000c7b79966523d34700c7b7946652503d34800c7b7a666524d3d3480000c7946652341a007
  | 8, 4 => 0xc7948866523d347c7b7b09466523d341a9c7b7949166523d35349c7b7aa946663523d34900c7bfb766523d34038c7b7b09466523d39349c7b7948d66523d341a9c7c6b79466523d340f900c7b794916652341a800c7b7a694523d340b800c7b7947766523d3480000c7b7943d340f0b7c7b79466523d3534039c7c6b79466523d340b9c7b7a6946663523d34900c7b7a694663d340f800c79466523d363400800c7b794665249341a8c7b79466523d38340f900c7b7946652341a038c7b7a6946652473d34900c7b79466523d3408800c7b79466473d340f800c7b79466413d340f8c7b79466523d38340b900c7947c66523d3400800c7c6b794523d340b80000c7b79366523d34700c7c6b794663d340f800c7b79466524d3d348c7c1b79466523d341a900c7b794523d38340b8
  | 8, 5 => 0xc7b79466523d36340390000c7bfa666523d347c7b7946660523d340b900c7b7948d663d3534800c7b7946652513d34800c7bf9466523d340f80000c7b7946d523d347c7b7946652493d34009c7b7947c6652493d349c7b79466523d3403009c7b7947c66523d3403900c7b7a66662523d348c7b79466523d340f0b900c7bf9466523d340b800c7b7ad9466523d34800c7b7947c6652341a800c7b7946652341a11800c7b79460523d340b800c7b79467663d340f800c7b794523d340b07800c7b794523d340f0b800c7b7946652483d3480000c7bf94523d340b7c7b7946661523d3534900c7b794666152341a80000c7bf94663d340f700c7948d66523d34008c7b7a69466523d340b900c7b794663d340f0b800c7bf946652473d348c7c6b7946660523d3490000c7b766523d34017
  | 8, 6 => 0xc7b794916652473d3490000c7b79452341a0b700c7b794663d35340f80000c7b79466341a0f700c7b794665247341a8c7c6b79466523d35349c7bfb7a69466523d34900c7c6b7946652341a800c7b7948d7c523d34800c7b7946766523d348c7b79466523d341a0f9c7b79466523d341a0b9c7b794918d66523d349c7c4b7aa9466523d34900c7b794523d341a0b8c7b7946661524e3d349c7b7948d66523d3403900c7b794663d341a0f8c7b7946661523d3400900c7c1b766523d3403800c7b7948d6652341a8c7b7946652473d341a9c7b7949166523d363490000c7c69166523d347c7bfb7b09466523d34900c7b7946d66523d34800c7b7946652413d348c7c6b79466523d341a9c7b794917c66523d34900c7bf946660523d348c7b7946652493d36349
  | 9, 0 => 0xc7b79466523d341a8c7b7946660523d348c7b79466523d340f800c7bf9466523d347c7b79466523d340b800c7b794523d340b700c7b794663d340f7c7b7946652473d348c7c6b79466523d348c7b79466523d38348c7b7b09466523d348c7b7948d66523d348c7b79466523d36348c7c1b79466523d348c7b7947c66523d348c7b7946661523d348c7b7949166523d348c7b7946652493d348c7b79466523d35348c7b79466523d3403800c7b7946652341a7c7bfb79466523d34800c79466523d34007
  | 10, 0 => 0xc7b79466523d347
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x28a03ed
  | 4, 0 => 0xc0f08d78b0e0c35a993e0b6b85cfd2037768e3d852f2dad7412c4c0c3d85b0a031bbc66f2e4205652de36a4d1a3d5d9e08ad950d05b69fab
  | 5, 0 => 0x92d8a7ad8f9c07d58df33a768309a2f0810c404c7f7ea6d9778c534b7351d88c722b8f286c585186654494fe64f163446443bb5d628356745f5b3ea15ec21de65e5aedce5ced91d75c248ab75bb94ea25ba5d3ed57ce5e4d575cc133547fdc915399ba99501e38624ff654644b95d8b34aef98724984c4c4496f9377454a439943373e3842e705ec417301ae3ffc2ba63e089e4838e3280c37dafb48346596853406fb6d32027c112f7328e22d666d912972a26f289f86b523f4e16023c1a1d71d55b2d71bbda20b198eaac216404dcb15cfdbe21303634c12ea31fa11f4399e0e36fc920e0471a40b162c150a9f9102095953a10818640100e9b516000b38de
  | 5, 1 => 0xff8839c4f3eefd31d5ab4d1bd2dac523c52b70b8bd50c101bb8a78aebad11d20b94d141fb62a1eb4b45048f0ad864e0ead7f1b51abc06f4eab1426aca99ed8e8a429118ca0e5f413a0d31df19f53f89199c95f7694bc66979411fecb
  | 6, 0 => 0x303678932ff825a02f92b54f2ee9b9092c502e222b1784542936b62a28a80b142826e6d9268a001c260f166725ab9bd7236874f6232e39f822b222c61d861cb51cf901621ca455561c95b89e1b1c601e1afa23581a2f583b1a14548d19c71a7518bc0d0e18190aed181787c915f6d4dc1466fefe145a8db214265522140c8cbc13f3e2151307c39212af6ad612acad6912a6d2d0123363a211cdbf17119a4b760ffa28b80f493d8d0ed4ae8b0e92c30a0df8d9640d23dcd70b5ce1b709a009430839755e067d9389066c264206631ec405a00c3a0568bf8904a61c66049c071f0486171a0419497f0367f5f902cd0815024c75900131561401156a7a01102fa1
  | 6, 1 => 0x78bebc30788113d67657a567748428466fce96c66f7bc3bd6e52297d6e334e396e13d0296d6466606bf24047658b4aa0654b0c6763c559c3633c9c6762a933f5623c406d5ff3b5c25cfb70fe5a3f6e8258cc3d8057a376d55709a736556e3f6c54cd2af4527908e04f139d334e52b9d64c33cc094c19e3804b4080ba49f5c3ad48dd6f0047ea4192472c6ea84619eb87458b99fe44557146437df3da418009df40b50b88403b86e73feb2d1e3e4f53ea3cf9979a3b92dcd13aee1a383a9da8683a497c6a3a1d770239d7a562397f4950386ad57538696bd63863dfae372e976036a2038835bf7a4834c051b634479e09334d606532cc1caa321af3da320767fb
  | 6, 2 => 0xff62552ffd2067a7f9c7841af81fae60f3498249ebd8c1dbeb860601e8c79d83e649b169e3a6c0d6e29446b5dfdb8a7edb2f0bc7d6edd6f2d6026116d34a7b1ed30b07e3d1f81b42cf8277eccacfdd4bc8e2e6d8c60a99bdc55f3fd4c22fec57c1f6bb26c0f4cc0ebe9dea01bd60dfadbb54094dba49bf0db494a8f9b1052602b02b4d3daf76e7bbacb23a8aab7234bbaa4bd99ca54614b7a155b4e89e70eac79d65ecee9cf718fc99c9a590996e049b9943ee4c93c3dcf5932a1aee9178bd169001ea168b963b2488cc629e889ae13c87c1087786b5e621851e6b5183c7f2378152f5ee7f46ed527902a7d978c31c4c
  | 7, 0 => 0x20aa9aed1e99648f1e4e94591df3a25f1df2f9b81d7a157f1c8f4ebb1c13630f1adf50d51ad149021a8690441a527e7c1a4fee7c198d8e9918ad9e48188a1eec1869479e1808da5c17d729ca178229a5173258121625c44214796bb01437e3ef1397f51e1321c4ab121f1f3011989ec71153d7dd10b15a63104b78ca0fdf60620fdcac990fac5d7e0ef3e02b0e1bd4710df7da710dcb21590d85dfb30d2ae08d0d1c33200c61a6350bbc1f660b632e4e0ad48c120a08dd9609f6ab5f09d264210835d9f407d8031107adb30d0720a4e7071de44c070f36df0574118305147199046fa4e5039a9fce0293f713024ee0560236f1340177369b010db1e501044c90
  | 7, 1 => 0x44870f90441b2eb043aa0fef43a177e941f7d35f40ccd9473e5409193da14df23cd143c43ca6e5433c160ac33a5b759339d7fc763914cc87390ad1c63846f15f367dd047365a80d835c99c8c34cbeafb340a6616330cedb9323564fd31fa8e0d31b7b78c3193c86731728dd8306b17d12ff9a9f22f7068302ef267022def9b8a2dc38e182cfff1782c2334072c158d9d2bde35b629fc7cac29f676dd29d61b0b29b19c0f2981897f296ddcfc2941aa5529187d7628fc424626b93b78269010e92655d5eb265030c8260068fa25764a4a2541d71c2493d931242af49b23ef806b23e1f5b32340385b227b8a6921bfb98721aa96fc214990102109987620ec4d16
  | 7, 2 => 0x6b4123d7694ca73368c3c4c867a3e8d966b603086563dc60651d18176499b6f16458719a63eeece4631b51b562abf668627982526240a12861d71c726183090460b19b885fe8945d5f46d9fd5f1777115f0935e95efa57415e6a13765cbbbd325c38c5495c2bf03a5bb82f335ba24cc85b6b468159f5b9645856a10c5821058b58153cb957ff360057b2bc0a565a0d155634bebe5580345054d38bed543b471053ec80fc522d26165086e6ca4f8ce9e84eb6dd5a4dff654b4c171cdc4b968ccd4af2643a4ad59c3c4a79ea894a5e344e49efe91c4952836247df418446820a58465de7254643b87245eb635a458fc8b9450ad8c244f6175b44ed915144ed7f55
  | 7, 3 => 0xa46cee23a4211b6da28f5370a175bd3ba164d7d4a135736ba078ffeb9f4ad41c9ea775279e7c57789c82572f9b29825a9b1b5ea29a2bd8829912d93998f6142198c88bf3969d7e16965a489495daea49939b2adf931a7bf79102ab8590cc71bb9092b3a08ec3d0798ebf825c8de189268cc3f5558c00c5668928ff6487b11ec3878dcbf1878129aa86a79cfe85e46d0f825c610f8199183d7e9f03847d2bd44e7c83a8c77c4008b87bb5b45e7b0a85d07af2846f7a61b19d78b374737742af4e7610745675a8b81d74e5882e748161a272c7aa7c72aae56471618cf7714e20186f014b376ecc10e86e8684626e3e1b486daeeb5b6d975c826c8ee72f6c6e429e
  | 7, 4 => 0xfa626008f6f9836ff63b52aff29e17b1f232379def319802ed2a42d4ed207164ecf84eb2e53d762fe2e9b6b3e0b1622ddb45a412da2073abd4b42ad0d43c3b8ad3eab39dd2aa13dfce2f3f49c8231b70c7036a09c51e5719c421cd00c3053673c2fc9e6dc121153ac0aa819cbf59a0eabecd91b6bd5063c5bcdecef7ba0a539cb3d3c7f4b39d9467b3768a53b2dfd5abb2ca3377b140f2d6ae50bccaae1b4f76adac4067ad813c10aa2e17aea98970f8
  | 8, 0 => 0x2a2be57a29860cfb295570fc2951fc25290dad4228e8776f2625bb48252a73122478b27c244f853823f3ea9723d7257f231d76192300b10122fca6291e0b2c4c1c7609331c25709f1b28d11a1a78dd3b1986c9dc190bd6af18a750cd16091848159c4985158ab62a148bf6d113e3525113b047101379cd9b137204e111d01b43116f8f4b10409b26102387df0db4c1470da7baf50cffca580cd260b50cc041780c5fb4c20c082de30bb3c2ec0b172fa80a643ae40a08a043085e1272082ff145079868f00793278c06464200053728e7050a336703d8e291020de1b8016dcc220158bbbb0130edf900de250d00d58d0700c1da4c008213cc007314780046e71f
  | 8, 1 => 0x66c6fe036636739163d9eb8961c86f0560fb2eb96097cf7060658b225ee8150d5c547b085a53c1d359c099e658b83f6f5844edd0581406825651ed8f55b01864549ad25f549420bb547fd26354314da953adf2bc521be0d54a4f86e149b3d4d649af714b496bcee649037f7548b258ef47ab52bb46b914f544f9938144e82579444c452942a55cae41d2ba7240f323c3406280f63f16798a3f15bd663e9009083d1b38973d1474c83c7b23013c34df3a3bcf312b3a5fe96c3a1bee393a02e38d386f5ad537b3d72f375e24f134a00cf73477f59b31d5c513316c405d2eb09cc82dde56492d7eb65f2d0605d62ce940be2afe8f892ac965be2ab77d3a2a950ad3
  | 8, 2 => 0xab5c56b6a91a1271a9015c32a874d702a73d9141a699eb9ba57cd773a50e5701a4f191e9a3c24f95a3a58a7da374ca96a22a26a8a07d93449facf4149f8a30819f161c089e0f73929d5b89a3983eef0297383e0896193021958baaa495341da3906cd1d18f7eae638c8dea528be55dee8b0ee97088d7417d8873cb318852d9238758dc418706f82d865afeb9842f0dc183a7478f835cdcbc82a0e467819c95a78193b2e780f3754e80697ac6801d00d07c05a95d7b803d507b1cf2827ae6790d79061ea4788a64f778166bf1773e5d8b743f0c277400d193736897a9721f221d71fa139a714f526b708e54b06ad8e0126a81586f69371e0d67daac3967082afa
  | 8, 3 => 0xfe62c681fca68050fb60cfe1f699840feff21729ebd223c1eb13f301e70ad7efdc3e0cbadb34783dd58cdd46cf7084efc93977c0c512e76cc47e9c4fc328bebebee42264be71a00ebcf0c3dbbce2d9c6bac8c868b7ca3328b5b1ac12b381a6b7b2d2d6a2b06ec013aff810b7aee2f3eeadfadfd9ad712125aca85e22
  | 9, 0 => 0xfc4a8ea8d5db65ebcf043061cd579cfdc8e7d80abdf5ef6ab7e8f329b1418643a85a47099ed41d53807e4b487c18378268906bd46151ff5460d99f9b51bc40eb42e3220139d9d4113939be7b388dcca5347272a928166d1d06379493
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xb0d6bf498561bc7a29fa51fb13af92d0
  | 5, 0 => 0xf7bca33ff71ccfefe6e98d10dfb16d30d6026116d32eb9abc7a99fd3c593e853be709245b494a8f9b16d0d069c5f7d6696f8df9d9656dd5d90027efb89180858800051b67e7872407cf727de7ce4a3347ad392c179e4e956793418e179053c1f7579ae3174ebc806721952d16fc0bcc661757fa3603265a3569608354fff642a4bce2414485e3835464f9ca24007a79f3eeca4e23db0ab4e3b2ab3713ab6d29a39ea0536372e97603185c29730d224d730217549293961b5290d9c7b220c11ef1b4cddc71a84134019f7e9d8194c448f187c3212175654fe164565a40ff6b83c0fcbb13e09b2213b07a810ad058fa63f0362e77a025e1457
  | 6, 0 => 0x161c97b915a2c816159e50f3158ab62a1517a7c1150abd1214ffb5d4137b12c6133bca6f1321c4ab129aee9c1205559711f5a4a61159a9f1112d4c4810f3862710b70b6d108c33661075078e0f5bda560edc07f50e9bec670e8a76d20e862cc20e4c611f0da49f200d6350ef0cd1b5230b41683e0ab3474409d959ad08d46ce308a5530c08a4fae90895942b085e1272084921b407adb30d0793278c073cf78906b7ce87067362c906711e2c0668f8480654708e0646420005fa40bc059eecb9057411830559ad8b0466785c040aff5103e1e2f903501b7602a4905202520193022b1acf02184b5f00e82ba500de250d00d58d0700a090f60049d73900391901
  | 6, 1 => 0x313eb1a9310f3faf30defc5230c1313630853c0630504cb22ef666ce2e089ae52dde56492db410422d12fffa2cbd528f2c99489f2bd829bf2b85c03e2ac718a129b19c0f2965211a29601493291249ec2893b80f287c35092822907f27e82f2e269010e92655d5eb25d7416c244af4302423254123e2e00b22c3b5f922486aa92109987621083cf52058a50320189c68200a5c5c1fe6afa71fd555411fc9ebc21f70ea0a1f472c6d1f410df51e0b2c4c1deb23281de1fc831ccea2e11c6bea831b9dda621b4f4dec1b1abb4e1afc22bb1a93d5c21a7575271a4951f318fc0dec18c83344185fc65b18584b7517de6b91178229a5172bc6091706565116fe0a35
  | 6, 2 => 0x4c7333964c53c7c54c3d51524c3bdf694c37f7f54b0a5a554a9806f24973dd3c4825154147ab52bb477f893747784fd74772670446e3fb6e469450f94658e55045b479f145a94c4a44e8a8b644b4870b43430f534330580342b78542426e9b4c4259d981424e36b94165ea0b40dc1ea940af8957407a86f83ff83cb53fa161423f7bf5743e8acb083d849ee53d5ea6ff3c93bc193c64cdf83c20d0153ba610c33b4690983b2979c93a8360a93a5fe96c39f6c01639ec3b1939a9a7d138fa999338e9183e37d46aa737bceb533768840d366e8f0b3654389035c052ef352477ff33dafdaf3390758a3382896a3263b5ae3258d19e3210cea331cc475731a0db7b
  | 6, 3 => 0x669afc6b6669e68765f061e665a374976563dc60651733e864b8118463e020fa63df0dfe63cbbdfb63b98000639cb825638343c263707171631b51b56302c51862deead662c7845f6281e97162202faa5ff8b41f5ece10d95e46ce055d422ab75d38241f5c3066845c22f7545aa64a0f5a53aea45a26ddeb59e99c5a59a9437e58b83f6f588528955827cc0657cff5ed57b01fa457709b8857448e5e56e4de6b56d4670556ce1d71565afb7455b018645551e89054c726885407bdbc5374022d52ecb06952cf823952650cb5521be0d550eb125e50ca8c7f4ffb78144f216bec4ea2f64d4e49d4984e34f0134e0a2a244dc4362f4cfd592e4c8cb81e4c864e29
  | 6, 4 => 0x8e35a4a48db8d3fc8bf95a868bafe5e98a93e1f18a5432028a2dec72893281be8849b7728758dc41873e410b871c756285145ebd84297bdb8370550e83664bec833c4a278327eda982e4261c82231c65817fb5437fefcb617ed701fd7dbc2d567d655b367d29ea417d1292ad7cabe7487c6556927c4070557b5d404f7ac07f667aaa47c37a5f232d7a20d5af79c1e7957935bc9678b03b72787f975675a9d9fc74e55b4574be0c8b7437947173a3b450736fdf46720495bc71cebe7f707582816f607df96f47a2846f12e87a6d9b19d56d748cfb6d66dab26d5e42ac6b8290cf6b11c3136afb59d16aef1b206ad8e0126acb080a6aa45dea6862817b68341e44
  | 6, 5 => 0xd1152119cfd5acadcd7dcb7ccd482f02cd02971bcc13d03ecbba152acb1bcb70cb0a352cc891a4d7c7e9c003c4b4de34c2f36d65c200c490c0f93c3dbfeed568bf4cf4b0bdf831a5bdc84688bca36fbfba8c8240b9b8cee6b900bd77b78e68a5b6fc6bdbb381a6b7b2d1d17db1f10103b125dea2afde54c2aef490cfacd77e5eac818637ac7484a0ab8c08daab235d66ab031aedaa18ccd6a91a1271a744adaaa72bc217a57cd773a115057da0974955a02c03559f0d2a3d9e141ec29e1108659d11272a9ca1d9379bf4c57c9b02a3d99a9530939a670bee96ce6721966da26b963c3b0d957845c0947e25d293dd395f93138e66926f0c1492515ab58f77f135
  | 6, 6 => 0xff9fe223fe538be0fba7887af9bb8705f7772f79f5e81042f5c1e1c3f09bd9caf0733668ef3d883aed1d9e4eec8f255ceb6a1727eaebfaeeeab77fe5e8823b44e3ab6a7ee11c22ffdeb9fd3cde1aa6feddf5ef75da8a1da6da2eb54fd873e047d81c3ba3d74611ecd6d5f40cd4bbda57d447317ad2aa13dfd1db4863d1979075
  | 7, 0 => 0x404c4ee03e927ee03d842e403cdb3bd03c8270d03b4adfc03a6faf3039c5ba703914cd00389a6e6036c36c703669189035d9ff5035bcd9e0333514c032af73b031ea60d03127fde0302f7d002d4a02002d15a9002bf277702beaa2f02bbb80802bad8520298fa15027cf6d4025f20f80258318a0242cc23021d153e02101464020fc632020f8cf401e7dd6a01e080c801b56e5501b2d6af01a0c78e019c2fcb01826939016688de0152d4f5011f7711011d734301179dfa0113d09e0110de3900f778c700e93db500de614900d38e6d00cc108300c4bf4d00b345ad00b1469e00ab8968009eebee0092989e007a2d7a005ec30200341e4200232fca001a5174
  | 7, 1 => 0x885d2af088227cb0881a7540862c51b0851ba360849e77f08455aff084555190844a8e60839dd590835339407f72f9b07dbd64907d9eea907bc5de6078890ec077bc3f6075e39ec075a8e8f074baecf074a36db073bd4b70733d60a07123cf906fc50bf06d1bb8e06af7e9106adf2c2069dfb94068de4e1068bdb32068ba467067323c606464200063f2a7106379493062751b70618c06d0605c2eb05d7580305ca8db805aa141a05843c58055448a8055011ad0540c17e0536767f051ae2ba051a47cd04ec71b504d9a7cf04d594b904b4461b04a3b6ad046dbf39046b8b99045b3910045afc0004507e810443f4ad043bae9c0430ad220416f18d040a0718
  | 7, 2 => 0xc0a33220c02c6d90bf7e1d20bf1d0510bc5b1920bc548440bb679620baeff2d0b95401d0b881d560b69e5820b5cd2f80b50a4b50b4c88ab0b30d15f0b1e17670afe8b7b0af7a98c0af5805d0af1235c0aee5e8c0addadf80adbfa780ad80f810acd43f10aca2ae90ac31f030aa8d89f0aa71d420aa044f90a9eeb910a879e9a0a873ca00a85270a0a801f020a6e90480a5d7ac20a51cb300a44f7c70a2b6deb0a08f99609df96f909de831f09cd447d099de10009923aa50987a686097a5a2c0979b9c309669d5009616aad095bea25095602880935a1c90910350d090ca4c40904ba7708e091f008d70c9c08c7d49308c2bdde08b653e9089fd9b4089aac3a
  | 7, 3 => 0x10516a1410285f1f102387df10238590101061c20fea639c0fda62450fd4c20b0fc190ed0fb7a5f30fb4d7900fae9f260fa89a630f5dc6490f5d74390f597fd30f3e57700f223a970f1875da0f0da6cb0ef96b1e0ef476040eecb85a0ec1fb020eae93600e999dfd0e7502c40e744be10e686caf0e5e6bf60e55ba930e48d0fe0e47f3580e26a0940e108ead0e0613e70e03822b0dcd6dce0dcb321b0dc8cb180daf32000dab6f7a0da7baf50da673fd0d9b85550d7b05e20d6a8c160d345a640d1c67af0cfd98db0cfbebec0ce058230cdbaf320cceeee50cb55a090cafd1230ca75c270ca3680f0c9735b20c872c600c7f21db0c7e74700c2924e70c1139b3
  | 7, 4 => 0x14853ddb14810a5c147e5a23145468ef144e95611431d049140f8f0f1401c13c14017c4513eb1ba213e964e313af2a19138af725137b12c61372cc3f1365d1831348eb471344c1c2133d22121322a14013165e291315fa081313b6541309f84e12f0999212eeb53c12ed546412c15f1d12ab8a2a1294fbe91274ad92123f9757123b3b991238e16c1225beaa121545c61208976911f676f211f5b44011f5a4a611dd088d11ba142c11aa797a118db2fb1186dafa11851af5117d9d401169304a1166006511508f7611448ad51140f4c4110cf50410cf79b510b7944510b5868c10b0667c109c2b5e1094954b108f57851079e67810728bcc105f47a4105231a8
  | 7, 5 => 0x18c3fe3f189b511818984482189718731884a51d1879c219187159b6186538db184b618418432f42182fe54218298226181d117c1814e4f417ee2a0f17e87e4417d77cdc17ab32bc1789c9431785e28f17812b7f17783c411762b9af175ce7f517538c7417514148174ea8bb17498ac6173e6d021727db2d172650c51725a9ad16f5cfee16e9554616d8446416bd62bd16b1fab316a6bbfa167b9ca316774c821670cf4e16632931164e80b4164d1e51164895b5162576bc15f1694115ebea6a15e57bed15e43abc15d7517915a0d804158a62ff1574a7ef1544f9e91525a3bc151966b914fc798b14e52f9814e2fcae14d892e314c3f26314aa3002149228a5
  | 7, 6 => 0x1e74a8ee1e7338171e59f2fd1e4ed02f1e2b81f81e297a851e1c2bfa1debe28f1dd634a01dd4d38b1dd322811db57d5e1d9bdb111d3c32661d2730ab1d19fa711d115ff81ce185ee1ce097c51c919ade1c6bea831c53443f1c3b59c21c29aea61c27170f1c00901a1be89c821be4d69a1be365941bd6ec171bb5c5531badd4451b8030d91b2c9b571b1161331ae52c4f1ae390591ad4b5c21aba71821a8dd73e1a8dbaae1a87a70a1a60235b1a34a9fa1a2aa12b1a2879021a27939b1a1236271a040bb319d90f5919d6158a19bc685719bc4a4119ad28b71959627b19476de719234de3190da060190bd6af19048e3018f654ba18eb304b18e7cb0e18cd32eb
  | 7, 7 => 0x22bf424022b1cab4226d7d8d2264cc10225d6d84225386ec2252221422478b582219c8b3220fd39f21fa915921af4b5d21a2dbd2217aa7a62178efa0215591c5214fd2952147ce67212c6ee421168d9e20f437f420eda15920ea64b320e9bdc020e71f5020e49d4220d772dc20bfbee420b9485a20ad4b1420a3efff2096e542205fb82a205c55b820572024205668e02048dbac2036e8452021d2ea20110a3c200fa4e1200a3f651fdd27391fd72c891fc70ef11fb62a671fb40a401fa444491f9745281f8967c11f410df51f3211f11f2e66891f0570181ef36e101eebd86e1eeb40381edcf7f31eda787e1ed5cb7e1ec8f0451eb7c6a61eb4e75d1e75b3d6
  | 7, 8 => 0x272c32d72721cb322719332c271762ad270ff1e32705d03b26e0d29326d6009026c347d626ad020726a4e7a9269fbce526990734268f8c1f267bbc3126588492264d9ef0263d89e82633b312262fe26b262a60322624ac2025fc59e425ec052325d578f925cf1db525c7d51d25c0db7c25906317255c36f9255afdcf25481d4c2545ce992536382b2521511f251e9084251bebd5250fe317250963ff24f6519724eb32d924e44c5424b3d22024a82243249ea49f2491363f24895989246252792455c7e0243c7821241cd5ea23e0bb84239c4cc8238ba3792388999323715b58235bb69123583f62235026f2233c44a2231b8bc5231892a82307bf3222e61a41
  | 7, 9 => 0x2b5640c62b34244c2b27d3802aeb7d4e2ae292902ab6ba562a964ffe2a916ef02a7ea50f2a571a6c2a4bca8a2a3ac47a2a2e9bde2a2282252a0783822a03ea6129fa889329f9378229db927429d7a80929b4fbcb29aae61429a64a152996f437299036ec294b592d293ed60829306c52292d0a10292b20da29185f3c2912af8d2910e1de28ec0f2c28e08c5a28d3732928c009ae28a3b2cb288e3f152858b42728548799284889dd284791a42833782028166d1d2815015727fcfeab27f2388827dfa58f27d82a5a27d3105927cba3b427c4d6e327a1c9cb278a98822780acf3277c8607277c3a41277bbb9c27795fbf275daa272750c8a3274e1161273512df
  | 7, 10 => 0x30056fd62ff8c49f2fdd69622fb8e6dc2fa73c4f2f5b1e962f3d7c732f3c3c122f352ba92f2416f22eff9d632ee6632b2ee50d122ed020992ecd638a2ebaba3a2ea2d93e2ea1b8972ea06a802e9d66dd2e9780692e9700a32e7007b12e142d542e09faec2e02babb2df175072de9fe032dde56492dd8b74f2dd6cdb12dd665f62dc3f2512da107c42d9884f02d742d402d6d59d32d5fbae22d2281f72d0dfb732ce7ae9b2cd044172cbc153c2c9d16b22c97379c2c8a7e982c7dcfad2c65fc952c5a37a32c50f7382c4e73d52c094f5e2bfe83962bd32d322bc7e4bb2bc220c82bc1e42d2bb60f652bb589222b9f01142b70af232b60075f2b5fe8d82b5e2f73
  | 7, 11 => 0x34b625d034a790013479248b347272a93467032e34442b28343f631e343688fe3428518934158cbc3415508233f2621c33d67bf633d5b05a33d4db3a33c78a3033b7ad2233934ac6336a75d53352c75533434f5333425447333c06c03332b06733316ab7332f7af8332a186132fb98d232d5837f32c7292332bc1e1b32a15196328d1cb6328b5c9732439e7331ea0dee31e58e6831cd273031b892ed31a714dd31a29dca31a0db7b31930b033192220f31898a09318770e73180aa8e31695b37314b2335313eb1a930fd9efa30bce7bd30bbfefc30b3667a30af9fc530749fb330570fee3053c690304dfaa9304b9a5f304900b2303940f8301f30ea301a7224
  | 7, 12 => 0x399986b339443e61393ba65b3939be7b3921503339120f7438fbe38c38e0a06938dffd0d38d26c8a38d1c397389acd5a389858d8388dcca5386776063851c93f3846ca63383bc420382b445c37fc0b4137fb465c37cd761337c5bd3a37b85da0379abb0e375c3532373a935837384d793716f23a3707655c36f0718836e4691236db479a36c5518e36b70fe636a8dcda369145053690e9b4368d485f3670ee2e3661585a3655a4f1362ff38e361a3a583610ad12360c14e035fd5d1135e4c03a35d7d60235b9f1f435b5349f35a8a2f6358f67c6357915bc357464ab35708daf354c2e663547bee2352477ff351e1bb4350c99a434fae22834f8637034e75b9e
  | 7, 13 => 0x3e8cee533e86dc7f3e5bd9fa3e3940c33e1f41683e09105e3e039f0d3dfed6593dfb27bb3ddfa2aa3dd8c6a23dcc2ecb3db72de63daf3eaf3d8cbf693d89b98b3d5d7d3c3d5c11793d032aab3cf2538a3cc7658f3cbae4283c98cc443c6476783c5a9c083c5826fe3c40272c3c38f9a83c31f1aa3c1e35183bf737da3beaabc83be2ef663be1dea53bd5ffea3bce5c4f3bbb62063ba77fd43b686d153b5ade583b3829203b1b36393b15cef03b112cd33b03a6be3b02652a3affc30e3ae3513d3ae14be13ad5dd0f3aa1b0f13a9ab39b3a66640f3a4042773a2974f63a1ed1f23a0bd1803a02e38d39f1418739ecd8d539e052a239d9d41139d458d339a3d058
  | 7, 14 => 0x431ada4b42fdb7f242f6faa242ee3b0a42e3220142d880c142d0c65a429baed9426e9b4c42390775422a361942060b3c41f8e90541f02ca341e1be9741d1f78e41c3a74141c0898641a1242d41557511413611394130c9d44129016f4128327a411da3b74112dc8441124111410c2d6d410243b040f3274a40ec63bb40e9e11440e79e6240c5d39040c42bc640b3acb9408d48c04084e13840845188407c1e89406c83d7405d4fb54026270e3ff940e03fe984f93fdd622a3fd24b983fccfe753fcabb193fbbe1893faddd0a3f8dea583f861ded3f3edb3e3f3bf0d53f1d22013f19fb023f183be33f0fd2ab3edf58063ed9f56b3e96e5213e9009083e8de437
  | 7, 15 => 0x487660ff48741a11486ff64d4867caa1485eb4aa485a94bb484c48e847fbcee447de057347cea3b247ab52bb47a803644799fe2d475b8961475169974723a4cd471fe94d46bd7c4d46b914f5468c38e34681b09c467aab8946700ec9465e312f463f1851463eb32c463b6e934605622b45ef716d45e172a345d425d145c5e53b4581a559457303a1455fd737455d840e45573f314546a569453f3d3e452a1e5d45234fca450e6f8444f9938144e4c03c44d4186644bd89054499e0444483b6c844809b4a446e4737444ed271444d69bf443496bf43e1ced543de00ab43c42a2743917902438f98524385cc6a43850014437a1234435d496a434ae3894342faa4
  | 7, 16 => 0x4e33ffa04e3157d54e0baec04e02c3b34df6cd454df4ceab4df42bd24df0cf7e4dd570394dd24d1e4d8c2b664d6eb7ae4d6167d34d5fe9664d3faec24d29cfda4d1e16e64cfdd7984ce0a0494cdfc49c4cbedb8c4c98e63c4c8304bd4c54d2be4c25b9ba4c1560674bba6bb84bb2494f4bb00a364b7b5ffd4b505f074b232b024b009db04afc619c4adcc9e94ad9a8eb4ac7ddd04aaf1ed44a940bd14a4db7214a49048c4a459a1e4a44f6704a19660649df593e49cb776749b3d4d649aa65d44999937d49945e43497feda74960ff5b495edbab494428054937cd8749359a76493422db491ee05749119b1e48fd859148f203f048ed105b48bc18b348b4e29c
  | 7, 17 => 0x5421fc6e541fcde8541af3ee53fc5c0253c2227b53a96e5f5396ee69538808a95386749d5375911853687d645326bada52e6743352dc31de52cc145552c344ae529814435293eaa6528f808e528789385264cd59525e120f522c4e0152296d1f521f4091521be0d551f3511c51ed029751d57b1a51d2729e51bc40eb518e220d5182a402517c8eb25171f00351583670511f9404511bf900510979bc50a387215090ab1b5089e00d508656c95082696e507174b3505b740b505ab787505273f44ffb8a1e4fb4f2b54f759f684f6429034f6156794f54ae804ef444e24ee628864ec075dd4ebf294e4eb0d1634e9e10524e8f13034e80cf9a4e6f9f4d4e3e054c
  | 7, 18 => 0x5941a0cd5937216559074cd858f15d9058e374c758dee47958b98b1858b5df2558a48dba585be414585ae0a9582fccb258064c0357f6798d57df06a457c1640457af2b7d57ab28535799358c575cb410575291f4572685d15718964f56f5142f56e76e5156cf85cc56c489d75698e55c568f65af567145a0566ab5c356653935563d47fd5602355455f1417555c482ea5594c3b55590a37c558f552a5585f4715561517355279755551c86de55179b4554fa724954ec6a8f54dd073154d8b6d254d1b31554c564cc54bccf0254a982a854a53a09549af0bf548dcbdb548d78cd54876a9a547fd2635471a31a544a1e13543737fa542e3754542abba754288f31
  | 7, 19 => 0x60658b226044be6e6034c266602980865f754b025f71aa225f70d72b5f40ec545f3516eb5f29517a5f2463485f10e49f5efa8f655ee8150d5ebc944c5ea0d3125e6133595e456aad5df414365de1fef35db824945d91c2e05d8d88d95d7df7975d6cb9085d63db9f5d5888435d3def2f5d1701aa5d1424495d0b8c435ccfec2f5cb9f35c5ca860015c9207f85c6906d85c5685775c31f52c5c1448a15bfff9e15bf676135bc0791a5bb795ca5bb277b75ba64b865b9baf7d5b99bfbe5b96d0e35b82ba565b81a0f85b4339b45b19aa105b0b965c5ae7e55e5ac70a6c5abe72665ab752885aac19975a9777725a7ed2885a1dfbaf59fd04d459e62d8259a495c4
  | 7, 20 => 0x66372866660f821a66085a336605d54065f1134265c3414c658bfbee658abe78657a1de06564654e654dfa786547029a6543d4ad6519a93564fd563564f8e07a64e6a23064617ca0645f188d64270f8563f566d563af62fd63862850637b7199636f27f5636deb84636d4a06634b9604632239b4630ed79e62f103e662d9978162cb6ec3628cde7662894dd16287bbc86237933c62231e9a61c75d4c61c75a8161a9c79c6197983361971343617c0ceb6156a1de6151ff54614a4f2c613cc3ad613982bf612e7ffa6105122060fc7bf360d99f9b60d7172e60a473b360a38f91609c40ea609b2adf60913864608762e760828c1c607d6f6a6068ee2e60660200
  | 7, 21 => 0x6cd7f32b6cb474c66cab74a66c5c1e9c6c59726f6c5377976c312d8e6c2c53cc6c0a0ff76bed4adf6bbf2d5f6bb5284f6b5d42b46b54701e6b49ae7b6b3b0b206b3590346b315bec6b13e66e6b0a48ea6b02623d6aeca8886aec93f86ad8e0126a90b8c86a0397d869d02ed1698cf8b469744c0b6973073669708ee76967cd5d69371e0d68feff1b68d3444d68cea1a168b7906c68906bd4687a96c1687a5d5768630f916862817b685616e068487f98681c33a8681263f067d081f767cac4f167caa05767b42e6167b1441f678099df6772606967443a31672ce5d867134ee866ed5e0b66d29b8966bb3e46669ade20668dcc14665fa65266446f9d663f8503
  | 7, 22 => 0x72d4494a72c602c072c04a3872a32cbf7268fce17260087372420ada7200688971e70f9571d65f9171bae99b71b21b7c719d73f2719797747156330171536bb071468c61713f63e6711e9582711e73cf7102174470fc661870ef00b570da3b1370d935a070c2b15b70915251708f5a07708e38fc707ce07f7051acd47034330a7015e2976fae96e06fa66c016f8de9936f7bf2776f7bcd636f739b896f691c736f6670626f4b17e86f44d2656f1f82ce6eeb66f16eda689e6ec994da6ec98f7d6e720d3d6e6472646e40bd866e3a53086e28eebf6e0391e26df513e36deef8e06ddb3d356dd507386dd3ae4f6d8e61326d7558136d5c40f86d53cc096d056457
  | 7, 23 => 0x79967e7d79712931796eafdc795078827929edd2791cac2679064d507902ac8379021c2d78bd3ae878a2cdba789891cd785f86fa7850af427848f5607839d28c781d3fdf77f411ab77e3b68e77d72bb877d074d87795d2f3777d0d3476dd122b76cf4f01769b9c9b767ee1437669d88d7640edbf76295f2775f4bc1575efdf1675b6637475b3684275ab2cb375582499754ae50f752dfda47511e94075099f477500338474f092ef74e94c1174d5f24974d0948a74be613274a807d1747f097e747c8f647461335d744db3c37423f5087400d19373dfdad873a41718737b06fd73546a1b734ffd79734079ed7315b4757315a07a730ce5c873044c9072f4bc0e
  | 7, 24 => 0x808eedbf807e4b4880697ac680116c0f800a923c7ffc3b297ffa7a697fd4b1b27fbfb8df7f95ca4a7f820b2e7f70f21e7f4457d27f3d38ba7f3341477efc88f07efbe5947ed34c7b7ec57cf17ebf26117eb0e9747e8495b77e7bcec87e6539b47e14f8d07e06703b7dff087b7de427f97dbc2d567d6a9eca7d56a80c7d4e3ecd7d44d7647d41ded37d28d6c97d1292ad7cf10cff7cbbadb07c7f19987c6727787c6556927c612efa7c37bfc07c34e66d7c1837827bdfd71b7bbb2e937b886e007b18ab657b0214637b0007fb7aff96877afb7c6c7ae80e2a7ac57ed87a81e1907a6013af7a5d3b0b7a5184f47a412b887a3bf84679d8406c79ce9be6799c06be
  | 7, 25 => 0x87e09e0787cb0a2987c73ba887654edf8758dc418731928b872be2c686f7b6a886ede72a86c1a93986aabcaa869759928689faf3867ba6d0865be3a186445230862ede0385fe025a85d8e69b85b0e42d85afa58a85a5ad5e85a4951185a162b085965b9b858d4a758586ec2f856c0a8685412740853e8f9e853d22c1852b3d3085256cb784dfc9f184abb93a84a2c5068431404e840f788983e135fe83d683fe83b9bee6839d2b43839c88348395b5ac835fb1ce83413ffe8311bb3282e34e1682cfddd782c8a9f182a79e028241613482332a7581e604b281cf562781a55740819626f2817d9343810f011980eb6c0980d9fe0180a550e2809785c5808f2873
  | 7, 26 => 0x8ea245e28e9dc48e8e3587008e0db95d8dfc7e748dda25f98db5512d8db5072a8d9b0eae8d98dec38d8a6b948d39e5fc8d0c2c2d8cf3ab0f8ccd02cd8cc22aa28c81e2f18c647fff8c5b9f248c5712708c495a648c315df88c2d04e58c282b578c21acef8c0869208b7bbfbe8b7327b88b537c738b40623d8b31c9258b2ae8978b232f738a9947c18a8847bb8a85e00a8a81fa298a5a732f8a5432028a507f468a376db58a1455858a13327c8a0e7ee189eb87b989a0e89b897b45ab8969d7a389673ccb8957ef5a89565d628954be748941d00f893faf3c893396998922ea2488f0d9e788d7fbf688d61099889c94a08852d923880d714b88047b4d87fc967e
  | 7, 27 => 0x9791b8ec9768d0559765b5639758073b9728c2d896f6f91d96dc520396d540fa96cc1c6b968835f2966e5c7b965293e19645b180961930219601d6a195fcf57f95c7b1a995b5ebd895ad85619593bd8d958d3d09954416e2951b8b3294da250c94cc92f994aa17f7944d5a599448cecb93c9e49693a96455938093ca9358cda4932a331292fc089e92f1942e92e6346692d7faf092ca185492a6072f92660d19925ac4ac9241a241922a5784921a913391cbf2bd91b937d0917bc31b9127a692911e58c3911c863791178e6990d9b65d90cf43fa90967db19071aaeb9037e1ea90378cd19034e51d901fce558fbb92a68f9fcb448f77aa1f8f74b1fb8f2328ee
  | 7, 28 => 0xa0da5aeda0c8021ea0b88b27a09b06dca07d9344a05d7113a04d2ea3a04bfc469f774d219f48105c9f2fb25a9f2e00509f20d8789efcdfac9ef856cd9ed5739f9ed41d539ed10ad89e8f0f809e5677459e30f2029e2eee1e9e2909c39dff72219def84919dc061ea9dba478d9d55f7519d4fa00b9d39f1999d3761139cfd31fb9ce94e449c8bd0ed9c8558219c6669719c5763aa9c301c279bbe73269baa95549b9d7c3a9b8f3ad89b5740779b50f2079b437fdc9b386f659ad9ed959acc0ae99aca6a309ab73be99a2e88599a0233e499c27273993e8d109901848d98fb971798fb55ae98a48de0982fa4e698086a2f97ea95579798dcc0979877399792d46a
  | 7, 29 => 0xaa0dd830a9f655cfa9d9aa0ea9b29714a96fa183a90956eda8ec3f60a8eaad52a8b209aea8866397a85a4709a82a43efa7db36e4a7d0f710a7a09c95a78ccd45a78334f9a77bea8ca736bed3a6cab89aa6a74b96a699eb9ba69957f1a64a212fa649dac7a62dd2dda605bee4a5f9a6bfa5f7a335a5f2767ea5e4aad1a5b968f0a57cd773a577a744a54d3b0fa51dd86ca51dc122a517de80a516824aa4e73d4ca4b57424a47b9945a415f54ea3e59097a3e151f7a3bcb555a3724fa8a369c737a33ef966a33de18ea32c78aca2a868a0a27b71dea2284c19a1c613cda194381aa17b0f91a167b4eba155fc49a14d24f2a0fb35bca0fb284ea0e2f2f3a0dc62ba
  | 7, 30 => 0xb40f1b8eb3c07796b39f9bd6b36df24db3408f66b2f024d0b2d3dd7cb2510211b2434c9fb2261a1ab1fdc1d3b1f10103b1e5f0efb1418643b12551f5b1038972b0eb8f5fb0e45f1eb0dbd112b0bc8d3cb07b3253b077b611b06ec013b05a0ac4aff810b7aff2aa1bafd75c08afa2bf56af6bd7a6af5a923caf587d90af37b5bbaeef5f49aee2f68faed6d24dae935fd8ae38b0eaae231009adf7eaeaadf78f3badacbb47ad831500ad472420ace666a8ace5e1deacd074c4acbdedd1acb075e2ac80e19eac7e8256ac784998ac68b251ac4e05e3ac41fb49ac05d0a0ac058458abbba034ab79b9f2ab19258aaa7442c6aa6935c1aa498532aa1a357baa1a2f88
  | 7, 31 => 0xc12d72bbc0b8f277c082130dc0801a1bc073ff1ac067e5d3c052b686bff5d2e9bf48aac9bf23ff28befa8ac4bee2e226be918476be8e6a7dbe800f14be17ca27bdf5ef6abdedbd98bd804e92bd0b1536bd027d30bcefaa73bc65ca58bc60974fbc553187bc375c8abc2364c4bc1e8d1ebc0ed958bbb15464bb5c35dbbb4bf364ba830367ba7ef476ba74c9f1ba6deac5ba5ae992ba194a24b9c9a05fb92610a7b917d08eb901198ab8831a24b88283bdb7e8f329b6e8cd53b6adcc7fb6ad3ad8b6897c94b677de89b6694f07b62c6561b5ff72c3b5d1dc8fb59386f9b58f8410b580b9d0b54c2f3ab538bcb6b5374793b51d955db4cec4c5b4c5e3eab4b48984
  | 7, 32 => 0xccf263ccccd48b4dcc055c81cbcac2d1cbc60c31cbc07d98cb825f98cb7086ebcb5b9856cb59ce73cb3d3442caa80be2ca8c3f31ca88cfa9ca4a93dfca24bd42c9b87e6ec99cd68fc9874e21c965f962c9657a82c927a71fc8e7d80ac8dc7c88c89ba58ec87a0f69c8695d80c83978e0c82d31e3c7e4c7b7c7d58360c7480a1cc6c206e3c6b3e8b5c67b4d2bc62e748cc5bb8095c5a26260c596c520c5826d88c56088afc518db47c4fe6a90c4c91a05c4b0a265c49eb2fac49cbb83c49a00fcc444b1abc43134a5c3ecc25fc3885ea8c33a6a38c315e537c2913e29c283453dc26c78aac268d9eac22cb739c227f392c209d88ec1dab5f3c1d04c6dc17fef8c
  | 7, 33 => 0xda0d5cceda05e62fd9d01c5dd9ce0f73d9cdc0a5d9c54cdcd98f96bbd91c406dd8c73d34d8840ad0d873e047d841a0ced814afadd80cdc4ad7adb87ad793f5c4d720f6f2d70e5950d6d82dc5d6c75f7dd6c141add630d475d60d6302d5db65ebd5d4a9e8d57e27d1d5192179d4430900d43b7d73d400608dd3f64da0d3e049e2d39a30c1d30339d4d2f78d71d2609a95d20b08a9d2094891d2013166d1b7a653d17d832cd0acab3cd0a5ce02d040a866d00ae15bcfdf2ec1cf5db896cf4fbb7ecf4d1956cf497608cf16dbc4cf044fc9cf043061cf02dc8ccf016031cec80e00ce2959d2cdf1c3f8cdca19bfcdbd9ad1cd625540cd58f3a7cd579cfdcd2bef0e
  | 7, 34 => 0xe7ea98a6e7caa357e7b2ef8fe7752a62e74179b6e6a609a8e687b4c3e63e4f1ce6328b4ee602a5fde5aca22ae50beaf9e50a3eaee4ff456ee4a4629fe466af8ae43d0831e42ea63ee42d6859e41b5aa8e36b8892e3693906e365c8e7e32f69c9e3264516e2f6c706e28bc423e23bbe82e232251ee1802bc5e17e72fae16eaffbe16d970ae16b4a0ae105e2abe0f7a935e0eb154ae08cf081e06792a5e0104df7df9e9a11df8b2068df177f9edeaa9d46de7f01c8dde2f0c7ddb04f4bdd5adb96dcce3deedc7bc5e7dc6f6bccdc4f9116dc455de5db9ecc9cdb34783ddb33f225daf81d48daf5c249daa8a8eddaa1fc04da9ae24bda87d5c6da64b752da4c822c
  | 7, 35 => 0xf9bb845df9586b22f9119bd1f83ff173f819aa5af8125a04f80e4aeef80a7535f804e21cf80358e1f78e2c79f7897856f6e5afc6f68cd995f5d7b922f5c1e1c3f5b273c8f50cc7bcf4f0723df4b58167f48f6582f479c2e1f42459f0f371e81cf32c2c32f2cf32d9f25c3bb2f23987b5f1f2d34ff09f6ffbefaea7f3efa057c3ef749003ef737f3fee1fb331edcf7893ed9bc49bed1c624eed191539ece987b6eca5b675ec91ef29ec60989bec4fcfcbec2feb81ebe9e93febe7c00bebbf436bebb13ea9eb7ed08ceb1b9dc5ea7ac361ea1adf1cea1acd6fe9fe899de9fe6699e987a9afe96793c2e962f9ade8f4b42be8da460fe81ed6a3e812b6f0e7f8a7d2
  | 7, 36 => 0xff65bcd2ff2df428fe882aaefe84e19ffd73afcbfc4a8ea8fbea22b5faa09ad9fa593347fa4e21fbfa488ef3fa22fb34
  | 8, 0 => 0x763cfa2075fa7be07332d7c0709cbf706d4a10706b5d23306a074e9068f62ed065335100617e63905e9753405e0a7e505bdf18305bdb6510577d0a3055fc3d705495f9e0540acdc053e39f6051399410511463204d9b09204d480e804cbdecd049e3ca7049d6dc8049046450454a6310414db5503eb217b03e47f3b033be0eb03397749032e794b032b33c2030ff8a002f66af402d2deaa02b61992028c0c570277a19402545a1202432c68023a61230238056b01b0605f01a337ca0189e0420156cd3a014df15e010ebc1c01045c7a00fb329900de6d8100cd92f600b899dd00b084d100a7c6ae007a2d7a006abfe40037ac0000130228001054b40002033f
  | 8, 1 => 0x12552850120851fd11d94f2711d1d88811cd3e7311a2a764118ff68a11448ad51101c41e10cf79b5107e85241024013e100581e10fb4d7900f3e57700f2134290ef2c3240eacb4e20e73140f0e417f3f0e4076d70e01e1400de931140daf32000d7fac5e0d77857f0d698a340d6516340d3be56b0d2c34290d08577a0cfa1c960cf4bbe50ce3a1940cceeee50c9921440c859f6e0c7c5c2c0bd00dad0b7b83700b65a85a0b64fd180b2a6ba20b1be5f90afc23a40af608e90af0fb1a0a6ce5cb09ebdb2b09b2d4370978f9190950012509497585092fa0fc09162607090ad98d08f7354708ef2cbd08b60375089539ba087a92bd083e2abb0836a7ac076a49b5
  | 8, 2 => 0x1afb66c31ad129241ac888a61a9fcc221a83070a1a754fef1a68275a1a67b98d1a5d18151a2beea61a0191af19f3583919f04e9219c6c4dc19853ff819678fbd19617c19195342a3193d86ec18fc9b9018d5444418b58a4318a2010e1884d966182206541814e4f417ded4c917d9827217419b0116e7228116e6f00316a6462f1621da381586a714158359ff15777e8b1567d7e4151966b914f566e314b9c6cf149a3047149687ca1462bca9145f7d2214556bda145468ef14504219143328651420dcfa141ef265141b836f1419cbc61412badf140be64413ea649a138ec9f91385e28b135b70b1132c00b9131c22af12db873b12d11c2712a84d06127c0d19
  | 8, 3 => 0x24188f442410105423c969c6237910ba237879ae235b4fbf2353ef8e2342f58f23372a76230adf9f22d0bd6922cc87d822ae0416228e34cd225ac53f2239d3432225c92321e7683221d7fc3b21cbe9842147529c20e1de6220d7c705209b60c6208ecb162083192e207c9eca20788fb42017e1021f995d341f6dcaa01f46ec6e1eeb40381ee4195c1eb12ddc1eae64c41e9935611e8d7e0b1e342a0d1e083b981e0782221dfa53131df4b1791dcbe20e1d90ce5d1d7eef7d1d7e0a4a1d625d581d2354dc1d068fc41cf90fc21cd92ebb1cd1a3d41c8006ca1c59441b1c1d05681c10c6ce1bcc21c51bbb5a841bba68451bb8f3dd1b8328391b4f4f561b2f5318
  | 8, 4 => 0x2fe0b9ca2fc44b4a2ee6632b2e9f1a022e7c70aa2d90117c2d61a0772d4211c82d21dd342d17b1c32cfe8baa2ce5cc8a2ca5f3622c91b97a2c7b3ab82c74526f2c536ffa2c2ea6ad2c2107d92bf899752bf09ce82bc7e4bb2b8df1b82b57d1a32b3a2f9d2b00ede02af4fe912af0b6222aedf6af2ac276502a6808182a15803629b7434b29b4e674299086d8298d9c39298bea712971b8042954703928ed15c028aa56f7284791a42813a7c1280a416127baf41327738537275e4f8b27500a6a2740825c271ff69f26090c9525eba58a25d63f4c25ca34cb25b927b0251dd746251bebd524f646f424eed12a24e2373224bd5bfd2471a8ce24407300242c3cd8
  | 8, 5 => 0x3a27b2b73a17dd9039f6b43839c9d50c3987be443976f1273960505639126c7e3906702438e7ba8e38e726bc38c5fb0b388dcca53878c85f384527ab383c673037d8cd5637a253e13797dc023763afe437526d9b3751041d372c3fc836eb919536b2381e367185c23612228835976d0c356630b2352e2a5c34f51ed134d0a83334ce7dfc34b0a7fc349c76be34924bbf34831c41347c5318345b5df933ff95e233f2621c33bda9ef338d7836335fc523334f4752333e00b93316b08e32f7e1ba32e1b0b032e1276332ceb8d4322c9c643211652731e3fe8931e092cf31b3a4e7317a79d331695f9d31608b22314ad6b631068c8b30fae6fb30c4797b30bbfefc
  | 8, 6 => 0x42bd074f429b4c3942868dda4279d60442296d1b41a420be4179ed884179bcf2416b837c4156acdf415575114112dc8441040b2841015d3940d8975140cc40d240b0974a4093c6ec408cc3d1405819524026270e40233f1b4003b0793ff3b1183fc26b603fbb860e3f6e3bb83f3bf0d53f1d96c23ee191483ed8eb393e9dade73e75c25d3e4fc0b33e41963f3e3f71853e3f48e83e0b1cca3daf50223d84f8733d70ba303d43d3a53d2225613cab3b713c3cbf563c184fef3c0c633c3bfdefc83bfafc1e3bdf20f43bd8e72a3bb6621b3b9177683b8ce6063b66303d3b38d1943b15cef03af1b8743acd28b63a944df23a8cdfbe3a50f01e3a4ebc2a3a2d2dad
  | 8, 7 => 0x4da8f4434d5ee8f14d1e16e64d10fdb54cd27fc54cc00ca64cbc5d704c98e63c4c8dec6b4c6f1d974c58ec8d4c58b0ad4bdba01e4bbe377f4b9c8d104b90ba874b505f074b185ace4af599194ab946bd4aad6eae4a8961ff4a7a18654a76d9e449fa797b49f9e12749e94c6949bfd68b495f937549555fd0493d5a9348e733bc48b8297248a9effc48a138c248938a1b485f14ef485649aa4827d8a54804d5fc47f3ac874798003a475c30d84726c7da465818dd462b12df462486874618a1c045c1b3754522009744e2351a44bd89054493f36c4418190b4404551e43df43f54399162f4396e01d4368387f435d025842e6806942e35aba42dbd62342d1e153
  | 8, 8 => 0x58bb519858b6f05458b5df255894d29f58808de4587d84c258243a84580f5fc2580dde4e57f537ae57edc10f57e926fa5760eeba5704611556ba4463563374075594c6a3555a8620555555085539458555265a0254d6727354b93f2354868b3e53fd039a53f405c653bb540453a4418f5392afef538572bb5379c69e5358d4d1533f63ac52ec2ba852df7c0652cf270752caad675289589652791923517b26a4516c829951465429513db7ef5111f170509dfff5509dbce650674371504dc2385022823a4faa22814f82f0914f82b7604f7777b04f655e0c4f3e2dc94f0a01ab4ee2bc574ebd91194eac42e24e94a4f84e8955164e5a13424e476e524de870a0
  | 8, 9 => 0x63c2292f63b6c33463adfcdd638bafba6373ede5636ca9f06351126d6332ef67631ce29262d8b2b462cdb435628916b8626d93cf626bced96264b51e624a9768624129996105122060a608e660a20104607c86716079009c602079f2601d7a365fab27c35fa4d81e5f9b69385f7d64a05f3bbf1d5ed172ca5e97f68d5e2a63615dfabd505dfa4c645dd164a65db203a85ce442d45c68973c5c40c0bc5c3ff5205c31bbaa5bfd8f8c5b9baf7d5b99bfbe5b96d0e35b7e9ad65b6696ce5b010d7c5ab618ce5a9be19e5a583a115a4fd32e5a4409815a376bf659ffe03c59fbe69559d5f68759b1ef3759a1cb1259868d98595b672e58dd22bd58ca6a1f58c4358d
  | 8, 10 => 0x6d6e766c6d5c6ae36d29fdc26cd88bfd6cad80d96c9eb5a46c981f476c6a5c636c4845716c078e116bddf6566bd1d05a6ba31fb96b8e49d56b57cced6b122f7b6ae8ba686ac4f2876abd067b6a8f7eed6a8dd1136a8d91556a6fc41c6a0cf10a69edbb7d69a055ff699b0e9a6998abfb6941c9a76926c826691c4c0168eca5f068a3ec48688bdf69678dbf0567624c8066ee3807666de3d36669df0d6656f2b56637286665c7801a65a7f1b46568cfe1655c985065266fab652528ee6502caa064c26bc464b99d7b649c3670648737326462b50a6462243864617ca06437c939643090c86425cba3641b0421641aecb66409dedf640845a563edbcfd63d4f627
  | 8, 11 => 0x7b901c807b8c35067b8a58867b7aea557b493b557aa6ecf27a9692c77a22df93797593ea793ff9c278fa598e78f424d378f09b8f78e924f978dbb97978bf78cd784884eb783cda6a77ffe71077ea4f6177a4126676d9ba57769b9c9b7669d88d7608015a75e033d175cbac99752b970374ec57d074985931748ffe80748a949b747fa52d7415e35273fb28e373dc2e1473a4171873971f03733dda067332229672903af67268cf16723fed657212fac572018d4271c8d40d71a5651771a2124d719fd7cf71892d89713dd40870f3e5f970de5ed77099da5470644b31705ab8816f8de9936f4ece2e6f1918b96f08fe476e868f186e0c18906e09454e6db0ea2f
  | 8, 12 => 0x888204a7884555a28811fef187acb2818795a579877f784a876698928764d42b871d45c086fb144f86ed76cd86e8295986e1b17486afaf73864bd7ce85f0f54b85cbfaf585af0ce385544cfb8514c833850c6a9c84fd79cf84cf08ca848ab93c847e8d6784677c8a8427055183e2842f83bfafce839a5b0b827d5e6182703ded826cb84981a8ce8d81a1662b817e227c80f77de880d39271805b32b88057685280494b6a7ff002437fab767c7f2ece9d7f2258ab7efbdaf17eeda17b7ed4fa897e5b863b7e584fb77e54807f7e174a9b7df999f07dec1d2a7dbb70a57d86cba47d7f986b7d56af557d51b0c97d0f7ecf7ceecddf7ce5377a7ca5bef37c03ef60
  | 8, 13 => 0x9810b0c798027751979b58a3972ac9ef96a5c512963df31596100360960fd34d95df9cd9956fbdb79525ea329517c59f950f3b3b94c3cbe194a2290593c2b97093b96263934af00d9322a3da930dde619309a8f892e66b1392dbf52d9299023c9276b204920856149205fc56918d9c9d91819691916943e1915b0a6b913dc06e91341b44911ec37f90d52f4490a871e59067db2a903509b78ffb37228f9acd408f8fdc3b8ed411f98e8c43ab8e5b58088dae19738da4a0398cc7c5708cb65e248c7af5e38c59be348c02962a8bdcf9e08b31208a8b232f738a83d4e18a3401928a319f478a225a3f8a02fe108a00cbd889848d26893a5f558912d88688abe5ba
  | 8, 14 => 0xa97efeaaa90f95a8a8ec3f60a8667fefa834aa9da8140e8aa7f74972a7ed4b39a7a4a166a7412e11a740fcbaa6b9760fa6aacc1fa670b501a63c6279a603838ba55cca38a55b51c5a532ab16a482445ca4517c53a36c5929a330d7a2a2a63d0ca25bdda7a227ae5ca219cce5a2197813a1b2aec7a1a112a1a1943298a0f68528a0d3306ca05d76a8a0120929a01080109ff8b91f9ff6874a9f19213d9e1dad089d73e40d9d43d7dc9d40370f9cfae44c9cd4a2cb9ccc07609ccb78239c8a990b9c4f5c8e9bd9afbe9bac81609b99ca9f9b9120009b8041769b42428999b818a89995af259982eaf0994f1a64994468d6993fb8ef990e1f169870660c984d4e83
  | 8, 15 => 0xbb60d124bb477f8abb2052a9bafdfe12bad22a6dbac284faba9b8db4ba949c4ab9e80642b9788e31b942eb94b90bd2f0b909d4f7b8f31f33b8777ed1b80a100ab7b85af0b7965830b711c482b68033b8b6032389b5b50a7ab5b01a52b565311eb5374793b4c15736b47e50d6b476c6dbb42bd361b3efe003b340995cb326933db2f024d0b1da5124b0f56c2bb08dea2eb06ee884b0354eefb02493b6affc86dbafbc3e86afaa56f6afaa3173af74ec45af2bedffaf1db489ae9922c9ae50bd08ae4c096dae219d89ae19ea50ad7f5a9bad4d1b5dad121dfeaccc3484acc67250ac4afbd7ac08488cabab84c4ab724194ab4651e4aab81ef7aa81dcbcaa595a22
  | 8, 16 => 0xcbdc946ecb35c262cae6eb23caad4a3acaa1a423ca30010ac9657a82c95bff45c9054ba2c8f2feb0c8e7d80ac8b6410cc8988117c888a0d0c7dbda26c7cc73b7c78b1d3ec6c56eabc669b6e7c5c03c17c4f615b3c4f0e310c4c66b10c4abe8d1c4776ec2c476d9c7c4285bd0c404dde1c3e7cb06c3dcf01bc3d7592cc3a2b42bc32b6756c29c82b9c2795133c26c78aac1f11431c099e9acc094bd65c03029d0c01a211ebffbfdb2bff50283bfe0fc02bfc24c01bfb33fd6bf90143abf5be81cbf100d5abeaff646be833bb1be7eb6ccbe17ca27bde8fa0cbdd4b347bd829587bd4469d2bd0f9ed7bc281fe3bc23e9e1bbe79520bba33fefbb9df91bbb7ddf0a
  | 8, 17 => 0xdfb3be4fdee2234fde69b789de2c994ede072aebdda5b298dd778287dd5649f5dcf776f5dc724c46dc6a7cd2dc6412d0dc09e09cdbd8b98fdbb64e08daad9165da905ee0da6a469cda41b0e6d9a671bad99765f8d98f96bbd93e8c61d90e440bd905b277d84e36bed841a0ced7da7904d7ccae9dd7852c68d76a8646d6ce7d0ed6bd07fdd6622fb0d63a1f08d6011ce1d521e9aad4b5409dd477408fd3e049e2d3a829acd3833d98d2b3c9f8d279f976d2781cf6d2609a95d1ab700dd154f218d103437ad0c31960d0b224b7d09d23cad00ae15bcffd0e34cf56b016cf511c5ecf3ad4e5cf043061cea57d58ce9ded2ece61e7fbce4d24e7ce234b17cd80bcb2
  | 8, 18 => 0xf4b962fbf4350797f410ce99f3e69ccbf3dacbb1f39e85fbf39b4322f3833b80f32e0685f2f683f7f2373414f1c76d4bf191ebe5f09f62d2f04f0c7defc77d4aef2c4ba9ef2b7e2feee6c193eeb4bfaceeb29575eea9ec6cee85de92ee85c37eedfdd747ed83200ded335ecbecdbf933ecd9301aecce3452ec6d350cebb2ee0feb773a4ceb1b118eea9e2ce3ea43cb30ea3a9133e9a79f97e91ee5f9e8f4b42be8da460fe8ac9d5be89cf02be8696b27e7b2ef8fe79cd046e7752a62e734dc04e72ff55ae6fbc93ce68af3d9e68949dbe4dc7b0ce478f815e45822c9e44c1f91e439958fe311e9b8e2e7efe7e2e760aae1f58345e1bce15be0c0605de0152f3a
  | 8, 19 => 0xfffe3a8aff53bb8dff10122afe49a1c1fe25f891fde86c97fd5bd256fc6aa553fc4a8ea8fc1f0c10fa2d26f0f9e7c7f2f99bd50cf927f70af922f2b5f880938cf79cef54f6efe800f65c08bef5c3386df5c1e1c3f57b8747f566aea4f55cf908f547d686
  | 9, 0 => 0xfd8c2e70f7c0f4dcf5c1e1c3f29a45d0e49264a9e0009cf6ddcf75e4d5e99f61c1fff3ebb1eed1eca1649e5495c6afa98c85317c8aab6e5f805f7c747be40b6477cfa2d2757b427b51f7e0ff4faac7223cdf8b9a3a4393ed31b3ba4b2e27fb172675dec520ead8521c0587e8154374e006716fb1
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xc6a8840f8d42081f1a841028010c103
  | 5, 0 => 0x2a2a8100d4085208a810a410004344240042082640c0203a4a184060043442f00629018010d107c420a407884148171882901800c4108c418a407502148200086081d250c20300218206003144280062084000c41080021a2120043442f1aa2102e150c203001882118d5108171082902e0105204001882118031480c000000500105107c81804060000002f10829028010d10bc818a4078841480c008688580084106c6a1040f50214822a042904000c510a002182078c41481b00829018010d1090021a2138831480c00000038010510ac2a184074c214823188290263105203002082100043441e984290463105203
  | 6, 0 => 0x10000000221284100000000030010820909420808004208200000007000000100041441c004208362145202000000100000002722421010000000b0020a2098841480e984290400000008000000120041442b1062901801051050020a20a002104100082883800c4108000000040021041800620840010510500000016003104200000004800000060020a20a0000002400000020010510a0018a214004104200082883800000050021a216000000180000004d40852080020a20a0000002000820840000000842908404c53108080000002414c5202c420a40e0041441400828810000000300000006000000240000002d3085208
  | 6, 1 => 0xa003104228a82901000841060000000b884148080062885001051050000000a00000010008608180000008000000040043441c0000002e31092000020a20a0031442b22a21010010510a000000040000001c0000003515052020018a214000000180086884e3484202c418a4060000000b1082901000000080020a2060000002c0000001e2105203a8aa04020043441c0086883800000080021a20a00000020000000400000003c69084040041440c006288500000005c420a40590324808008288562145202000000170d4308080000004414c52020000000e00000028004288400105103000000140041442aa0429046550c202
  | 6, 2 => 0xf45414808008688580000002001882100000001c00000028000000300000010000000140042082000000070020a206000000200000005000c510a649904040021041000860818010c1030018a214000000180082881000000070020a2098d4208000062084001051070020a206003104200082882800841040018a2140051440b2a8210100000008000000159543080400828828010c103a8aa04040000000a0a8210100000008002182074551080b1062901800c41080021a20f9401880a128410100000001a2a0a4040000002c0086882800000050000000e002104100000005e54c4202c420a40400314428000000280000007
  | 6, 3 => 0xc2a18406004344140062885000c4108000000120031440c006208400105104c428a4059053480800000050000000a002182075021482000828830000000900188210004144100062885640062020020a20a000000100000001621052020018821000420414008288380104108000000100043441c00828828000000b0000000a0000002c0082883800c510ac420a40e0000001c008688580084106000000160041440c0042083000000030020a2080000000400000020000000aa610a41000000024000000500000005002102060041440c008608180104108a6a984040041442b2a86101001051050020a2158831480c000000480145102
  | 6, 4 => 0xa0000002000000058010d10bcaa184020000002000000050000000b000000080000001a9aa6101000c4108ca00c405515408080000002c1504202002082100043040c006288500105106c420a4040031440c008208400000004c620a4060032040c0000004000000080000000f054108080086083640c5203002082100021041aa042904515052020021a20a003104230284100000000070020a2060041440800a28815408520886a184000041440c0082084000c4108000000100031042000000048000000b0020a20a000000200000004000000020018a214004344140000002000000040020a20a0000001c000000280000002
  | 6, 5 => 0x84a104040051440800000038010510a0010820c0041442800a28810000000900000016003144280000001800c510ac418a4060041441aa2a81010010d105c420a4060000002000828856210520300000010000000140000002800841040021a20e00000010008288500000008000000120021041800828838010d1090010820d5154080a8a8290100000004c800c404002104100000004000841040020a2060000002310a29010000000400108208003144280000002801451020021020a0000000800000026414d202001082080031042000000030010d10b000000120031042000000010000000a001902060032040c0000004d4085208
  | 6, 6 => 0x135154080400828856150c2030000000a0000001c0000000000000010021a2160041441c00868848010d1050000000e0043442c0082883d4550201a8aa040400000020000000280000008000000040000002c0000004000000080020a20c000000080000003e2105205000000140000001aa2a8100b14c4202
  | 7, 0 => 0x140000001b1a201000000000b0000000a0042041400000028000000400000011515208082c07100800000080000000c00420408000000280000009c800440000414408000000400000008002182018440480000000038008410200000014000000040000003800000080000001000000008000000380105106000242050d31080000000030000000ac2182400000000240000002e310920000000006000000161284100000000060018a2060000001c0000003800000030000000800000028006288500000004c421a402120188000000001c04c12000000000e00000020000000200000003000000050502880710a290100000005
  | 7, 1 => 0x100000000c0000000000000060020a2060000000e8a86100800000080020a20a00000010000000280000005a28244020000001c00000028000000600000014000000220240900000000060000000e0000002c0000002640852000000001412028800000000380000008000000118505880400000040000000300000008000000181c05101000000060000000a0000000c0082084000000040000000a0000001800000040000000b809824000000000e0280100000000030000c204000000140000004800000030000000a0000001f22a6100b14c420042908400000000202c05100800000060020a2140000001c000000180105107
  | 7, 2 => 0x160000000f0864900000000030010a210000000140000001800000060000000c004144140000005000000080000000a0000000c00000048000000ac218240000414418008088000000008000000140000002c00000040010510a000000060000001f0a8410080000005000000140000001590609006210520200000014000000183440900000000070b01c4020000002000000030000000480908400000000140000001b24c820000000004000000280000003000000048099040000000028000000480000009000000140004840a020710000016101c480c4010100880000000030000e1010000000e0000000c000000180085108
  | 7, 3 => 0x1014008000082882000000070000000a00000008000000000105104000000030d43080000000028000000900000010000000258a621000000000b0000000a0030440000000028000000a0020a206c1300800000000280105105c428a4020000002c348290100084106ca21a403453148080000001e10c1200809884000000001f2001100610c1200000000140000001322641000000000600000014000000200000005b20c1200000000139432480aa2a810080000004000000079153080602071000580a2020000000800000020000000380000008000000100000002800000010000000ac201440000000010000000400000000
  | 7, 4 => 0xe000000272060900000000030020a20e000000200000005631452010000000800000010000000400016102002a02040000001c000000480000008c080c4000000001000000008010510a0000000e0000000c000000200000008c2202400000000142c07101630022000020a2080000000d886090000000004c080c4000000001800000020000000b000000100000002b22601000000000884a1040000000010006408000000008809824000000002000000048000000a000000120000001000000028000e1000010a214000000229a82900e40c92008080c4000041440c00000040000000b0000000a00000020000000383806200
  | 7, 5 => 0x160a01880000000028000000800000012000000140000002800000030000001000000014000000580000008c21824000000001400000030000000400000012000000100000005640c1200000242020000000800000040000000b000000110c404800000000500000006000000120042040c000000500000005000000100000002400000024040a2000000001381210803188490051505202000000160041441f18429000000000800000010120188080000004800c41080028a2058c0088000082881d140a202c428a402c932080000820846150c2010000000a000000171a80100001511010000000800000010008288380000004
  | 7, 6 => 0x14000000131082900800000070000000a00000023204290005905201000000118851480400000046150c20286a184020031442800000020000000482a084000000001c2460900631452020000000a0000001b106290100000008000000140000001000000040010d109849824018d4008000000002d140e2020000000c0041440c00000058000000600000006000484098a031010000000a00000010000000202460900414c1200c081c400000000080000003801051020018a20612304800000000500000004609024014821080b10a290153505202c6a1040000000020000000400000008000000100041441702841000000000a
  | 7, 7 => 0xc4880400c932080000000046454c201000000080000002712031000580a201c21824000000001800090814040a20000000012000000171801100404842000000000e000000200000002000000040000000e000000240000001800000070000000e0004840000000040008510a000000100000002000000028000000b4090040000000017224010000000004000000080000002a1062901410c12000000000d954308040000003640852000000000600000024000000300000005000000174542480800000040000000300000011843048032220100411012000000000f900188080000005848c5202000000138141080000000028000000a
  | 7, 8 => 0xe0000002000000040000000a000000178c4248030884900000000070500c4040000002000000028010510300208204003144082c829010010c1030000000d0d4308040000002800000060020a20600000024240510000000006000000060000002f20011004040e2000020a21595210808000000180000008000000078910080308609000000000800000014120088000000003000000080010a2000000000c00828828014c10120880400000584072001100000000070020a21400000018000000480000007000000098c214800000000580105105429024000000002f0880900000000050000000704304800000000500105105
  | 7, 9 => 0x80000000c000000400000008000000078430480000000038014d1020001c2020031440e02609000000000800288204000000100000005e3480200c2202400000000140000005800000080000000f053048021284100000c510300000011854208080086081904402000029a20550314808008288180000001000000100000000c0000002c04c1200000000060000000c0000004000000050b01c402000000040000003c21012000000000c0000001602031000000000780a004000000000c0000004404062000000001189400800000000400105102000000080000000834809006150c20100000014000000200086081e4006202
  | 7, 10 => 0xa00000010006208400000008000000140000001c0000002515052020018a214000000100c011000000000500000000000000221a861016550c201808824000000002000000020000000ac2102400c9210808008208400000005808144018d42080000000020000000a0000000a0001840800000050000000400000002000000200086081800000030000000f885448080000005000000070000000e0e01880a8a05101000000030000000c0000001400a2881621052010000000c00000028000000541040200000000100000002c0000002634402000020a206000000170880900634842020000000800000014000000180000009
  | 7, 11 => 0x901c4018143080000000020000000800188210000000200000003640c1200000000060000001c0000005800000050020a20a00414428000000280000005000000114521480800000058000000800000002000000280082084000000080000000c0041441000000038000000a0000c205850588098a621000010510a0000000e0a0188070860900634402008098a400000000200000003838062010000000e0000001c006288100000008000000100000001c0009081324c820000000010000000140000002800c410800000006000000140086080e21452020000001000000014000000400105105000000100000002c00a888100000008
  | 7, 12 => 0x190206812008032240100000000080000000800000022020510041504202000000118d1008000000004000000060700c4020000001000000040000000b00000009013248000000002000000030000001000000020000b081644402000918a4040000001000a2881104402000000001745434804000000280006102c081c4000000001000050810000000bc60044000000002c0000005e21452020002c2040000001000000056140a202000000099431480400000040000000484a10400000000100000001e10c1200a8aa04020000001000000040000000b000000150120480000000028000000705004400c121480000000028580a201
  | 7, 13 => 0xc6a1040000000004000000100000005a8aa04020000001400000040000000bc48804000000000c0000001800c410803004400004104232264100000000070000000e000000200000004c0485200000000100041440c0000001800c5103c218240000414428000000400000009000000100000000c0082882801451020b20a4039541080800a80810000000a00000010000000130282100611012000002c2020a0188080000002001051030000000e0000001800090810000000a000000140000002f288690100006102000000100000000800620840010110000000014000000100000003414c120000000010000000100064081d4550202
  | 7, 14 => 0xc6900400004144131a8010010440200000000080000002b0880900000061020000000e0000002082201000000000200188210120388032062901610c1200c428a404120088000000002800000050000000c00414416a284100838062020000000a0000002000000030000000a00000014851008000000002800000060000000800000022028010021484200000000100031442800828810000000400192200000000200000004314c42000018a21400000020000000300000008000000118443480000050810590520100000010000000200000002e510d2010000000901018803024210000000008c2202400000000200000003000c4108
  | 7, 15 => 0xc080c4000000002000000040000000300000005454148080000004204802000018821000000014000000280000008a498a40400000028008408100105105000000080000001c0000003e250420064990400000000080000004000c4108c428a4020000002800000028001210280882400000000100000004d210520100000010000000218a6210100000005ca988404005144080000002d4548202c08244000000002800000028000000a000000060000000c0000001e344020084a104010100880322641000000000886a1840200000014008288182802200c22124000000000b20429000000000a000000080000001c0000003e10c1200
  | 7, 16 => 0x10000000180000002800000030000000e000000100000004a1484200001822000002840b10a290100000001a2a10403843048000000002800000080000000b9032480000820845154420200182200000000180000004434c42000028a2054504880708809000000000300000010003044000000002c1504200c6212401884348080000004000000070020220000430408000000180000007000000100004840a1a86100000000050000000c0000000c0000003000000080000001600000000000000500000005c21824000000001e026090000000008c8990400000000200082885000000050000001589100800000000380000001
  | 7, 17 => 0x188211844048000062084000000050018a2140000000c000000500000006a8aa04020000000c00000050000000500000016000000140000004000000080000001600000018000000300105106c2202400004144180000004068c52020000000a00000014000000280085108002022000000001c0000001c2105201000000060000002b18011006050c2000000001000000018000b080e21052010000000d4501880a0242900028062010020a2060031440c00a8081001051020000000d054108031a20100611012000020a215814208030860900000000050000000e000000118a62100000000030000001016028808000000280000004
  | 7, 18 => 0xc4202400000000180062084000000060000001188514808000000400000005001882100000000c0000004000851080000000c0000000c00000038000000aa6a9840212018800000000380000004608044000041441400000030000000a00024203813108000082882800000090700c40391320802a0a29008000000400000016003044028a84101000000080000000f8d4008020264900000000030000000e0000000400a28810000000b001882110132480000000038000000b0000000a1a204800000000400085102a2824404c13008002c07101000000090000000e00000010000000180000007050044000043040800000010000000b
  | 7, 19 => 0x100a0188000082882e3002200c428a4020000002c0000005800000080000000c000000261a8610000000007a828a4040000000c00000038480e20000000010000000200064081800000060901440000000017200310100000007000000080031440f086490061002200000000108120080322401000000000362182400852108000000005000000080000000c000000140082885000000070000000e0000000c00000020010510500208210000000140000002000000060000000e00000000000000200000006000000154d41480800000040000000800000010005144081c031000000000b8420a40595430807086090000145102
  | 7, 20 => 0x7843048000000002800000000000001000414418000000580000005000000160041440c0000001c04c1200a2a184020000001c0000002800000080000000a0000001400000020000000a0000000e00000014000000400000003001822000000001c0000002000c51020500c402c41008001c011000000000300000013954308080084082e35082000000001000000010000000000000008c48804000000001c00000040000000a00000016000000180000004001501010000000b8841480400000030000000900000006000000101c05100000000080000000a0000002b028410000105103c6a0040190018808000000280000004
  | 7, 21 => 0xc829a40200000020000000580000004000000160000001b0207100000000040000000e0000000f0a64100800000050000000a000000180082885611012000000000e000000200000004000000060018820400410420000000480000004429024000042040b1082900800000050000000c000000221882900800000080000000b01210800000000400105107000242040000000c3460900000000080010a2100000001400820810010d1000b20a40589100800000000200000006a29904020000001b18849000000000a00000015844048000062885000000050000000a00000024000000400000003000000120000002f086090000000005
  | 7, 22 => 0x1041100800000b0808010c103c081c401884148080000003c31052020000000c00000018000000400000004c21824000000002c00620840000000309182400000000000000004000000018418240000000000000000580000008000000060000001800a288100000008c420240000000020000000300000004002182030d430802020310000000005002082040000001c000000500000004000000158d510808000000400000000609804000000002800a488100000003a2814402000000040000004800000080000000a000000100000002800000080000000a0000002e8a86101000121018098240000000014000000180000002
  | 7, 23 => 0xc004344080000004000000090000000c00000028006288500105106002a22040000001000000058000000000188210000000100000001e35002000000000f9543080400a80808000610000000006000000040000002800000060000000a00000018000000480000008c2102401902148030a09100800000050000000f01028803028610000000008002082100031440c2c03101001451020000000c0000000a1a861008000000600000008000000140000002d140e2010000000e0000002000000018010510300000006000000040000001800000040000000b94414804000000280000009000000160054040b122010000000008
  | 7, 24 => 0xc89004000000000c0000001e34402000010a210000000231a401000000000ba8aa04020040440000000035140e2010000001000000010000000400000008000000100000001c000000480000009000000078504880800828834350c200000000100000002000000038000a100000000080000000c000000404802200001882100000000c000000280000008a298a4040a0188080000004e100a2000000000f8831480b180110000000007000000079441480800000020000000b0000c20400404400000000480000005000000100000001000000026154820100000010000000100000002e44c82000000000c0041441c000000280000004
  | 7, 25 => 0xa0000001f1082900e110d2000000000c0000001c0000001800000030000000a0041442b1262100000000060000000e000000200000004001051060020a208000000200000003000000080020a2060000002c000000400000003000000100041442800000046210520100000016000000180000003868c1200000000140000001c000000500000001c810a40000018408000000400105106609024000000002310609000000000a00024202000000230aa4101000000080000000a0e01880800000048010510200000008004304080000002000000060018a214411008019264100621052010b00c40301028801024010000000005
  | 7, 26 => 0xa898a4040003840b1aa4101621052010002c2040000002a1284101001501010020a214000000200000004404022000000000e00000010000000400000008c2aa0402000000200082882c0406200000000100041441b2242101324c8200000000080000001800000040000000800212204000000140000002000000050000001184304800000000180105103c21824018c42480000000040000000b0000000d8430480000828830010510686a084000000002b1082901058062020020a20400000028000000280000003000000100000001c000000400000003000000001a31480800050800000000a0000000a00000020000000400000008
  | 7, 27 => 0xa2a10404000000200082883000000080000000a0000001c0000005000000050000000b8c00880000828810000000aa282440400000027188490000000009000000100000002c00828818000000900000002852108000000003801051040000000a00000023122010000000008000000170d4308000000003c04c1200000000100041440f08409000000000800000010000000100000004000000030000000c0051440a8a0310100000005000000108510080000a488100000008c6a004000000002c0000002000000030000000a000000230aa8100800000040000000a0000002800000050000000b0020a2140000001c000000200108103
  | 7, 28 => 0x10005144080000004541452020020a20600000024006288180000008000000060041440e1a8210064006202000000100041441982429000000000800000008160188040000002b14c420062814404000000140000003801451020000000f0d4308002c0910080105103000000079151080b0880900304c02000001c2020000001b12861000000000400000010000000221082901431012000000000d51540804000000480000004000000020051440b0a64100800000080021020a000000142407100001051050020a20a0000001f0aa810100000002000000080000000c00828850000000a0020a20a00000020000000500000005
  | 7, 29 => 0xc0041441000000058000000662988400000000140000004001051030010a200120188000000002000000060000001600000020000000400000003c2004400000000200000002e414d2010000000e004144280000004058122020000000a0000002f0242100635442020020a2150130480000000028000000800000010000000210a201000000000a00000016000000140009080800000090020a2040000001b0886900304c0200000000120000000e0203100614c8202c62124000000000c0000004000000060000000e0031042302641000000000800000012002144231803101001511020020a21400000020000000440500200
  | 7, 30 => 0x10000000228a62901000000070000c2040000000c00000020000000a0020a214000000231a4210100000008849824000000000c0082881800000000000001701304800000508100000003000000080000002000000044350c200000000120000002c000000400000008002a020390534808000000400000004000000120041440c00000048480a200000000060000001000808800000000a0000000a0032040f1220100000c510a00000017810188000000001800000030000001189300800000000400000005429084000032440b128610000000008000000160000000c00000040000000a00000007011048000000000c040e200
  | 7, 31 => 0x141a3048010a42101000c11000001c204000384080009081411012000020a21400038404000000200000007a298a40400000028000000380000003000000060000001b288290120480200c89004000000002c00000058000000700000006000184098a4290100000006070144021604880400000054350c2000000001000000020000000400000004000142044110080000000040000000a000000120000001c14031000000000900000014000384080000003001451020000000800000020000000200000008808824000054440800000028000000aa8aa0402c50288080000004800000050701440200000020000000280000006
  | 7, 32 => 0xc2041a414808008288380000008000000060000002318011005140a2010000001000038408008608200150102a281c4020000002c0000003000000060020a20e000000240062084000000040000001400404400000000180000001809824000000000c0000004800000090000000d0101880000000040000000780902400005444040000001000000030000000a000000240000001a148120000014204004044000042885514c8201000000060e0288080082882e30022000d20a403515408040000003000000090000000c0000002400000040000000500000006000000200000002800000020000000a00038408008288200000004
  | 7, 33 => 0xa281c4040e0288068a6490100000008000000110d4308000000001800000070000000e005444080000004000000080000000989018800140310000000008070044018141080000000030000000503004400000000200000003800000080000000a0041440c0000004000000080000000b45028808008288100000008000000130d430800000000200000004c418a4020000001c0000003a1484200a281c4038930080000000040000000300000006000000280000004000000050000001200000020000000480000005000000120000002400000010000000b00000011010288000000002000000030000001145320808000000380000003
  | 7, 34 => 0xb02440400000020000000500000003000000160000002f1003101000000060000001400000020000000180000008000000074503880800428850000000a0020a20d8d54080800000040014510200000006000000100000004621512010020a20c00000004008288506905201c4a08401013048000000005800000080000000800320408000000400000008c418a402004044000000002000000060000000e0000002800000014350c2000000001589100800000000300151101050044000002840a8a071008000e1010000000e0000002c0000004800000090000000000210410004208361550202000000120000002400000040008510a
  | 7, 35 => 0x100000000c000708100000002000000100041440e02051000000000a0000000151540808000000500000003000000164110080000000028000000000000014000000231a42101000000080000001400000024000000101802200002a22020000002c0000002800000090020a21400000015024010000000005a281c4035154080400070810000000ba2a0a4050102880000808800000000a0701440200000020000000400000005000000100000002a1a8610000000009000000100000000400828850000000100000010000000131a421010000000800000009450288040000004000000080000000e0043040c000508100000003
  | 7, 36 => 0x100002840800000040000000300000004000000200000001431012000000000600000021024010000000003
  | 8, 0 => 0xc00000020000000500000007000000160000002800868810000000a00000014004204040000002000000040000001400404400000000400000002000000140000001800000020000a1000000000e000384040082880800121010000000e0000001000868800000000400004200000000140000004000000050000000400000018000000180012100000000080000001800408800000000b0001c2040000002800a8880800c9102000000100000001400000020000000900000014000284000040080000000080002c202000000200000001800000070000c2020000001c0000001801001000000000800000020000000200000005
  | 8, 1 => 0x2022000053040400a28810000a10100000014000000200000001000000050000001400000020000000380000008000142000000001400000030015010100000008000000180000002000411000000000c0004840000640800000000a0001c20000000024000708100000005000000060000001000000038000000800000014000000000000004000121000000000400204400000000180000005000000080000000c00640808010d1010000000800000028000000280080100000000100000002c0000003800000080028a2020000001000000030000000600000000003144000000002800000080000000c00404400000b08080006100
  | 8, 2 => 0x14000000040000002000161010000001000000020000000200000003000000140002840000620800000000a000000060000001800000030000000800000010000000200000003800c91000000000800038400006088000109100002002000000001400070808000000600192200000584040080880000000030000c2000002840000000000000000300000016000000140060880000000040000420000214400000000180000003002102000000001800000028000000800000008000184000000000800000030000000c0000002800000038000000600000014000000140000001800000090010a20000410400008288080000009
  | 8, 3 => 0x1882000000000c00000040000000a0008020000410400000000300002100000000060043040000070808000e10000000012000000200064880000000080018a2020000002800000040000000a0000001000000020000000500012101000000080000002c00000018000a1000000000a0000001000000000000000b0000000e0000002000010800000000a0000000a00000010000000080000008000000140000000c0042880000000040002420200414400000000380000005000242000020440000208800000000a000000140000002000000018000000a0000000e0000840000000028000000a000000040000001000000000000000a
  | 8, 4 => 0x20220000000028000000280000008002a220400000028000000500000001002182000000002c00000040000000500000014000000200009080000000080000000e000000180064880000000030000000c000000100000004000000070000001200310400000000300150101000000060000000400a8880800000080029a202000384000000002001011000000000c0000002000000040000000a000000080000001c00000020004010000000014000000200000002000000020028a2020000000c0000003800000020000000a0000000c00090800000a10000000014004104080080880000000030010020000028404000708000109100
  | 8, 5 => 0x8000000140000005000000030000000e0000000000090808000e101000000060000001c00000048000000800000008000000100042880000000080021020000018400000000180000003000000080000002000000028001610100188200000000200020080000000080001c2000000000c00a68808000000200000006000084000000004000000080000000e0000000c0000001800000030000000a0000002000000028000000000000014000000280000002801511010000000a0000001800000038000000800000014003204000000000000000040001c200004244000009080000021000020020000210400000000180000003
  | 8, 6 => 0x2982020000001400000050000e1000002c2020031040000000058000000a000000140000001c0000002800000080008020000204400008688000006102001802000000000400000020000e100000000100000001400070808000000500000010004304000000001800000050021a200004144080000004000121000000000600000008000000180000004000000140002840800050800014d102000000100000001800a2081000c9100000042000000002000010800000000300000006000000280084080800000030001c20000000028000000180000008000000080000001400000040000000a000242020000002000000018014c101
  | 8, 7 => 0x100000000c00000028010110000000014000000280000005800000060000000a0000002800000028000000a0000000a000000080000002801051000000000a0000002c00000058001610200218200000000240000000800000080000000e0000002c0000004000841000000001400000008000908080000003000000100000002000050800000e101002a2202000000280000005000841000021220400404400000000300000003000000060000002800000030000000a0000000c0000002000a808080000003000000020003840800000018000000a0000000e0000000c0001080001051010000000600320400000000180000006
  | 8, 8 => 0x14000000280000002800c5100000042000000001000a60808000e10000000006005144040000005000000080010020000000014000000180000008000822000000002800000038010910000014204004004000005080000000010021a20000008400008608080000003002a02020003840400a2881000000060000001000534404000708080000003000000160000002000000038000000a000000080000002800608800000000a00000006004204000003080000000070020a200002044000000002000c11000000000c0000002000000018000000300210200000184000003080000000030020220000000020000000200105100
  | 8, 9 => 0x21020000038400006288000006100000000140000000c0000005000000010000000c00000020000000280000000000242000043040400860800000000100000010000000180064880000000030020220000000028000b0808000000a000142000000000800000040000000800000006000384000000005001051000001c20200000028000000580081100001082000000000800000028000000a00000014002144080000003000000040000000c000000000000003800c010000000010003044000000002000c510000102200000000040000004000000060000000a00000004000000500000003000000140000001400a288080000008
  | 8, 10 => 0x108200000000200084080800021000000000e0010440000a28810000000500000006000000080009080800000030000000e000000200000002800000080010a200000000200000005800000080000000800000028000000300000006000000100000001800000028000a100000000080043040000828800000000b000000060000000c000000400000008000000100000002000000028000000b00000006000184000000001800000030010a200000184040000001800c4100000000140000002000030810010d10000000010003044000000002800000060000000c0000000c0000005801011000000000800514404000000500000006
  | 8, 11 => 0x420000000010000000200000004002182000000002800000040000a10000000006000000200080880000061020010a2000000001000000018000000b00000010000000180064080000000080000000c000000180000003000000080000000600000020008408080000008001822000054440400000010000a10000024202000184000000000000000050000000600000010008688000000000000000100000001000620800000000000000014005304040064880000c1100000802000000002000640800000e100000000020000000c0003080800000030000000a0000001400000040000000a0000000e00430400000000500000002
  | 8, 12 => 0x21a200000584040040080000000000000001400000004000000200150102000000100000001000000030000000800000010000000040000001800121000000000c0000001000000040000a1000021820200414404000000280000008000000140000000c000508080000003000000160000000c0086880800000040000c2040000002800000018000000a00188200000000280040880000401000000000a0000001c0007080000000050000000600000020000000400150101002102040000002000200800000000a001922000000000c00420810000000200000006003244000000004800121020000001000320400000000200002100
  | 8, 13 => 0xc200000000280000002000000050000000800430408000000180000009001822000000002400000018000000200000006000384000000003801081010000001000000018000000400000008000000140000000c00000050010d10000024202001044000000005000c510100212200002104000000005000000030000001000400400000b08080002100002a2202000000100060080000000050000000a0000002000000018000610100218202000000100000005000000030020a200000584080000004000000080000c2000000002000000048000e10100000010003204000000005800000060020220000000024006008000000004
  | 8, 14 => 0x1400028400000000400000001000142000000001800408800000000800000014002144000000004000061000000001000000010000b0808000000300000010003144080086880000000080000001000000000000000180000004000000140001840000000040000000a00000010000000100000001800801000000001000000004004208000000006000000080000002800860800000a10000000004000000280000003000121000000001400540404006288080000008000000100000002800600800000000a000000020000000c0000005001051000028a202000000180000001800000080010220000000010000708000000007
  | 8, 15 => 0x6000000200000003000000060000000800314404000908080006102000142020000001c000308000000003002a22020010040000010800000000a0001420000404400000000500000008000000140000000c0000000000000080000001000018400004288000000009000042000000002800640808000000300000006000484000000001800000040000000c000000140086880000000060000000c0000001000030800000000800000014000000280000002000000060000000c0000000c000000180101100000000080031040800000050000a1000028a2020000002000628808000000a0000001200000020000000300151101
  | 8, 16 => 0xc200000084000007080800000050000001400404400000000500000008002a020400000008000000180000008000000140000002000868800000000a00000004000000240000001000000030000000200540404004008000041100000000140000000c00000028000000800000010000000140000004000000020002420200000010000000400000005000000120000002800808800000000a000822000042040800070808001610100000002000184000000005000841020000c20200048408000000500000007000000060000002000030800000000a00000008002044000080880000000030000001400000018000000400000003
  | 8, 17 => 0x120000000800208800000000a000000100010440000050800000000400000006000000200042080000000080018a2040000001000620800000000a000000060003840000000040010c100000000160000000c00000040000000500000006000000280000004000000080000000c00000028000000500006100000000060000000000000018000000a00202200000000040000004000000080000000600434400002088000000004000000080000001000000050000000300000014000000280000001800c4100000000100000002000000040000e1000000000a0000002800070808010d100000000140000000c000000400150101
  | 8, 18 => 0x1200000028000508000000008000142020000000c00000040000000400000010000384040000002000000080000000000008400000308000000004001022000000002c000000180000002000000060003840400860800000000a0000001000000000006408080151102002022000000001000000050000000a0018a2020000840000000040000000500000008002104000005080000000080000000e0002840000050808000a100000000140000002000000018000000500000016003144080000004000021000000001000000014000000400151101000142000001840000a8080800000080019020200000028008688000002100
  | 8, 19 => 0x1000000100043040000000040000000a0000000600008400000508100000008000000100001840000070808000e10100000010000084000000004000811000000000a00028400006408100000000000000080010040000000050000000a
  | 9, 0 => 0x200000000000000000000000000000000000000400000000000000100000000000000000000000800000000000000200000004000000100000001000000000000000000000008000000000000004000000040000000000000010000000000000000000000000000001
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
  | 3 => 1
  | 4 => 14
  | 5 => 87
  | 6 => 188
  | 7 => 300
  | 8 => 223
  | 9 => 23
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 4
  | 5 => 62
  | 6 => 416
  | 7 => 2316
  | 8 => 1241
  | 9 => 29
  | _ => 0
def facts : List SliceFact := [(Restriction17.dom, Restriction17.roots, Restriction17.goal, 9), (Restriction27.dom, Restriction27.roots, Restriction27.goal, 9), (Restriction41.dom, Restriction41.roots, Restriction41.goal, 9), (Restriction43.dom, Restriction43.roots, Restriction43.goal, 7), (Restriction46.dom, Restriction46.roots, Restriction46.goal, 7), (Restriction47.dom, Restriction47.roots, Restriction47.goal, 7), (Restriction48.dom, Restriction48.roots, Restriction48.goal, 7), (Restriction49.dom, Restriction49.roots, Restriction49.goal, 7), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 6), (Restriction50.dom, Restriction50.roots, Restriction50.goal, 6), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 6), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 205, 8, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffff000000000000ffff0000, 16)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction27.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction41.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction43.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction46.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction47.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction48.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction49.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction50.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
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
private theorem tagChecked_204 : ∀ i, 204 ≤ i → i < 205 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 1 204 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 205 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36)) (range_split (range_split tagChecked_48 tagChecked_60) (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)))) (range_split (range_split (range_split tagChecked_108 tagChecked_120) (range_split tagChecked_132 tagChecked_144)) (range_split (range_split tagChecked_156 tagChecked_168) (range_split tagChecked_180 (range_split tagChecked_192 tagChecked_204)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 14 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 2 12 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → dat.check 4 i = true := (range_split z4_0 z4_12)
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
private theorem z5_84 : ∀ i, 84 ≤ i → i < 87 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 3 84 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 87 → dat.check 5 i = true := (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 z5_84)))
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
private theorem z6_180 : ∀ i, 180 ≤ i → i < 188 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 8 180 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 188 → dat.check 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 z6_36)) (range_split (range_split z6_48 z6_60) (range_split z6_72 z6_84))) (range_split (range_split (range_split z6_96 z6_108) (range_split z6_120 z6_132)) (range_split (range_split z6_144 z6_156) (range_split z6_168 z6_180))))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 300 → dat.check 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split z7_36 (range_split z7_48 z7_60))) (range_split (range_split z7_72 (range_split z7_84 z7_96)) (range_split z7_108 (range_split z7_120 z7_132)))) (range_split (range_split (range_split z7_144 (range_split z7_156 z7_168)) (range_split z7_180 (range_split z7_192 z7_204))) (range_split (range_split z7_216 (range_split z7_228 z7_240)) (range_split (range_split z7_252 z7_264) (range_split z7_276 z7_288)))))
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
private theorem z8_216 : ∀ i, 216 ≤ i → i < 223 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 7 216 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 223 → dat.check 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_12) (range_split z8_24 z8_36)) (range_split (range_split z8_48 z8_60) (range_split z8_72 (range_split z8_84 z8_96)))) (range_split (range_split (range_split z8_108 z8_120) (range_split z8_132 (range_split z8_144 z8_156))) (range_split (range_split z8_168 z8_180) (range_split z8_192 (range_split z8_204 z8_216)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_12 : ∀ i, 12 ≤ i → i < 23 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 11 12 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 23 → dat.check 9 i = true := (range_split z9_0 z9_12)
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
def target (x : Fin 7 → Bool) : Bool := (312248725886992377254744495721015199936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [13, 9]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [14, 1]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114972

theorem PEqualNP.Outside.L_meta_114972 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312248725886992377254744495721015199936 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312248725886992377254744495721015199936 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312248725886992377254744495721015199936 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312248725886992377254744495721015199936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114972.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [13, 9]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [14, 1]⟩, ⟨.and, [15, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
