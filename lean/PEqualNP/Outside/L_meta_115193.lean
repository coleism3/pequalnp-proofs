import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115193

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
def dom : Nat := 0xcccccccccccccccc
def goal : Nat := 0xccc08880c8c08800
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (3, 11), (6, 22), (7, 15), (7, 23), (7, 39), (10, 11), (14, 15), (14, 30), (18, 22), (19, 23), (19, 27), (26, 27),
  (26, 30), (26, 58), (35, 39), (35, 43), (38, 39), (38, 54), (42, 43), (42, 58), (46, 47), (46, 62), (50, 54), (50, 58),
  (51, 55), (51, 59), (2, 11), (2, 15), (2, 22), (2, 23), (2, 27), (2, 30), (2, 39), (2, 43), (2, 47), (2, 54),
  (2, 55), (2, 58), (2, 59), (2, 62), (3, 63), (6, 63), (7, 63), (10, 63), (14, 63), (18, 63), (19, 63), (26, 63),
  (35, 63), (38, 63), (42, 63), (46, 63), (50, 63), (51, 63), (2, 63)]
def dictW : Nat → Nat
  | 0 => 0x88808880888088808800880088008800808080808080808044444444444444440c0c0c0c0c0c0c0c00cc00cc00cc00cc0000cccc0000cccc00000000cccccccc
  | 1 => 0xc0c0c0c000000000c0c08080c0c08080c0c00000c0c00000c000c000c000c0008888888888888888888888888800880088888888000000008888000088880000
  | 2 => 0xcc00cc0000000000cc008800cc008800cc000000cc000000c8c8c8c8c8c8c8c8c8c88888c8c88888c8c0c8c0c8c0c8c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000
  | 3 => 0xccc0ccc0c0c0c0c0ccc0ccc000000000ccc0cc00ccc0cc00ccc00000ccc00000cc88cc88cc88cc88cc88cc8800000000cc00cc00cc00cc00cc00cc0088008800
  | 4 => 0xcccc888888888888cccc888800000000cccc8800cccc8800cccc0000cccc0000cccc0000c0c00000cccc000000000000ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00
  | 5 => 0xcccccccc88880000cccccccc88008800cccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0ccccc0c000000000cccc8888cccc8888cccc8888cccc0000
  | 6 => 0xcccccccccccc0000cccccccccc00cc00ccccccccc0c0c0c0ccccccccc0c00000ccccccccc000c000cccccccc88888888
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xebd3ffff99fe43cd9fffff0f1c7e78ffffe1fe07fc0fffffc003fff
  | 1 => 0x8000000003800000000000000002000000000e5ebafffcff39e2
  | 2 => 0x428a0006018c3a8400000c030001080000180600020400003000600
  | 3 => 0x14000000660000001000000000700000000000000081000003000c0
  | 4 => 0x428a0006018c3a28580000cc037850b000019806f0a000000330000
  | 5 => 0x180000007800000200000000e0000400000001c002b57000333c6df
  | 6 => 0x5bba000679fdfab400000cf3000064c00001e1c700c0000003c0000
  | 7 => 0x1c2c00007e01bc38000000fc000064c00001e1c7000800000003800
  | 8 => 0x60000007800000c000000f00000074f00001f9c7f0e9800003f38e0
  | 9 => 0x628a0007818c3ac400000f0300018700001e01f8030e00003c03f00
  | 10 => 0x75ec0007e67fbce800000fcc00018f28001e07f8eb1e00003c0ff00
  | 11 => 0x7e800007ff8c00fc00000fff0001f800001ffe0003cf80003fc3fe0
  | 12 => 0x7e2c0007ff81bcfc00000fff0001f880001ffe0603f450003ffc61d
  | 13 => 0x1ff00001ffff803f980003fff8e0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xc48d195842000064c50d0c6800003860ae03a800000fc001fef
  | 1 => 0xfffeaede2b9cfbfffd1938523197fff8a9488a12e0000a890ea3182
  | 2 => 0xfffeaede2b9cfbfffd5d3c5731d7fffab818ae0087fff5063000e08
  | 3 => 0xffff3a02e68021fffe76e5cd4f7bfffcc58b109c57fff84883010c4
  | 4 => 0xffffbffeefbfffffff7ffddf7ffffffcedcb9a9ef7fff9db173539a
  | 5 => 0xffffcc05794001ffff9b3af2f397ffff061541e407fffdfff77dfff
  | 6 => 0xffffefdf7bfdfbffffdc0ef78043ffff3675e5e72ffffe64ebcac65
  | 7 => 0xffffff77ffe7bdfffffc0fff8043fffff7fff5ff7fffff8f3ea3f8a
  | 8 => 0xfffff167d46715ffffe00fa88003fffffffffffffffffffcffffcf5
  | 9 => 0xfffffedfffdcfbfffffc0fff8043fffff7fff5ff7fffff8f3ea3f8a
  | 10 => 0xfffffbf7f6ffbdfffff40fed8043ffffffffffffffffffff3ffff9a
  | 11 => 0xfffffec7ffdc31fffffd3fffb1d7fffff81fff0087ffffefffebfef
  | 12 => 0xffffff77ffe7bdfffffecfffce6bfffffc5fff86a7fffff6fffee7d
  | 13 => 0x3ffffff9ffffcd7fffffcffffcf5
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0xa1844e380b391f28e76503
  | 3, 0 => 0xc286514c6484b4a9934b48d93cb4ce480b4d247cb49184494d67651491a446489940b4be9651491744a4
  | 4, 0 => 0xb6484c2d7191944b5b647d92d6d95944b5b69651216da1944b5aa46512d6dad934b5b636512d6691944b5b646522d6d92044b5b645912d6d91944b5b64654156d91b4465b647512d709194495b6464e2d6d9194d15b64651296db1544b5b5c6512d6d9194475b67919456469944b5ce464f2d6d91940b5ba46512d7589944b5be46512d7291944b5
  | 4, 1 => 0x2479944b5b646112d7491744b5
  | 5, 0 => 0xb6489944b6d6d91944b6b6c91944b6b6b91944b6b6465134b6b646512c26b6991944b6b646512c86b646512c0602d91944b5b646512c36b6465544b6b6485944b6b6465744b602d6512c15b646512c56b646d944b6b646512c16b646513cb6b646512c96b646512c46b646512c6602d91944450246512c05ced91944b6b6465444b602d9112c25b6465130b602d9192c35d2d91944b6c2d91944b6
  | 6, 0 => 0x2d91944b5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xdf13457bc5a39007ad5a4bf3969bd365
  | 3, 0 => 0xeae1dd80bfb7b38daa7196219438374763436eac616154235fb6f8cf5ac4e607552ca6814e209c9444a70b5841d3703d
  | 4, 0 => 0xfe0c3a35f9667b03f5da786de965675fde729ac9dcfd204fd10dda72cf5a7d66cdaa4a32c5f067a2b2221453909835ba8f81fe3084cee95f835c82817d085cae7b951e1b7aeb88b578bd900f77f2ab786b8590d468ed944257c7cc4b519ff1454d435c2f4c56b02f3fb7ae8a3cccd6923716f1a231d815ec28db512e27d0c29b1249af3611e9cadf0f38daf4
  | 5, 0 => 0xf4519fc1ed0463d0ebf4bc2ccda0e5d4c87c1ab1b6d42b39b06484319c9d3ced96a3fc397b951e1b7b24ad67783b29a27776763c717644996532469b6246ea4b5aa7db3059c2c3ba51f129c14e4dfd864e3aa1c14df369dd40b8f94337bd43182e38145f1590b5fb100d3cd408204e9b074f5c6f05a6f97505351308
  | 6, 0 => 0x7b951e1b
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 34
  | _ => 0
def NN : Nat → Nat
  | 2 => 4
  | 3 => 12
  | 4 => 35
  | 5 => 31
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | _ => 0
def facts : List SliceFact := []
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 54, 6, 64, widthAt, 1, 32, 0,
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
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 36 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 48 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 54 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 54 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 4 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 4 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 4 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true := z3_0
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 31 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 7 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 31 → dat.check 5 i = true := (range_split z5_0 (range_split z5_12 z5_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true := z6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z2 i (Nat.zero_le i) hi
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
end Restriction0
namespace Restriction1
def dom : Nat := 0xcccccccccccccccccccccccccccccccc
def goal : Nat := 0xccc0c8c0c8c0c8c0ccc08880c8c08800
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(272225893536750770755942290686446927872, 6, 70)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xf000000000000000f000000000
def goal : Nat := 0xe0000000000000008000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (37, 39), (37, 101), (38, 39), (38, 102), (100, 101), (100, 102), (36, 39), (36, 101), (36, 102), (37, 103), (38, 103), (100, 103),
  (36, 103)]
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
end Restriction2
namespace Restriction3
def dom : Nat := 0xf000f00000000000f000f000000000
def goal : Nat := 0xe000e00000000000c0008000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1246151246048358630914873113423380480, 38, 54)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction3
namespace Restriction4
def dom : Nat := 0xf0f0000000000000f0f000000000
def goal : Nat := 0xe0e0000000000000a08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction4
namespace Restriction5
def dom : Nat := 0xff00000000000000ff00000000
def goal : Nat := 0xe0000000000000008000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(19014759003423441023481340231680, 35, 39)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0x44004400440044004400440044004400
def goal : Nat := 0x44004000400040004400000040000000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (14, 30), (14, 78), (26, 30), (26, 58), (42, 58), (46, 62), (46, 110), (74, 78), (90, 94), (90, 122), (106, 110), (106, 122),
  (10, 30), (10, 58), (10, 62), (10, 78), (10, 94), (10, 110), (10, 122), (14, 126), (26, 126), (42, 126), (46, 126), (74, 126),
  (90, 126), (106, 126), (10, 126)]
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
end Restriction6
namespace Restriction7
def dom : Nat := 0xcccc000000000000cccc00000000
def goal : Nat := 0xc8c0000000000000888000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa, 15), (0xff00ff0000000000ff00ff00, 24)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction6.lower
end Restriction7
namespace Restriction8
def dom : Nat := 0xffff000000000000000000000000
def goal : Nat := 0xeae0000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa, 15), (0xcccccccc00000000cccccccc, 30), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xff00ff00ff00ff00, 56)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction6.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0xffff000000000000ffff00000000
def goal : Nat := 0xeae0000000000000aa8000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (33, 41), (35, 39), (35, 43), (37, 39), (37, 45), (37, 101), (38, 39), (38, 102), (40, 41), (42, 43), (44, 45), (46, 47),
  (46, 110), (97, 101), (97, 105), (98, 102), (99, 103), (99, 107), (100, 101), (100, 102), (104, 105), (106, 107), (106, 110), (108, 109),
  (108, 110), (32, 39), (32, 41), (32, 43), (32, 45), (32, 47), (32, 101), (32, 102), (32, 103), (32, 105), (32, 107), (32, 109),
  (32, 110), (33, 111), (35, 111), (37, 111), (38, 111), (40, 111), (42, 111), (44, 111), (46, 111), (97, 111), (98, 111), (99, 111),
  (100, 111), (104, 111), (106, 111), (108, 111), (32, 111)]
def dictW : Nat → Nat
  | 0 => 0xff00000000000000ff0000000000f0f0000000000000f0f000000000cccc000000000000cccc00000000cccc000000000000000000000000aaaa000000000000aaaa00000000aaaa00000000000000000000000055550000000000005555000000000000000000000000ffff00000000
  | 1 => 0xffff000000000000000000000000ff55000000000000ff5500000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x50700001b01f828000000d8003ebe3ffff93f8101ffffe001fff
  | 1 => 0x70f0000f80f80246600063073e09aa8000c7358c4c00000638000
  | 2 => 0x1fc00003ffc001f5f1ffffc9fc0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffff7bf5bb7bfffffbd02dd80800002102912100000003e000f5f
  | 1 => 0xfffff1ef92f8affffe7cf36f3ebfffeb56d7359dffff5816b9080
  | 2 => 0x3fffff83ffe141ffffebdfadf95
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x986535
  | 5, 0 => 0x97653169765436976532607653050976515
  | 6, 0 => 0x976535
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0xa062de29
  | 5, 0 => 0xd0b0b48d7fc15a0574c38ae73f8b05f72b9cbaf7
  | 6, 0 => 0x83fe27d0
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x83fe27d071210a453db8ac933820b6c0
  | 5, 0 => 0xf3c50d6df2cf6d4ed63c30c2d0608402cc2abe0db65c827a86bbc8a98696e2f183fe27d063d882455bd06c3946ed4d713b3ae32926fe6cc3262300e623dc17831e2665290bc654b9094c6c0409466efb
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x3e
  | 5, 0 => 0x501524a4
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
def facts : List SliceFact := [(Restriction4.dom, Restriction4.roots, Restriction4.goal, 5), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 5), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 4), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 10, 4, 112, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xcccccccccccccccc, 62)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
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
end Restriction9
namespace Restriction10
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xeae00000eae00000aa800000aa00
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5192217630372313364474373467013120, 7, 39)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeee0eae000000000eec0aa8000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340277174624079928654192539534171832320, 38, 54)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeec0aa80eac0aa00
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(14757395258967641292, 20, 22)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xf0000000f0000000f0000000f0
def goal : Nat := 0xe0000000e00000008000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(19014759003423441023481340231680, 7, 39)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xf000f000f000f000f000f000f000f0
def goal : Nat := 0xe000e000e000e000c0008000c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1246151246338500827622384115368591360, 6, 22)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction13.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0e0e0e0e0e0e0e0c0a080e0c0a000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(319019586840962221640188233472310046720, 5, 13)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal : Nat := 0xe000e000e000e000c0008000c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1246170261097508678281985287001211120, 18, 22)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0xcccc0000cccc0000cccc0000cccc
def goal : Nat := 0xc8c00000c8c00000888000008800
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4153774104297850691579498773610496, 7, 39)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xffff000000000000ffff0000
def goal : Nat := 0xeae0000000000000eac00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcccc0000cccc0000cccc0000cccc, 14), (0xff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction17.lower
end Restriction18
namespace Restriction19
def dom : Nat := 0xffff000000000000
def goal : Nat := 0xeec0000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xaaaaaaaaaaaaaaaa, 63), (0xcccc0000cccc0000cccc0000cccc, 14), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction6.lower
end Restriction19
namespace Restriction20
def dom : Nat := 0xffff000000000000ffff000000000000
def goal : Nat := 0xeee0000000000000eec0000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340277174624079928635746076935438991360, 53, 117)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0xffff0000ffff0000
def goal : Nat := 0xeec00000eac00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcccc0000cccc0000cccc0000cccc, 14), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction17.lower
end Restriction21
namespace Restriction22
def dom : Nat := 0xffff0000ffff00000000000000000000
def goal : Nat := 0xeee00000eae000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f0, 4), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction20.lower
end Restriction22
namespace Restriction23
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeee00000eae00000eec00000eac00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (17, 25), (18, 22), (19, 23), (19, 27), (20, 22), (21, 23), (21, 29), (21, 85), (24, 25), (26, 27), (26, 30), (26, 58),
  (28, 29), (28, 30), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59), (52, 54), (53, 55), (53, 61), (53, 117), (56, 57),
  (56, 58), (60, 61), (60, 62), (81, 85), (81, 89), (82, 86), (83, 87), (83, 91), (84, 85), (84, 86), (88, 89), (90, 91),
  (90, 94), (90, 122), (92, 93), (92, 94), (113, 117), (113, 121), (114, 118), (114, 122), (115, 119), (115, 123), (116, 117), (116, 118),
  (120, 121), (120, 122), (124, 125), (124, 126), (16, 22), (16, 23), (16, 25), (16, 27), (16, 29), (16, 30), (16, 54), (16, 55),
  (16, 57), (16, 58), (16, 59), (16, 61), (16, 62), (16, 85), (16, 86), (16, 87), (16, 89), (16, 91), (16, 93), (16, 94),
  (16, 117), (16, 118), (16, 119), (16, 121), (16, 122), (16, 123), (16, 125), (16, 126), (17, 127), (18, 127), (19, 127), (20, 127),
  (21, 127), (24, 127), (26, 127), (28, 127), (49, 127), (50, 127), (51, 127), (52, 127), (53, 127), (56, 127), (60, 127), (81, 127),
  (82, 127), (83, 127), (84, 127), (88, 127), (90, 127), (92, 127), (113, 127), (114, 127), (115, 127), (116, 127), (120, 127), (124, 127),
  (16, 127)]
def dictW : Nat → Nat
  | 0 => 0xffff0000ffff00000000000000000000ffff000000000000ffff000000000000ff000000ff000000ff000000ff000000f0f00000f0f00000f0f00000f0f00000cccc0000cccc0000cccc0000cccc0000aaaa0000aaaa0000aaaa0000aaaa0000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x61c307000000007807e03c01f802891626000000033030c19e0c3c03260c8c000000007871c00f1c1c1429515000000003300d87640ed
  | 1 => 0x1fff00000000001ffffff0000000fc07f000000000fff0007ffc000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffffffffc78f9e7957e4bd2bfa4ffffffff1f3e3cf3574db9ead3dbfffffff6d5add757975ca3f5c7dfffffff6d7ad9e5734ddaf653ed
  | 1 => 0x3ffffffffffc001ffffff0800101fffffffff01fc0fff2007ffc800
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 6, 0 => 0x2c6886
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 6, 0 => 0xcfa8956b
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0xf0321d5acfa8956bade09bc881649cce64d13fa55f3d9060589f8bcc44aa9d7f25d39280
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x2e1d
  | _, _ => 0
def widthAt : Nat → Nat
  | 6 => 22
  | _ => 0
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 9
  | _ => 0
def facts : List SliceFact := [(Restriction18.dom, Restriction18.roots, Restriction18.goal, 5), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 5), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 5), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 6, 3, 128, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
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
end Restriction23
namespace Restriction24
def dom : Nat := 0xf000f00000000000f000f0
def goal : Nat := 0xe000e00000000000c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (5, 69), (6, 22), (6, 70), (7, 23), (7, 71), (20, 22), (21, 23), (21, 85), (68, 69), (68, 70), (84, 85), (84, 86),
  (4, 22), (4, 23), (4, 69), (4, 70), (4, 71), (4, 85), (4, 86), (5, 87), (6, 87), (7, 87), (20, 87), (21, 87),
  (68, 87), (84, 87), (4, 87)]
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
end Restriction24
namespace Restriction25
def dom : Nat := 0xf0f0f0f000000000f0f0f0f0
def goal : Nat := 0xe0e0e0e000000000e0c0a000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74277535725078705212825333760, 5, 13)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction24.lower)
end Restriction25
namespace Restriction26
def dom : Nat := 0xff00ff0000000000ff00ff
def goal : Nat := 0xe000e00000000000c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(290146623926088692237598960, 18, 22)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction24.lower)
end Restriction26
namespace Restriction27
def dom : Nat := 0xf0f0000000000000f0f0
def goal : Nat := 0xe0e0000000000000a000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction24.lower
end Restriction27
namespace Restriction28
def dom : Nat := 0xffff000000000000ffff
def goal : Nat := 0xeae0000000000000aa00
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1137795174466405143736560, 65, 69)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction27.lower)
end Restriction28
namespace Restriction29
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeae0eae000000000eac0aa00
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 9), (3, 11), (5, 13), (5, 69), (6, 22), (6, 70), (7, 15), (7, 23), (7, 71), (8, 9), (10, 11), (12, 13),
  (14, 15), (14, 30), (14, 78), (17, 25), (18, 22), (19, 23), (19, 27), (20, 22), (21, 23), (21, 29), (21, 85), (24, 25),
  (26, 27), (26, 30), (28, 29), (28, 30), (65, 69), (65, 73), (66, 70), (67, 71), (67, 75), (68, 69), (68, 70), (72, 73),
  (74, 75), (74, 78), (76, 77), (76, 78), (81, 85), (81, 89), (82, 86), (83, 87), (83, 91), (84, 85), (84, 86), (88, 89),
  (90, 91), (90, 94), (92, 93), (92, 94), (0, 9), (0, 11), (0, 13), (0, 15), (0, 22), (0, 23), (0, 25), (0, 27),
  (0, 29), (0, 30), (0, 69), (0, 70), (0, 71), (0, 73), (0, 75), (0, 77), (0, 78), (0, 85), (0, 86), (0, 87),
  (0, 89), (0, 91), (0, 93), (0, 94), (1, 95), (3, 95), (5, 95), (6, 95), (7, 95), (8, 95), (10, 95), (12, 95),
  (14, 95), (17, 95), (18, 95), (19, 95), (20, 95), (21, 95), (24, 95), (26, 95), (28, 95), (65, 95), (66, 95), (67, 95),
  (68, 95), (72, 95), (74, 95), (76, 95), (81, 95), (82, 95), (83, 95), (84, 95), (88, 95), (90, 95), (92, 95), (0, 95)]
def dictW : Nat → Nat
  | 0 => 0xffffffff0000000000000000ffff000000000000ffff0000ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaa
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x70e1c1e0000000f80f80f807e004891319c000000c60c60c7879fc264c8d5a00000031c31c30775f2050a2a1700000001b01b07681cf
  | 1 => 0x7ffe0000000000ffffff00000007f01fe00000000fff000fff8000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffffffff1e3cff92f92fa4fe47ffffffffcf9f3ce6de6de7b79fcffffffffad5abab5cb5cb1f75f2ffffffff7af5ef5bb5bb5f69fcf
  | 1 => 0xfffffffffffc00ffffff0404128fffffffffe03f0fff000fffa090
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 6, 0 => 0x2c6886
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 6, 0 => 0x8fe3c9f1
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0xf07da970ede6a83ce935918bc7bc99cb8fe3c9f156d1def050b8596f
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0xd08
  | _, _ => 0
def widthAt : Nat → Nat
  | 6 => 22
  | _ => 0
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 7
  | _ => 0
def facts : List SliceFact := [(Restriction25.dom, Restriction25.roots, Restriction25.goal, 5), (Restriction26.dom, Restriction26.roots, Restriction26.goal, 5), (Restriction28.dom, Restriction28.roots, Restriction28.goal, 5), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 6, 3, 96, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction25.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction26.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction28.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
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
end Restriction29
namespace Restriction30
def dom : Nat := 0x44444444444444444444444444444444
def goal : Nat := 0x44404040404040404440000040400000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(90388882938272629464719999483821179904, 50, 58)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction30
namespace Restriction31
def dom : Nat := 0x55555555555555555555555555555555
def goal : Nat := 0x44404040404040404440000040400000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(90741964512250256923566561981804856388, 20, 22)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction30.lower)
end Restriction31
namespace Restriction32
def dom : Nat := 0x55005500550055005500550055005500
def goal : Nat := 0x44004000400040004400000040000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(90388882938272629464719999483821179904, 28, 30)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction32
namespace Restriction33
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xee00ea00ea00ea00ee00aa00ea00aa00
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(225972207345681573661799998709552949760, 8, 9)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction32.lower)
end Restriction33
namespace Restriction34
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeee0eae0eae0eae00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(340277174703306882224190799899808235520, 106, 122)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction22.lower)
end Restriction34
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeee0eae0eae0eae0eec0aa80eac0aa00
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 9), (3, 11), (5, 13), (5, 69), (6, 22), (6, 70), (7, 15), (7, 23), (7, 39), (7, 71), (8, 9), (10, 11),
  (12, 13), (14, 15), (14, 30), (14, 78), (17, 25), (18, 22), (19, 23), (19, 27), (20, 22), (21, 23), (21, 29), (21, 85),
  (24, 25), (26, 27), (26, 30), (26, 58), (28, 29), (28, 30), (33, 41), (35, 39), (35, 43), (37, 39), (37, 45), (37, 101),
  (38, 39), (38, 54), (38, 102), (40, 41), (42, 43), (42, 58), (44, 45), (46, 47), (46, 62), (46, 110), (49, 57), (50, 54),
  (50, 58), (51, 55), (51, 59), (52, 54), (53, 55), (53, 61), (53, 117), (56, 57), (56, 58), (60, 61), (60, 62), (65, 69),
  (65, 73), (66, 70), (67, 71), (67, 75), (68, 69), (68, 70), (72, 73), (74, 75), (74, 78), (76, 77), (76, 78), (81, 85),
  (81, 89), (82, 86), (83, 87), (83, 91), (84, 85), (84, 86), (88, 89), (90, 91), (90, 94), (90, 122), (92, 93), (92, 94),
  (97, 101), (97, 105), (98, 102), (99, 103), (99, 107), (100, 101), (100, 102), (104, 105), (106, 107), (106, 110), (106, 122), (108, 109),
  (108, 110), (113, 117), (113, 121), (114, 118), (114, 122), (115, 119), (115, 123), (116, 117), (116, 118), (120, 121), (120, 122), (124, 125),
  (124, 126), (0, 9), (0, 11), (0, 13), (0, 15), (0, 22), (0, 23), (0, 25), (0, 27), (0, 29), (0, 30), (0, 39),
  (0, 41), (0, 43), (0, 45), (0, 47), (0, 54), (0, 55), (0, 57), (0, 58), (0, 59), (0, 61), (0, 62), (0, 69),
  (0, 70), (0, 71), (0, 73), (0, 75), (0, 77), (0, 78), (0, 85), (0, 86), (0, 87), (0, 89), (0, 91), (0, 93),
  (0, 94), (0, 101), (0, 102), (0, 103), (0, 105), (0, 107), (0, 109), (0, 110), (0, 117), (0, 118), (0, 119), (0, 121),
  (0, 122), (0, 123), (0, 125), (0, 126), (1, 127), (3, 127), (5, 127), (6, 127), (7, 127), (8, 127), (10, 127), (12, 127),
  (14, 127), (17, 127), (18, 127), (19, 127), (20, 127), (21, 127), (24, 127), (26, 127), (28, 127), (33, 127), (35, 127), (37, 127),
  (38, 127), (40, 127), (42, 127), (44, 127), (46, 127), (49, 127), (50, 127), (51, 127), (52, 127), (53, 127), (56, 127), (60, 127),
  (65, 127), (66, 127), (67, 127), (68, 127), (72, 127), (74, 127), (76, 127), (81, 127), (82, 127), (83, 127), (84, 127), (88, 127),
  (90, 127), (92, 127), (97, 127), (98, 127), (99, 127), (100, 127), (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (115, 127),
  (116, 127), (120, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xfffff0f0fffff0f00000000000000000fff0fff0fff0fff00000000000000000fafafafafafafafa0000000000000000f0f0f0f0f0f0f0f0000000000000000055ff55ff55ff55ff00000000000000005555555555555555000000000000000033333333ffffffff000000000000000000ff00ff00ff00ff
  | 1 => 0xaa00aa00aa00aa00aa00aa00aa00aa00550055555555550055005555555555005500550055005500550055005500550033003300ff00ff0033003300ff00ff0000ffff0000ffff0000ffff0000ffff0000cccc0000cccc0000cccc0000cccc00000000ffffffff00000000ffffffff0000000000000000ffffffffffffffff
  | 2 => 0x55505550555055505550555055505550505050555555555050505055555555503030f0f03030f0f3333ffff3333ffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000ff00ff0000000000ff00aa00ff00aa00ff00aa00ff00aa00f000f000f000f000f000f000f000f000cc00cc00cc00cc00cc00cc00cc00cc
  | 3 => 0x111111115555555511111111555555550f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 4 => 0x33333333ffffffff33333333ffffffff3333333333333333777777777777777733333333333333333f3f3f3f3f3f3f3f333333333333333333ff33ff33ff33ff33333333333333333333ffff3333ffff333333333333333333333333333333331515151515151515151515151515151511551155115511551155115511551155
  | 5 => 0x404040404040404040404040404040403f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3737373737373737373737373737373733773377337733773377337733773377333f333f333f333f333f333f333f333f3333777733337777333377773333777733333f3f33333f3f33333f3f33333f3f333333ff333333ff333333ff333333ff
  | 6 => 0x5555555500000000555555550000000055555500555555005555550055555500555550505555505055555050555550505550555055505550555055505550555055005500550055005500550055005500505050505050505050505050505050504c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c44444444444444444444444444444444
  | 7 => 0x707070707070707070707070707070705f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a555f555f555f555f555f555f555f555f55555555555555555555555555555555555555555555555555550000555500005555555555555555550055005500550055555555555555555050505050505050
  | 8 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a08f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8888888888888888888888888888888888888080888880808888808088888080888088808880888088808880888088808080808080808080808080808080808077777777777777777777777777777777
  | 9 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa8888aaaa0000aaaa8888aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa88aa88aa00aa00aa88aa88aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00a8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0a8a8a0a0a8a8a0a08888000088880000
  | 10 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaa88aa88aa00aa00aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa8888888800000000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaa00000000aaaaaaaa00000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 11 => 0xafafafaf0f0f0f0fafafafaf0f0f0f0fafafafaf00000000afafafaf00000000af0faf0faf0faf0faf0faf0faf0faf0faf00af00af00af00af00af00af00af00aafaaafaaafaaafaaafaaafaaafaaafaaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 12 => 0xc0c0c000c0c0c000c0c0c000c0c0c000c0c08080c0c08080c0c08080c0c08080c0c00000c0c00000c0c00000c0c00000c080c080c080c080c080c080c080c080c000c000c000c000c000c000c000c000bfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbb33bb33bb33bb33bb33bb33bb33bb33afafafafafafafafafafafafafafafaf
  | 13 => 0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000c0c0c0c0c0c0c0c0c0c08080c0c08080c0c0c0c0c0c0c0c0c0c00000c0c00000c0c0c0c0c0c0c0c0c000c000c000c000c0c0c0c0c0c0c0c08080808080808080c0c0c0c000000000c0c0c0c000000000
  | 14 => 0xcc80cc80cc80cc80cc80cc80cc80cc80cc44cc44cc44cc44cc44cc44cc44cc44cc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc00cc00cc00cc00cc00cc00cc00cc00cc00c000cc00c000cc00c000cc00c000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c888888888c8c8c8c888888888c888c888c888c888c888c888c888c888
  | 15 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00ccc0ccc0cc00cc00ccc0ccc000000000ccc0ccc000000000ccc00000ccc00000ccc00000ccc00000cc88cc88cc88cc88cc88cc88cc88cc88cc88cc88cc00cc00cc88cc88cc00cc00cc88cc8888888888cc88cc8888888888cc88cc8800000000cc88cc8800000000
  | 16 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c000000000ccccc0c000000000cccc8888cccc8888cccc8888cccc8888cccc8888cccc0000cccc8888cccc0000cccc888800000000cccc888800000000cccc8800cccc8800cccc8800cccc8800cccc0000cccc0000cccc0000cccc0000cccc0000c0c00000cccc0000c0c00000
  | 17 => 0xcccccccccccccccc0000000000000000ccccccccccccc0c0cccccccccccc0000ccccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc0c00000ccccccccc000c000ccccccccc000c000cccccccc00000000cccccccc00000000cccccc00cccccc00cccccc00cccccc00ccccc8c8ccccc8c8cccc8888cccc8888
  | 18 => 0xccccccccccccccccc0c0c0c000000000ccccccccccccccccc000c000c000c000cccccccccccccccc8888888888888888cccccccccccccccc8888888800000000cccccccccccccccc8800880088008800cccccccccccccccc8080808080808080cccccccccccccccc4444444444444444cccccccccccccccc0c0c0c0c0c0c0c0c
  | 19 => 0xcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fccddccdd00550055ccddccdd00550055cccccccccccccccccccccccccccccccccccccccccccccccccccc0000cccc0000cccccccccccccccccc88cc88cc88cc88cccccccccccccccccc00cc00cc00cc00cccccccccccccccccc00cc0000000000ccccccccccccccccc0c0c0c0c0c0c0c0
  | 20 => 0xeac0eac0eac0eac0eac0eac0eac0eac0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0a0a0e0e0a0a0e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0dddddddd55555555dddddddd55555555dcdcdcdc50505050dcdcdcdc50505050cfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0f
  | 21 => 0xececececa0a0a0a0ececececa0a0a0a0eca0eca0eca0eca0eca0eca0eca0eca0eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaaeaeaaaaaeaeaeaeaeaeaeaea0000000000000000eaeaeaeac0c0c0c0eaeaeaeac0c0c0c0eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaeae0eae0eae0eae0eae0eae0eae0eae0
  | 22 => 0xeeccaa00eeccaa00eeccaa00eeccaa00eec0eec0aa00aa00eec0eec0aa00aa00eec0aa00eec0aa00eec0aa00eec0aa00eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaacc00cc00eeaaeeaacc00cc00eeaaeeaa00000000eeaaeeaa00000000ee00ee00aa00aa00ee00ee00aa00aa00ee00ea00ee00ea00ee00ea00ee00ea00
  | 23 => 0xeeeeccccaaaa0000eeeeccccaaaa0000eeeeaaaaeeeeaaaaeeccaa00eeccaa00eeeeaaaacccc0000eeeeaaaacccc0000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaeeeaeeeaeeeaeeeaeeeaeeeaeeeaeeeaeeeaeeea00000000eeeaeeea00000000eecceeccaa00aa00eecceeccaa00aa00eecceac0eecceac0eecceac0eecceac0
  | 24 => 0xeeeeeeeeeeeeeeee0000000000000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeccccaaaa0000eeeeeeeeaaaaaaaaeecceeccaa00aa00eeeeeeccaaaaaa00eeeeeeccaaaaaa00eeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaaeeeeeaeaeeeeeaeaeeeeeaeaeeeeeaeaeeeeeaea00000000eeeeeaea00000000
  | 25 => 0xf0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0f080f080f080f080f080f080f080f080f050f050f050f050f050f050f050f050f000f000f000f000f000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaeeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaaeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaea
  | 26 => 0xf0f0f0f000000000f0f0f0f000000000f0f0f000f0f0f000f0f0f000f0f0f000f0f0c0c0f0f00000f0f0c0c0f0f00000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f00000f0f00000f0f00000f0c0f0c0f000f000f0c0f0c0f000f000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f000f000f0a0f0a0f000f000
  | 27 => 0xf0f0f0f0f0f0f0f0c0c08080c0c00000f0f0f0f0f0f0f0f0c000c000c000c000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0a0a0a0a000000000f0f0f0f0f0f0f0f0a000a000a000a000f0f0f0f0f0f0f0f08080808080808080f0f0f0f0f0f0f0f05050505050505050f0f0f0f0f0f0f0f00000000000000000
  | 28 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c00000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f000f00000000000f0f0f0f0f0f0f0f0e0e0a0a0e0e0a0a0f0f0f0f0f0f0f0f0c0c0c0c000000000
  | 29 => 0xfaf0faf0aa00aa00faf0faf0aa00aa00faaafaaafaaafaaafaaafaaafaaafaaafaaafaaaf000f000faaafaaaf000f000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f888888888f8f8f8f888888888f888f888f888f888f888f888f888f888f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f500000000f5f5f5f500000000
  | 30 => 0xfafafafafafafafafafa0000fafa0000fafafafafafafafafaaafaaafaaafaaafafafafafafafafafa00fa00fa00fa00fafafafaaaaaaaaafafafafaaaaaaaaafafafaaafafafaaafafafaaafafafaaafafafa00fafafa00fafafa00fafafa00faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0aa00aa00aa00aa00
  | 31 => 0xfcfcf0f000000000cccc000000000000fcfcccccf0f00000fcfcccccf0f00000fcfc0000f0f00000fcfc0000f0f00000fcf0fcf0cc00cc00fcf0fcf0cc00cc00fcccfcccf000f000fcccfcccf000f000fc00f000fc00f000cc000000cc000000fafafafafafafafafafafafafafafafafafafafafafafafafafaaaaafafaaaaa
  | 32 => 0xfcfcfcccf0f0f000fcfcfcccf0f0f000fcfcf8f8fcfcf0f0cccc8888cccc0000fcfcf8f0fcfcf8f0cccc8800cccc8800fcfcf0f0fcfcf0f0eccca000eccca000fcfcf0f0fcfcf0f0ccccc0c0ccccc0c0fcfcf0f0fcfcf0f0cccc0000cccc0000fcfcf0f0f0f0f0f0cccc0000c0c00000fcfcf0f000000000ccccc0c000000000
  | 33 => 0xff000000ff000000ff000000ff000000fefefafafefefafaeeeeaaaaeeeeaaaafefefafa00000000eeeeaaaa00000000fefcfaf0fefcfaf0eeccaa00eeccaa00fe00fa00fe00fa00ee00aa00ee00aa00fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcccccf0f00000fcfcfcfcf0f0f0f0fcccfcccf000f000
  | 34 => 0xff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff000f000f000f000f00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff0000000000ff00ff0000000000ff00aa00ff00aa00ff00aa00ff00aa00
  | 35 => 0xffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0ffa0ffa000000000ffa0ffa000000000ff88ff88ff88ff88ff88ff88ff88ff88ff88ff8888888888ff88ff8888888888ff88ff8800000000ff88ff8800000000ff55ff55ff55ff55ff55ff55ff55ff55ff50ff50ff50ff50ff50ff50ff50ff50ff11ff11ff55ff55ff11ff11ff55ff55
  | 36 => 0xffaaffaaffaaffaaffaa0000ffaa0000ffaaffaaffaaffaaf0a0f0a0f0a0f0a0ffaaffaaffaaffaa0000000000000000ffaaffaaff00ff00ffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaa00000000ffaaffaa00000000ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
  | 37 => 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ffc0ff00ffc0ffc0ff00ff00ffc0ffc0ff00ff00ffc0ffc0c0c0c0c0ffc0ffc0c0c0c0c0ffc0ffc000000000ffc0ffc000000000ffc0ff00ffc0ff00ffc0ff00ffc0ff00ffc00000ffc00000ffc00000ffc00000ffaaffaaffaaffaaffaaffaaffaaffaa
  | 38 => 0xfff0f0f0fff0f0f0ffc00000ffc00000fff0f0f0fff0f0f0ff000000ff000000fff0aaa0fff0aaa0fff0aaa0fff0aaa0fff0aaa0fff00000fff0aaa0fff00000ffeeffeeffaaffaaffeeffeeffaaffaaffccffccff00ff00ffccffccff00ff00ffccffc0ffccffc0ffccffc0ffccffc0ffccffc000000000ffccffc000000000
  | 39 => 0xfff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00000fff00000fff0fff0fff0fff0ffc0ffc0ff00ff00fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0fff0fff0aaa0aaa0aaa0aaa0fff0fff0ff00ff00fff0fff0ff00ff00fff0fff000000000fff0fff000000000fff0faf0fff0faf0ff00aa00ff00aa00
  | 40 => 0xffff8888ffff8888ffff8888ffff8888ffff888800000000ffff888800000000ffff5555ffff5555ffff5555ffff5555ffff333fffff333fffff333fffff333fffff0f0fffff0f0fffff0f0fffff0f0fffff0000ffff0000ffff0000ffff0000ffff0000c0c00000ffff0000c0c00000fffcfff0fffcfff0ffccff00ffccff00
  | 41 => 0xffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffaaaaffff0000ffffaaaaffff0000ffffaaaa00000000ffffaaaa00000000ffffaaa0ffffaaa0ffffaaa0ffffaaa0ffffaaa000000000ffffaaa000000000ffffaa00ffffaa00ffffaa00ffffaa00ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a000000000ffffa0a000000000
  | 42 => 0xffffccc0ffffccc0ffffccc0ffffccc0ffffccc000000000ffffccc000000000ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c000000000ffffc0c000000000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaa00ffffaa00ffffaaaaffffaaaaffff0a0affff0a0affffaaaaffffaaaaff00aa00ff00aa00
  | 43 => 0xfffffaaaf000f000fffffaaaf000f000fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffffa000ffffa000fffff0f0fffff0f0ff00f000ff00f000fffff0f0fffff0f0aaaaa0a0aaaaa0a0fffff0f0fffff0f0aa00a000aa00a000fffff0f000000000fffff0f000000000ffffccccffff0000ffffccccffff0000
  | 44 => 0xffffffff00000000aaaaaaaa00000000ffffffff00000000aa00aa0000000000ffffffff000000000f0f0f0f00000000ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00f0f0f000f0f0f000ffffff00ffffff00aaaaaa00aaaaaa00fffffaf0fffffaf0ffffaa00ffffaa00fffffaf0aa00aa00fffffaf0aa00aa00
  | 45 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffaa00aa00ffffffffaa00aa00ffffffffa8a8a0a0ffffffff88880000ffffffff50505050ffffffff50505050ffffffff00000000ffffffff00000000ffffffff00000000ff00ff0000000000ffffffff00000000ccccc0c000000000ffffffff00000000ccc0ccc000000000
  | 46 => 0xfffffffff0f0f0f0fffffffff0f00000fffffffff0f0f0f0fffffffff000f000fffffffff0f0f0f0ffffffffa000a000fffffffff0f0f000fffffffff0f0f000fffffffff000f000fffffffff000f000ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000ffffffffc000c000
  | 47 => 0xffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffff8888888888888888ffffffffffffffff5555555555555555ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0000000000000000ffffffffff00ff00ffffffffff00ff00fffffffffcfcf0f0ffffffffcccc0000fffffffffaf0faf0ffffffffaa00aa00
  | 48 => 0xffffffffffffffffccc0ccc0ccc0ccc0ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000ffffffffffffffffaaa0aaa0aaa0aaa0ffffffffffffffffaa88aa88aa00aa00ffffffffffffffffaa00aa00aa00aa00
  | 49 => 0xfffffffffffffffff000f000f000f000ffffffffffffffffeeeeeeeeaaaaaaaaffffffffffffffffeeccaa00eeccaa00ffffffffffffffffcccccccc00000000ffffffffffffffffccccc0c0ccccc0c0ffffffffffffffffcccc8888cccc0000ffffffffffffffffcccc8800cccc8800ffffffffffffffffcccc0000cccc0000
  | 50 => 0xffffffffffffffffffff0000ffff0000ffffffffffffffffffccffccff00ff00ffffffffffffffffffaaffaaffaaffaaffffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff0000000000fffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8000000ffffffffffffffffffffe0000000000007ffffffffffffff8000000d5f1d5e8ffffffffffffe000000000000789bff03f12fc308000000f2abffffffffffffffffe0000000000007f8448e7fffffff80000003e1e3e1fffffffffffffe00000000000007fc07fc0ff03ff
  | 1 => 0xff99ff9c00000000000000000000000007fffc7e3ffff3fc0000000f1f9f1fc00000000000000000000000007f83ffe3ff0fffc0000000bb9f3b9f000000000000000000000000067e7c7ff0fdf3ff0000000b199319c00000000000000000000000006783c7e30f0f3fc
  | 2 => 0x81fc07f01fe01ffffffffffffffe001fff0007ff8003fffc000ffff00980260154015a000000000000000071c00018e0003b718000ebf28003fff0001ffffffffffffffffe000000ffffff80000003fffffff8000000ffffffffffffffffffffe0000000000007ffffffffffffff
  | 3 => 0xa142852a0e2a17000000000000006601b00d80d876400fc0ed03cf942bd7a1411d5e8ffffffffffffe198064ff27f200980703f12fc30942850a14101408ffffffffffffe198064032032009807000120030922478f320a3e1fffffffffffffe18606303f83f878400e40ff03ff
  | 4 => 0x1e3c0003e1e000000000000000001fe07f00000007fc07fc00000001e147853e0e3e1700000000000001fe01b03f80d87fc00fc0ff03cf10204083018301c0000000000000180060030030078007e00f003fc0c183060c140c1a000000000000007801c00e00e0078071800e03f2
  | 5 => 0xb4e9d3a5470d468ffffffffffffe7987e43f21f218983f00f120c30a4cbd7a4461d5e8ffffffffffffe618784ff27f218183803f12fc30a2dc8b7f3ff73ffffffffffffffe60679f0419cfff87ffff1f1ffff9e3c78f3e1e3e1fffffffffffffe1fe07f03f83f87fc07fc0ff03ff
  | 6 => 0xaeddbb7dff7dfebffffffffffffe67e79f3cf9cff8ffff1ff1ffc33aeddbb77e7efe7fffffffffffffe67e79f3cf9cf9ffc3ffcfff0fffaeddbb74ffecfffffffffffffffe67e79f3cf9cf987ffffcf0fffffaeddbb74e66ce63ffffffffffffe67e79f3cf9cf987c381cf0f0c03
  | 7 => 0xf163d7ad0a1d5e8ffffffffffffff818e0ff27f278804803f12fc30befdfbf5e76de6bffffffffffffe7fe7ff3ff9ff98fc3f1cf1f0c33affdbff4ff6cfebffffffffffffe67ffff3cffff987fff1cf0ffc33aefdbbf4e7ece7fffffffffffffe67e7ff3cf9ff987c3ffcf0f0fff
  | 8 => 0xf366cd9f3ff73ffffffffffffffff878e3c71e71ff87ffff1f1fffff366cd9f2ab72a5ffffffffffffff878e3c71e71ff8448e71f1140df5ebd7ad4e1d4e0ffffffffffffff99fe4ff27f278987803f121c00f56ad5ad4b154a8ffffffffffffff998e4c7267278984f031121430
  | 9 => 0xf367ffff2abffffffffffffffffff878e3ffffffff8448e7ffffffff366cd9f7fbf7edffffffffffffff878e3c71e71ff9fffe7ff3fc3df366cd9feeffee7ffffffffffffff878e3c71e71fffc78fffff1c0ff366cd9febf7ebfffffffffffffff878e3c71e71fffc4fff1ff17ff
  | 10 => 0xff7efdffeaf7ea7ffffffffffffffff8ffc7fe7ffffc48ff1ff140ff3eecfbf3fb73edffffffffffffff87fe7c71ff3ff87ffe71f1fc3df3fecfff2ef72e7ffffffffffffff87fffc71fffff8478ff1f11c0ff37ecdff2bf72bfffffffffffffff878ffc71e7fff844fff1f117ff
  | 11 => 0x1100108000000000000000000000000000038700000e030ffffffffeeffee7ffffffffffffffffffffffffffffc78fffff1c0ff7efdfbf6ebf6e5ffffffffffffff9ffe7ff3ff3ff9c78e7ff31c0df76eddbf6bb76adffffffffffffff9f8e7c73e73ff9c4fe71f3143d
  | 12 => 0x61c3870c1e1c1e00000000000001e01f80fc07c07803f803f00fc005122448919111880000000000001981860c306306083c703010f0300c993260d548d4a000000000000007871c38e18e007bb718e0ee8320489122055085480000000000000018704382182001bb700e02e830
  | 13 => 0x75e8000d5f000000000000000001f99fe4000000789bff00000000075c3d70d5e1d5e00000000000001f99f80ff27c0789bf803f12fc007523d48d591d5880000000000001f99860ff2630789bc703f12f03071e3c78d1f1d1e80000000000001f81fe0ff07f07883ff03f10fc30
  | 14 => 0xf5ebd7ad5f1d5e8ffffffffffffff99fe4ff27f2789bff03f12fc3075ebd7ad401d4000000000000001f99fe4ff27f278980003f12000075ebd7ac1e1c1e00000000000001f99fe4ff27f27803f803f00fc0075ebd7a919111880000000000001f99fe4ff27f26083c703010f030
  | 15 => 0x5122448b199318c0000000000001981860c306306783c7e30f0f03cfffffffdff7dfebffffffffffffffffffffffffff8ffff1ff1ffc335b366cd9b971b8b00000000000019e787bc3de3de0e7c71f01df033fffffffdff7dfebffffffffffffffffffffffffff8ffff1ff1ffc33
  | 16 => 0x80020008000810000000000000006000000c0000060000000c03c000000000000001000000000000000000000000000000000000003c000000000000001000000000000000000000000000000000000003c0f7efdfbf7fbf7edffffffffffffff9ffe7ff3ff3ff9fffe7ff3fc3d
  | 17 => 0x200820140000000000000000000000000070000e00e003ccaeddbb74e66ce73ffffffffffffe67e79f3cf9cf987c381cf0f0fc30c993260c448c52000000000000007871c38e18e00783018e0e0bc2081020408040812000000000000006001800c00c0060001800c03c2
  | 18 => 0x81000008040000000000000000006001800000000600018000000000000000000000000000000000000000000000000000000000000000810000280c20140000000000000060018000000076000f80e003cc080020008000800000000000000006000000c0000060000000c0000
  | 19 => 0xa002802a082a14000000000000006600000d800076400e00ed03cc0a102802a042a00000000000000006601800d800076400180ed00000a002802a002a00000000000000006600000d800076400000ed00000000000200820140000000000000000000000000070000e00e003cc
  | 20 => 0xa1428508040000000000000000006601b00d80d8060001800000000a142850a060a03000000000000006601b00d80d8064001c00d00030a140002a0e0000000000000000006601b000000076400fc00000000a002802a002a00000000000000006600000d800076400000ed0000
  | 21 => 0xa142852a002a00000000000000006601b00d80d876400000ed00000a1428508040000000000000000006601b00d80d8060001800000000a1428500000000000000000000006601b00d80d8000000000000000a1428520082014000000000000006601b00d80d870000e00e003cc
  | 22 => 0x1a3468d3a1e3a1f00000000000001e607b03d83d87e407fc0fd03ff0e1c3872e1e2e1f000000000000007e01f00f80f877c07fc0ef03ff8a142853e1e3e1fffffffffffffe06601b00d80d87fc07fc0ff03ff0a142852a0e2a17000000000000006601b00d80d876400fc0ed03cf
  | 23 => 0xaeddbb76e6ece63ffffffffffffe67e79f3cf9cf9f7c38fcf0f0c032edc0006e6e0000000000000000067e79f0000001f7c38fc0000000aeddbb74e66ce63ffffffffffffe67e79f3cf9cf987c381cf0f0c0320c18304060c06000000000000006007803c01c018003800f000c00
  | 24 => 0x1000100000000000000000000000000000038000000e000ffffffffeeffef7ffffffffffffffffffffffffffffc78fffff1fcff366cd9f2ab72a5ffffffffffffff878e3c71e71ff8448e71f1140daeddbb76e6eee77ffffffffffffe67e79f3cf9cf9f7c38fcfef0fcf
  | 25 => 0x1000100000000000000000000000000000038000000e00000000000000001000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000000000001000110000000000000000000000000000038000000e3c0
  | 26 => 0x1000100000000000000000000000000000038000000e00000000000000001000000000000000000000000000000000000003c00000000011000000000000000000000000000000000387000000000
  | 27 => 0x489122055085580000000000000018704382182001bb700e02ebf0000000001100118000000000000000000000000000038700000e3f0000000001100000000000000000000000000000000038700000000000000000000001000000000000000000000000000000000000003c0
  | 28 => 0x100001008100000000000000000000038000000038000e00e00008102040914091a000000000000006001800c00c0063871800ce3f2081020409140812000000000000006001800c00c0063871800c03c2081020409040912000000000000006001800c00c0063801800ce3c2
  | 29 => 0x810200140815000000000000000007003801800003b000e00ebc00489122055085480000000000000018704382182001bb700e02e8300c993260d448d42000000000000007871c38e18e007bb018e0ee80200810200140814000000000000000007003801800003b000e00e800
  | 30 => 0x89122409448952000000000000006071838c18c0063b018e0cebc208910200944814000000000000000607183801800063b018e00e800089020409440812000000000000006071800c00c0063b01800c03c208900000944000000000000000000607180000000063b0180000000
  | 31 => 0x810200150815800000000000000007003801800003b700e00ebf000810200150814000000000000000007003801800003b700e00e80000800000150000000000000000000007000000000003b7000000000000100000008000000000000000000000038000000000000e000000
  | 32 => 0xc100000c04000000000000000000780180000000078001800000000c013000c008c00000000000000007800038e00000780000e0e00000c013000c008c00000000000000007800038e00000780000e0e00000c000000c0000000000000000000078000000000007800000000000
  | 33 => 0xc013000d108d18000000000000007800038e000007b8700e0ee3f00c000000d1000000000000000000078000000000007b870000000000c113040c048c12000000000000007801838e00c00780018e0e03c20c113000c048c00000000000000007801838e00000780018e0e0000
  | 34 => 0xc980000d540100000000000000007871c000000007bb718000e0000c980000d540000000000000000007871c000000007bb71800000000c813200d408d40000000000000007870038e180007bb000e0ee8000c113040c048c12000000000000007801838e00c00780018e0e03c2
  | 35 => 0xc9932600000000000000000000007871c38e18e0000000000000000c993000d548c00000000000000007871c38e000007bb718e0e00000c980000d540118000000000000007871c000000007bb718000e3f00c980000d540000000000000000007871c000000007bb7180000000
  | 36 => 0xc9932600000000000000000000007871c38e18e0000000000000000c9932600000010000000000000007871c38e18e0000000000003c00c9932605508548000000000000007871c38e18e001bb700e02e8300c993260c448c42000000000000007871c38e18e00783018e0e0802
  | 37 => 0xc9932601100000000000000000007871c38e18e0003870000000000c9932601000100000000000000007871c38e18e00038000000e0000c9932608040812000000000000007871c38e18e0060001800c03c20c9932608040000000000000000007871c38e18e006000180000000
  | 38 => 0xc9932609448952000000000000007871c38e18e0063b018e0cebc20c9932601408140000000000000007871c38e18e0003b000e00e8000c9932601400000000000000000007871c38e18e0003b00000000000c9932601100118000000000000007871c38e18e00038700000e3f0
  | 39 => 0xaeddbb74f66cf63ffffffffffffe67e79f3cf9cf987fb81cf0fec039cb850a1d541408ffffffffffffe1f877c03203200fbb71801200300c993260d548d5a000000000000007871c38e18e007bb718e0eebf20c993260c008c00000000000000007871c38e18e00780000e0e0000
  | 40 => 0x210821140000000000000000000000000070380e00e0e3ccfdfbd7addf5d5e8fffffffffffffff9ffcff27f278fbff1bf12fc305dba4489dd5118800000000000019f9f7cc3063060fbf71b010f030aeddbb74f76ce63ffffffffffffe67e79f3cf9cf987fbf1cf0f0c03
  | 41 => 0x1100118000000000000000000000000000038700000e3f000000002118211c0000000000000000000000000070387e00e0e3fc0000000200820140000000000000000000000000070000e00e003cc0000000211820140000000000000000000000000070387e00e003cc
  | 42 => 0xa1428500000000000000000000006601b00d80d8000000000000000a140002b1e0118000000000000006601b000000076787fc000e3f00a142852a0e2a17000000000000006601b00d80d876400fc0ed03cf00000002118211c0000000000000000000000000070387e00e0e3fc
  | 43 => 0xc980002d5c2014000000000000007871c000000077bb7f80e003cc00810202148a15400000000000000007003801800703b0e0ee0ebcc0a142852b1e2b1f000000000000006601b00d80d876787fc0ede3ff0a142852a0e2a17000000000000006601b00d80d876400fc0ed03cf
  | 44 => 0xa950202b4e8140000000000000006671b3801800767b0fce00e8000a940002b4e0000000000000000006671b0000000767b0fc000000000800000140000000000000000000007000000000003b0000000000000100001008100000000000000000000038000000038000e00e000
  | 45 => 0xc013000c008c00000000000000007800038e00000780000e0e000000800000150000000000000000000007000000000003b7000000000000100000008000000000000000000000038000000000000e0000000a952a52b4eab57000000000000006671b38d98d8767b0fceedebcf
  | 46 => 0xa952a52b5eab5f000000000000006671b38d98d8767b7fceedebff0a940002b5e0000000000000000006671b0000000767b7fc00000000c980000d540000000000000000007871c000000007bb71800000000c013000d108d18000000000000007800038e000007b8700e0ee3f0
  | 47 => 0xe982802f542a00000000000000007e71c00d800077fb7180ed00000e153850c008c00000000000000007e01b38f80d80780000e0e00000e153002e0e8c00000000000000007e01b38e000077c00fce0e00000e142852e0e2a17000000000000007e01b00d80d877c00fc0ed03cf
  | 48 => 0xe982802f542a00000000000000007e71c00d800077fb7180ed00000e953a52f4eaf57000000000000007e71b38f98d877fb0fceefebcf0e153852f1eaf1f000000000000007e01b38f80d877f87fceefe3ff0e140002f1e0000000000000000007e01b000000077f87fc0000000
  | 49 => 0xe9d3a700000000000000000000007e71f38f98f8000000000000000e9c2852f5e2a17000000000000007e71f00d80d877fb7fc0ed03cf0e9c2852f542a00000000000000007e71f00d80d877fb7180ed00000e9c2850d540000000000000000007e71f00d80d807bb7180000000
  | 50 => 0xe9d3a72f5eaf5f000000000000007e71f38f98f877fb7fceefebff0e9d3a72e0eae17000000000000007e71f38f98f877c00fceef03cf0e9d3a72b4eab57000000000000007e71f38f98f8767b0fceedebcf0e9d3a72b1e2b1f000000000000007e71f38f98f876787fc0ede3ff
  | 51 => 0x4100000a188201400000000000018018000000006703c0e00e003cc4102040818101900000000000001801800c006006003c003000f3c05122448919111880000000000001981860c306306083c703010f0304102040818101800000000000001801800c006006003c003000f000
  | 52 => 0x5002400b00130000000000000001980000c30000678000030f000004102040819101800000000000001801800c006006003c703000f0004102040a18921940000000000001801800c006006703c0e30e0f3cc4102040a18901800000000000001801800c006006703c0e3000f000
  | 53 => 0x5120000b198000000000000000019818600000006783c7e000000005102440b18131800000000000001981800c306006783c0030f0f0005002400b11130000000000000001980000c30000678387030f000005002400b00930140000000000001980000c30000678000e30f003cc
  | 54 => 0x5122448000000000000000000001981860c306300000000000000005122448000000100000000000001981860c306300000000000003c05122448919111880000000000001981860c306306083c703010f0305122448000000000000000000001981860c30630000000000000000
  | 55 => 0x5122448000000000000000000001981860c306300000000000000005122448010001000000000000001981860c3063000038000000e0005122448200820140000000000001981860c30630070000e00e003cc5122448200800000000000000001981860c30630070000e00000000
  | 56 => 0x5122448818101800000000000001981860c306306003c003000f0005122448818000000000000000001981860c306306003c00000000005122448200820140000000000001981860c30630070000e00e003cc5122448011000000000000000001981860c30630000387000000000
  | 57 => 0x5122448b199319c0000000000001981860c306306783c7e30f0f3fc5122448b19800000000000000001981860c306306783c7e000000005122448b00130000000000000001981860c30630678000030f000005122448a18921940000000000001981860c306306703c0e30e0f3cc
  | 58 => 0x5930204b99c081200000000000019e187800c00c67e3c7f800c03c24912244898509920000000000001861818c0c60c6063c01b00cf3c2f5ebd7af5f9f5fcffffffffffffff99fe4ff27f27f9bffe3ff2fffc75e8000f5f800000000000000001f99fe40000007f9bffe00000000
  | 59 => 0x5120000b198000000000000000019818600000006783c7e000000004b162c5ab8f2b97000000000000186781bc0de0de767c0ff0edf3cf4b16040ab8f0180000000000000186781bc006006767c0ff000f000593264cb99d399e00000000000019e1878c3c63c67e3c7fb0fcf3fe
  | 60 => 0x5b166c5bb8f3b9700000000000019e781bc3de0de7e7c0ff0fdf3cf5b026c0bb813b8000000000000019e7800c3de0067e7c0030fdf0005122448b199319c0000000000001981860c306306783c7e30f0f3fc5122448000000000000000000001981860c30630000000000000000
  | 61 => 0x5b366cdba013a0000000000000019e787bc3de3de7e400030fd00005b366cdab8f2b9700000000000019e787bc3de3de767c0ff0edf3cf5b366cd8181018000000000000019e787bc3de3de003c003000f0005b34285bb9e2a1700000000000019e787b00d80de7e7c7fc0ed03cf
  | 62 => 0x4d9a0408dd501800000000000001879f1cc00600607bf71b000f0004103040000080000000000000001801800f8060000000000e0000005b366cdbb9f3b9f00000000000019e787bc3de3de7e7c7ff0fdf3ff5b366cdba0f3a1700000000000019e787bc3de3de7e400ff0fd03cf
  | 63 => 0x5d200000c00000000000000000019f98600000000078000000000005c9a400bd55300000000000000019f871cc3000067fbb71b0f000005c02400bc01300000000000000019f8000c3000067f800030f0000051a1020b1d881400000000000001981f603801806783f7e0e00e800
  | 64 => 0x5d237480d108d1800000000000019f9860fbe630007b8700e0ee3f05d237480c008c0000000000000019f9860fbe63000780000e0e00005d224480c00000000000000000019f9860c306300078000000000005d200000d10000000000000000019f9860000000007b87000000000
  | 65 => 0x5d9a440bdd5318000000000000019f9f1cc3060067fbf71b0f0f0005d337480c048c0000000000000019f9878fbe63000780018e0e00005d237480c008c0000000000000019f9860fbe63000780000e0e00005d237480c008c0000000000000019f9860fbe63000780000e0e0000
  | 66 => 0x4103040000080000000000000001801800f8060000000000e0000005dba448bddd319c00000000000019f9f7cc3063067fbf7fb0f0f3fc5dba448bd55300000000000000019f9f7cc3063067fbb71b0f000005dba4488dd5018000000000000019f9f7cc30630607bf71b000f000
  | 67 => 0x6003800c001c0000000000000001e00000fc000078000003f0000005f377cd2e0eae1700000000000019ff87bfbfe3d877c00fceef03cf5f340002e0e000000000000000019ff87b000000077c00fc00000005d237480c008c0000000000000019f9860fbe63000780000e0e0000
  | 68 => 0x61c38704060c0600000000000001e01f80fc07c018003800f000c0061c0000c1e000000000000000001e01f800000007803f800000000061c0000c1e000000000000000001e01f800000007803f80000000006003800c001c0000000000000001e00000fc000078000003f000000
  | 69 => 0xefdfbf7cfe7cfe3fffffffffffffe7ff9ffcffcff87ff81ff0ffc03efddbb7cfe6ce63fffffffffffffe7ff9f3cf9cff87ff81cf0f0c0361c3870c1e1c1e00000000000001e01f80fc07c07803f803f00fc0061c3870000000000000000000001e01f80fc07c0000000000000000
  | 70 => 0x69d0000c9e400000000000000001e61f980000007863f8180000000f5ebd7ad5f1d5e8ffffffffffffff99fe4ff27f2789bff03f12fc3071e3c78d1f1d1e80000000000001f81fe0ff07f07883ff03f10fc30f1e3d7ad1e1d5e8ffffffffffffff81fe0ff27f27883f803f12fc30
  | 71 => 0x61c0000e1e820140000000000001e01f800000007f03f8e00e003cc61c0000e1e800000000000000001e01f800000007f03f8e0000000069d3a74c9e5c9f20000000000001e61f98fcc7cc7863f81bf0cffc269d0204c9e408120000000000001e61f9800c00c7863f81800c03c2
  | 72 => 0x6bd4285ebee2a170000000000001e67f9b00d80dff67f8fc0ed03cf6bd4000ebee00000000000000001e67f9b0000007f67f8fc00000006b03ac0eb89eb940000000000001e67800fcde007f67c0e3fedf3cc61c3870e1e9e1f40000000000001e01f80fc07c07f03f8e3fe0ffcc
  | 73 => 0x6bd7af5ea01ea000000000000001e67f9bfcdfcdff640003fed00006bd7af5a18921940000000000001e67f9bfcdfcde703c0e30e0f3cc6bd7af5000000000000000000001e67f9bfcdfcd8000000000000006bd7870ebefc1e00000000000001e67f9bfc07c07f67f8fff00fc00
  | 74 => 0x61c0000c1f000000000000000001e01f800000007803ff00000000061c3870c1e1c1e00000000000001e01f80fc07c07803f803f00fc006003800c001c0000000000000001e00000fc000078000003f0000006bd7af5ebefebf70000000000001e67f9bfcdfcdff67f8fffedffcf
  | 75 => 0x61c3870c1f1c1f80000000000001e01f80fc07c07803ff03f00fff061c3870c1e1c1e00000000000001e01f80fc07c07803f803f00fc0061c3870c1f1c1e00000000000001e01f80fc07c07803ff03f00fc0061c0000c1f001180000000000001e01f800000007803ff00000e3f0
  | 76 => 0x6fdfaf5efffebf70000000000001e7ff9ffcdfcdff7ffffffedffcf6ddb870cdf5c1e00000000000001e79f9cfc07c0787bff1bf00fc006dc3b70cdf1cdf80000000000001e79f80fce7c0787bff03f0efff06dc0000cdf000000000000000001e79f80000000787bff000000000
  | 77 => 0x7123c48c001c0000000000000001f81860ff063078000003f0000007123c48c001c0000000000000001f81860ff063078000003f0000007003c00f009f0140000000000001f80000ff00007f8000e3ff003cc7003c00f009f0000000000000001f80000ff00007f8000e3ff00000
  | 78 => 0x71e3c78200820140000000000001f81fe0ff07f0070000e00e003cc71e3870f1f9c1e00000000000001f81fe0fc07c07f83ffe3f00fc0071e0000f1f800000000000000001f81fe00000007f83ffe000000007123c48c001c0000000000000001f81860ff063078000003f000000
  | 79 => 0x71e3c78f1f9f1fc0000000000001f81fe0ff07f07f83ffe3ff0fffc71e3c78f001f0000000000000001f81fe0ff07f07f800003ff0000071e3c78c1f1c1e00000000000001f81fe0ff07f07803ff03f00fc0071e3c78c1e1c1e00000000000001f81fe0ff07f07803f803f00fc00
  | 80 => 0xfedffb7fe67fe63fffffffffffffffe79ffff9cffffc381ffff0c037e03f80fe01fe000000000000001ffe000fff8007ffc0003fff00007e00000fe0000000000000000001ffe0000000007ffc000000000007de3f78cde1cde00000000000001ff9fe0ffe7f0787bf803f0efc00
  | 81 => 0x7e13f84fe05fe120000000000001ffe018fff80c7ffc001bfff03c27e10000fe0400000000000000001ffe0180000007ffc00180000000ffebffafff1ffe8fffffffffffffffffe4fffff27fffff03ffffc30ff7ffdffeaffea7ffffffffffffffff8fffffe7ffffc48fffff140f
  | 82 => 0x7e00000fe0800000000000000001ffe0000000007ffc00e000000007e03f80fe01fe000000000000001ffe000fff8007ffc0003fff00007e03f80fe09fe140000000000001ffe000fff8007ffc00e3fff03cc7e00000fe0800000000000000001ffe0000000007ffc00e00000000
  | 83 => 0x7e17f85b00930140000000000001ffe01bfff80de78000e30f003cc7e17f80fe0ffe000000000000001ffe01bfff8007ffc00fffff00007e14000fe0e00000000000000001ffe01b0000007ffc00fc00000007e03f80fe09fe140000000000001ffe000fff8007ffc00e3fff03cc
  | 84 => 0x7e17f85fe0ffe170000000000001ffe01bfff80dfffc00fffff03cf7e17f85fe01fe000000000000001ffe01bfff80dfffc0003fff00007e17f85fe07fe030000000000001ffe01bfff80dfffc001ffff00037e17f85c001c0000000000000001ffe01bfff80df8000003f000000
  | 85 => 0x7e83fa0ff51ff580000000000001ffe700fff9807fffb703fffebf07e80000ff5000000000000000001ffe7000000007fffb70000000007e03f80ff11ff180000000000001ffe000fff8007fff8703fffe3f07e00000ff1000000000000000001ffe0000000007fff87000000000
  | 86 => 0x7f23fc82a082a140000000000001fff860fffe30076400e00ed03cc7f23fc8000000000000000000001fff860fffe300000000000000007f20000ff9800000000000000001fff8600000007fffc7e000000007e9bf80ff55fe000000000000001ffe71cfff8007fffb71bfff0000
  | 87 => 0x7f16040ff8f01800000000000001fff81bc006007fffc0ff000f0007f23fc8ff99ff9c0000000000001fff860fffe307fffc7e3ffff3fc7f23fc8fe01fe000000000000001fff860fffe307ffc0003fff00007f23fc8c181c1800000000000001fff860fffe307803c003f00f000
  | 88 => 0x7fc3ff0b18131800000000000001ffff80ffffc06783c0030f0f0007fc3ff02a002a000000000000001ffff80ffffc0076400000ed00007f23fc8fe01fe000000000000001fff860fffe307ffc0003fff00007f20000ff9800000000000000001fff8600000007fffc7e00000000
  | 89 => 0x7ffc0002a0e00000000000000001ffffff000000076400fc00000007ffc000000000000000000000001ffffff0000000000000000000007ffc0004e6600000000000000001ffffff000000187c381c00000007fc3ff0ffe1ffe00000000000001ffff80ffffc07ffff803ffffc00
  | 90 => 0x7ffc000fffe00000000000000001ffffff0000007ffffffc00000007ffc000c1e000000000000000001ffffff0000007803f80000000007ffc0000d1000000000000000001ffffff000000007b870000000007ffc000015000000000000000001ffffff0000000003b7000000000
  | 91 => 0x7ffc285fffe2a170000000000001ffffff00d80dfffffffc0ed03cf7ffc000fffe00000000000000001ffffff0000007ffffffc00000007ffc200fffe08000000000000001ffffff00c0007ffffffc00c00007ffe448ffff11880000000000001ffffffc306307fffffff010f030
  | 92 => 0x7ffe040ffff01800000000000001ffffffc006007fffffff000f0007ffc000fffe01180000000000001ffffff0000007ffffffc000e3f07ffc000fffe00000000000000001ffffff0000007ffffffc00000007ffc000fffe01000000000000001ffffff0000007ffffffc000e000
  | 93 => 0x7ffe448ffff30000000000000001ffffffc306307fffffff0f000007ffe448ffff01800000000000001ffffffc306307fffffff000f0007ffe448fffe00000000000000001ffffffc306307ffffffc00000007ffe440ffff31800000000000001ffffffc306007fffffff0f0f000
  | 94 => 0x7ffffff000000000000000000001ffffffffffff8000000000000007fff870ffffc1e00000000000001fffffffc07c07ffffffff00fc007fff748fffe8c000000000000001fffffffbe6307ffffffce0e00007ffe448fffe00000000000000001ffffffc306307ffffffc0000000
  | 95 => 0x7ffffff200820140000000000001ffffffffffff870000e00e003cc7ffffff080408120000000000001ffffffffffff8060001800c03c2fffffffd5f1d5e8ffffffffffffffffffffffffff89bff03f12fc30fffffff4e66ce63fffffffffffffffffffffffff987c381cf0f0c03
  | 96 => 0x7ffffff2a0e00000000000000001ffffffffffff876400fc00000007ffffff200820140000000000001ffffffffffff870000e00e003cc7ffffff080400000000000000001ffffffffffff8060001800000007ffffff000000000000000000001ffffffffffff800000000000000
  | 97 => 0x7ffffff015081580000000000001ffffffffffff8003b700e00ebf07ffffff014081400000000000001ffffffffffff8003b000e00e8007ffffff011001180000000000001ffffffffffff80038700000e3f07ffffff2a0e2a170000000000001ffffffffffff876400fc0ed03cf
  | 98 => 0x7ffffff0d108d180000000000001ffffffffffff807b8700e0ee3f07ffffff0c048c000000000000001ffffffffffff80780018e0e00007ffffff0c008c000000000000001ffffffffffff80780000e0e00007ffffff0c008c000000000000001ffffffffffff80780000e0e0000
  | 99 => 0x7ffffff818101800000000000001ffffffffffffe003c003000f0007ffffff2f5e2a170000000000001ffffffffffff877fb7fc0ed03cf7ffffff0c008c000000000000001ffffffffffff80780000e0e00007ffffff0d5400000000000000001ffffffffffff807bb7180000000
  | 100 => 0x7ffffffc1e1c1e00000000000001fffffffffffff803f803f00fc007ffffffc1e000000000000000001fffffffffffff803f80000000007ffffffb199319c0000000000001ffffffffffffe783c7e30f0f3fc7ffffffb19800000000000000001ffffffffffffe783c7e00000000
  | 101 => 0x7fffffffe01fe000000000000001fffffffffffffffc0003fff00007ffffffcdf5c1e00000000000001fffffffffffff87bff1bf00fc007ffffffebefebf70000000000001ffffffffffffff67f8fffedffcf
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x4b0c6000000000000051b9232ac364190000000000000000000000049042000000000000050992202c12401000000000000000000000002457fe0000000000002a04484777f7cd7000000000000000000000003086000000000000001a803280360190
  | 1 => 0x7fcff80000000000007bfde36bf7f71d400000000000000000000007ffffe0000000000007bfdfb7ff7f7dd7000000000000000000000077fffe0000000000006beddb7f77f7dd7000000000000000000000063ce7800000000000063a9c36b47671d4
  | 2 => 0xfe03f80f81e001bff0007ff8002ddfc000bf6f00000000000000000ac02b00a81400135c0005ae00029538000ab620000000000000000001fff8007fe000000dfffff800000037fffeff00000000000000000000007ffffe0000000000007bfdfb7ff7f7dd7
  | 3 => 0x50a1428208400a2029014814852001a80a4038800000000000000002050a101042010804492252200880602412c030000000000000000020408101002010804402202200880600012003000000000000000001021c3800060082021036836840000800b602b8
  | 4 => 0x70e0000308001aa06d00000005a807a80000100000000000000000070a1c28308601aa02903681485a803a80b60398000000000000000070e1c38308601aa06d03683685a807a80b603b8000000000000000060c18303086012804c02602601a8072803603b0
  | 5 => 0x120408109002051844422202210982600812003000000000000000010010a1080420410400b2252210102002c12c030000000000000000083020c24fa9e2041920410c92a04d97d1413d47000000000000000070e1c38308601aa06d03683685a807a80b603b8
  | 6 => 0x383060c5d35a66545922c90c958dd3a16f1b4c13000000000000000383060c1f39e66545922c90c919fc3b3cb3f0d93000000000000000383060c1cf99e6545922c90c91854f97cb093d47000000000000000383060c1c31866545922c90c918543814b090c03
  | 7 => 0x10a100042000000092252200000002412c0300000000000000003a3468d1d31a675c5d62eb0eb18dc3e14b1b0c3300000000000000038b462d1c31866557d62c95eb18563c14b098c23000000000000000383e60f9c39866545ff2c90ff98543dbcb090f2b
  | 8 => 0x4952a54a4fa9ea868a3451a51ae04d9fd1c13d4f0000000000000004952a54a4528aa868a3451a51ae0448c51c1140d00000000000000010000000800004104002000001010200080000000000000000000000204081010020108044022022008806000120030
  | 9 => 0x4953fffa457fea868a3dfffffae0448c77fffeff0000000000000004952a54ed56aaa868a3451a51fe9d6ac7dd3541d0000000000000004952a54bc738ea868a3451a51be5478d5bc91c0f0000000000000004952a54a75aeaa868a3451a51afac4bed1f7159d
  | 10 => 0x4952a54a4528aa868a3451a51ae0448c51c1140d00000000000000049d6a75a4528aa87ae7451f73ae064cc51c1942d0000000000000004972a5ca4728ea869b3451ad9ae0458d51c11c0f000000000000000495ea57a45a8aa868ef451a77ae044ded1c1172d
  | 11 => 0x82850a1410421109244922522408b0602412c0300000000000000007972e5cbc738eed6db36d9ad9be5478d5bc91c0f0000000000000005952a54ac528ae96ca3651a51be1468c59c1140d0000000000000004b56ad5a552aab8e8e7473a73ae8c4ec51d3143d
  | 12 => 0x9081020480401411600b0050050132002c00c00000000000000000082850a1410421109244922522408b0602412c030000000000000000b2a54a9592525559754baa5aa50db3612e1ac83200000000000000092850a1490421519644b22522509b2602c12c030
  | 13 => 0x9284000490001519644200000509b2600800000000000000000000092810a0490421519600b22500509b2202c12c01000000000000000092850a1490421519644b22522509b2602c12c03000000000000000092850a1490421519644b22522509b2602c12c030
  | 14 => 0x92850a1490421519644b22522509b2602c12c03000000000000000092850a1490421519644b22522509b2602c12c03000000000000000092850a1480401519644b2252250132402c00c02000000000000000092850a1410421519644b22522408b0602412c030
  | 15 => 0xc3c78f1e1462998ba65d32f32e68b46c34d2d03c000000000000000bab56ad5d35a775d7d6beb5eb58df3e16f1bcc33000000000000000aab56ad5535a734d3d69eb5eb48cf1e1671bcc3300000000000000092850a1490421519644b22522509b2602c12c030
  | 16 => 0xfffffffffffffff240850212895006000808c0040160812822c23c0fffffffffffffff242850a12a95406011808c08c0160913822c2bc2fffffffffffffff04081020288500200080040040120812802423c0000000000000000dbd7af5ed56abf9fee7f73f73fe9f6ec7dd3d43d
  | 17 => 0xfffffffffffffff454a952a2ca588a2829414a14a720c1e90e433ccfffffffffffffff3c3870e1eb9d667459a2cd0cd1974b93cb2d2fc3fffffffffffffff342850a1aa95447051828c08c1170b138a2c2bc2fffffffffffffff242850a12a95406011808c08c0160913822c2bc2
  | 18 => 0xfffffffffffffff6c78e1c36fb9ea6499a4c92c92b64d97d3493d47fffffffffffffff6870e1c34f39ea449924c92c92a44d8553493c47fffffffffffffff656a952b2ea588e2939414a14a760d1f90e433ccfffffffffffffff654ad529201408e282949ca14856000802ac0288
  | 19 => 0xfffffffffffffff6d4af52b6cbd8ae68294dda14af64c1e93ed33ccfffffffffffffff6d28f4036abc0ae61184dd8002f6491393ed0180fffffffffffffff6d00f403603c0ae60004dd8002f6400013ed0080fffffffffffffff6d7af5eb6fbdeae69bb4ddaddaf64d9fd3ed3fcf
  | 20 => 0xfffffffffffffff6d7af5e92a800ae69bb4ddadd856091b80800308fffffffffffffff6d7af5e943186ae69bb4ddadd8c4418943890e0bfffffffffffffff6d7a00036f800ae69bb0000002f64d9fc0000100fffffffffffffff6d70f5c36f3deae69924ddac92f64d8553ed3cc7
  | 21 => 0xfffffffffffffff6d7af5eb603c0ae69bb4ddaddaf6400813ed0288fffffffffffffff6d7af5eb6fb9eae69bb4ddaddaf64d9fd3c93f4ffffffffffffffff6d7af5eb4f39eae69bb4ddaddae44d8d53c93e4ffffffffffffffff6d7af5ea2ca58ae69bb4ddadda720c1e90e433cc
  | 22 => 0xfffffffffffffff6f7efdfb7fbfebee9ff4ffaffafecdffd3ff3ffffffffffffffffff6f7efdfb7fbfebee9ff4ffaffafecdffd3ff3ffffffffffffffffff6d7af5eb7fbfeae69bb4ddaddafecdbfd3ff3fdffffffffffffffff6d7af5eb6fbdeae69bb4ddaddaf64d9fd3ed3fcf
  | 23 => 0xfffffffffffffff7d7a60c3ef986ef6dbb2c90c93f74f9fcb090d03fffffffffffffff7d7a0003ef800ef6dbb2000003f74f9fc8000100fffffffffffffff7870e1c3cf39ee54d926c92c93a54f855b493c47fffffffffffffff7870e1c3cf39ee54d926c92c93a54f855b493c47
  | 24 => 0xfffffffffffffff808102040841100120090050040038002400e040fffffffffffffff7d7af5ebefbdeef6dbb6ddaddbf74f9fdbed3fcffffffffffffffff6972e5cb4f39eac69b34d9ad9ae44d8d53c93c4ffffffffffffffff7d7af5ebefbdeef6dbb6ddaddbf74f9fdbed3fcf
  | 25 => 0xfffffffffffffff86811a043847112920092650041ab8202436e0d0fffffffffffffff8609182438c7112800892600441a9832a43663d0fffffffffffffff860118043046112800092600041a902024364090fffffffffffffff8489122428c510212089045044123812a424e3c0
  | 26 => 0xfffffffffffffff868d1a343046112924c92652641ab0602436c2b0fffffffffffffff868d1a340841112924c92652640038402400e260fffffffffffffff868d1a302885112924c92652601228528024a3e0fffffffffffffff868c00043880112924c00000041ab87280000100
  | 27 => 0xfffffffffffffff968d1a34b8c7153964cb2652651bba72ac36e3f0fffffffffffffff868d1a3438c7112924c92652641ab872a436e3f0fffffffffffffff868d1a3438c6112924c92652641ab872a436c3b0fffffffffffffff868d1a3438c7112924c92652641ab872a436e3f0
  | 28 => 0xfffffffffffffffb081420588511451600b885005053a002e08e040fffffffffffffffa6ad5ab53ad7516935c9ae5ae41eb973a63eebf2fffffffffffffffa6ac50a53a95516935c08c08c41eb973822c2bc2fffffffffffffffa4a952a52ad5506131898c58c4163913a62cebc2
  | 29 => 0xfffffffffffffffb4a952a5aad55471718b8c58c5173b13ae2cebc2fffffffffffffffb2a54a959a535559754baa5aa50dbb612e1ae872fffffffffffffffb0a142858a515451710b885885053b012e08e842fffffffffffffffb0a142858a515451710b885885053b012e08e842
  | 30 => 0xfffffffffffffffb4a952a5aad55471718b8c58c5173b13ae2cebc2fffffffffffffffb4a94285aad15471718b885885173b13ae08e942fffffffffffffffb4a850a5aa95547171828c08c5173b138a2c2bc2fffffffffffffffb4a80005aa8014717182000005173b1388000100
  | 31 => 0xfffffffffffffffb6ad5ab5bad7557975cbae5ae51fbb73ae3eebf2fffffffffffffffb6ad4285bad1557975cb8858851fbb73ae08e942fffffffffffffffb6ac0005ba80157975c20000051fbb7388000100fffffffffffffffb6015805b0561578400bae00051f92202e3e4090
  | 32 => 0xfffffffffffffffb6280005ba80157851820000051f9b3388000100fffffffffffffffb6215885ba575578510bae08851f9b212e3e68d2fffffffffffffffb6015805b0561578400bae00051f92202e3e4090fffffffffffffffb6011805b0461578400b2600051f92202c364090
  | 33 => 0xfffffffffffffffb68d5a35b8d7157964cbae52651fba72ae3ee3f0fffffffffffffffb68c0005b880157964c20000051fba7288000100fffffffffffffffb62958a5bad75578518bae08c51f9b33ae3e6bd2fffffffffffffffb6295805bad61578518bae00051f9b33ae3e4190
  | 34 => 0xfffffffffffffffb6ad0205bac1157975cb0050051fbb73ac00e140fffffffffffffffb6ac0005ba80157975c20000051fbb7388000100fffffffffffffffb6a15a85ba575579710bae58851fbb212e3ee8d2fffffffffffffffb6ad5ab5bad7557975cbae5ae51fbb73ae3eebf2
  | 35 => 0xfffffffffffffffb6ad5ab00000157975cbae5ae000204000008220fffffffffffffffb6ad5a35bad6157975cbae52651fbb73ae3ec3b0fffffffffffffffb6ad1a35bac7157975cb2652651fbb73ac36e3f0fffffffffffffffb6ad1a35bac6157975cb2652651fbb73ac36c3b0
  | 36 => 0xfffffffffffffffb6ad5ab10a11557975cbae5ae00429410208aa62fffffffffffffffb6ad5ab02885157975cbae5ae01228528024a3e0fffffffffffffffb6ad5ab49042157975cbae5ae509b2602c12c230fffffffffffffffb6ad5ab18210557975cbae5ae10523410a088a22
  | 37 => 0xfffffffffffffffb6ad5ab43880157975cbae5ae41ab87280008320fffffffffffffffb6ad5ab40841157975cbae5ae40038402400e260fffffffffffffffb6ad5ab12a95557975cbae5ae0162953822cabe2fffffffffffffffb6ad5ab12a80157975cbae5ae016295380008320
  | 38 => 0xfffffffffffffffb6ad5ab5aad5557975cbae5ae5173b53ae2cebe2fffffffffffffffb6ad5ab58a51557975cbae5ae5053b412e08ea62fffffffffffffffb6ad5ab58a00157975cbae5ae5053b4108008220fffffffffffffffb6ad5ab438c7157975cbae5ae41ab872a436e3f0
  | 39 => 0xfffffffffffffffb8b162c5cb597655792bc95c95857b816f09ec43fffffffffffffffb6ac0815ba82157975c22202251fbb7388120130fffffffffffffffb6ad5ab5bad7557975cbae5ae51fbb73ae3eebf2fffffffffffffffb6ad5ab5b056157975cbae5ae51fb2602e3ec2b0
  | 40 => 0xfffffffffffffffc5cb972e2ce598a3a29d14f14e723c1eb4e4f3ccfffffffffffffffb6ad0a15bac2157975cb2252251fbb73ac12c130fffffffffffffffb6ad0a15bac2157975cb2252251fbb73ac12c130fffffffffffffffbebc60c5fb98777d7de2c90c959ffbf3cb090d03
  | 41 => 0xfffffffffffffffeefdfbf77ffffb6dbdedef7ef6befdf7f77ffff7fffffffffffffffc7cf9f3e3ce799aba6dd36f36e7abc7eb4f6f3fcfffffffffffffffc7cf9f3e3ce799aba6dd36f36e7abc7eb4f6f3fcfffffffffffffffc7ce952e3ca599aba6d414a14e7abc7e90e433cc
  | 42 => 0xfffffffffffffffeffffff800001befbffdfffff840204800808228fffffffffffffffefff1a377fc71befbff9265266fefdffe436e3f0fffffffffffffffef7bfdef7ffffbee9bbdffaddefeddbff7ff7fdffffffffffffffffefffffff7ffffbefbffdfffffefefdfff7ffffff
  | 43 => 0xffffffffffffffff7ee952fbea59dfbf7d614a14f7fbf7f98e433ccffffffffffffffff5ebd7afaef5dcf3f39f9cf9cf773f1fbeecfbcefffffffffffffffefffffff7ffffbefbffdfffffefefdfff7fffffffffffffffffffffefffffff7ffffbefbffdfffffefefdfff7ffffff
  | 44 => 0xffffffffffffffffdfb4287efd15ef7fbbb885887f77f9fee08e942ffffffffffffffffdfa0007ef801ef7fbb2000007f77f9fc8000100ffffffffffffffff8f0e1c7cf39fe55f926c92c97a57f855b493c47ffffffffffffffff8f1e3c7cf79fe55f92fc97c97a57f857f49fc47
  | 45 => 0xffffffffffffffffe71f9c7ff7fff7cd92fef2c97bfdfa57f7f7cd7ffffffffffffffffefce1c7ffb9ff7dfde6c92c97bffff7db493d47ffffffffffffffffe71f9c7ff7fff7cd92fef2c97bfdfa57f7f7cd7ffffffffffffffffdfbf7efeffdfef7fbbfddfddff77f9fffedffcf
  | 46 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0007ff801ffffff2000007ffffffc8000100ffffffffffffffffefce1c7ffb9ff7dfde6c92c97bffff7db493d47ffffffffffffffffefdfbf7ffffff7dfdefef7ef7bffff7ff7ffff7
  | 47 => 0xfffffffffffffffffacf407fabc1fff75c6dd8007fffb739bed0180fffffffffffffffff7bfdefff7ffffedbbfffaddfffdfad7fff7edffffffffffffffffff7b5807ffd61ffedbbbae0007ffdfbfee3e4190fffffffffffffffff7af5efffbdfffedbb6ddaddfffdfbfdbed3fcf
  | 48 => 0xffffffffffffffffffcf5c7ffbdfffffde6ddac97fffff7dbed3dc7ffffffffffffffffffbffeffffffffffbbffffddfffffbfffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0007ff801ffffff2000007ffffffc8000100
  | 49 => 0xffffffffffffffffffffff800001ffffffffffff840204800808228ffffffffffffffffffef5efffbdfffffff6ddaddfffffffdbed3fcfffffffffffffffffffef5effabc1ffffff6ddaddffffb7b9bed0388ffffffffffffffffffef5efffb9fffffff6ddaddfffffffdbc93f4f
  | 50 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffdfffffffffffffff77fdfffedffeffffffffffffffffffffffff7ffffffffffffffffefefdfff7ffffff
  | 51 => 0xfffffffffffffffc5ca952e2ca598a3a29414a14e723c1e90e433ccfffffffffffffffc4c993262ce59821a08d047046323c16b464f3c4fffffffffffffffc2c58b161c639909a44d22722628bc643452f074fffffffffffffffc0c183060c619801a00d007006203c043440f044
  | 52 => 0xfffffffffffffffc7019c06306619aa000d3680067a902034f64090fffffffffffffffc6cd83063ce19929a4cd0070063abc76b440f144fffffffffffffffc5cb972e2ce598a3a29d14f14e723c1eb4e4f3ccfffffffffffffffc5cb83062ce198a3a29d007006723c1eb440f144
  | 53 => 0xfffffffffffffffc7ce00063c8019aba6d00000067abc7e80000100fffffffffffffffc7c19f063c6799aba00d36f0067abc2434f6f0d4fffffffffffffffc78d9c0638e619ab24cd3680067ab872b4f64190fffffffffffffffc74b9d2e3ce799aa829d36a14e7a9c3eb4f673dc
  | 54 => 0xfffffffffffffffc7cf9f3a0c2199aba6dd36f36a602c4c10c0b26cfffffffffffffffc7cf9f38288519aba6dd36f36852285a80a4a3e8fffffffffffffffc7cf9f3c104219aba6dd36f36c48b0682492c238fffffffffffffffc7cf9f38000019aba6dd36f36840204800808228
  | 55 => 0xfffffffffffffffc7cf9f3c38c619aba6dd36f36c5ab87aa4b6c3b8fffffffffffffffc7cf9f3c084119aba6dd36f36c4038482480e268fffffffffffffffc7cf9f3a2ca599aba6dd36f36a722c5e90e4b3ecfffffffffffffffc7cf9f3a2c8019aba6dd36f36a722c5e80808328
  | 56 => 0xfffffffffffffffc7cf9f3e0c6199aba6dd36f36e603c4c34c0f26cfffffffffffffffc7cf9f3e0c0019aba6dd36f36e603c4c00808228fffffffffffffffc7cf9f3e3ce799aba6dd36f36e7abc7eb4f6f3fcfffffffffffffffc7cf9f3c388019aba6dd36f36c5ab87a80808328
  | 57 => 0xfffffffffffffffc7cf9f3e3ce799aba6dd36f36e7abc7eb4f6f3fcfffffffffffffffc7cf9f3e3cc619aba6dd36f36e7abc7ea4b6c3b8fffffffffffffffc7cf9f3e306619aba6dd36f36e7ab06834f6c2b8fffffffffffffffc7cf9f3e2ce599aba6dd36f36e723c5eb4e4f3ec
  | 58 => 0xfffffffffffffffe7ee50a73e9559ebb7d08c08c67ebd7f822c2bc2fffffffffffffffe4e9d3a72ef5d861b18d8c78c6363d17b66cfbc6fffffffffffffffd7cf9f3ebce79dbbe6df36f36f7bbe7ebcf6f3fcfffffffffffffffd7ce0006bc801dbbe6d20000077bbe7e88000100
  | 59 => 0xfffffffffffffffeffee1c77fb9fbefbff4c92c96fefdffd3493d47fffffffffffffffedfbf7ef6ffdfae7bbbdddfddef67d9ff7edffcffffffffffffffffedfb83076fe19ae7bbbd007006f67d9ff440f144fffffffffffffffe7efdfbf3ef7d9ebb7ddbefbee7ebd7fb6fefbfe
  | 60 => 0xfffffffffffffffeffbffef7ffffbefbbbdfffddefefdbff7ffffdffffffffffffffffeff1ffc77f7ffbefb92dfffc96fefda577fffcd7fffffffffffffffefffffff7ffffbefbffdfffffefefdfff7fffffffffffffffffffffeffffffb4f39fbefbffdfffffae46dcd53c9be6f
  | 61 => 0xfffffffffffffffefffffff707e1befbffdfffffefef06837ffc2b8fffffffffffffffefffffff6ffdfbefbffdfffffef67ddff7edffeffffffffffffffffefffffff4f79fbefbffdfffffee47dcd77c9fe6ffffffffffffffffeffef5ef7fbdfbefbff4ddaddefefdffd3ed3fcf
  | 62 => 0xffffffffffffffff6ed8307bee19d79f5cf0070073fbf77bc40f144ffffffffffffffff0c1c30580501c51e00f8870050532002e08c000fffffffffffffffefffffff7ffffbefbffdfffffefefdfff7fffffffffffffffffffffefffffff7ffffbefbffdfffffefefdfff7ffffff
  | 63 => 0xffffffffffffffff7ce0005b0001dfbe6d20000055fb26808000000ffffffffffffffff7ad9c07bae61dfb75cf3680077fbb73bcf64190ffffffffffffffff7019c07b0661dfa400f3680077f92203cf64090ffffffffffffffff7ef4287bed15dfbf7db8858877fbf7fae08e942
  | 64 => 0xffffffffffffffff7cfdf3db8d71dfbe6dfbef36d5fba7aaebee3f8ffffffffffffffff7cfdf3db0561dfbe6dfbef36d5fb2682ebec2b8ffffffffffffffff7cf9f3db0461dfbe6df36f36d5fb2682cb6c2b8ffffffffffffffff7ce0005b8801dfbe6d20000055fba7a88000100
  | 65 => 0xffffffffffffffff7ed9f07bee79dfbf5cf36f0077fbf77bcf6f1d4ffffffffffffffff7efdf3dbad61dfbf7dfbef36d5fbb7baebec3b8ffffffffffffffff7efdfbdba575dfbf7dfbefbed5fbb692ebeeafaffffffffffffffff7cfdf3fbc779dfbe6dfbef36f7fbe6c3efef2fc
  | 66 => 0xffffffffffffffff8f1e3c7cf79fe55f92fc97c97a57f857f49fc47ffffffffffffffff7ef9f3fbee79dfbf7df36f36f7fbf7fbcf6f3fcffffffffffffffff7ef9f3fbae61dfbf7df36f36f7fbb7bbcf6c3b8ffffffffffffffff7ef9f3fbee19dfbf7df36f36f7fbf7fbcc0f36c
  | 67 => 0xffffffffffffffff801e007c0781e54400fc90007a552003f494000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0007ff801ffffff2000007ffffffc8000100fffffffffffffffffffffffff7fffffffffffffffffffed7ffffeff
  | 68 => 0xffffffffffffffff8f1e3c1c3187e55f92fc97c918563814b098c03ffffffffffffffff8f0e1c7cf39fe55f926c92c97a57f855b493c47ffffffffffffffff8f00007cf001e55f922000007a57f8548000000ffffffffffffffff871e1c7cf79fe54d92fc92c97a55f857f497c47
  | 69 => 0xffffffffffffffff8f1e3c7cf79fe55f92fc97c97a57f857f49fc47ffffffffffffffff8f060c7cf187e55f922c90c97a57f854b090c03ffffffffffffffff8f1e3c7cf79fe55f92fc97c97a57f857f49fc47ffffffffffffffff8f1e3c34f39fe55f92fc97c92a46d855349bc47
  | 70 => 0xffffffffffffffffcf80007ef801e75f9a2000007b77f97c8000100ffffffffffffffffaf5ebd7df7bff5dfd6feb7eb7adffe57f5bfc77ffffffffffffffffaf5ebd7df7bff5dfd6feb7eb7adffe57f5bfc77ffffffffffffffff8f1ebd7cf7bfe55f92feb7eb7a57f857f5bfc77
  | 71 => 0xffffffffffffffffdfa952fefa59ef7fbb614a14ff77f9fd8e433ccffffffffffffffffdfa0007ef801ef7fbb2000007f77f9fc8000100ffffffffffffffffcf9f3e7effdfe75f9afcd7cd7b77f97ff6dffc7ffffffffffffffffcf850a7ef955e75f9a28c08c7b77f97ca2c2bc2
  | 72 => 0xffffffffffffffffdfaf5efefbdfef7fbb6ddaddff77f9fdbed3fcfffffffffffffffffdfa0007ef801ef7fbb2000007f77f9fc8000100ffffffffffffffffdcbf72fecfd9ef7e29fddf14ff77e1ebfedf3ccffffffffffffffffdfbf7efeffdfef7fbbfddfddff77f9fffedffcf
  | 73 => 0xffffffffffffffffdfbf7efe07c1ef7fbbfddfddff772083fedc288ffffffffffffffffdfbf7ee2ce59ef7fbbfddfdde723c1eb4e4f3ccffffffffffffffffdfbf7e800001ef7fbbfddfdd840200800808208ffffffffffffffffdfbe3c7eff9fef7fbbfc97c97f77f9fff49fd47
  | 74 => 0xffffffffffffffffefc0007ff801f7dfde2000007bffff7c8000100ffffffffffffffffef1fbc7ff7fff7df92fef7c97bfffa57f7ffcd7ffffffffffffffffe01f807f07e1f7c400fef0007bfd2203f7f4090ffffffffffffffffdfbf7efeffdfef7fbbfddfddff77f9fffedffcf
  | 75 => 0xffffffffffffffffefdfbf7ffffff7dfdefef7ef7bffff7ff7ffff7ffffffffffffffffefdfbf7ff7fff7dfdefef7ef7bfffe57f7ffef7ffffffffffffffffefde3c7fff9ff7dfdefc97c97bffff7ff49fd47ffffffffffffffffefd1a37ffc71f7dfdeb265267bffff7ec36e3f0
  | 76 => 0xffffffffffffffffffff7effffdffffffffddfddfffffffffedffcfffffffffffffffffefde3c7fff9ff7dfdefc97c97bffff7ff49fd47ffffffffffffffffefdfbf7ffffff7dfdefef7ef7bffff7ff7ffff7ffffffffffffffffefc0007ff801f7dfde2000007bffff7c8000100
  | 77 => 0xfffffffffffffffffcfff3ff07e1fffe6dffff36ffff2683fffc2b8fffffffffffffffffcfff3fc0781fffe6dffff36fe572483fc9c228fffffffffffffffff7bfdeffffffffedbbfffaddfffdfbfffff7fdffffffffffffffffff7bfc07fffe1ffedbbfff8007ffdfbfffff4190
  | 78 => 0xffffffffffffffffffffffb6fbdfffffffffffffaf66ddfd3edbfeffffffffffffffffffffe3c7fff9ffffffffc97c97ffffffff49fd47ffffffffffffffffffe0007ff801ffffff2000007ffffffc8000100fffffffffffffffffffffffcf79ffffffffffffffe57fcd7fc9fe6f
  | 79 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff07e1ffffffffffffffff2683fffc2b8ffffffffffffffffffffffffff9ffffffffffffffffffffffc9ff6ffffffffffffffffffffffffcf79ffffffffffffffe57fcd7fc9fe6f
  | 80 => 0xfffffffffffffffff31fcc7f37e7ffe592fff8c97ffd3a17fff4c93fffffffffffffffff01fc07f07e1ffe400fff8007ffd2203fff4090fffffffffffffffff011807f0461ffe400b260007ffd2202c364090fffffffffffffffffffffffff7fffffffffffffffffffed7ffffeff
  | 81 => 0xfffffffffffffffff29fca7faff5ffe518fff88c7ffdb33bfff6bd2fffffffffffffffff280007fa801ffe5182000007ffdb3388000100fffffffffffffffff85fe17f07e1fff644fffd227fff2603fffc0b0fffffffffffffffff53fd4ff57ebffeca3fffa51fffd6ac7fff549d
  | 82 => 0xfffffffffffffffff7a0007ff801ffedbb2000007ffdfbfc8000100fffffffffffffffff71fdc7ff7ffffed92fffac97ffdfa57fff7cd7fffffffffffffffff4bfd2ffcff9ffec29fffa14fffde3ebfff73dcfffffffffffffffff4a0007fc801ffec292000007ffde3e88000100
  | 83 => 0xfffffffffffffffff7bfdee3ce79ffedbbfffadde7a9c3eb4f673dcfffffffffffffffff7bfc07fffe1ffedbbfff8007ffdfbfffff4190fffffffffffffffff7a0007ff801ffedbb2000007ffdfbfc8000100fffffffffffffffff7bfdeffffffffedbbfffaddfffdfbfffff7fdf
  | 84 => 0xfffffffffffffffff7bfdeffffffffedbbfffaddfffdfbfffff7fdffffffffffffffffff7bfdefff7ffffedbbfffaddfffdfad7fff7edffffffffffffffffff7bfdeff37e7ffedbbfffaddfffd3a97fff4e9bfffffffffffffffff7bfdefcf79fffedbbfffaddfe55f8d7fc97e4f
  | 85 => 0xfffffffffffffffffadfeb7faff5fff75cfffdae7fffb73bfffebf2fffffffffffffffffac0007fa801fff75c2000007fffb7388000100fffffffffffffffff8dfe37f8ff1fff64cfffd267fffa72bfffe3f0fffffffffffffffff8c0007f8801fff64c2000007fffa7288000100
  | 86 => 0xfffffffffffffffffcfff3b6cbd9fffe6dffff36af66c5e93edb3ecfffffffffffffffffcfff3b4c399fffe6dffff36ae46c4c13c9b26cfffffffffffffffffce0007fc801fffe6d2000007fffe7e88000100fffffffffffffffffadfc07fafe1fff75cfff8007fffb73bfff4190
  | 87 => 0xffffffffffffffffffb8307ffe19ffffbbf007007ffffbffc40f144fffffffffffffffffcfff3ffcff9fffe6dffff36ffffe7ebffff3fcfffffffffffffffffcfff3ffc7f9fffe6dffff36ffffe6c3ffff2fcfffffffffffffffffcfff3fcc799fffe6dffff36fe57e4c3fc9f26c
  | 88 => 0xffffffffffffffffff1ffc63c679ffff92ffffc967abc2434f6f0d4ffffffffffffffffff1ffc36f3dfffff92ffffc92f66d8553edbcc7fffffffffffffffffffffffff7fffffffffffffffffffed7ffffeffffffffffffffffffffee1c7ffb9fffffff6c92c97ffffffdb493d47
  | 89 => 0xffffffffffffffffffe00036f801ffffff2000002f66ddfc0000100ffffffffffffffffffe00034f001ffffff2000002e46dcd40000000ffffffffffffffffffe0001c3001ffffff2000001c563c948000000ffffffffffffffffff1ffc7ff7ffffff92ffffc97ffffa57ffffcd7
  | 90 => 0xffffffffffffffffffe0007ff801ffffff2000007ffffffc8000100ffffffffffffffffffe0007cf001ffffff2000007e57fcd48000000ffffffffffffffffffe0005b8801ffffff20000055fba7a88000100ffffffffffffffffffe0005ba801ffffff20000055fbb7b88000100
  | 91 => 0xffffffffffffffffffef5efffbdfffffff6ddaddfffffffdbed3fcfffffffffffffffffffee1c7ffb9fffffff6c92c97ffffffdb493d47ffffffffffffffffffed52fff941ffffff69ca14fffffffcaac0388fffffffffffffffffff0a17ffc21ffffffb225227ffffffec12c130
  | 92 => 0xfffffffffffffffffff8307ffe19fffffff007007fffffffc40f144fffffffffffffffffff1a37ffc71ffffffb265267ffffffec36e3f0fffffffffffffffffff1a37ffc61ffffffb265267ffffffec36c3b0fffffffffffffffffff0207ffc11ffffffb005007ffffffec00e140
  | 93 => 0xfffffffffffffffffff9f3fffe61fffffff36f36ffffffffcf6c3b8fffffffffffffffffff9f3fffe19fffffff36f36ffffffffcc0f36cfffffffffffffffffff9f3fffa19fffffff36f36fffffffd8c0b36cfffffffffffffffffff9f07ffe79fffffff36f007fffffffcf6f1d4
  | 94 => 0xffffffffffffffffffffff800001ffffffffffff840204800808228fffffffffffffffffffe3c7fff9ffffffffc97c97ffffffff49fd47fffffffffffffffffffdf3fffd61fffffffbef36fffffffeebec3b8fffffffffffffffffffffffffb9ffffffffffffffffffffdbc9bf6f
  | 95 => 0xffffffffffffffffffffffa2ca59ffffffffffffa722c5e90e4b3ecffffffffffffffffffffff92a955ffffffffffff856295b82acabeaffffffffffffffffffffffc90421ffffffffffffd49b2682c92c238ffffffffffffffffffffff9c3187ffffffffffff9c563c94b898e2b
  | 96 => 0xffffffffffffffffffffffb6f801ffffffffffffaf66ddfc0808328ffffffffffffffffffffffb6fbdfffffffffffffaf66ddfd3edbfefffffffffffffffffffffffb6fb9fffffffffffffaf66ddfd3c9bf6fffffffffffffffffffffffb4f39fffffffffffffae46dcd53c9be6f
  | 97 => 0xffffffffffffffffffffffdbad75ffffffffffffd5fbb7baebeebfaffffffffffffffffffffffd8a515ffffffffffffd453b492e88ea6affffffffffffffffffffffc38c71ffffffffffffc5ab87aa4b6e3f8ffffffffffffffffffffffb6fbdfffffffffffffaf66ddfd3edbfef
  | 98 => 0xffffffffffffffffffffffdb8d71ffffffffffffd5fba7aaebee3f8ffffffffffffffffffffffdbad61ffffffffffffd5fbb7baebec3b8ffffffffffffffffffffffdba575ffffffffffffd5fbb692ebeeafaffffffffffffffffffffffdb0561ffffffffffffd5fb2682ebec2b8
  | 99 => 0xffffffffffffffffffffffe0c619ffffffffffffe603c4c34c0f26cfffffffffffffffffffffffffbdffffffffffffffffffffdbedbfeffffffffffffffffffffffffff7fffffffffffffffffffed7ffffeffffffffffffffffffffffffdba801ffffffffffffd5fbb7b88808328
  | 100 => 0xfffffffffffffffffffffffcf79ffffffffffffffe57fcd7fc9fe6ffffffffffffffffffffffffcf001fffffffffffffe57fcd48808228ffffffffffffffffffffffe3ce79ffffffffffffe7abc7eb4f6f3fcffffffffffffffffffffffe3c801ffffffffffffe7abc7e80808328
  | 101 => 0xffffffffffffffffffffffff07e1ffffffffffffffff2683fffc2b8ffffffffffffffffffffffffff9ffffffffffffffffffffffc9ff6ffffffffffffffffffffffffeffdfffffffffffffff77fdfffedffef
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x8ab7d789d4
  | 4, 0 => 0xbd446046e2c2c56028a371616d72f8118cb0b6b8ac095a415a6c56046e2c2dca2b02341616e315811b8b0b4196b613a585b5c56086e2c2dae2b063716162b0d811b8b0b6e8ac08dc5858ac0a006e2c2dae2b03359616d710811b8b0b4297b611658591456046e2c2cae2b02371616d7158129cb0b6b8ac08d8585b5c56046d2c2dae2b0e371216d7407d1b8b0b6b8ac14dc5859bc55146e2c2dc22b02371616c936451b8b0b6b85c08dc585b7c56046e28adae2b02561b96d712811b8b0b6b9c204dc585
  | 4, 1 => 0x16b97408dc585b6c56046e2c2c55fee64e9616a7156c2fcdcb738ac08dc585bcc55fe6e2c2d0a708a371616d72d811b8b0b548ac08dc585b7c55b0bd372c55be9d419616d715861b8b0b6b94408dc4a5
  | 5, 0 => 0xb5c55b0ad40905a85286c228dc4a6c45ae2a8137131a9b156c204dc586b9455b08134161af76b73adcfe586b5c5608e74e961ad7158339d3a586b5c56046e2c051ad715811b8b0416a1455f6d837161a852f6c228c6586005ae046e2c0516f76f8ab9d7a6e68ac3604e74e961a85157f360dc586b745604e74e961a85156da28dc586a1455b0ad45105a85156c2e4dc586b5c56230237161ad71578204dc586b5c56046e2c0edad71581330dc586b5cbe2b0237161add156c204dc586b5d022b0237161ad71587408dc586b5d0a709d37161ad7156fa75085869145604e74e961ad7106c204dc586
  | 5, 1 => 0xb7c55ced85ea75af76b90204dc4a6bdd09ceb63f961a85156c2a5146e600456046e2c0256d7158639d3a586005ae2b022c0b96d715811b8b04a6b95ae2b0237161af56b8ac08dc586bdd0a2b0937161ad7288139d3a4a6c05ae7e8137161ad7156c208dc586bddadceb53f961af74290228dc4a6bd44604e74e961ad7156c2dcdc586b5ca1b08137129ad715811b8b0486bd445b08137161adf6b8ac08dc586b850a5ed84e961ad715813fcdc586b5ca22b0237161b01429fa28dc586b5c56046e31961ad73873b4d3a586b5cbdb08131961ad715811b8d0586b5c56046e35961ad7156da04dc586
  | 5, 2 => 0xb5c2e04e74e961ad7156c210dc586b5c56046e2c11da85368aa28dc586b7c5604e74e945ad715811b8b02e6b5c4a04e74e961ad73873a7502586b7c55b08137145ad715812b4dc586b5c49b08137161adb158139d3a586005ae2a6e2c0556d7158139d10586005ae2b02370ed6ab156c228ca586b5c5604e64e961ae7158139d3a586bcc55fee74e961a2ad845200dc586bdd0a44a64e929af36b8ac08dc586b5c5604e747161a53156c228dc586b5c5604e14e961a853873a7514586b9c55b08137161af74273ac53a536b5c55ce9540955ad72d6c204dc586a1455b0bf37161aa9156c204dc586
  | 5, 3 => 0xaa455b09d32961af74273ae4fe586b5c56046e2c145a85227839d3a586bddae2aa74091dae74297b613a586b5c561ce74e921ad7407d39d3a586bdc55fae04e961a57156c204dc586b5c55b0a740961a85106c228dc586b5c560ae74e961af7428ac20dc586b950a5ad84e961af542963613a586bdd0a2aa74511daf7429ea28dc586a5455b08a37161aa7156c228dc4d6b8455b08137161a85156c29d14586a14a9b08a37161ad715813e8dc586bdd0a7eb937161a852273b1d3a4a6b5c5604d737161ac90f6c228dc586b5c56046e2c025ad7156c2f4dc586a1361628a37161ad715811b8b0156
  | 5, 4 => 0xbddae7eb737161ad71581c08dc58691455b08137161a851578228dc586
  | 6, 0 => 0xa1455b08a371605cf58a1455b08a37161ef7429439d3a78253deed74298b9ce6587bdd0a2ae772a30b0f6ba14bdb0cc4e961e85156c34d146e2c3d0a2ad856a28dc587bdd5a8515739fcb0f7cb5d462ae74e961e85156c228dc5805bdae852073b613a4a7bdd0a2ae763274a6f7bb5d0a2aad4e931ef76b8ab9d7a6e2c3dee84e74e978b8587005eed715409b898d93b5d0a7ee54e961ef74273ac5146e2c3dae85106c274dc587bddae8515571b8b0f7bb5c81ce9d40929eab428ab61146e2c3dee851573b153a5870050a2ad8451b876d7ba5d0a2ae74e931ef759a14a1ce9d253deed71573a5102587a14ca2ad8451b8b0f7ba1455a28a37161c01158139d3a5804b50a45156c274dc587
  | 6, 1 => 0xbdd0a3d157ca748ef7ca148a2ae74e961ef71573a74fa7c2c3802d71573a74b0156b5c55b0ad409b8b0f7ba1455ca8a37161e85156c228dc5823bd0a2b0f6c228dc587005ae2b0273a7476c008ab61146e2c02daf74291455ce872c3dee9b428ab9d3a4c7bddda853f71a74b0f7b8ab9d027f3e961ef96ba5455ce9d2c3dee951573a28dc587b5d0a2ad83d9b8b0e00a1455b06e2c09daf36b8ac09ce9d2c3deed7428ab94fe587bddae2ae74da04b0e00b5c55b081370edaf7428aab5146e23bdee85259139d3a4a7bdd3685157ca748ef7bb5c55a28137161e85156c3513a8a2c3dee851573a9d14587b5d0a5ee76c1d0b0f6ba1455e09d37161ef7429139d969d253e12851573a7514557
  | 6, 2 => 0xbddae2ae74ba04b0f428ab61146e2c135ed7158139d3a5823bd0a2ad863228dc587c9dee853f451b8b0f7bb5d0a2add56a75ef76ba1455146e263dee2ae73f9f4f8587b5d0a5ed83a1b8b0f7b91455ce8137161ef73973a750258253dae2ad8409b8b0477b5d0a59156c274b0f7bb5c55ce8f42161ed74297b613a632c3dee8515853553a587bdd0a2b0a70274b0f6ba1455b69d37161ef76b8aab5026e23bdeed7428ab9d76447a14a244e76c27494f6ba1455b0ad4e905ef72b8ab9d026e2c3deed71573a9d02587be5ae851073a74b0f7ba1441ce8a37161e9b428ab613a6e2c3e12d71573a7502557b5c55b081371605cf93b5c55ce9540961ef7289139d3a81253e26d71573a7504587
  | 6, 3 => 0xbdd0a7ee75ca74b0f93bddae7e8137161ef76b9a455ce9d2c3dae2b0273b5d3a587c05ae852f73a74b0f7ba145614d24e961ef94da1455ce9d2c3dee84e73f9f4b04a7bddae851573b0488f80acd0a2ae74e961ef74da14fd989d2c3deed1428ab9cfe587b5c5604e74e96012f80b5d0a7e9d37161ed71573b617a9d2c3dae2ad86ba04dc587bdd0a611573a1cb0f64a1455b08a37161ed75d8ab9db69d2c3dee9b428ab9cfe587a139db0b14ea28b0e00005ae2b02371616d7158139d3a580abdee851573b113a587c25ae853f71a74b0f7bb5d0a2ae756a15ed7156c204dc5804bdee9b428ab9d3a557b5d0a50d84e9b894f7ba1455c08a37161ed71573b613a842c3dee8515451c8b0477
  | 6, 4 => 0xbdd0a2b0873a74b0f428ab61146e32961ef96ba14a1ce9d253dee852873a28dc4a7b5d0a5ad84e9b8b0f6bad50a2ae74e961c017bb5d0a2a9d1eb632851573a7114587bddae852873a1c94f7ba14fda49d45161ef7429eb9d3a8a2c3e06851573a7514587aa50a2ad84e9b8b0f7ba1455cec043961ef7428ac1dce9d2c3dee851573ae8fe587a5455ced84ea28b0f7ba1455146e2c131ef76ba14813a6e253dae851573b753a557b5d0a2aad55a748ef6ba14f1cedb4e961ef748a1455f29d23b802d7158139cdc586bdd0a2afb739b8b0f7ba14bdce8a31961f276ba14edce9d2c3deed7428ab515a9d7bddae2a81391608ef6b8ac09f4e74e961ef7428ab9d5a8a20bdee851573ae4dc587
  | 6, 5 => 0xbddae2a813716022f8ab5c55ce9d42161ef7428ab9d3a8a2b3deed71573adcdc587bddae7ee75ba74b0f7ba14e62ae54e961ef1428abc1ce9d2c3dee851557a28dc587bddae50e7409b894f228ab9db09d40961ef7428ab8d146e2c3d0a2af073a7514587bdd0a7ee34ea28b0e00a1361146e2c051ad7158139d3a5828bdae85156c1b8b0307bddae2a813716098f6ba1455b0b437161ef76ba2455ce7f2c3dae85156c214dc587a1455b08a3716076f6b8ab61026e2c145e85156c331146e2c3d0a5f156c228dc587bdd0a7e8a3716094f7bb5cbdce8131961e851073b613a8a2c3dee852273b453a4a7b5d0a2ae74ea54aaf7ba1455146e2c045ef76ca1465ce9d2c3deed71573ab502417
  | 6, 6 => 0xbddae952f73a74b0f7bb5c55c68137161ed7157839d3a812c3deed73f71a7502587005adb0813716028d7bb5d0a2aa84e931ef7428ab75146e2c3dae2b0273a74b03b7b5c5604e766274b0f7bb5d0a2ae756275ed7408ac09ce9d2c3dae2b116c204dc587bdd0a2ae74f274b0f6b8ac3a04e74e961ef76ba1485ce9d253dae85156c318dc587b5c55b0813716076f7ba1455cec64e939ed7156c331026e2c3dae5f156c204dc587bdd7e851573a74b0f7bb5d0a2ae75d909e85156c228dc580a3deed71573a08dc587bdd36852873a7494f7bb5cfd026e2c129e85156c3553a8a2c3dee2ae7451fcf8587bdd0a6515851b8b0f7bb5d0a2ae765111e85156c228dc5820bdee851573b193a4b7
  | 6, 7 => 0xa14a1ced84ea2894f6b8ab61026e31961ef76b8cb9d3a812c3dee44e74ea04b04a7bddae2add409b8b0f6b8ab61026e34161ed7428abc1ce9d23bdae85156c2b53a477b5c5604e74e96028f7bb5cb5ce8137161ef7428ab9d429d2c3d4e85156c228dc587b5d0a2ad84e998b0f7bb5d0a2ae75c161ed7156c204dc580a3d0a2afb73b613a587bddae851573b0486e00b5c09ce9d2c051a85288ab61146e2c3deed74273ac10e587bdd09ce8a3f96094f7ba1455ce8a35961ed7156c204dc5820bd0a2ae76da7514587a1455ced85ca74b0f7ba14fe648a37161ed71588c09ce9d2c3802d71581274b0186bdd628515851b8b0f428ab61146e31961ef7428cb9d3a8a2c3daec3157839d3a587
  | 6, 8 => 0xb5d0a2ad8449b8b0f6b8ac09ce9d2c121ef76ba14554a9d2c3dee8515451b894477bdd0a64e7451fcb0f6fb5c5604e74e961ef7428aa28dc5824bdee851552228dc587c9d0a2ae74e228b0f6b8ac09fee74e961c016ba14e1ce9d2c35ae51158139d3a587bdd0a4115451b8b0f96b5d0a7ee34e961edf6b8ab61026e2c3dee9b428abc53a587a1455b08d451b8b0f80a1455ce8a37161f01429fb9d3a8a2c380285156c228b02e6a1455b08a3716094f6ba1465ced84e961ef758a139d629d2c3d0a44e76c274b04a7b5ca22ad8409b8b0f80b5d0a2ae743961ef76b73a04fe58253e32f7428ac28dc587b5c55cedb4ea04b0f6ba14a1e0e74e961ed74e8ab613a6e2c3dee85156a228dc587
  | 6, 9 => 0xbddadce7f3e16094f7bb5d0a2ae54e931ef76b90455026e2c3dee852d739fcfa587bdda6851573a1cb0f7bb5d0a20f94e91def76ba7455ce7f2c3dee851584b9d3a587c65ee84e758a74b0f80b5c55ce8137161ef76ba1455026e263e02d73f73a7502587bddae8515579b8b0f7bb5c55cebe4e961e852b8ab613a6e2c3802d7156c204b02e6b5c55b0813716094f6b8ab9db09d41161ed7428ab614e9d2c3802f7428aa28dc4c6c9dae853e73a74b0f7ba1481ce9d45129f096ba14fdce9d2abdee851873a7514587b95ae2ad8409b8b0f7ba148a2af94e91def56b8ab61026e2c3dee851573b0d3a587c6dae2ae75ba74b0f6b8ab9db0b74e961ed72873b613a81253deed71573a4902587
  | 6, 10 => 0x5eec1428ab9d3a587bddae2ae7421b8b0f7bb5c55ce8134961f016baec55ce9d2c3deed715409b894477bddae851553a748ef7bb5d0a2af84e91df016ba14e9ce9d2c3df2d74e8ab9d3a587c250a2ae74ea28a6f80a6d0a2ae74e961ed7158139d3a582538022ad8409b8b0096bad0a2ae76da74b0f6ba5455b09d37161ef76ba74fd989d2c3dead7158139d3a587
  | 7, 0 => 0xcb5eed7428abe53a478bddae851573a74cc588005ee85152c08830097bdd0a2ae74ea28b0328005ee84e74e8ec2809700536851573b613a587bdd0a451573a74f6588005ee852273a74b04a7bddae2ae7409b8b0148bddae8515739fcb02b8bddae851573b893a588c25eed7429439d3a4a8bddae851573b693a588bddaea7429fb313a588005ee9b4273a74b0147bddae851573a74b0348b5d0a2ae76c2b53a588be5ae85288ab9d3a588bdd0a511573a28dc588bddae851573a74d2588bddae851573a74ce5880050a2ae74e96012047bddae951573a7514588bdd0a2af94ea28b0478bddae85154e9b894478bddae2ae7409b8b0418005ee2ae74e96014097005ee852873a75144a7ca5ee851573a7514588005ee85154e8ec30097005ee2ae74ea0476097c85eed71573a7502588
  | 7, 1 => 0x5ee951573a74b0097c05ae851573a75265880050a2ae76c16044097bdd36851573a74b0148c05ae851573b6d3a588005eed74e8ab9d3a3b7005eed7428aa74dc4c7bdd0a2ae74ea28b04c800602d71573a74b00b7bddae851573b413a588005eed742739fcb04a7005ee84e72c08828097bddae851573b093a588005ae851573b6d3a587b5d0a2ae76c274b02e8bddae751573a7502588bddae85157e39d3a588bddae853f73a74b0558bddae851573a74b0288bdd09cec658a7514588bddae851573a7528588005eed7428cb9d3a5870050a2ae76c27476097bdd0a451573b453a588005ee851573a28e4587c9dee9b428ab9d3a588be5aea7428ab9d3a588bdd4e851573a28dc588bddae851573a74b0398be5ee851573a7514588bddae851573a74b02a8bddae851a88b9d3a588
  | 7, 2 => 0xbddae851573a1cb04a8005eed7429427494187005eed72873a75024a7b5d0a351573b613a588ca5eed71573a7502588005f2d7428a96044187b5d0a2ae76c274b0408005eed7428aba53a327bdd0a2ae75127514588bddae851c8ab9d3a588bddae9d1573a74dc588bddae853f6627514588bddae2ae7409b8c6588bdd0a2ae74ea28b0538bddae851573a290e588bdd36851573a74b0188005eed7428abe48e227005ee85154e978b0187bddae2ae74ea04b00d8005eed74e8ab9cb0227b5d0a751573b613a588005f2d7428aa7476187bddae851573a74c4588bddae2ae7409b8d0588bdd66851573a74e8588bddae851573a28fe588bddae851073a7514588bdd0a2ae76927514588cb5eed7428ab9d3a4c8bddae351573a7502588bddae851573ab53a478bdd0a2ae74ea1d0c588
  | 7, 3 => 0xa1455ced84ea28b03b8b5c55ced84ea04b0518a1455ced86627514588005ee2a9d2c06016097005eed71573a7504587bdd0a2ae746a28dc588005ae852873b613a4a7c05ae851573b5d3a588005eed7428ab9cb02b7005eed71573a04e45870050a2a9d2c0601208700455ce9d4096012087be5eed71573a7502588bddae851568a74dc588005ee851573a28b02e7be5ae851573a74b04a8bdd0a2ae7451b8b04a8bdd0a7ee74ea28b04a8005ee8515739fcb0097005ee851073a74b0097bdd0a671573a7514588bddae2ae74ea04b0328005eed7428ab9c98227bddae95157cb9d3a588bddae851573a74b0468bddae511573a04dc588bdd0a371573a74b0448b5d0a2ae76c274b00d8005eed71573add3a587be5ae851573a7514588bddae2af94ea04b0478bdd0a2ae74ea28b0118
  | 7, 4 => 0x50a2ad84ea28b0187be5aecb428ab9d3a588bdd0a2ae74e9fcfa588005ee851573a7476277b5d0a2ae76c274b0308bddae85218ab9d3a588005f2851573a74b0097005edce9d2c05016097bddae851573a74b0358bddae85153a1b8b0478b5d0a2ae76c274b0328005eed71573a74760a7bdd0a45157cb9d3a58800509ce9d2c05012087005ee849d4516030147cb64ed7429fb9d3a588005ae85156c228dc587bddae2ae74ea04b04c8c9dae851573b753a588bdd0a2ae75027514588bdd0a2ae74ea28b00c8bddae851573a7536588bdd3685288ab9d3a588bdd0a2ae74ea28b0508b5d0a2ae76c2d13a588005ee853f66274b0097005ee85157439d3a3b7b5d5685156c274dc588bddaebd429439d3a4a8005ae85156c274dc3b7005ee851573a1cb0097b5d0a2ae76c2750a588
  | 7, 5 => 0xc3deed7428ab9cfe588005ae851573b6076227bdd0a2ae74ea28b0558005f2d7154e960300b7bddae2ae74ea04b0118005ee851573a6114587005eed742738ec44147bdd0a451573a74b0448bddae85278ab9d3a588c25ee85398ab9d3a588bdd0a2ae757a7514588bdd1a851573a74b0448bddae852873a7494188005eed7157ca748e0b7005ee2ae74ea28760b7005ae85157396044047bdd0a2ae771a7514588bddae851573a24dc58800509ced84ea28b0147005ae85157ca748e087b5d0a2ad856a74dc5880050a2ae74ea2876087bddae85107cb9d3a588005ae9d1573a74b0087005eed7428a8ec44187bddae851573a74b02f800602d7429fb9d3a587bddae851573a74b01a800455ced84e96016097bddae851573a74b0218005ae851573a7476047bddae85157539d3a588
  | 7, 6 => 0xbddae853f66274b0448bddae851573a1cb0448b5d0a2ae76c228dc588bddaec7428ab9d3a588005eed74a8ab9cb0227b5d0a2ae76c274b0118b5d0a2ae76c3193a588b5c55ced84ea04b03b8bddae851556a74dc478b5c55ced86627502588005eed71573a74980b7c25eed7428abc53a588005ae851573a74b0067a1455ced84ea28b0148bddae8515739fcb0448005ae851573a7498087bddae851073a74b0448bdd0a571573a74dc588bddae851573a74b2588005eed71573a04b02e7bddae2ae7409b8b04a8bddae851573a9d3a588bddae7ee74ea04b04a8cb5ee85228ab9d3a588bddae85157c39d3a588bddae851573a74ec588005ee851578a7514587bddae851573a74b0368005eed74a8ab9d3a3b7bdd0a65158539d3a588b5d0a2ad84e9b8b02e8c9dae851573a752a588
  | 7, 7 => 0xbddae851573a74b01f8bddae851579b9d3a588bddae85157ca74e8478005ee731573a7502587bdd0a2ae76ea7514588b5d0a2ad84e9b8b0478005eed7428ab9cfe3b7005eed7428839d3a3b7b5d0a2ae76c274b0508bddae9d1573a74e8588bddae851576b9d3a588005ee85228ab9cb0227005ae2ad84e9b8b00b7bddaea7429439d3a4a8c1deed71573a7502588bddae853a73a74b04a8cb5eed7429fb313a588be5ae851573a74b0448005eed7429039d3a4a7b5c5622e76c27502588005ae2ad84ea04b0187bdd36851573a74b04a8005ee2ae7409b8b0097bdd0a731573a74b03b8bddae951573a74dc588bddae851573ae53a588bddae851573b813a588005ee85228ab9d3a3b7005eed69d4096030147bddae851577b9d3a588005eed7428cb9d3a3b7cb5eed7428ab9cfe588
  | 7, 8 => 0x5ae84e74e8ec28087005ee853973a74b0147005eed7428839cb0227005eed71573a6102587bdd0a651573a28dc588005ae2ae74e96016047bddae851573a74e0588bdd0a7f3273a7514588bdd0a651573b193a588005eed7429fb313a3b7bdd6285158539d3a588005ee2ae74e9604e0b7005eed7428abe53a3e7bdd0a451573a74dc588005eed7428ab9d0e3b7c25eeb3428ab9d3a588bddae851573a1ce6588005eed7154e8ec300b70050a2ae74e9604e087bdd0a2ae74ea28b0008bddae491573a7502588bddae2ae771a7502588005ae84d84e96030147005ae2ae74e96014087005adced84ea04b0147bdd0a2ae74e980bc588005ae85154e8ec30087cb5ee851573a28dc588bddae85157db9d3a588005ae2ae74ea0476087bddae851572a74dc588005ee851573a1d0c587
  | 7, 9 => 0xbddae851573aed3a588bddae852873b453a4a8005f2d7428ab9cb0227005eed6e72c088280b7005ee851573a7114587c75ee851573a7514588c25eed71573a5502588a9d0a2ae76c27514588005ae84e72c08828087bddae852873a74f64a8bddae851573b393a588b5c55ced84ea04b0148cb64e851573a7514588b5d0a491573b613a588005ae2ae76c274760b7005eed7429fb30b0227bddae851573a7526588bddae851073a74dc58800455ce9d4516016087005eed71578a7502587bddae851573a752e588a14a22ae76c27514588bdd56851573a28dc588bddae851573b6d3a588005eed7152c088300b7005f2d7428ab9d3a3b7005eed6e74e8ec280b7005ee851573a28dc3b7bdd0a2ae74ea28b0018bddae2ae74ea04b0558005ae85152c08830087005eed74297b9ce8587
  | 7, 10 => 0xbdd0a2ae75a2c93a588bdd0a2ae7451b8b02e8bdd62851573a28dc5880050a451573a74b0087bddae851573a28e4588bdd62851573b193a588bedee851573a7514588bddae2ae76ea7502588005ee8515739fcfa587bddae851572a74b0478bddae85157b39d3a588b5d0a3b1573b613a588bddae84e7632c53a588bddae851573a752c588bddaec9428abe53a478c25eed7428ab9d5a9d8bddae852f73b313a588c8deed74e8ab9d3a588bddae851573a74b0208bddae851573a74b0248bddae851573a74b0328005ee8515451b8b0477b5d0a2ad86ba74dc588bdd0a2ae756a28dc588bdd66851573a74b03b8bddae9d3f8ab9d3a588bddae852873a75144a8bdd3685157cb9d3a588005ae2ae76c160440b700602851573a7514587005ae951573a74b0087c2dee851573a28dc588
  | 7, 11 => 0x5eed7424e970b0187bddae8515739ecdc588005ae851573a1cb0087bddae85154e9c8b0478005ee8515739b8b0277005ae2a9d2c06016087bdd0a2ae76b27514588005ee85289139d3a4a7c9deeb3428ab9d3a588bddae851073a74b0478b5ca22ae76c27502588bddae99428ab9d3a4c8005eed715739fcb00b7c7dee851573a7514588005eed71573a04dc3b7bddae851573a68dc588bddae851573a74b00e8bddae851573b493a588005ee851585228dc587005ae8515739fcb0087005ae851073a74b0087c6612851573a7514588c65ee85158539d3a588c9deed7429fa74dc588005ee852873a7494097005eeb34273a74b0147bdd0a2ae76a27514588bdd36851573a74b0448cadee851573a7514588bdd0a451573a74b0478bddae2ae74ea04b0008005ee451573a74b00b7
  | 7, 12 => 0xbddae851572b5d3a588b5d9285156c274dc588bddae2ae756a04dc588bddae851573a74b4588bdd4e85398ab9d3a588bddae851573a74ee588bddae851573a74b03f8bdd0a2ae7451b8b0478005f2d71573a74b00b7005ee2ae7451b8b00b7005ee9b428ab9d3a3b700602d7428aa74b0187cb5ae851573b8d3a58800602d71573a7502587bdd0a411573a7514588bdd66851573a74b0148005adce9d2c050160870050a2ae7451b8b0087c05eed7429fb9d3a588bddae851573aecfe588005ae85156c3513a587bddae851573a74f4588c2deed71573a04dc588bddae851973a74b0328bddae853e8ab9d3a588bddae851573a74c04a8bddae951573b5d3a588005eed73f66274b00b700612d7428ab9d3a557bdd0a2ae74ea28b03e8a1455ced84ea28b04a8005ae853f66274b0087
  | 7, 13 => 0xc25eed74e8ab9d3a588005eed7428ab9d3a347c65ee851573a28dc588005eed7424e96030147bddae851f8ab9d3a588bddaea7428abc53a588c65ee851573b193a588b5d0a2ae76c27512588bddae851573b053a588bdd36851573a74dc588bddae851573a74b01b8bddae851573a813a588005ee85157ca7514477bddae851556a74b0478bddae2ae7409b8b02e8bdd0a2ae74ea2894478bddae9f428ab9d3a588c05aebd428ab9d3a588bdd0a2ae74ea28b0578005ee8515738ec44097bedeed71573a7502588bddae85157ca74b0118bddae852073b313a588bdd0a2ae74ea28b0498bdd0a2ae75227514588b5d0a5f1573b613a588005ee9b428ab9cb0227cb5ae851573a74b0558bddae85287cb9d3a4a8bddaea1428ab9d3a588005eed715409b8b0477bddae851573a74c8588
  | 7, 14 => 0x5ee84e758a7514587bddae851573a74f2588005eed7428aa74ba587c05ae851573a74b0188bdd6685288ab9d3a588c8deed74a8ab9d3a588bddae851573abd3a588bddae2ae74ea04b03e8bddae852f73a74c6588b5d0a2ae76c3513a588005ee2a9d4096030097b5c55ced84ea04b04a8cb5eed7429439d3a4a8005ee851573a75144c7005ee853f8aa28dc587c05aecd428ab9d3a588bfdee851573a7514588bdd4e851573b193a8a8bddae851573a1ce8588bddae851573a74b0458bddae851573a74e2588c7deed71573a7502588c15eed7428ab9d3a4c8bdd0a50e74ea28b04a8005ee853973a74b04a7bddae851573ab53a418005f285154ea28b0187005eed71573a7508587bdd0a2f1573a7514588bddae2af473a7502588c25eed7428abe53a478bddae851073b5d3a588
  | 7, 15 => 0xb5d0a411573b613a58800536851573a74b0087bdd0a2ae74ea28c0588bddae851575b9d3a588c8dee85228ab9d3a588bddae851578a7514588bddae852f739d0dc588b5d0a2ae76c274b03e80050a2ad84e9603009700455ced84ea04b0097be5ae851589b9d3a588bddae85154e9b8b04c8bddae9d1573b313a588bddae851573a74b02d8005ee849d2c06028097005edce9d4096028097bddaeaf428ab9cfe588bddae851573a6114588bddae2ae7409b8b0478b5d0a2ae76c3593a588bddae852c8ab9d3a588bddae85268ab9d3a588b5d0a2ad84e9b8b0518b5d0a2ae76c274b0418005eed71573af53a587bddae411573a7502588c25eed7428ab9d3a4c8005ae2ae7409b8b0087bddae853f8ab953a588be5ae851573a74e8588b5d0a2af473b613a588bddaeb9428ab9d3a588
  | 7, 16 => 0xbddae50e74ea04b04a8bdd0a2ae74ea28b04f8005ee84e74ea2876147bddae851573b050e588005eed74e73a74b0147005f2d7154ea04b0187a14ca2ae76c27514588bdd0a2ae768a7514588bdd0a511573a74f0588bddae2f1573a7502588bddae852873a74dc4a8bddae851573a8d3a5880050a2ae74ea28b0047bddae851573a74b0238c8deed7428839d3a588b5d0a2ae76c274b0108005ee2ae74e8ec16097bddae851573a1cb0438bddae85157a39d3a478bddae851573b253a58800509ced84e96028097bddae851588be53a4780050a2ae74e8ec12087005ee85154ea2876187005eed7157ca7502477bdd36851573a74b0478bddae2ae74ea0494478005eed74e8aa74b0187005eed7429439c94227bdd0a2ae763228dc588005ae85156c1d0dc587bdd0a2ae74ea1506588
  | 7, 17 => 0xbddae853f4e9b8b04a8bddae2ae76ba04dc588bddaea7428ab9d5a9d8c9deed7528ab9d3a588bddae851573a1d0c588be5aec9428ab9d3a588bdd92851573a28dc588bddae8515739fcb0428bddae84e74e980b8588005f2d7424e96030147c9dae851573b953a588005eed71573a75024c7bddae851573a74fc588bdd0a2ae74ea28b04b8c9e12d7429fb9d3a588c9deed7428abe53a478005eed73f8aa04dc587bddae851573a74ba588bddae851573ab93a588c9deed74e8ab9d3a588bfdeed71573a7502588005ee851578a74b00970050a2ae76c275143b7c05aea7428ab9d3a588b5d0a2ae76c27494478005ee2ae72c08816097bddae85154e9b8b0118005ae9d1573b613a587c05ee851573a7514588bddae85168ab9d3a5880050a2ae72c08812087005eed7427ca748e147
  | 7, 18 => 0xbdd0a2aee73a7514588bdd0a2ae74e9ecf0588bddae2ae74ea04c0588005eed7428ab9d3a3c7b5d0a2b116c274dc588bdd36851573a74e8588bddae9d1573a74b0188b5d0a2ae76c1d0dc588b5d0a2ae756aad3a588bddae852f73a74b04a8bddde851573b953a588005eed74273a74b0127bddae85208abe53a478005eed71573a5502587bddae851573a74b0298c25eed74a8ab9d3a588bdd0a2ae74ea28b04e8bddae851573b353a588005eed74273a7498147bddae85157ca748e148bddae85157cb753a588bdd0a3d1573a74b0478b5d0a2ad84e9b8b03b8bddae9d1573a74b0148bddae853f8aab53a588bdd66851573a74b04a8b5d0a2ad866274dc588005ee951573a7514587bddae93428abe53a478b5d0a50e76c274b04a8b5d0a5f156c274dc588bddae851573b213a588
  | 7, 19 => 0x5eed6e74e960280a7005ee851573a28fe587005eed7424e8ec30147005ee851073a7514587005eed6e74ea0476147cb5ee85398ab9d3a588bddae851a73a74e8588bddae853f66274b0518bddae851573a74b0388bddae851573a74b01e8bddae2ae768a7502588bddae851573a74b0258bddae851573a1cb0518bdca2451573a7502588bddae851571a74dc588bddae85157939d3a588c25ee85228ab9d3a588005ae85154e96030047005ae84d84e9b8b0147c05ae851573a7514588005ae2ae74ea04b0047005eed72873a74940b7005ee85154e9604e187005ae852873a7494087005eed7154e960300a7ac50a2ae76c27514588bddae851573a7114588bdd0a731573a74b0448bddae8515739fcb0518005eed7154ea0476187bddae851073a74b0518005eed7428ab9cde3b7
  | 7, 20 => 0xbddae851573a752058800509ce9d4516028087c25eed7428ab9d0e588bddae9d288ab9d3a588b5d0a2ad84e9b8b0148005ee85398ab9d3a3b7b5d0a2ae76c3453a588005eed7422c08830147a14a2451573b613a588bdd0a2ae74ea28b0548005ee853f6627514587bddae2ae74e9fcf8588bddae8515739fcfa588b5d0a2ae76c274f6588005ee851573a290e5870050a2ae76c274b0277c25eed7428ab9cfe588bddae851573b293a588c25eed7428839d3a58800455ce9d2c02c12087005ee2a9d45160300b7be5ae851573a74b0518005ae2ae76c274b00a7005ae84e74e96028047005ae85156c27476187b5d0a2ad84e9b8b0418005ae851573a74b0077005ae2ae76c275023b7005ee84e74e9604e1470050a2a9d4516030087c05eed71573a7502588bddae8515451b8b0478
  | 7, 21 => 0xbddae85289139d3a4a8c5deed7428ab9d0e588005ae84e76c16044147c95eed71573a7502588c8dee9b428ab9d3a588005ae8515738ec44087bddae851573a74b0168005ee85398ab9cb0227bddae851573a74b01c8bdd0a451573a74b03b8bddae851973a74b03b8bdd0a2ae772a7514588bddaea7428abe53a478c25ee851573a28dc588a1455ced84ea28b047800455ced84ea28b00b7bddae851573a74b02c8bddda851573b8d3a588bddae851573a74ea588bdd36853f8ab9d3a58800602851573a74b0097bddae85157bb9d3a588005eed74a8aa74b0187cb5eed7428abc53a588005f2851573a7514587005edce9d45160280b7c25eed7429fb313a588005ae85156c16044187005ae84e76c27476147bddae85288abe53a478bdd52851573a74dc588bfdeed7428abe53a478
  | 7, 22 => 0xbddaea7428ab9d3a4c8bddd2851573b593a588005eed7428abc4b0227c9e12851573a7514588bddae85318ab9d0e588bddae851573a7d3a588bddae853f8aa74b0328bddae85156ea74dc5880000285156c228dc586b5d0a2ad84e9b8d0588bddae8515739fcb03b8bddae851073a74b03b8bddae851573a74b0198bddae851573a74b0268005ee85228aa74b0187005eed74273a74940d7bdd66851573a74b0448bdd0a2ae74ea28b0028005ee451573a7502587bddae851573aa93a588bddae851573a74b0318bddae2aee73a7502588005ae851573a74b0037005ae951573b613a587bddae852873b5d3a4a8bddae851573a74be588bddae851573a1cb0298005eed7428abc53a3b7bdd0a2ae74ea28b00f8005eed715738ec440b7bddae852d73a74dc588bddae85157cb513a588
  | 7, 23 => 0x5eed742739fcb0147bddae2ae74ea04b0548005eed73f6627502587bddae851573ad0dc588b5d0a51156c274dc588bddae851588b9d0e588bddae851573a14dc588be5ae851573a74b03b8bdd0a2ae7451b8b03b8bdd7a85228ab9d3a588bddb2851573a74b0328bddae84e74e9fcb04a8bddae2ae7409b8b0518bdd0a2ae766228dc588bddae851573a74d65880050a451573b613a587bdd0a5f1573a28dc588bddae85208abe53a588005ae2a9d4096030087bddae851573b3d3a588b5d0a2aee73b613a588bddaec5428ab9d3a588bddae8515739d0e4588bddae851573a913a588005eed74288274b0187005eed71573a04fe587be5ae851573a74b0528005ee852273a74b0147bddae853f66274b03b8b5d0a2ad84e9b8c6588c05ae85157cb9d3a588bddae851573a1cb03b8
  | 7, 24 => 0xbddae851573a7522588bddae2ae74ea04b00f8005f2d74273a74b0147005ee84e7451b8b0147bddae851573acd3a588bddae85157739d3a478bddae471573a75025880050a731573a74b0087c9deed7428ab9d0e588005eeb3428ab9cb0227bddaea7428ab9d8c9d8c25eed71573a04dc588b5c55ced84ea04b0478005ae2ad84e960300b7005ae851573a74b0057bddae85157ab9d3a588005eed74273a1cb0147be5ae851588b9d3a588005eed69d2c060280b7005ee8515451b8b0187b5d4e85156c274dc588005f2d71573a7502587bddae8515739b8b0308bddae851573a74b6588bddae851573a70b0448bddaeb7428ab9d3a588005ae851073b613a587005ae849d2c06028087005adce9d4096028087bddae85157ca7514478bddae951573a74b0188005eeb3428ab9d3a3b7
  | 7, 25 => 0xbddae851573a7524588bdd0a2ae77027514588bddae851573b913a58800602d7428ab9d3a3b7b5d0a471573b613a588005ae2ae72c08816087bddae851073a74b0188c9e12d71573a7502588005ee851573ae53a587bddae851573b713a588bdd22851573a74b0478c25ee9b428ab9d3a588bdd0a2ae7451b8b0418bddae851573a1cb0148005ee85157ca748e097bddae851573a74b017800002d7156c204dc586a1455ced86327514588c9dee851573a28dc588c9dee853f73a7514588bddae2ae74ea04b0028bddae851573a7532588bddae851573a75144c8005adced84e960280b70050a2ae76c228dc587be5ae851573a7520588005eed7428ab9cb0297c8deed7429439d3a4a8005ae2ae74e8ec16087bddae853f8aa28dc588005ee731573a74b00b7bdd0a451573a74b0188
  | 7, 26 => 0xbddae851573b653a588bdd0a2afb73a7514588005ee851573a7498097bdd0a2ae74ea28b01f8bdd0a512273a74b04a800602d7428ab9cb022700002d7158139d3a586005eed7428aa7476187bddae851573b18dc588bddae84e74e9ecb04a8bddae2ae7409b8b03b8bddae853b8ab9d3a588005ee85157db9d3a587cb632851573a7514588c25ae851573b8d3a588bddae2ae766204dc588bddae5f1573a04dc588005ae85157839d3a587005eed7429fb8d3a587005eed71578a74b00b7bddae851573a74d4588be5ae851573a74b0148bdd0a2ae7451b8b0148005f285154e96030097bddae85156a274dc588bddae851573b793a588bdd0a2ae75ca7514588005ae851578a74b0087bdd0a2ae76aa7514588b5d0a2ae76c274b00f8bddae85358ab9d3a588bddae851573a74b02b8
  | 7, 27 => 0x5ee9b428aa74b0187005ae2ae76c204dc587c9dae851573a7538588bddae85157cb453a5880050a2ad84e9b8b0097005eed6e7409b8b0147005eed7428aab53a477bdd0a2ae74ea28b00d800566851573a74b0087bddae853a73b313a588bddaea7428ab9d3a558bdd4e85228ab9d3a588bdd36851573a74b03b8bdd0a351573a7514588bddae85208aa74dc588bddae851573a74b01d8bdd36851573b313a588bddae851573a74b03a8005eed7428ab9cc2587005eed74273a7476147005eed715739fcf8587bddae2b1173a04dc588005eed715409b8b0187c05ae851573a74dc588b5d0a651573b613a588bddae9d157cb9d3a588bddae851573b453a588005ae85156c274b02e7b5d0a2ad84e9b8b04a8b5c55ced86ba7502588b250a2ae76c27514588bddae851573a70dc588
  | 7, 28 => 0xbddae851573a60e8588c9deed71573a04dc588c9deed73f73a7502588bddaea7428ab9cfe588bddae85288ab9d0e588bdd0a2ae7451b8c6588
  | 8, 0 => 0x2d71573a750258043e5af76ba14a22ae74e96240000bddae8515739fcb0e00005eed7428839d3a587bddaea7428ab9d3a58224802f7428ab9d3a58250260017bb5d0a2ae72c08831000bddae2ae74e960760b8bddae851573b313a5823c802f76b8ab9d989d2c02e2f76ba1455ce9d3716029200b5d0a2ae74e96076088005ae851573b313a580445eed74294455ce9d2c1127237bb5d92851573a74b137bb5d0a2ae74e9d0b051900002f74291455ce9d2c3802f76ba1455dce74e9620017bb5d0a2ae72c08829000bddae851573a7476188bddae851573a74dc5820c802f7428ac29ce9d451623277bb5d0a2ae74e9b8b1200c95eed7428ab9d3a58800632f7428ab9d3a8a2c45eed753a1455f2e74e9624016ba1455ced84e9b8b1000bddae84e74e9b8b0148005eed7428ab9d3a3b0a4003277bb5d0a2ae72c08a0017bb5d7a8515739604517bb5d0a2ae74ea28b04a9
  | 8, 1 => 0x64ef76b8ab9d3a5805c002f76ba1455cee54e9622f76ba1455f2e74e96095200bddaea7428ab9d3a3b8005ae851573b613a5823c002f7428ab9d8c9d4516200000b5c55ced84e96016f7bb5d0a2ae74e96076309005aebd428ab9d3a58044002f76ba1455ce9d1d8de2f76ba1455ce9d2c0ec65200bddae84e74e9608e14800002f96ba1455ce9d2c3800017bb5b9d3a580a02dc0000bdd0a2ae7451b8b0f7bb5d0a2ae74e9b8d0589005eed74294455ce9d1dc5eed7428abe5ce9d4516240000b5d09ce9d2c05010e00bddae851573a74b054800002f76ba14fd989d2c3deed747a1455ce9d2c1126f76ba145622e74e9608f200005eed7428ab9d0e587c25eed7428ab9d3a742c4802f76ba14553a58238620017bb5c55ce9d409608f000bddae2b1173a74b00b800002f76b8aa74b01805be12f76ba1455ced74e9624016ba145622e74e96011000005ae85154e96030087
  | 8, 2 => 0x5eed7428ab5d3a580c465af76ba1455ce9d451624017bb5c55ced74ea04b1000b5d0a2ae74e96030088005eec9428ab9d3a8a2c4003237ba1455ce9d451620017bb5d0a2ae74e9c8b117bb5d4e851573a74dc589bddae85208ab9d3a5823ce12f76ba14fe2ae74e96240193c25ae851573a74b1000bdd0a2af973a74b0098bddae851573a74b0470a4deed7428ab9d3a742c0ee4017bb5c55ce9d2c05017000bdd0a7f1573a7514588005eed7428ab9d3a580145eed74294455ce9d371626f76ba1455ced74e96077200bddaea7428ab9cb0228bddae93428ab9d3a5823c802d7428ab9d3a580a0222f76ba1455ced766274b137bb5d92851573a74b0519c8deed7428ab9d3a5828c802f97bb5d0a2a9d2c0620017bb5d0a2ae74e9601f000bddae85238ab9d3a588005eed74294455ce5811464ef76ba1455ce9d2c11e6f76ba1455ce9d3718cb137bb5d0a7f1573a74b0519
  | 8, 3 => 0x642f76ba1455ce9d2c4002f76b9fc55ce9d4096200193bddae853f73a74b117bb5d92851573a74b03b9c8deed7428ab9d3a581dc802f76ba1455ce582508a2f76ba14a22ae74e9608f200bddae84e74e9602811800002f74da1455ce9d2c3dfef76ba1455ce9d2c11e4017bb5ca22ae74e9601717bb5d0a2ae76ba74b0149005ae85288ab9d3a58044002f76ba1455cead4e9622f76ba14fe2ae74e96077200cb5ee851573a74b0098005eed7428ab9d3a4a1dc0030b7bb5d0a2ae74e9622f76baf50a2ae74e9d0b1393bddae851573b5d3a58900002f76b8ab9d026e2c3802d7428ab9db09d3a1620016ba1455ced86ba74b1000bdd0a2ae74e96088098005eed7428ab9d3a8a1dc002f76ba139dae9d2c05232d7bb5d0a2ae74e96095200005eed7428ab9d3a3b7c25eed764a1455ce9d2c4802f76ba14ca2ae74e9620017bb5d0a2a9d3a16031000bddae2ae74e960300b8
  | 8, 4 => 0x5ae851573a751458044002f76ba1455ce9d2c11e32d7bb5d0a2ae74e9608937bb5d0a511573b5d3a589005eed7428d455ce9d2c4002f76ba1455ce9d2c1022f76ba14a2451573a74b1200bddae85157cb9d3a3b8c25eed7428ab9dba9d2c4802d764a1455ced84e9620017bb5d0a751573a74b1000bdd0a2ae74e9b8b009800612f7428ab9d3a8a2c40030d7bb5d0a2ae74e9622f76ba1455ce9d2c0ec67200bddaec94273a74b014800646f76ba139d3a580a4002fd7bb5d0a2ae74e96232d7bb5d0a2af973a74b1200005ee85157396044097005eed7429fb9d3a580a4612f76ba1455ce9d2c1467237bb5d0a2b1173a74b1200bddaec9428aa74b018800646f76b8ab9d3a812c45eed7428ab9d3a742c0624017bb5d0a2ae74e9605d17bb5d0a2ae74e9b8b04a9bddaea7428ab9d3a5823cdeed7428abe5ce9d2c11240000bdd0a2ae74e8ec12e00b5d4e851573a74b0088
  | 8, 5 => 0x5eed7428ab9d3a581840032d7bb5d0a2ae74e8ee0017bb5d0a2ae74e96065184bddae851573a74b03b9c25eed7428ab9d3a952c4e12f76ba1455cecc4e9624018cbddae851573a74b1000bddae87428aa74b0188005eed7428ab9d689d2c464ef76ba1455ce9d2c1564017bb5d0a2af94e9608f000bddae851573a750a588005ee851573a7514581dc002f76ba14553a58288622f76bb250a2ae74e96031200bddae2ae74ea04b0518005ee851573b313a8a2c4002f76ba1455ce9d220ee0017bb5c55ce9d2c12817000005eed7429439d3a4a700652f76ba1455ce9d2c4002d7428ab9d3a58250222f76ba9d0a2ae74e9d0b137bb5d4e851573b5d3a589c9deed7428ab9dc69d2c4802f76ba1455ce9d4c1622f76ba1455ce9d451608f200bddae2ae74ea28b00b8005eed7428abe5ce58114646f76ba1455ce9d2c0526f76ba1455cecc4e960a3200bddae851573a74b00d8
  | 8, 6 => 0xbddae851573a74b0510c4802f76b8abe5ce9d2c02e3237bb5d4e851573a74b1200b5d0a2af973a74b0088bddae851573b5d3a58254e12f76baf50a2ae74e9626f76ba1455cecc4e96077200005eed7428ab9c76227bddaea7429fc55ce9d2c4deed7428ab9d3a58288527237bb5d0a511573a74b1200c9dee851573a7514588005eebd428ab9d3a8a2c465af76ba1455ce9d3716240184bddae84e74e960290000050a2ae76c2751458700002f74273a7514580a3802f76ba1455ce9d2c13200196bddae85157396045193bddae851573a74b0519c25eed7428ac45ce9d2c4deed75ea1455ce9d2c14640184bddae85154e96031000c25eed71573a7502588005eed745a1455ce9d1dc002f7428ab9d3a58238260016ba1455ced84e960a3000005ee2ae74e9601609700002851573a74b009043800017ba14553a8a2c061c017bb5d09ce9d2c14429000be5eed7428ab9d3a588
  | 8, 7 => 0xc9deed7428ab9d3a581dcdeed75ea1455ce9d2c0ee4017bb5d0a2ae74e960a117bb5d0a2ae756a74dc589005ae851573b613a581dc002f76b8ab9d3a582202e0016ba1455ced866274b1000b5d0a2ae74e96088088c25eed7428ab9d3a580c4802f76ba1456229d2c0620017bb5d09ce9d2c0ec29000bddae2b1173a750258800002f76b8aa7502580c3802f7428ab9d3a742c0260017bb5d0a7ee74e96095185bddae851573a74dc589005eed7428ab9d3a9c2c4002f7428ab9d3a8a2c0623097bb5d0a2ae74e96029384bddae85158a39d3a589bddae851588b9d3a581dc802f76ba1455ce8a371620017bb5d0a2a9d2c0ec31000bddae851573a74b0118005eed7428ab9d8c9d2c4002f76b8ab9d3a812c0ee0017bb5d0a2acc4e96031000bddae2ae76627502588bddaeab428ab9d3a6e2c4802f76ba1455ce9d370ee2fd7bb5d0a2ae74e96089200bdd0a2ae74ea28b0148
  | 8, 8 => 0x5eed7428ab9d3a471dc003277bb5d09ce9d2c0520017bb5d7a84e74e96029000bddae85248ab9d3a58800002f76b8ab9d3a3b05b802f76ba1455cee34e96200000b5d09ced84e96028e00bddae851a8ab9d3a3b8c8deed7428ab9d3a58254802f74294455ce9d451622f76ba1455f2e74e9d0b1200005ae851573a747608700002f7429cc55ce9d2c3deed753a1455ce9d2c14640183bddae851573a74b117bb5d0a2ae74e96076149005eed7428aba5ce9d1dc5eed7428ab9d3a6e2c0ba6f76baf50a2b1173a74b1200c9deed7428aa74b01880064ef76b8ab9d3a812c45eed764a1455ce9d451627237bb5d0a2ae74ea28b1200b5d0a2b1173b613a588cb5eed7428ab9d3a5823c800016ba1455b09d2c061c0000b5c55ced84ea04b0f7bb5d0a511573a74b051900002f76ba1274b0180a3800017bb5b9d3a812c051ef76ba14fe2ae74ea28b1200bddae85154e9b8b0478
  | 8, 9 => 0xcb5eed7428ab9d3a742c4802f76ba139d3a580a0420017bb5d0a2ae74e8ec61196bddae851573b5d3a589005eed7428ec55ce9d2c4002f76ba139d3a580c0520017bb5d0a2ae74e8ec6517bb5d0a2ae74e9b8b0479bddaebd428ab9d3a580a4802f76b8ab9d3a6e2c02e0016ba1455ced84e96029000b5d0a2ae74e9b8b0088bddae851573b5d3a58224deed7428ac45ce9d2c06240000bddae851578a74b0e00bdd92851573a74b0098005eed71573a7502580c4003237ba1455ce9d2c0260017bb5d0a2ae72c11c45193bddaed5428ab9d3a589c25eed753a1455ce9d2c4800017bb5c55ce581102dc017bb5d0a2ae74e960ab000005ae85157396044087c9deed75ea1455ce9d2c4deed7428abb1ce9d2c1124017ba9d0a2ae74ea28b1000bdd0a7f1573a74b0098c25eed74294455ce9d2c4deed7428ab9d3a581d8624017bb5d0a2a9d2c06029000bddae2ae74ea04b0148
  | 8, 10 => 0x65b276ba1455ce9d2c45eed75ea14a22ae74e9624016ba1455ce9d2c11c1117bb5d92851573a74b0449c8deed7428ab9d3a58224800016b8ab9d3a5805821ef76ba1455ced74e9b8b1200b5d0a511573b613a588c25eed7428ab9d3a58254802f76ba14fe2a9d371620017bb5d0a50e74e9602917bb5d0a7f1573a74b0449bddaea7428ac45ce9d2c4802f76ba9d0a2a9d2c0620017bb5d0a2ae76b96045000bdd0a2ae74ea28b04a8c25eed7428ab9d3a8a2c4802f76ba1455ce9d2c0022f76ba1455ce9d2c06029200bddae85288aa74b0188005eed7288ab9d3a812c4002f76ba1455ce9d3a0ee0017bb5d0a2ae76ea74b117bb5d4e851573a74b03b900002f759a1455ce9d2c3deed753a1455cecc4e9626f76bb250a2af973a74b1200bddae851573b5d3a3b8bddae851573a74b03b1bc802f76ba145e2a9d2c0622f76ba14a22ae74e96077393bddae851573a74b0189
  | 8, 11 => 0x5eed71573a750258254002f76bb250a2ae72c08a00191bddae85157396045000005eed74273a74b0147bddaea7428ab9d3a580c4802f7428abe5ce9d451623277bb5d0a2ae74ea68b1200bedeed7428ab9d3a588005eed7429fc55ce58114002f76ba14553a8a2c0622f76ba14a22ae74e96031200bddaec9428ab9d3a3b800646f76ba1455ce9d1dc000017bb5d0a2a9d2c061ef76ba9d0a2ae74e9602937bb5d0a2af973a74b0519c25eed767a1455ce9d2c4802f76ba1455ce9d449622f76ba1455ce9d4516077200bddae853f8ab9d3a3b8bddae851573b313a8a2c4802f76ba1455ce9d2c0ee00000c05ae851573a74b0e00c25ee851573a74b0098005eed7428ab9d3a952c464ef76ba9d0a2ae74e9624017bb5d0a5f1573a74b1000bddae85154e980b0188005aea7428ab9db09d2c4002f76b8ab9d3a582382e32d7bb5d0a7f1573a74b1200bddaea74273a74b0148
  | 8, 12 => 0x2f74273a74b01404be12f76ba1455ce9d2c1126f76ba1455ce9d4516029200bddae85208ab9d3a588bddaebd428ab9d3a58254802f76ba1455ce9d2c0fa00000bdd0a2a9d2c06012f96bddae851573a74b0519005ae851573b613a58254000017b8ab9d3a812c025c017bb5d0a2ae74e8ec67193bddae851573a7514589005eed7428ab9dac9d2c45eed7428ab9d3a742c11e6f76baf50a2ae74ea28b1200bddae2ae74e9d0b00b8bddaec9428ab9d3a6e2c4802f76ba1455ce9d2c1060018fbddae851573a74b117bb5d0a2ae76ba74b0479005ae851573b613a8a2c4002f76b8ab9dae9d2c02e2f76ba14762ae74e96089200b5d0a2ae74e9d0b0088005ee851573a74b03b04c002f7428ab9d989d2c0260017bb5d0a2af473a74b1000b5d0a2ae76ba74b0088c25eed7428abe5ce9d2c4802f76ba139d3a8a2c0520017bb5d0a2a9d2c12831000bddae851573b513a588
  | 8, 13 => 0xbddae851573b313a58224802f76ba1455ce9d4396200191bddae2ae74e96017000005f2d7428aa74b0187005eed7428bc55ce9d2c45eed7428ab9d3a6e2c1464016bb250a2ae74e9601117bb5d0a2ae76ba74e858900612f76ba1455ce9d1dc002f7428ab9d3a580a0260017bb5d0a2ae74e9fcb1000bddae7f1573a74b00b8bddae851588be5ce9d2c4802f76b8abe5ce9d409622f76ba1455ce9d2c12831200005eed7428abe53a477005eed7428ab9cb051114000017ba1455ce9d450edc016ba14fe2ae74e96011000bddae851573a749447800002f76ba7455ce9d2c3802f76ba1455ce9d2c15e0017ba14ca2ae74ea28b1000c9dee851573a74b0098005eebd428ab9d3a5804c5eed7428ab9d3a8a2c0626f76ba1455f2e74e960772000050a2ae76c274b0097005eed7428ab9d3a58084002f76ba1455ce9d288ee2f76ba9d0a511573a74b1200cb5ee851573a7514588
  | 8, 14 => 0xc9deed7428ab9d3a58224deed75ea1455ce9d2c11240000b5d0a2ad84e9b8b0f7bb5d4e851573a74b04a9005ae851573b613a58224002f76ba1455cecc4e8ee0017bb5d09ce9d2c11029196bddae851588b9d3a589005eed74273a74b01407c0032d7bb5d0a2a9d2c0622f76ba1455f2e74e96029200bdd62851573a7514588bddaea7428ab9d3a8a2c4e12f76ba1455ce9d371624017bb5d0a2ae73a1b8b117bb5d0a2b1173a74b0449005eed7428aa74b0440c45eed74294455ce9d4516272d7bb5d0a2ae74e96077396bddae851573b313a58900002f76ba1455ce9d263e4ef76ba1455f2e74e96240184bddae85157396045000bddae85288ab9d3a588005fef76ba1455ce9d2c4002f7428ab9d3a580c0262f76ba14a22ae768a74b1200bddae84f973a74b0148bddae85288ab9d3a7b2c4802f76ba14a1ce9d2c12a2f76bb250a2ae74e9608f200bddae84e74e96028138
  | 8, 15 => 0x2d7428ab9db09d1db803017bb5d0a2ae74e96200000a1455ce9d4516010e00bddae851588b9cb022800002f76ba1454b0220c3802f76ba1455ce9d2c13e00000bddae84e74e8ec28f7bb5d0a2ae74e9b8b03b9005eed7428ab9da29d2c4002f753a1455ce9d2c0262f76ba1455cecc4e9b8b137bb5d0a2ae74e96088149bddae852f8ab9d3a6e2c4802f7429448a2ae74e9620017dbddae851573a7477000bddae2ae74e960a20b8c8deed7428ab9d3a742c4800016ba1455ce9d2c011c017bb5d0a2ae74e9ecb117bb5d92851573b5d3a58900002f7428ab9d3a5813b802d7428ab9d3a582882200000bddae2ae74e96014e00bddae85157396076228005eed7428ac45ce9d1dc002f74294455ce9d2c02600000bddae85154e8ec30e00005eed71573a75023b7005eed7428ab9d9858114002f76ba1455ce9d4d16200196bddae84e74e96029000bddae851573a74c0588
  | 8, 16 => 0x17bb5d2a2ae74e961f2d7bb5d0a2ae74e9603137bb5d0a51157cb9d3a58900002d7428ab9db058113e12f76ba1455ce9d2c11e40184bddae2ae74e96017000005eed7427396044147bddae851588b9d3a6e2c4802f76ba14553a6e2c06200193bddae851573a7477000bddaebd428ab9d3a3b8bddae851573a74b0440c4802f7428ab9d3a8a2c11e32d7bb5d0a2ae74e96029200005ee2ae74ea28b00b7
  | 9, 0 => 0x5eed7428ab9d3a587bddaea7428ab9d3a588bddae85288ab9d3a588bddae851573a74b0188bddae851573a74b0148c9deed7428ab9d3a588bddaebd428ab9d3a588005ae851573b613a587005eed74273a74b0147bddae851588b9d3a588005eed7428aa74b0187005eed71573a7502587bddae851573a74b03b8bddae851573b313a588c25eed7428ab9d3a588005ee851573a7514587bddae851573a74b0518bddaec9428ab9d3a588c8deed7428ab9d3a588bddae853f8ab9d3a588bddae851573a74e8588bddae851573b5d3a588bddae851573a74b0478005eed71573a74b00b7005ae851573a74b0087bddae851573a74dc588005eed7428ab9cb0227005eed7428ab9d3a3b7cb5eed7428ab9d3a588bddae851573a74b0448bddae85157cb9d3a588005ee851573a74b0097
  | 9, 1 => 0xbddae851573a74b04a8bddae851573a7514588
  | 10, 0 => 0x5eed7428ab9d3a587
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x6f6da30f
  | 4, 0 => 0xffbd7875f6c34dc3f50657e4f3058f7fefef9721eecde2d4e8b6f095e402b127dc7ba967cf876d12cd980bafc34a3e69b83cdd2bb4dacb61a6148235a5fe2ad59f88d9da9b5129839b1ab4df976050c792133a5e902078ca8f92fc8c803f2bad7dc022e66f959fad6f863de56f62e5a16d4d738068c8ad6556ffcd835693504d53ad78b351ddee96516ef8c6502248994791a67f40fc4fcf3e6349d43e475cf0193f9054096a81910942fbbd0293376e026e5a61
  | 5, 0 => 0x6b02e9916affa97d6ab7b89d66020f3e656247905ec5bae85cc5b2c95cb6e16d59239075582df94654554c1b53b859aa53a6e5ec52fc107a51b6f98a51483fb1505647e04bccb49a4a017e3648cc5cb0469f6c6c4613ae8f426bf4b6410764853f2b4ff339ef7c2039bb11dd38ef8d9e37c2cbe0351a660233fe080332d5d6c3314d7ae5304a146a302d9e6b2d15ca8e2cdf55ea2c6a461e2b9bf5492b0e790b28128b0723127e031e4941e41e0b62141d20a2671c0f04e31bbaa82c1946ea19193b9f65191e6cf717961119178fa685174a1f9b13f50f6b111984e9106c39400f9973100f84c3f10e24351e0953301e086f4b4006be0c66044429e4012786ac
  | 5, 1 => 0xfa3d2167f82d3809f6c90eb7f68390cff6337458f3f84203ecea7545eb9dc518e9a8352ae8c46e8ee857f158e7701ce0e30d22fee233445fe1c891eedfc89651dc7c0a8cdb55b8abd72f7c43d081c858d027eadfcea0878ccdc1b6d1c9d9b94ec8606e3dc7a0c6fac6591293c1839b9cc02117b0bce5fa38bac81702b9262d6ab4bb0cd3b2de85a6b12293fca5b7ec7ba4e5fe10a03d8f819e0eb3ed9de9d6e09b2f229c98a1a4249457d879923eca42912904f78f87c9538d52ae148c1a337d8ba780b28b6b13a08a495f5388ff073886231ae1856f0ba285391933848056df8451d7c584326d1481b4382c7ebc596d7b4d1e7575c752326f36f3de6e404a72
  | 5, 2 => 0xfc9d7c52fbe9cfcdfa8d4e70fa3da59f
  | 6, 0 => 0x2d8b38152d65083c2d43665e2ca481762a66452f29f8c8ae292fcb3b28f42b2728ce2a93288aa671282eb90227fa563e27b84d7b246866ac23be9fdb23b7141421bb1a8e20f23f0420ea882120e0e9ad209d2b511f174f1f1e8a5e631e14aeba1cfbf4d21b63cb951b4080f21b281f5d1b06eaec19f6004a1972d75919074b70184ac6c0172b3a1b16314c0315f0aecb153dd2161474e4221111be4d10aedb631065bd700ff9dc140fc5b6e10f37a0430f27558a0e2f93a7096d920908f33a2a07f1701c07bfdd61074faed30728778b06977163067b25fc061e4d6705e7e465055fe553044a493003cf16d00357ff4802014ffa01ac61c900ddc40f008e3f4f
  | 6, 1 => 0x63dbeabc63c00fab623c643661d48f1261a1bfdc614af1415fed845a5f699f995f4372645ca3b6ce5bef4aed5babb44c5b9c942f59a7d6cb586176b7581db39e57ff972157b635845761991456ce19925643938154ec94c054a1a9e953dafd5b531c974c52461f2151e5b8bb51c54ad550026f154f405bcb4e5a02254dca231a4cc6a3714cb32cb74c9e107b4b33131f4a08a5df49afb29848f8d67047eb096a47638a6c4714e64146086b6e42e735074237ea8b3dfc01ce3dc3bcbf394caa6e38fa743f38d6c7a23841c82f38196e1f3781e83a374e6bc4354c065f34df892933ff407833f7b4b13316bb6d32beb53c3202308c31ec5c4e2ec56df32e1550b1
  | 6, 2 => 0x9a5c803499dff9a998fa7b5198544c6b9818f8d197d0411f976018299735caca968916079608caef95f0d83095b9221e95b58496952dd9a692448b368eac48758bb846f18a96c3be8a378fc589482b798926bc28888dafc28879707f87a6aa4f8594e064844a63b182eb995f81f5c2d1814e0f5480a516687ffde7fa7dd512b67daec0de7da89f3d7cd938027cd1ac3b7bc843117b4489987ab194d1785b19ec77a2e8c87755853376d1352a7686444274413b5173e53f34737324337370bfc572aaf8c27200dd2571009a5c705fa3096fe680746fca3c936c9778126c07d1f86ad0d9b56a92f9e56a6f2fd6687b52c667818ce6655535cd641da8ea64173e56
  | 6, 3 => 0xcbc590e9cb7fb2e8cb268e9cc84d8995c73865e2c6df070dc6088931c55e81bdc38e0786c24eea03beccf561bbca4ee5bac0d096ba8ac208b9d72c12b9c4be63b9b01749b89c1ee6b7388732b6e1ec6db561aa30b51afa5bb4d71f0eb499e976b30b2304b2d217b2b2c59c1ab28f22a5b1f16de1b1c8491cb16f24d0b0c8966bafb287b7afa841fcaf708beaaf6cee62aee54372adefe619ad80fc16ac950168abe7b5bfaa1848c0a99fb19da90ec0a6a53f11eca4ceac9da33783cca31351cba2de25f4a2c59cb2a230da4ba15e141ba13d41c5a071f73aa01fc2469f83a84b9f76bef19f4c4a309e8676a89de314019cc783c09b8638309b1fb5429a858397
  | 6, 4 => 0xf29bb6baf20d2659f1ee1c45f1a757f3f164cf72f10db0f0f04bc3aeefd0c89aef78121fef5db605ef2c808cef22626bef160976eef467beeec55f6dee8a53d4ee7b8278ee778cf9ee58e237ee3a0650ed012079ecc3bc30ec4bf73beb58e987eae83180ea7378b4e9f29a51e79929dce77a9161e7483119e57cfab5e4bd6d28e44f707be447d92fe34c02a6e29f9bace29ee17ee18f2b0ee05c8558dfe7dc74ddf2769bdc82e104dc12abc0daa6cc72d836b279d82dd7bdd7d84f9ad7a0044dd74aec64d5a64c39d56af89fd4d2ea08d4c418acd3e308e3d302cac2d10a03dcd0eff0fed07788c6cf1913fcce66b53ece515342cce6335dcc946589cc4c9c44
  | 6, 5 => 0xff722e57ff661d77fd8d93a0fcce3b1efc570578fc346537faef5656fae6d49ff96b2e76f95373e8f84b5eeff8325decf726e89bf6f48846f6e7d6eef56cf509f3a975c5
  | 7, 0 => 0x106d44d71013e9df0f7bcae00f4c6ccd0ebaf9120e0a39f60df260fb0d7c59a40d77a49e0d69fe910d41e8dc0d1c33200c7e17480c7a28220ba681eb0b8afff60b632e4e0a8bfa060a85081d09e9353a0958f027094f637c0931534e08e4359908af6116086488ae0859727d0851e6b60823342907c49972079ca36f078efbd0074b5d1107486867070f36df06d2358f06d1bb8e06ba1bed067f0a4b06765e75065ec3e30573ab4c04be0c8404b4e6bf049ac3de045b3910045a842d0450dd2d040a968e03c7aaca03c01f03038e847f036691890359e7ed02d6237b027df8380257f657015eb6df013740240131eb8200e895ab00c4bf4d0074d9070026ebd3
  | 7, 1 => 0x24a238a724092c4123f4ecfe23ef806b23e3e79223d2843523a5cf95235347ff22f3ec412266cae222478b5821f7a512217c033e2164bc74215a81d921533c44214bb07d21105ce320df379f20ade5742094afe120899f5b204652611f7925241e380f421d7788cf1d46ea621d2cc92f1cb48bb21c67810b1c3562041c2092e71c1ced0a1b393b941ae9554e1ab6fefc1a9fff771a6091e31a5ee8db1a5454481a3e6ce01996170f191bfd5a1869479e18074ab9179376b3173131d11568c5241547f0f514b4c6a814704ee81454b18814477a3d14161a5113cbdd4713669ede134d5876134816431316c418130c554c1249be7d11fa84b511e6198e1182f114
  | 7, 2 => 0x37b0a839376c316437474e3b3740db6f35d7fcb3351f8250350c99a434c6f0f7333f643532fb98d232b147493281291f325478cc32283a8131d896dd3194c603316c54af30d7084c30a956253080456e3067360e3030a1ca2fb9c5c12f8d06012eff9d632d8519242d4b374b2c64aae22c5c146c2c04fb872b4a4e712b12df282a9c59e42a6b16892a69578b2a402f702a27c4f42a25f69429fea26729fc7cac294b29b9294aee91294619a22927a6a8291f8d8528548799283cc22427fc758527b89c1f2733c37026fee0e226e53e4526a8a91b269e1c30266531b926195b442612403d260068fa25e2918625d6a8122521cb5125183ffe24c8532d24c3a7f8
  | 7, 3 => 0x49aa72f449945e434965ea204930076148fc789548e825e648cf9e23489e4bf8488d3f574872aab3485c4451484e8b4e4843011c47e2ad1447546682468c38e3463eb32c44b1e62644a3fadc448a3d254453c3b043f0c33343ae806c4385cc6a436f6ebf43364dbd429c16f6420413bc41f42bf041c2120441b57cd0411d81d140b3acb93f7b96ec3ed3d9573ed1b3b73ea822ed3e9476fa3e8ece4a3e59a2733e42b90e3dac56ca3d269bed3cde2c1b3c4e4c803b9b3ec53b927b5e3b7ea6da3b6129333b4cf73e3b23249a3b11eba53b031a493ae07a083ac7c6af3a51f76a399b6b27396b2841395b30de386da15a385dab5b3843003f3803216b37ed4d2d
  | 7, 4 => 0x588f6a645858655f5839807d58375ac257d04cfa5779631d576cef3e5745cb64568f65af55f33a1155e5f2125552a89154b7c9ba54542b6e544c7af0543b471053ef017653b00f5c535b62e853129aaa52c7945052b403b152a5e538529610a9522a5e8151ef08eb51ece33051e77d2451d8060b50feb8075082696e507345855044ee1d4f8ce9e84ee8c38a4ed6ec1c4e88e7cb4e750f8f4e6256ed4e4d94314e43dcbe4df0cf7e4d6cea604d6af08e4d4b17094d15d7204cb8b9b14c218af64c04ebda4bdfe6ef4bc2fb7b4b9d451a4b97b1274b23be7b4ab0a6374aaa72b34a60bff14a4ef38c4a37f1dc4a3560d249efe91c49e80b9649b1235949aad515
  | 7, 5 => 0x6e4e78116e42b25f6e3b85bc6d827dc56d79d6d56d62b2fa6cf9f94f6cee42d36cbce08d6c6e31e06c6b6d7d6c5011e16bfa5f416bc2757f6b9ee6f06b3664d76b2d689c6aec93f86a9e91396a526a2e6a2118036a0f2c9a69e231bd69c1008a6987dcfe68b2dc0c67c818c3674f6d1567006da265d3f9a46554aee6652ed4da64fbbd9164d25e9163b2d1ec6386dfc7636e3136636dc6df63550b8262b3e26162913b8c626f45dd625ead1d622768b361c973e6619b79a86153c9946152d6e360fc7bf36041bb535f756e6e5f2621005eb2743b5e9c25d45e1ea47d5d3673345cabbe8e5bfa76615bf0bba25ba809a35a96f2825a068b8059e0776658902a40
  | 7, 6 => 0x8146dd33808a065880281949801d00d0800e8aed800bf2707fe30e3c7fcaecfa7fb96ea97f9e533e7f4c9d117ec57cf17eb721637e91b32b7e89c85d7e1b182b7e0870037df66b4f7d85541e7d4e3ecd7d0c754e7c6727787c2029847bd801d77b6358f37b02657a7ad7076c79bfa1627893bd4b787bcb5178538fa07811327f77a5c474776e902f76eddd0076dd4c2976295f27760babec75de5ed475b7630c7519ca0975123e42748c8fda740ddb9273e4a7d673bdf54c73b22ef873a4c4ac736faf3b736a492f73671fd273370d707320bf9e730f6f167247940c723ff5f471d0df78718695e571640fda711b909c70e78a1c70cb594d703f952b6f739b89
  | 7, 7 => 0x9626130b960f5be595a2e161956796f0943b9519941a00fe93eb223d933f3d6092f24b6092a2651a92050f3491b937d09123c52290bbd7459092b3a09042cd5a901858208fde52708f6eccd88f6ddd628ebf825c8e95809d8e8ea0a18e7b706d8dcdd1508d6998c48d387e0c8d21b2fb8c8f9c608c5779a88c084ef78bbb1e138bafee1a8b848d208b2b46378b2918ca8abd89988a952cb88a9185f58a82c3198a4b54908a3bfcd68a35d11989f6fef789c6273089b582cf88bc7c5788af3d7787fc4b2f8724964887212a6e86b2724e859f121c8579df4b854ccbaf84f8c2578431404e83d6039583cfc25183c65cbe83543991834bd4b0823a1ca081a4b077
  | 7, 8 => 0xa54d3b0fa4a54b6fa4809d38a47cfb2da469a535a445591ca43dcd55a3eb0479a3e8a4f5a3e40ea4a376ad7aa36cec9ba32c78aca2f1a4c0a2eb3514a2d57237a273e623a246836fa212ede2a1e232caa1b3b4fba1b1225aa0db61d2a0b74d12a08efc3ea078ffeba05d7113a037c609a02274079f5234fc9ed10ad89ecb6db69eb02c239e83af1f9e7bca129e4a2d439dd82e499d872c1d9d7ccc799d27de489d1fbecb9d0ba35d9c8a06e69c1440d99b03f6719aded9af9ad5cd559a9e86c29a2e885999e83bd199e3d1f7999b8fb198ff47a198f4eaea98869346986ecdd1986e8b2f985c75c297d281f797cb320897c2bb1497baaaf097a894bc96498d45
  | 7, 9 => 0xb8f59afbb8894623b8831a24b857f3f8b83333deb80cd943b7fffb06b7673021b7332e66b6f161a3b6df4814b6752221b62f1a54b5b3e0bbb5a932dbb59ec1b7b540b6f9b50b4683b4e63451b4c55ba0b4bb603db4a304a0b4012782b2fb0f8db2e89ebab2a6b69ab28f1d1ab281d2d0b245fec6b226379db214ac9bb1e8d102b116f69bafc2137baf5a4b2daf262b57af0fb185aef50097aee66f40aec3d1f4ae929545ad472420ad309326ac9b7a62ac67ebf0abca32adab9acc9fab9a4e98ab31bddbab246901a9c9cf22a9bd5656a9430d26a8ebb905a8df16d3a8ca16e9a8b209aea8491b12a831cb2aa817535ba78c2139a76ca66aa75f04faa62e8bb9
  | 7, 10 => 0xc7ad12f3c761b273c73a25b7c736eef7c6c41137c6c1715cc644854bc6096d27c5e77dafc5caea91c57c53a5c574452dc567e2f5c5242061c4ab47bac40622f0c3db4fa5c36f1d94c2913e29c27ccc45c25c7cfcc224336bc21ea36dc1ef6c8cc1a8b0ebc1a68b30c12d72bbc12d2976c0efae25c0d61b42c0c8d322c0b20827c04a2bdebffe961dbff55ceebfe2dbd5bfd81cf1bfbef595bf9bc25bbecd91b6be705b02bdf1fa3ebdaa777ebd9b6eacbd500bacbd36970dbc7261b1bc6dbb83bc0c4160bbfc3475bbdaef35bbb15464bb998eefbb65698ebb5532bbbb1842c4bae2b1e4bad80fedbaba4d55ba92cb9eba0e23c3b9f199dcb9d9ddd3b95af5f4
  | 7, 11 => 0xd89d9276d7a9640ad761e14ad71e5b8fd6f0e1ddd6b02b38d5cfc34ad5b5dfc0d5ae53f9d5ad9b8bd560f8b9d51a04dbd5154793d5010850d4d35506d4319fcfd42e4220d3f8c389d3a903a8d39814c0d38adaaed36792c1d35e29d3d343979fd25f440ad240afefd1d93588d1d2080fd1b7a653d180a3c7d1685d49d07f9086d0664461d04ffc2bcfec0070cfa68949cf992687cf4d1956cded8cc2cd3956c1ccf9cbffccdff7eccc9674f8cc6522cdcc2f177ccbcdc661cbc50bcecbaab100cba7c4f4cb9ae675cb752588cb593274cb10e7f7cace6067ca9ecee3ca8b376eca7ea801ca4d1b6bca2b8b39c9a188dec8985108c869666fc84fdae2c80ead54
  | 7, 12 => 0xeabe5e07eabbd84aeaa01830ea4ce380ea017007e9ec327ae97a8142e95df315e8777d9de7f7f9d6e7f7f902e7c93317e7a74d13e77896a4e70d12dfe6e37b06e6b135cbe6ae8f9ee5bf75f8e584225ee5525041e5333344e47452efe41a6f43e4150937e41139b2e3c2b0a0e3afc4dfe3a1bae8e37b4c77e2e9b6b3e2e04906e25edbb6e24fbad4e1bcfd3ee1b57177e188f611e1665daee144f5c0e141c1a0e090b285df2f5f4bdf04d4f4dedb8a2dde62b186de0d7302ddea91d7dd2437b7dc86ae04dbe67a72dbaddb42dba87536db82a990db601ab7db33e046daf81d48dad98235dad116b0dacbd80bda05e62fd9b5ffe9d975f183d939e0a5d8e4e7b9
  | 7, 13 => 0xfe4d87ecfdcc7303fdaad146fd6e72d9fd27d97afb6cdb43facadc56fab8e51cfa67b3c4fa4190b6fa3138f8f86e7d4ef85366aff8431ae9f7ef0d24f7ee5fd0f7a61b06f75c2824f6a6c3f4f65c08bef5c352adf5965877f55fdf02f55ea6e4f55d0b25f525b3bff5081cf4f48b44b3f47c7357f399301df331b203f328685ef21d124af20faa70f20b744bf1ca3448f0b519a8f0975b12f068113ff04f0c7def9ae99cef7b55b3ef65bdc5ef3eeed5ef3118fcef206d0beed36765eeb8721cede5abeced9960caed95c342eccc49fcecb547c0ecaee5deeca75a17ec25b3cdec04f6efebb9b8f2eb560f11eb2454e9eb0e0e79eb0c351beafa8d52eacc0840
  | 7, 14 => 0xffce4b0dff76dfc4ff3b8c2aff3a07b5fe915b90fe4fe0ed
  | 8, 0 => 0x1d90ce5d1d5483d91d0dc18d1cf87dfd1c8b86661c1aea371be6619c1bc10fb61bba68451b3864871adf64641a2beea61988ef971986c9dc198163d019678fbd1866b64a1822065417ded4c915d238ea158ab62a149f361114556bda1452a05d14332865141ef26513cf0c1f13b047101379cd9b12d11c27120851fd11d1d8881181f24210b499f8106984cf103832a40fbb5b380e01e1400db4c1470d7fac5e0d77857f0cd260b50c5fb4c20bd7b74b0b2a6ba20b2993850b1be5f90a6ce5cb099dfa6808f73547079868f0076a49b5075fa7be061a0db80577d0a3055fc3d7048858900413f7c603cd63e2016dcc22014df15e00b084d1008213cc006abfe4
  | 8, 1 => 0x3e4fc0b33def62a23d64610a3cab3b713c8c6c9d3c3cbf563c369c323c34df3a3c2676863c1289173b9177683a5455dd39e982553976f127384527ab36eb919535f247c434d0a83334a00cf7336c71be3338cd9c3324113b31c204fd31608b2231068c8b2f626d3d2e402b722e27fb172c2107d92ac965be2ab77d3a2a950ad3295570fc2954703929058ab628ed15c0289e0c9c287f3dc82867bbc1280a416127c86ce027baf4132786c7f525b927b0251dd74624bd5bfd2478b27c2437f8d6237b2521237879ae235b4fbf2342f58f22eca22922d0bd6922ae0416225ac53f223bf66b21cbe98420788fb41f6dcaa01eb12ddc1e35f3271e083b981df4b179
  | 8, 2 => 0x5f941f8d5edbf8195eb2743b5d918e7d5d6de01d5ce442d45c68973c5c547b085b7e9ad65b659f0f5a5e36e45a3002915a0e934059c56d2059c099e6597586da596147975950f1a6591d08e259122a2e58c8d457577513cf5760eeba55fee27c558aa58354d7dcfb54d6727354314da953f405c6538572bb531e003a529923c85289589651f7e0ff519ed554516d1ac9502359954fcb43744e9b85bb4da98e344c7f73d24b11f0af49b3d4d649af714b49845fa849555fd048bed9b248b258ef48938a1b4633237845f771e244e82579444c45294341184b42bd074f42a55cae4236a79441d2ba724112dc8441040b2840c863e5406c6b6f3e9dade73e7b4a08
  | 8, 3 => 0x7e2ce4147dfe730f7df999f07ceecddf7c8277537c7bb2c47bd52baa7ad3bdb17aa6ecf27a467e047a22df9379f697be79c01e4979061ea478f09b8f784884eb7788a7a57723f1b5748a949b745b6ac9744c5cc7744033f07415e3527400d19373fb28e373c5fd0c736897a97318b163725e3fe3719fd7cf715c1a077107995e70e0aa5870d44f526f2fff5a6f2c5a3f6ef8ac436d743f776d6e766c6cd88bfd6ae8ba686ac452016a9e37a76a1fb53f69f1443a69edbb7d6998abfb6875487e6615b0be655c985065266fab63dc6de263c2292f63adfcdd638bafba633bc97463037797626d93cf6232012161c86f05602079f26008b47d5fd269615fa4d81e
  | 8, 4 => 0x994468d6983eef0297fa38e197e25c989793c34c97383e0897188d8f956fbdb794f7792d94ca98ed937b7d719322a3da925756259161bb3c913b6f8a90f3fe1890db5b8190d52f4490a871e59090c03c9035213a90034d1b8f278ce78e5b58088e0f950e8cb9acb98cb225fd8c8dea528ba359878b31208a8b0ee9708abf032a8a5dfa538a3401928a05908d89c0860789b8d589894c935b888994d1888972e98829c92188205e4a8811fef18810e0768758dc41866edea0857d3b628514c83384abef31848ab93c842f0dc18427055183d71f0b835cdcbc833e0de882b3120582abde01827c9890822cb24a81dd16ed801d00d07fcd1a8a7ef6c8f67e54807f
  | 8, 5 => 0xbf635990bf2edc2ebf100d5abdf5ef6abdd4b347bd633634bbd4b646bb354a2ebac8c868bac7849db942eb94b8e4649cb8c595c8b7e8f329b7b85af0b71feed7b6e481b1b5374793b4cd6360b47e50d6b42017b7b1eed1ecb1e6ca2cb1da5124b1cb238cb0d076d1b06ec013afaa3173af260a10ad88bb71accc3484acc67250ac980866ac103e19abe0c65eaba741d7ab887303ab3ba194aaa63c4eaa94425da92eeb01a874d702a834aa9da7412e11a6efef84a6b9760fa5def07ca5abefc4a4432fc8a37d83c6a22a26a8a227ae5ca1d7c816a0f68528a0dcb741a0bf54d2a07ece65a01209299fffde659f9478ea9eff3b5c9d5b89a39c2d8d1f9b424289
  | 8, 6 => 0xdc6a7cd2dc2abc5cdbf056e6dbb000fddb34783ddb163872da6730a7d9fce9a7d9cab7a8d95d8adad841a0ced7a911f4d7a0ffbbd71aa000d6ce7d0ed697600fd64eeca0d647bc6bd6011ce1d5fb56d7d5a420a2d56592cad2e92712d275a6bbd24735b6d1e2c1d5d1706509d0cb39fad00ae15bd004750eced11fdcce95a019ce6ba23acc8d94e3cbc6697ecb926da4c99bcf93c8ab97f9c85ea5f9c85258bcc81fd3d7c80ebfb3c4f802ddc4de855fc4da37fbc4c66b10c4b0145ac4214646c3f62800c3e7cb06c3a2b42bc3645ed2c334189ec2bf3a08c2bcb9dbc2795133c26484bcc1b73913c174a990c11744f5c0e63171c0d480debfb33fd6bfa8576f
  | 8, 7 => 0xf8bba07ef802b2b3f7ca8876f6cffd84f699840ff663edcbf65c08bef566aea4f5081cf4f5081779f4b962fbf410ce99f3e69ccbf3dcb59bf39b6382f32f362cf32e0685f2e4351df2a2f1a6f1eac91bf1da161cf1874119f0c18d54f09f62d2f08585f2f0764fc6f04f0c7defff2637eff21729ef96a41eeea9ec6ced83200ded28ea7aecfa7975ecb226aaec5cb156eb7e7db9e9a79f97e91ee5f9e8d369a0e8ac9d5be89cf02be8696b27e8131133e770f61de4dc7b0ce4302c8de348632de311e9b8e2df2e6ae2a2ceeee1f58345e195c17be1818708e0152f3ae0009cf6dfdc89dbdf79e331df46d827dd778287dce1acd9dcd90103dcb44a84dc887696
  | 8, 8 => 0xfff79207ffb82d63ff823013ff061810fd9a9d90fcf578c6fca68050fb974956fb60cfe1fa660d3ffa379c3afa2d26f0fa17a253f99bd50cf9727d89
  | 9, 0 => 0xfd8c2e70f8a07337f5c1e1c3e49264a9e0009cf6cf043061c8e7d80ac1fff3ebc1d182e6c055872abdf5ef6ab81f6c9eb7e8f329b7990ce3b1eed1ecb1418643a1649e549de1a317979e5bba807e4b48805f7c747c18378268906bd4672e5f9651f7e0ff5152bc354faac7223939be7b347272a92e27fb172675dec520ead852154374e006379493
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xbb5f0fe154ec94c0200a9a9f
  | 5, 0 => 0xd13d8f8bcf1a099cccf9cbffc69ed534c506a500c07cb251bf481869be267d70bcd4872cb9fa85bcb9d50b51b83ed567b4406a01b36d24d1acdc0adeab62b7f8a4274634a09fa108a00326bb9f41e1619c38eaa991230ff78e5d67a98be19f0689b680067fa8fe9b7f6da4d57701c168746e27dd71224f7a6b67c57d6af7b33b666a24cd65b63b09614e3ba360f3955f60b9f8f25ddd7e9f5c0fe8665b8a9f4b5a323f6355224ee052ea75c550101591484d5e084796d1d73eca8db7370f567e2e572d662e2ee35e228756f5227f8fe01e0dee4a133b0e0412a855ae1030e5a60ea89ab80a33d88909c7d36a08cfed2907f1701c03a850f6026a19ef010a5a88
  | 5, 1 => 0xf223fe35f068113fee3a0650edab3000e6b135cbe2f72591e1f92c80e0df45e4dd09073ddce24cf7db42ea7fd76ce466d625434e
  | 6, 0 => 0xeae5e3e0e8ce4e90e12bf340e0b336d0dfd8a760df260fb0d8bf13d0d6c85ea0d41e8dc0d25f6c10ca415f40ca0fe0e0c7a28220c08926f0bc18cb90b8200350b679bc60b42e5440b2746820b10d69b0a5992b009c0c3a0099dfa68094f637c092ec76a091244450867d09a083d664e07fb356107f9d06507d680c4076391060759c9b60720f43f06afb1ff068ded47063398a20632c8e806032b4f05fe8ac005eb4e4305c01a5905a3f3ef059a3954055543880535d6ff03eed64503bca3870387da7a033c492e02ce8b900293b8a6024f544b01e5a14c01d0e08a0199fc9e019045de017ae541016dd92c0153efbf0131b78800c8e3450092e1b7006bc398
  | 6, 1 => 0x1c5643b71c2535e91bddb6a01bcbdda81b9107ce1b855df41b6f40311b247b1a1ae921541a8ff2a81a42284b1a2ea66d1a1b0c3d19a7781a1988ef97198163d0196a9183194f438f191f17031912b28318aa0feb186f312e186d2829186324fd183bd5fe17c6339e1777992017495f3016cc21d9166e3f41161895a815d5e5f0158ab62a1585b4d0156fea6f1536de9d1534d5d6151a0d8814bf01ff147d35c81464e062145966081452a05d143e7a7c140e4be813f1812813dd181013c3acc813bffaf613ba23821293c2b612839a0411ca594511ae20f711a19dc2118e3cd110ac0eb9106a693e106984cf103832a410200b4d0fe9a45c0f6d98e80ef9ed63
  | 6, 2 => 0x2be61e122b81c3112b3c27ee2adfd5b02a3ea3f92a16cda5299cd5d229879bca2935fa3329132b3c28a0b23e288847d42826e6d927e19c1c27ad8425270ad06726b7a157266b100f265d28d1265867da2621b72c2601b6cd25bffc3b252f1096252046e824c8406724a532e124437c25243c0d0624361aff24144b4923e3e79223d0d0782373335522d4635322bc9c9922aedfad2263f261223ca8f721fd463d21ec4bd32185072a2078c94d2070bbed1fd816dd1fd5b7331faace151f6c27cf1f0cad541eaecd061e956fe91e8bc4f21e8850a11da640111d8e59841d3b5bb21d2fb4ab1d10ebf01d0960291d0958381cf4f7111cc4b0bf1cafbfd41caf82b0
  | 6, 3 => 0x39d53531395b30de394a383738f4690d38e1f5c43889e99038359dca382e4eef37f80a9837b71e5a37a8b9e93781b44037040ba836edbe0b36ac60dd36aa9f1b36a00fb83698e6d1368596b03615770235ed92a435d3546035c37ef035b18d3035701d46353e3a47353236a034f7eabe34c52379343e3d58340ae0a133dfedf733a08178336b16bb3338cd9c3324b64332e046c932c471c032602198318a1ee83180d832311e36943049e0702f74a45f2f2b2b102f18a2252f00597c2ec88e662eb3d3062e80c4512e6fd3f72e5029bf2e4791612e349f942df6d6722ddb7fd92ddb4bdf2da74bbf2d4b374b2d24e0f32cf7bf7e2c502e222c4ddcc22c252046
  | 6, 4 => 0x46de347746c4b938465c26ca460a7050456d1d2f44c1fc8d449599b0445f47bb443f1776442a19e04422cb8243bce37443b0327a43aa0aaf4356ba9f433928334325839d425c7dbd4193b233418ef935416d679e4125b4b440f37b8140a952b5408e4c83407fd9d4405628b7401fb5d3401ecaf64014929d3f2908373ee67a623ea1d7523e8cdc503e6649d23e0d94e73dfae5f13d4871a43d262e833ca4ddad3c7fe0d83c73222f3c6d72a53c52272f3c2676863c1b1d873c1a07443c06a4f93bf85c2c3bf730a23b7ea33a3b7cbe273b7a31e53b78223d3b6889f13b3c70f63b3bc9103b3b8e873b206c593ab3211d3a9fb2983a7fb9e93a7f202a3a6ad9a3
  | 6, 5 => 0x52b4e4ab52b1a46952b19078528db54252867e485241535c5209dd4051ec81a8515e1b285159d89c510ced5f510cb97450e9a93550e9753b50541f0e50319677502fe8c7502a50e850141eeb4fa359aa4f5dc0164ee8a1504ed9ab204ec4e5b54e4e35844e41db044e3c02114e24aaf04e1974f94e07a22b4daf1e7d4d91f2594d87193a4d4b77bd4d28d0804d10f8114d0a50c14d0523944cb5b9c94ca05d4b4c795dbb4c35d5754bc7c6084b9fd59e4b8cadef4b240e6b4aa2f9314a34ea114a27fa3f4a014a3c49aad5154991985049761cd3494ac6ca49300761486b3cd24857875d47fa100947f2da5747edd10747e9988047b3fd4847651da84742b9d0
  | 6, 6 => 0x611c87746082217f6039a06a5fe559475fd914015fc686e55fc1da1c5f65bf705f55c3235f2fed7f5e715ce55e13d74e5de4bc145cff181b5ca068b55c0c5bc25bf82ed05bd4e09a5bc9836a5bc2ff705b7fcf175b62f9b45b4663015b3032895b0f04fe5affc64d5ac394e85a5682f85a068b805988a25959687e8b59122a2e5911f634590d899a58f786ad58ea1ab258c91cb9589d52ea5822b799575abc6156ffdb7056bb705a569abff756502c87564f6b3b5624dc715576023b5554809a54f332dc54ef843654d63a4d547b4200545db94b54492836544727ff5422436f541d8d6b539177255364915e535021be53129aaa5301a20352f3ecf852f01c6b
  | 6, 7 => 0x7264e3ab71ff33db717a44f9716d9f50716c35b0714d8b23713000f570f44c5870ab7c0670a723037019e4986f8fecb96f8509a66f5f537b6f0727b16ee173246edc63aa6ed645f66eadcf536ea6ee026e5119226e0092026dfe91cb6dfc29d86da831f06d7789026d09cff76d078b8a6c7066416c39a4b46c37ed266bfd44d76bae5add6b1a20136ae36ff76ab0f2a36a9e91396a95861b6a0a305e69e11366691da7a368ff2de868fdcde968f8dbc86875487e686b47476838f9ef6837d21167b26ce7674f2c826749f3c6673b1b20665356cc659c22ae653faf91651d1bfe6396fdcb634fd58d63369b506312fd3f6302309662913b8c6218a0c461b1c2d2
  | 6, 8 => 0x82cd2422825f1292822cb24a81755afb8108238080c47e2f805eaa59800c7b498004d41d7ffc859b7feb4ddc7f9231457f81a29e7f7b57037f60f92f7f2cbdc07f1c4c377e498cd17e2024b97da586047d74a8ff7cbf38f27cb75fe67ca3498c7bd8cf5c7b5ac0b07b4ec8f97b307b647b2b92967ae9e6a17adec5377a3c79667a2f1f1879a6637a799d625f7982b7ae797726387966edbb78d4eed378cc1cd4789c8890782a29d277ea799d77dc120a7790757f778056e97723f31777131a6b76bfe53076be66fe765dd814765a6b5475f65d5f7580ed3674b82eb874905c0f747516347440d6fe74148e3273bdf54c72e860e572a1847e727e032672748c7d
  | 6, 9 => 0x8f5756da8f4da6ba8f2d1cc48f18221e8ef38c878eca25028e9d07ee8e66f0928e47c5db8e003df58df864b38dd311948dd21ea48d9e017c8d12754c8d119a978cfc5fb28cf90a1d8bf1f04b8bd8099e8bafee1a8b717f818b1e1a658b08b0908ae0d89a8abcdee08aadb6038a5bdecf89b582cf8957e5d2894a56d08912ee9188bc7c57883e1ce588345ca987de954187b5290b876af7728758dc41872b60f8870997088706071886c139c386858618867eaf43867ba872864aa84f86352307856e95b484fc2e8684d7fe2a84912d23847cb0cc846d2e658454fbe98431404e83c65cbe83bcc71b8384bccb8384bcc5837fdc0b8375e23383473844831ceb8a
  | 6, 10 => 0x9f7fa1369f644ba89f23cd759efc9ef59e9f1ec19e9c2cf59e6ee41f9e5b5ba89db031d79d3b2c7e9d1a21449cd455569cab79499ca3032b9c612a509b97d2e29b8ae39b9b4e3c859b2cc4c79b2384549a9aed4a9a911f6b993f12e4993af40a9937de2799378cfe99096d229887d293987eb2b698512dd39760090997282d0e96ce65e09676a2be961115839533d22e94c36be39497aa2f9480f8c99470bef0939dcb899334806d932d98a89327043d9323c1a792f266f392ef6de892bc487892b96b9d9253f25c92325c95922542b6921bd8b491a1e3699147ee3f913b6f8a90d76f5a90c4e42490ab9b4f906450b1903fb60c901daf868fd6430b8f5c7f9b
  | 6, 11 => 0xad7b2d30ad584309ad279d41ad04d993ac5b707dac2966e2ac2766ababd34280abd28e28abb1c06baba0d7c9ab9b11afab04a8afab004070aaee4ce4aab47ea9aa75c467aa4ea8bdaa20d0b0a9ea81f8a9e7f6e5a9b00732a97e5736a93e59d4a8f32dc5a8bb76a3a8a3698fa8978037a88271bfa85471baa8448342a817535ba7f45d97a6da7c81a6b9d734a6a0d08da687b6f3a63c1a9da583ecc9a5434fe9a5050305a4d42834a4d1460da49bc8c2a47c64f0a438b18aa3d7a039a36cec9ba318f652a2ea9daaa273e623a25c7bc9a1f586b1a1efec3ca1cf2d22a1330beca130137ba0bd70e4a092c578a08fbdefa07ece65a06f442aa002121b9fe31fd8
  | 6, 12 => 0xbf945cd4bf1f5d5cbf1a848cbee231c9bebb51febeb49eb3be98ca3ebe20e5cebe0e6d6ebdd8e0a1bdb67cc8bda9e74bbd8df87cbd56d3ebbd363221bcb1993abca20776bc29d8f5bc1767e6bb9d5a64bac7e243ba8c0875ba05e4d4b9b7f60ab949c82fb924c98fb8e8cf0db8a6daaab82968a9b74fd117b72cbb42b6799eeeb662e315b612224fb5c48d66b595b0deb56ec685b50bb34cb5027d5eb4faf197b4553a71b3d0dacbb3cdd607b34707d6b346b33cb30e1fe0b2f25dd6b2f1bc9eb2ef47f3b2e10398b28389e0b273c9fab1e6ca2cb1bd1bdcb109137ab108441cb100fd89afcc2e24afb967a5af2a552aaea36b5eae23d22dadd53029ad88285b
  | 6, 13 => 0xcd1a1064cc8f9bb2cc87dd3bcc6690d6cc5d1b0dcc5bdaf8cc3d7d3bcc03a8e6cbcb4b5acba91aeacb752588cb212faccaca162bcabeb67ecab01472ca8b376eca1df77fca08a2fbc9d2a9e5c9aa5fddc97605d3c966d145c94cbc82c8d08d2ec891470dc859dbcac7e9c003c79071b4c6a465e2c5f688e1c540a855c4e771a0c4d44d06c4cfc81ac4b61f75c482fadbc4422fddc434b83ac41ef35ac3edae22c3c91a6bc3b80ff5c3a1ebc4c3895939c3694d7ec36770fec335c102c30916a2c29b46dec28da43cc268bfedc255e80ec21c0661c1eefe13c1a8b0ebc178005ac15767e0c0c160b9c0aab97ec056f814c055872ac00af83dbff38469bfdfe772
  | 6, 14 => 0xda11ff13d9abf572d969a2fad92c6262d91d4f10d8a1cb4ed886dfefd86e68a4d8521a8ad83ee905d8184186d813e51dd7f413aed7d58e43d7797dcfd75b95afd73624c6d70e3db7d6c86b73d697600fd68f954bd687cf4ad670d40fd645c8a0d628dbbed5a47c02d5a420a2d5869f09d581b8b1d52834b8d4f1b955d490280ed4319fcfd40660fcd375cf74d343067dd2bb268ad29121a4d289ffedd1f231a0d1a2de3dd130c7b4d107eeb0d0bf12a5d0b52d7fd0ac5b80d084ea15d0819567d03b5898d03b3085cfeb6ba8cfc98c1bcf43b10acf35c3dfcf0af65dceb25b63ceb173d6ce506599ce3bcffdce06dc68cd72c629cd6ff049cd68aa13cd55f1a4
  | 6, 15 => 0xeb42f4f1eb258a25eb23469dea910cacea2ec131e9fc1760e9d505d8e984df62e9803947e93390bee8f0c12ae897ea7fe897c902e8777d9de830109ae7ddf37ce7b6ba6de73c6280e6a3a5e6e69c5acce685cbbce636160ae61dfaa2e6040610e5f4e707e5b11143e501884fe4107fd6e3edb690e3902cc6e31b2deae3124e56e2f96ba4e2867b6ce23c1d7be21ae8ebe1bd065ae1b3a359e1b2d148e195c17be13bf647e109786fe0cd1053e0c063ece074b2a9e03c41e7e0346613e01d88a3dfef31abdee586dcde34b253de0d4ac9ddf999a9ddca5e1cddaaa7c8dda7c3fcdd799bc3dcdd94b5dc439e04db601ab7dafd2a36dae4ff7ada465c4eda21e5c9
  | 6, 16 => 0xfacadc56fa901f5efa7cde3efa781163fa56e21cf963a2aff956edf5f9357504f9201825f7d51a86f6f0be24f6d86ce0f6a4a3b7f68b3d7ff689cc95f684d1d5f66faea7f63b7536f5d1dafbf5c352adf5c1e1c3f56c8c0bf54891d4f4c9dfe6f4ad7e93f434df3cf431f22af3f7a0eff3b29797f3b153d7f3514d18f346a2b3f2fad119f2f09a2df21df3d3f2098456f1bb971cf0ed8e92f0b4ee16f03a2303f01a7183eff2f75bef5be5ceef5529a5ef3118fcef2251c0ee65f244edac273aed7c7832ed4f4056ed2ff30fed2738d9ecfa7049ecf1419becc239aeecb226aaec8da6aeec8abe8cec7b5f1cec4720f4ec08b08debf45a2beb677880eb651779
  | 6, 17 => 0xfff79207fff4bca2ffb327b7ffb206c5ff9fe223ff9e0f99ff8a5218ff3f047eff2c248aff00a0a2fe9e84f0fe234df0fe1aab4bfdfed050fdadc901fda62fb5fd8e3d03fd63febafd138af3fcef93cbfcc9b822fc6f11defc2ba854fc19e688fc0c125cfb325bfefb2e144afaf8a92dfae48408fad45c9e
  | 7, 0 => 0x4bdab8904b1007a04885890044b33250443f4ad0428b3f30409f99b03fb816303d7571e03bbdbed03b4766e039e5c2a0351f10e034927570343c5d5034138150338f68d032323430321720c02fdcc0702ea07a402e4ee1f02e0ba9002d3c16602d2ac3802a7ed5d029da6c40293f713024fc3e5023161f70229148c022465be01f6a52001e080c801c8359101c0569e01bfe52f01bdb09801a8f358019683b80195482e01909e9e018ef7f1018e06e3015f4c73015e95e20152d4f50137a5f3011f7839011f771101179f2d0117549801142ac900d6261700d5a07900cd173100b345ad00a4169100673428005c8c2c00322ed2001ee5120008bbb2000397cf
  | 7, 1 => 0x9cd447d09bf90ec09a1db52099dfa6809669d500950200f094711e9093d3a0d0923ae6f0904ba7708ff681d08f960ef08f7354708f44a5308ebeb6908e3661a08c535f908c0f8b908aafb450885d2af08830809087045ae0850452a083617a90824f2350821575f080a4e9807f8abfc07f8067107d967a007c1deb407b3e0e107920bd2077bc3f60759db750714d81807123cf90707d66106fddaea06bf509906b1cff906a408b5069dfb9406803eec06716fb1065c009106581da406541da206379493062c6f2205d1600005d0a90605b898c405ac8f29058fd1ca0579ba2c056e0b3d05310c1104f38ed304e309a504df39f604def1ca04d9a7cf04bf360b
  | 7, 2 => 0xde129540de116c00dd10ae20db54d5d0daf32000d9fd3b80d95629f0d8891350d85dfb30d7a25d00d65f2cf0d6481e50d6278200d44ea420cef29b80ce91bcf0ce3a1940cdbd8c80cd88b4c0cce52380ccc914b0cca4cfb0cbeb80a0c872c600c7c8bdc0c7b1c3a0c3af2ba0c33b9c70c3074110c23d4220c1d10880c17d9380c1160d90c1139b30c02ebee0be5653c0bae16d80baa8f740ba6f52d0ba168660b9f65030b9d0d810b968c3d0b7057eb0b6b23940b5b8ac80b4c88ab0b41c5200b39014a0b2c8af00b120a690afffe5e0aee5e8c0ab009660aa87d9f0a87960d0a86f5460a83d80a0a71b9000a51c2750a320d520a2c4c190a1db0f509e789c0
  | 7, 3 => 0x1372cc3f134930991345687a133d2212131eb463131d404d1315b48612f01a7d12bb919d12ab2549127e383412761e81126897e8125bbe0c1238e16c123745bd121545c611f676f211eb4c3811dd088d11d1d88811a26e941187840e1185bfaa1171d9de11684715115a46531153d7dd10f4d04210dec9ab10d22e4710c6c8df10bab76a10a71ff510a68b2b107e5ada106984cf1050b23c1039df41102f8f7f10285f1f1026a74d100bd88e0ff0e54f0ff092b30fef08cf0fda62450f9b42880f8420790f809bbd0f74b3680f5d74390f39d6670f05de770efe4c790e7644990e6807390e3b37ed0e1d00fd0e1cc9680e1cc6960e1bb3c40df008fc0de456ce
  | 7, 4 => 0x1833d17c1808da5c18027f5118025d1517fece1817ee2a0f17e1e26817ded4c917db1d3917d729ca17b1f1c817b1bc4d179404e31791c549178e743a1789c943178743841747b284172c8ba317004fd616f231b416d97b4416d82e0b16c8d26c16c0df8916b1fab316af081b16964991169375b11651b376164e80b41643fc681635930715d238ea158359ff1574a7ef1554a846154374e0153f1a5715371297152ca70e151e5732151cb66414ff114d14f84d5114e5eb2c146a2956146806c51465a7a1145f7d22145f14ba145468ef14506b521447995314414c1c141d65b91418050f140f8f0f13ea4cd513e9053713cf0c1f13c7bef813aae9551379cd9b
  | 7, 5 => 0x1c0ecc0b1c08b5651c072db11c0587e81bf7d90f1bf109881be5be601be585111bd987271bd90a3b1bcb48db1bcb1e011bc2094f1ba270a31b98f26c1b8802b01b82dd711b62f1211b5d489d1b51e3ea1b4f4f561b4661bd1b3872b71b3743ce1b26c84b1b0dadc41afef08b1afa74f51adb4d421ad6e2051ac8497e1aa236cf1a8dbaae1a6de2e81a566c4b1a4d88561a32bc191a2879021a0f3cc719fb49f019fa5dfa19b8e3fc19b6cfaf19b552ed19a1a835199ba1381988ef971986c9dc1964e11b19634af1193db17b1938115719284a5f1920441d190c8b9e18fe202b18f0020318cb713918ae1755189b6235186538db184b6184183b5486183ad3f3
  | 7, 6 => 0x20ead85220e7c09220dd868720cdb82c20c055a720bf402d20bc1e3820abef5d20a3efff20788fb4205fb82a2043bdcb20382f1d2028cfb62017e10220119c7c1fe8aae41fcf702f1fc70ef11fafd28b1fa868f91f79a22f1f6b82621f6a1b5a1f68bcae1f2e66891f06b2041f0039441ef15eb21ec0e1e41ea0be561e8f61481e869ea61e74a8ee1e3fc25c1e1c2bfa1e169fd61dfe10121db85f851d76e7bd1d684a671d6623ac1d65a76c1d55c5f61d47183a1d33f3511d2bd5dc1d1b4d1c1d115ff81d0e58a51d09052d1cfe88041cca541d1cc2c8561c8b86661c7dbd491c64144f1c5313d81c4c49491c462ead1c3ffaae1c1aea371c13630f1c0fb012
  | 7, 7 => 0x25a3a8ee2596d74e258d5767256fbe33255fcb882550085c2549200b25307645251bebd5250f5808250e77c0250d9e3325022e4b24f1dc4b24e9f64f24b5543d249ea49f249e80f8247ed85f2472d4ab2461ac5d245fe76b2434cb1024340aa72424751b23ee2a8323dc589723c310b523bbc51b23b8a04d238ba379235c79be23583f622349848c23409a6222cd8fd322bb9aef22b1cab422b0738f22af984622a8678922912db8228c8f74228645aa22792c242236ca16221659122213ee7022138e7e2209508221fa2bc221f724f121e3414b21dfdf9d21c624ce21bfb987217bec5d2174015d216b4aad2157571e214878cf211912bd2103a39d20fb7acd
  | 7, 8 => 0x29f6964b29e4b49c29d61b0b29d4e95329c3425a29bd9b3829ac1d46298b847d297bba74295f72a4293840c22935563829306c5229298835291b364b29187d762912af8d29120b7428fc424628ee7bac28c009ae28a3b2cb289d566a288df1cb287b48c828690cbe2867bbc1285452e9283586082830f43327febf4327ecdbde27e3821e27dfa58f27df470727d2c4ae27cd499427ad537827908336278ed9b7277c3a41275daa27273ffb012703cd5f26fc3ca326d52424269996e426842d0f2675dec5267441d3265ae116263b382c2633f5a82628028e2624fc2626218e78260aa60a25ec052325eb9a4f25db3dee25c8caa525b6b43825b3fa3325adb3c9
  | 7, 9 => 0x2f4e964e2ef267022ef06fef2ee6632b2eb701b92eafb71d2ea80e0c2ea458242e97b8352e6cc0122e64f8e92e3f130a2e36469d2e27fb172e1f70912e004f572df8a7ef2dea47f82dcf6edb2dc694ce2dc38e182db087f92d9cfcb62d742d402d5663ca2d2281f72ccd1e522c9e4ebb2c5a37a32c5958b92c52ebd92c4e73d52c2992f32c252c3e2c245b912bf6e05f2bdb4e7e2bc86f5a2bc0ed1a2b8a0a1a2b7feff82b7815362b72ce622b6fe8482b62b7902b5f5c1b2b4a33c82b3e3ef52b3b37ea2b35a66b2b2088962b1c69162b1a167b2afb64332af6f96c2ae19a892ad2d3592ac931462a9d5e432a4c739e2a387d852a30f1be2a181a6e2a06c5c1
  | 7, 10 => 0x32fe8d8732ef2c1432ed022c32dec47e32db858832d2fa1d32c8096c32bc1e1b32b589f732a9228e32a15e1b329723353291bf373276ad383251609b325141de324c1d61324205833232d0b931e0475b31db6c7731da1fde31d4871731a02ae43192220f3160f2ae31570a8331403d703103762a3100eee130cb37f330cacdcd30ca18f830c266c830bec88030b230d130ab8f0930a9b134309624533095d33d30954fa9308aa702306b17d130503a85303940f830337f12303259363000ff9b30000ca02ffc75482ff03db72fecfcd32feb17ec2fe6e6362fe46bfc2fe1a08d2fb8ce552faa4b472f8970cd2f7e118c2f750b112f721e3a2f702c282f56112b
  | 7, 11 => 0x376fc9513751fbe537421e1e36feda2036e00ce036dbead836d1f13a36b6761736ad2af436a2da9e3689aca1367bd8c9367b195c367a3222361b78533611fc8c35ea5c8235d353a335d2540335ada0433599652835598b99354c2e66351e1bb43516515d351583f835094db634ff52ed34fc381934dd694534d1e87634d0a83334b9fdeb34b6708934b35aa634b1aadd34a4f2d034a409613484e9a1347bcfe7347272a9344342de343f631e34359073342eb40134285189341b4e6b34155082340a661633f48b3b33ed744b33ea25e533d4337a33847d60336bd237336764a2335fc523335176c43349e3453347bbb833300dcc332c539b3317e981330403b1
  | 7, 12 => 0x3bce5c4f3bcaf84a3ba231503b9ab32f3b8438533b7d958c3b7d8e9a3b2b6b293b19779d3b0fa0343af28d023ad5c7d53ac5c8833ab2e4993a9646823a7d46c03a7b596d3a4dab1a3a351ab13a102d6f3a0bd18039f46aff39d9d41139d6d82739d366e839bdb74c39b78ae039b2781b399986b33976f12739662b7b395fd2c53946ca3139443e613939be7b392f2839392bae563929f721391ea2fc39153e7f39120f74390a82b439079e3a3902f6ed39001da438fb1cd538f8aec438c8d85a38c294cb3872c7bb385f49cc3851c93f384d475f383d1feb383ae62938230e6f381ed65a380a015d38013c4b37fc0b4137fa6f0237d68a58378cbba23777801c
  | 7, 13 => 0x40d8a39240ce10a840c42bc640c1f07540bbde7a40a923ea40839c4b407a3118407807ae406f442a406f3edb404cc28c402bab9f3ff940e03fd479473fd0c5103fcc95bc3fc509f53fb384a03f88b2b63f352b7e3f0d0c5d3f07214a3f05ab053f0507fa3edf9be23ea3a4543e9dade73e5bd9fa3e3190923e25899f3e1703063de670fd3dd8c6a23dd7f8483dccf7ed3dcbc0b73dc5c7fd3db81fc13dae1ea63daa07763d9020a33d8e6dc03d836dc23d6cfdfb3d42db5d3d2ab67c3d259c443d0bda083cea84683cd63b553cc1bad43cad51bc3cacf2c93ca6a02c3ca333b13c8464dd3c7616033c67a0b53c2502da3c1644f43c0b3a6e3bdd90943bd152e8
  | 7, 14 => 0x45069d5f44fe3b4944e4c03c44e2ab7344adfb2244809b4a447d16a24479810c444d97734437a3c3443496bf44275fa0441d1b5743e8ef3943e85b8a43e7e57043d3d4d043ba5cba43b9ae8043885c55438440f6436f5ee0436dfdd9436387124354eed1432dcf0d42e61feb42d880c142be102942af236b4293526e428cbdfe427126774260e6af425b485c424d2af642416ab54240a5e642390775422a361942231f01421c4d0c421440004209bc3d41e85dff41da712141d70fd741cbe2ff41b7971c41af1de74178f39e416065f441519c5f413d61d541343e33412f4202412c284241257d8b4116874f4112026d410dc2ff410243b040ec2fa640e9e114
  | 7, 15 => 0x49f793a549f7896a49f6fea449cb776749cb09b749b6671c499109f549883b7c497feda749555fd04909c50348e39f8f48dadfdb48cc49e448caeb5f48ac85d248aa19e548a319c04893121e488ecca6486f84c2485eb4aa4803dde247e9988047df418447d039cb47c70a6047a45a5847a2ca0e4788c255478772324781a1b94761d006473b60c047109e754707a8364700abb746f0f91646ed9af746d056c846bf85b846b914f546a72bb7468c57f94681b09c467aab894655b88746514118464a2c3f4643b872463b6e9346332378462c94804615837c45ec7e9345d70f9f45cab6ef4593a561458c65e64565fe77455ff863455183d5452b83b1450e6f84
  | 7, 16 => 0x4f145b194ef69aca4edad7d94ece922a4ecb075a4ebdc09b4e89511d4e6dda554e6c2db14e6ac4724e6914a94e5a93754e2fa15f4e2b813d4e17ddaf4df570fd4ddfc3894db5ecb64d7721c54d6eb7ae4d6b6a244d685fb34d3fb4394d25df0c4d0d74164cf1d44d4cdcc3f34cd919484cd604744cd3bd234cd18d814cca446b4cb5b9c94cad7f534c8c82744c69e54a4c47a3fd4c475f0d4c45d5dd4c2dd84c4c08ca674bdd7af14bbf65104ba14afd4b8c1a7d4b4c75504b4348154b232b024b01f58b4afd202d4ae6cb974ae4d6f94ae3ac0d4ad59c3c4ac829f44abadff64a96d7ad4a86f0f04a82eae24a8043f54a5823a84a5662254a3cec994a3943fd
  | 7, 17 => 0x54002fe953e1618753e038c253de0db353c3442353a89b4e5398fa655396ee69538808a9536b451453687d6453356fb15332c37b5332ac93532018e553194fd353041d8653023f4e52fe33fd52ebf58a52d4794052ba60b952a76325529c0f44529923c8529814435293eaa6528db5425287f14f5266c77252467708523626555233face521bf6f451f7e0ff51ec81a851eb9812515fc3f65159570c5152bc355141b905511de90f51164a2851112d5d510193d550f1b88d50d8d1565094985650872fcb5086414350776b3150766e16505ce31850328328502359955010e0c950023b1b4fb4f2b54faac7224f983c944f95e37c4f496ceb4f253e954f210e24
  | 7, 18 => 0x58c8d45758a5211e589705ae588e81675876e96c586a95d5586a92ab5860d4395856fee35856a10c585510435842443b58340bb75817d20b580f7ad3580c041658064c0357e6a99a57ca7d1557c9e48257bb70b257b7857e57b1e1b157b0654357abe465579ddac957930f65577b2cae576f790557258ef0571e8b3f56fecba256fe116856fb893d56f5142f56c6cd445698e55c5668c25756661e47565c8e26565c01475650c0c7564df06a5633fe3c55e28b25557fdd5855711f9d556b74405561517355556c7654f06fea54ddaf2554d7dcfb54d1c7a854cabcdc54b3895c54ac2bc254a4c7345494713f5481771d54644b8c545024f25438f56e542d67ec
  | 7, 19 => 0x5c54da795c4d4eb25c3313965c2f84695c2d91435c25cd505c0bb4ef5bfe72e55bf676135be5380a5be205375bde48595bcf14f15bb82f335bb795ca5b81a0f85b7e9ad65b7673525b74fbeb5b6f00e85b652e255b58898b5b52fb1e5b113d475b106d935af905bc5af423bb5aee7ec95ae80e915adfb81d5adce7575ac8af1e5ac70a6c5a8522475a7ed2885a764b265a6e77535a5e36e45a4560d65a2835d45a23344e5a0e934059fdd49e59fb845959f41dbb59eae4e059bb324e59b137c559b11f36599c624d597c73c1596f7d31596aee6c595c9e2f59565f8f59342e6b59303a0e592c1d5f59281fb459122a2e5911f634590292e258fe698458d5b13c
  | 7, 20 => 0x6178ec0d6173e09b61720560616d99dc614f223361352e9561340bcf61296c366110589160f2ca8c60df28fb60d99f9b609b2adf609b1e1460658b2260608a27601d656c6008b47d5ffea4085fc392f65fa4d81e5f9e22345f9ad7135f941f8d5f8ea0105f80b0bb5f57f5615f4b0f2d5f1d68435f17622f5f00db325efab08d5ee4c9fd5ee2ed7d5ebeba135ea254cc5e40b94d5e2599015e0a509b5dde1cc05dd996a85dcb8cef5dabc7605da0e1e55d99561e5d8ac50d5d8986bd5d7981b25d5972e25d5708e75d4df6b55d4b10ad5d4600cf5d301c7e5d2567a55d1791ff5d1424495d00cc4f5cc72b785ca8912b5c9528625c89c3025c6eff7f5c5d3858
  | 7, 21 => 0x6688f74d667ef70666753c6d6646512566378b7b662b90f16615b0be65feb37c65d6ab2a65c52d3d65c2cafb65bf731465a4f90065a220446598599065945fc5658ba7cd656ad7476560d87f655c985064f73dc664c6f01464c47b47649411ae648454a0647f2f72646165d1645dfdf3645cca88644a63586443357b643295426419f8996410b2bd640412ce6403ded463f365d063eeece463ecca9e63e3b2ba63a3828a6399619e63860eb863824a2c637c5449636b5db86347da7262ef90f662dc594062abf66862a5dfcb629695306283b3b0626a1cab62562c816255f9856246f7d16246367262379bdd620d4ca161f1428461d0d82d6190b62a617c0ceb
  | 7, 22 => 0x6b93b6386b90319b6b87af986b80ecab6b705ca86b4019296b2c14f76b13e66e6b1273cc6b0f4fdf6ae697e16add85e16abf2d896ab65bef6a8dad3e6a8c39fe6a7dbe286a72d5e36a4c02226a46d44b6a3dab0f6a37fc026a2dd7e269dd5ec969c1b81c69aa97f169946ae4698204aa697569b5697308a8694710fc693837dc68fa4e1e68ee42a868d6087268d56b3668aebc7c6899c55368906bd46876e6606873a85c68116f3b680cf5c567fd164467f54af367ec173a67e20d5567e0104067d3dc7667b8f9ba679820d86796b54e678c4ead67831ae467726069672e5f966721df35671d785366ec8dd966eb7acd66aa2fd566a2a40e66922d02668b7477
  | 7, 23 => 0x6f1f82ce6efdf5636ef53d666ef14bf36ed664416e7432cc6e6f33866e67a8a66e5443f16e47f1bd6e3e01606e3153776e15d1b36e13ba556e11292d6dfffe906dd484a66dc2ee356db0a4576d6bf2f16d666eac6d5aafc86d39e4ad6d39e2736d28c1a96d1945246d1514826cfcf5106ceeeb8d6ce7195b6cda73886cd9b82c6cd88bfd6ca4ecfc6c9f840b6c8e6f886c726f686c7082236c7066416c6b87626c67705b6c66dffa6c63e3f76c5d4f046c5377976c522b006c3dfdf76c38737f6c368b836c335c2c6c3291cc6c30b1476c30a9fe6c27d7ff6c1e313e6c18682d6c16f9b46c0c6a516c078c5a6bf843bb6beb649a6bcc73d46bc90d166bb6ad04
  | 7, 24 => 0x73f936e973c98f4773c5fd0c73a24eac73846ad473811ae57353cc197332229673087c6973044c9073034e9272ea522972e07fdb72cb70ab72c61c1872c602c072bb44cb72b1a14572ae118a728875897273dc3b726cd995724aa2e0724613a47245eb33721eab8c7212fac571cf3bd771c0b56671bae99b71a494297199e04d71979774718778207174e49e7146c12c71308110712f823b711ff8817112c0047107995e71045a6870fd353070fc3ddc70eafdd370dbc1e570d86f8c70cdb2b370c280bb70940f2e70889f99705868497054cce2704cff856fe37acf6fc702616faade926f8145896f77abae6f73b55f6f6670626f58996a6f4132396f3202f0
  | 7, 25 => 0x790b92cc7908a88d78fb506d78f0edd878dbb97978d3a26a78a2755d78814a02787e55487879b2a87874ee8d7873da06785f4fbd7859113478528eca7851ccd878324dce782aa2af781e48b977e02b7377dfab8077cfa2d27795d2f377809a99777d461077600abc774a5a0677475fc67723f1b57718c7cd770e72b376cefbcb76c78585769c2df57698947a767f4e17767de0bc766140c3764f6fb775beeed375bdc22c75a8ee8875834ebf757bc2f8757b427b7570b514754e2e7a7531ab817525d818751741257500338474ef5ea374e979d174e94c1174e4501074d373fb74b5b84074a7dee1749cbb5a748ffe80747ad4567444550774025c6e7400d193
  | 7, 26 => 0x7dbe2f727d95c8d27d7a6b0f7d65c4db7d5d94707d0f4f427ca6fac27c84f4ee7c84e8077c8277537c6c84797c5ec8f37c23bad17c22f6257c1837827bfc3c307bf9a2607bdce6737bc850357bbf1d587bb2c2e17bafe2927b9e07bf7b8841f97b81de157b8142a77b7d03097b7a2abd7b6cb5947b577d377b14fa457b1297617b0a783b7b028deb7b014f6d7afc5ae47ac8f4567aa039ff7a835ee67a805be97a7bd15d7a6bd4a37a68de117a6763a37a61b19d7a5e7d0f7a3fbfe07a26ffa07a264a5b7a23b9c87a1ad7d379f4bb7d79ce9be679c11d0379c01e4979b02ed279a68324796eafdc7964636779563992794903ab792eb1457929e2eb791ed49d
  | 7, 27 => 0x8224fc008205531681e5b85481d602a281b9ce7181b1b52981af580f819a8f6181997721817f828f817063868156f17481472d57810e7589810474df80d90ef380c5d52980bf391a80b8df3580b657468098528d807e4b48807c322980616222805f7c74804ae3758040171a803e68d4803802da8032911d802450737feef5477fe2bdee7fdc0bea7fdb9ad77fcd1a8a7fa99b9f7fa3729a7fa033db7f9586637f95670a7f8b76127f87234d7f6a5e357f67de9a7f59f3cd7f55d0537f3a61547f36760d7f1e1a1b7ef261687eb4f5b57eb0e9747eae24067e9bea0b7e88e7c77e81f1047e54807f7e276b737e24dc547e15b55b7e14f8d07dfb273f7dc3e1f6
  | 7, 28 => 0x8698ea148693f0358679140d86641566864de7c68636e5568629d9348610773585f9f2cb85ef136a85ee438485d8e69b85c8ef9585bf1e3085bef62685b0e42d859f6318859df110858f0c66858cf7b8856e16d0855d79b28547385885256cb785190d2885118161850cc073850b43be84dee9d584dd96a184bd728784b5e6c084a390ab84a0ad6f849e8a048493599784745de58454fbe9844a7db0843b20bd842deb31842d3f548428ad74841bdadc83f05c1783e778cd83ded40d83bafe1783821d328375766383723b72833b0529833ab3a783396e7683380ee083264bd38306bcb582cd52b982c6aba682b0203482628959826247e08243a85e822b1228
  | 7, 29 => 0x8aede1a38ad7624d8aca29d08abf032a8ab3fb8c8aa8d6968aa7fd0b8aa33c1c8a9dce3f8a8fd9588a78caab8a694d4e8a5bdecf8a4348278a376db58a319f478a1ebf6b8a1c164a89dba11489cdb43289b8d58989aef6938989e6608962485e8957ef5a89575b20894c935b8947b6c48943616d893ddc55892fc55588f513ce88e3b4d688b55f2f88ab6f8e88a4afe0888c6286888994d1888449fc888202d48881eea28867d581883c85e8882f4a3488205e4a8810e0768809232d87f6db9b87ca040b877cfac6877637d98772d6798758dc418747502e873a8aa5872ed4fa8701e4a386f733fd86f2717486ede72a86cd40d386cb420086b1631b869ec31c
  | 7, 30 => 0x90303d079022e587902131c59001edbc8ff450278ff1935c8fe64c5f8fd2b0e38fb09c8b8fac8d168f7ef18d8f68bf158f5263cb8f4f514b8f46e4898f278ce78f2328ee8efed4158ee409638eb468318e99cdcf8e992bb18e5b5b8c8e3659928e1631b88e0b8e0d8dec70bd8de189268ddeda0c8d9d37518d66f9128d426bcf8d1d64c88d15708e8d02041c8d001e118cfaab1f8cf798978cde972c8cdd65fb8cc22aa28c9a3c978c96af358c9399528c91e9898c8a09208c85317c8c690b118c6253df8c282b578c200d098c0d665e8c0a9bdb8babbb778b90c8548b7bbfbe8b77f7c38b66b5888b2123d88b1580368b1474218b0aaf728af56d6a8af20c87
  | 7, 31 => 0x9460a94a945a63ed9448cecb9448b6ba944531af942e26c1942a8c7a940c011593efd55c93e3d40293a37598939e3f0d93983e9b93893a0a937b7d71937908679349e67393454b79933a82a3931a7bf7931217949305431d92fbad2392d958a892d645f792d2fec092c4503892a6072f927745de926b72b49268207992486e129245f3b392401c6092262b7c92203f40921eaa139217d3869217048f9213d2919210cc0592004e5491f2e12a91e20c7b91d110cb91986cd191714fee916c99199165d039914a4854913b6f8a912708dd911f0b449106d09490e202c190db5b8190d6e15290c90f7290a44571907b5f97906ccb399040c77e903fb60c9032bd1e
  | 7, 32 => 0x98801626987f57d8985a6fc49854e33b98395ad09831a63f9820d5ae981ee78b980d918a98086a2f980860cd9801ab7d97cb7a5497c6de2597c41c6f97b750f897b6657297b047cb97a2d448979e5bba979877399793c34c97873545977b2a339758dc06973cbdea9714fe3c96edf95096d7e6a396c846b696bfda8e96bb812f96bae1c096a1d6ba969703789695e8a8969353b89691be4b968e8863967425ac9660616c964e88d39619302195f0c3de95ee7c1895ee6df195e2937f95d25e9b95c4623a95ae79e09568abc7954416e295195f559512196e94e11ea394d1e7fe94d015d394c9038e94c0523294b610c194837d13947e89c7947cd410946c2759
  | 7, 33 => 0x9c77939d9c678a009c40ae4c9c25855f9c25251a9c1a67379c16f4329c0e5e369c022b5b9bf923369beaa3b99bde15109b96b0a69b66c1db9b54dfb29b3f28ea9b2658139b25ee549b1b5ea29b16676a9b0738959b071f809aefa0599aeaff899ac9d3d89ac2b2fa9aa8f61c9a91d3789a8544379a84535f9a75cc619a2d69a29a18cbee9a09516f99fb16bd99f45e4d99eab5e499d5aec299bb16a799b78c5099b1ad3999ae79539997d5c899971e039994e5f3997a4ccf9978ebf7996f37e19960bfb8994a89239942504f993ac488992945809927f51c99208de99910517a9905bc379903586498fde96c98fde86998e14ea898cd0d8c98bece5198a48de0
  | 7, 34 => 0xa0dcb741a0d9fa18a0c37db4a0b94e6fa0a9db40a083586ca0614a21a05d2e8ba0538b00a04c4f2d9ffc5fed9ff938319fe0b6309fdf45569fd7b98f9fcbfc709fcac03f9fc4d5f49fa8d73a9fa7490c9fa1ff149f9500b59f774fc09f4a8bf09f265d1e9f0f09e29ef615159ef03b0e9ed41d539ec8eb2d9eb945639e6d508c9e6c96a59e5d36569e2ccdf99e1b2b1d9e02df139e01e77c9de1c3029de1a3179dd87f649dcd330b9dc2b1a49d9c9eac9d9451459d73e40d9d666ff29d60f9e89d5d5b549d40370f9d2a1c7c9d1565fb9d0d9edd9d0c62059d0bc25d9d0708709d03ec2f9d000b309ceb2dc69ce955ab9cdcc2249cc332399ca54ce09c84bc85
  | 7, 35 => 0xa493475fa47c058ca4632ee1a45e43b2a45c4c87a45653aea4268a48a4233c22a41efe81a4153c0da413489ba3f34c56a3eed781a3cd363fa3bcd2e1a3b8f8f3a3a8ef23a37b5655a3714078a3688471a35d5fd9a341502ca32e3cdea31c5047a3188932a30de3fba309bc46a2d7c458a2d54635a2c6a772a2c521afa2ba9f04a2a868a0a29c70bea292e90ba27de17ea26f773ea26b5157a2371ff7a232c60da1fc4c98a1fa93eda1d7c816a1d40bfea1d0d9bfa1c429b5a1c2dc18a1b3c1c5a1ae4567a190e472a181d8fda175bd3ba1748b34a1699f70a16915fba1649e54a1608f42a1395dcfa12db5a6a12bd01da12b0576a103f718a0f68228a0f5d517
  | 7, 36 => 0xa80580cba7d34bc2a7a3da89a7a24a42a781b6c3a77489e9a7610cbca7605f01a75f5fb3a7527a4ea7516f71a73e345ea736bed3a72cd488a72c77baa72876dea725d964a721b0a8a710441fa7077b4aa6fb825da6dbb4eba6da6f5ea6be61c3a6b958d7a6ab93a5a6a66eb4a694cfc7a68c531aa67fb1e1a678a189a666d0f6a66599f2a660a6f1a64eca2ca636c8d4a6336a6ca62dd2dda6118dc7a60302faa602856ba5ee7b6ea5e54671a5cd5ea9a5c81da4a5c0afa3a593abcfa55a8e35a553116ba543fb82a5242da1a5240447a521bf40a51dc122a5032182a4ec9aada4ec5424a4d88da4a4d67f95a4d36e79a4cf5a09a4c641a4a4bd4952a4a97653
  | 7, 37 => 0xac419845ac3fa603ac3df7f7ac3c2466ac356f4cac2c09b3ac2966e2ac2766abac134d5aabed2536abdd9548abcc673fabc3ef55ab7a745fab77066eab710601ab70324fab68e8abab6427b4ab4af516ab413360ab3e37cdab363b51ab1893f3ab15f016aafcf5c9aab0bd7caaa7ffd3aa94425daa788568aa7442c6aa702f42aa6935c1aa5a607caa29dabda9f71fd8a9ea3c53a9d9aa0ea9b844b7a9a2c84ea9a044d4a98a1aafa9811645a96fa183a93c2cf9a9330a9aa925841da9076dbca8f688d4a8edab7ba8ec3f60a8e80269a8e05a9ba8d0f3d9a8be3bf9a89320eea874d702a85c786ba856acc2a851f026a832c37ca81dfbdea81c7a8da80948d9
  | 7, 38 => 0xb0c769f1b0bd02a7b09a5411b08db88bb06ec013b06e52b5b06054d0b05cb178b04c3f50b03d008ab03a7e7eaff8b247afe1a008afddf471afb2e8e0afafac8eaf9a308aaf98fdc3af89c867af59a1c9af3b7775af37b6b2af2b46b4aedc33daaebd5db7ae8951caae737f24ae727c33ae6af06cae620520ae5a6d11ae556299ae4bbe9eae3ac8a6ae1227b4ae062777add3d3a3ada6fa3bada5629ead9c8266ad9b3dcead92f459ad899f4fad7f852bad7c17f1ad65f09aad5adf64ad55a8d9ad4c8562ad486ca3ad3d3009ad2a8c69ad1abdf9ace59682acdef75faccfc2e2acc0d0d1acbdedd1acb20654ac8d3accac80e19eac743a6bac72c2c6ac4e05e3
  | 7, 39 => 0xb5a6deb1b59688bcb58f8410b5822e44b576ce45b548296ab5424c8eb535b621b5282eb2b5188b32b512508bb50eeb0cb50e68c8b50362e8b4f37b5fb4e46d80b4e291b5b4df56c7b4c9829cb4bbb7c2b4a560c2b4a26955b49a0f8fb4909157b4813da4b47a1cc6b4576e43b4412539b42d7adcb41d8f07b409e4e9b400cf03b3e5dd45b3d5f518b3d527feb3b1413cb36a30ccb3691705b3618674b35997ccb335e41db2fb3179b2f6f34ab2e10398b2c4950bb2b035f8b281f8d6b23b44b1b20c7cceb1eed1ecb1e6ca2cb1e617a0b1cb238cb1c647deb1af9ebfb18cf532b16dcf3eb1528f91b1418643b140f2d6b12e5c53b10867edb1038972b0f96e68
  | 7, 40 => 0xb9f27546b9ed2f65b9d3d56ab9cec6e6b9b116d9b9afb7deb9a1b396b98f235bb98dbd7db98631b6b97bc05fb96124ecb94a6e34b945299db93ca825b92610a7b91789d0b8fa71a1b8f34eb5b8f038d2b8c1c7cdb8abe76bb8a5c55ab870af2fb86f7711b8673fa3b856f460b84642aeb841e04bb83b18ebb81f6c9eb816c574b812070db7e8f329b7990ce3b79474bcb78d6302b77f15afb76bc09bb7664d5cb75e18c4b757b192b7475a27b71f44cdb7194f4bb70ce46fb708c087b70372a3b700da73b6c7cea3b6c41454b6b6ff2db69605edb68ff2e2b657b815b63e1031b61759abb6135168b5f0e7a4b5e96c33b5dc8ee6b5c4fac0b5bf950cb5bda4ca
  | 7, 41 => 0xbfec9683bfdd54f0bfd13f67bfc8f793bfbd1d01bf9cb03dbf9033b0bf79f975bf6dd465bf4c4cf7bf20112abeffde7dbee0ac4ebea4f430be9cf1babe944e28be8e6a7dbe7dab70be343795bdf5ef6abdf53721bdedbd98bdd6684dbdb1b4c3bda31b53bd973fdfbd64dbedbd1a6f0bbd0b1536bcccba09bcb359f3bc8076ecbc7f3e76bc754a41bc742a43bc646619bc570e35bc45a1b8bc248230bc191cc2bbeecd73bbeddab3bbdfd73ebbaef544bba768f7bb9d5a64bb9a7aecbb7e6c19bb773687bb70ef82bb5dddc7bb354a2ebb3097c4bb1bfbb3bb18d2babb0c7b76bad81019bacd552ebaa03136ba9299eaba69b173ba497a16ba2fc9c1ba2a4985
  | 7, 42 => 0xc3dd8383c3c0429ec3c017b5c3b94c13c3a2b42bc38ffae4c38dfffec387e5ffc37d09f1c371a6d7c349dc98c34761d7c33e000dc31c7a0ec30c62e8c3053673c301ea15c2e4fa1dc2d097eac2cd7026c29b2b27c296581ac2838cddc2821e41c27ecfe5c27af334c2798a81c275928fc26c78aac256fcb9c256c011c2551ce2c2480c1fc23fa358c222b5cec1fff3ebc1ef6b46c1eabaf2c1e68c8ec1def2d7c1d565aac1d3e459c1d182e6c1af45a3c18e2560c17debc3c178e126c1593ca3c148e2c1c131af6dc1144195c10ba483c0f79332c0dd4330c0ce8154c0cd6610c063a83fc05b323dc055872ac043bce6c028f31ec0230ff8c0044779c0006182
  | 7, 43 => 0xc890891ec8757159c86ad1b1c8676569c85ea5f9c82b9faec82a4eacc8231b70c8225a38c8125428c801965cc7f138d8c7f05f06c7be79dec7a00fa9c78d8bf4c72f3661c72d905cc6eb05a3c6e2e00bc6de340fc6d5c9d4c6ce2618c6cb3a71c6c2748ac6b6a2edc696612bc6880aa3c6773314c65f83b0c653eb61c62e748cc5f992c4c5f81a96c5f47548c5c6c742c5a48f02c596c520c59322f3c5924a24c587f044c582e392c5821592c55d6159c553b4a5c53e6be3c52bac28c51d9ee8c51c52f1c4fcc889c4a247bfc48c82dfc48b993bc48b029bc4793245c474a388c46fa7a6c46dd9cfc452ae14c446ad1ec410cadcc40751f7c3e7cb06c3ddb6f2
  | 7, 44 => 0xcc554d19cc4e104ecc464840cc35a42fcc21dec1cc2154ddcc19c916cc07332acc02990bcc023987cbfb8543cbe9294fcbd4be09cbd47caecbc55cefcbb7d724cba57e5ecb926da4cb891bbdcb87c6b4cb750c20cb71ca74cb70ce8fcb4eb4b6cb47401bcb19656fcb16631fcaf020decad0b8f9ca91dff1ca8523d8ca6c34b8ca51bdddca382c7aca36f72eca30370eca2ddecaca24c723ca13f665ca12ec3eca01eb20c9f0b267c9e19a13c9d52640c9d0bbdcc9c161b1c9b01c13c9a3559cc9a2dca3c99c5af1c989e057c97a37cac97252f1c9533cbbc944ab7ac92afd78c900372dc8f33aa1c8e7d80ac8dc7c88c8c91e57c8b8ae38c8ab97f9c89c601e
  | 7, 45 => 0xd23893c1d22edb02d20f5dc4d1f22779d18a1ad0d14bde88d13aec74d132cb67d1254c0ad10ca061d0eb7b64d0cbceb1d0bc5192d0b9b6c6d0adb31fd0922019d0877d15d06752f8d04d6fb9d02f3625d00ae15bd008f837cff3693ecfd244ddcfc73533cfb24eb1cf92441bcf865d20cf85a8e9cf7d5af3cf75750acf38fea2cf341d99cf2ca1c2cf2180cacf1bfdf7cf043061cf021078cf016031cefb5b88ceb00097ce6ba23ace5cca8ece594cf7ce3fee3fcdfc07cccdec463bcdd96c57cd9e00d8cd8f7f87cd3bad29cd1b9846cd18f040cd146d4ecd092810cd060448ccf977faccedc630ccdf9fd3cccbaad2cc9b804ccc8a550ecc6fd463cc6faa71
  | 7, 46 => 0xd59e6e1ed5634330d53dd31cd5373decd533734ed50c2b14d5089417d4dae212d4c5b4b6d4b80a62d4b34c42d4b28b5bd49c249ad490280ed48e72c2d46db395d464a0efd44ae8bbd44adf77d43cc0dcd4233387d413cdeed4075a6cd405660fd3d139b4d3d09a0dd3b455d9d3b2f9e0d3a9cb6ed38d0656d379b86ad3670ab3d3523659d33d9b82d335b888d3325706d32acb3fd31d884ed3079c9ad3064714d3015bddd2fed15ad2f1b7d9d2e9c63fd2e92712d2dc71fbd2c70faad2bd1f97d2bcdb4ad2bcbad8d2b8979cd29793aad295bd7fd2912a04d2909635d28c2cbad2676a31d2635137d25ec045d255841bd249e05ad2491cbdd248e7c4d23be48b
  | 7, 47 => 0xda0858cfda005423d9fecd6bd9f60d0bd9e87a86d9e1c651d9de8f33d9d8c495d9d1fcd7d9c67952d99a0d1dd98f96bbd976c053d97486cdd958914ed95599a7d937ae6bd8e58528d8de9e1cd8d77af6d8cb8ae6d8967328d8883c0ed882b216d8431762d841a0ced83ee905d82a7051d7e56c5bd7de099ed7a333bbd77746fbd75b9be0d75a851fd7502641d74ea9abd7470b5bd732884ed707d3bbd6cce9dbd6c7cf60d6b7458fd6ac2ccfd697600fd679b1c3d66532e1d663b314d6622fb0d647bc6bd636a842d62b940fd62b128fd629cb7dd5fbd304d5fb56d7d5efb305d5eed05ed5e65622d5dc0c90d5d5f1cfd5d05dd2d5b48c6ed5b45e9ad59eea18
  | 7, 48 => 0xddd45057ddc47d43ddb259cadd8e3bf6dd7bb30add6f7467dd6ed773dd6e6d4fdd200cf4dd0fc0bbdcfe631ddcfb0540dcf06987dcd90103dcd1a015dcc3f0afdcbc3812dca796f7dca48874dc88c915dc86757bdc7925f2dc7644ccdc7553f3dc6b55fbdc6b04c9dc47d3c7dc3c6363dc2ccd87dc2c01e4dc2b446cdc25b370dc122370dc0178bbdbfbcc9fdbf7a5f7dbe709b0dbdeeeabdbd423d8dbbf12b9dbb000fddba8d152db8408b9db6cf1eddb4acf54db43d28fdb34783ddb1feb3ddb1bafa1db190370db005bc7dafd2a36daf6d2fadaf3cb96dab91dd3daafaa82daad9165da985eceda905ee0da8ca72bda87d5c6da4082cdda2073abda0f6bec
  | 7, 49 => 0xe2c49da2e2a5430fe29ac72ee28c34dde253c9eae2354d11e23507f9e217ac61e1adf2dee1a06110e196b27be195c17be193f53de185eccfe108909ae0e899aee0d910e1e0bc814fe0ad8df9e06c9b09e065de51e0624180e05ec825e05cc130e05aa77de04db315e031071be01e5b91e01c1e85e016ff66e011162fe00b23f2e0009cf6dff54367dfebbc59dfe28e33dfdc89dbdfd7371cdfd28bc4df8b2068df8a4cb2df83d4d1df8210aedf684bf3df567410df4c011cdf421012df2baef9df25401bdef346c5def32289def0106edee80e56dee645c4ded480afde7f01c8de61acbcde60024fde5cafc8de5b645fde02f07dddf21557ddf143ccddd94079
  | 7, 50 => 0xe7e82940e7b151f4e79f87dfe79b9895e76e953ce7653356e732a277e72de566e70eb147e6f316f5e6e8fb92e6da0cf9e6756e13e66f8207e66d5822e653ae90e65151e6e63509ade6253562e619d372e60f23f6e6032676e602a5fde5ccaf69e5ccad01e5c701bfe5bdc0abe5b06690e59890bae594b457e59104f3e5803a27e57cc6bbe538b216e536f3dde5333f30e51aaeefe5078373e4d72601e49c7d86e496c0b3e49264a9e4717e4ee460dd4ae45d2d56e43b5586e3fa8a88e3f6ab1de3e7a0dae3e22f13e39d56e0e394d494e3902cc6e38f7b16e38edb7de388994fe36b8892e3694d86e35e28ebe35dbccbe3533b69e34ab947e2d24b33e2cc6abc
  | 7, 51 => 0xec55be96ec47f65dec1eeb81ec012ef8ebf5d7e6ebf21aa6ebcab1b9ebb6a171eba0d954eb571759eb470b6aeb3a2fb7eb2e6691eb2dae73eb104431eb0dd754eb0641bdeafe862ceab99754eaadc983eaab8669eaa5110cea7ac361ea7537bcea5668e8ea5122c5ea3ee6e1ea3e4855ea364d3aea1ebcc4ea11b4fce9fc1760e9f7baf7e9e16bc6e9b77e90e9abd36de9a0276fe99b6a4ce98f07dbe9763f82e9753665e9600e28e9551908e9329dd8e92d8453e9291550e916ba7ce909a268e904a641e9034601e8f05f7ae8e1b1c9e8b1dc6fe88df456e8491062e83e1b31e836e7b6e82ea936e82789a7e81e6e60e811a72ce8052628e8044050e7fdee32
  | 7, 52 => 0xf0bc3832f0ac4c2ef091fd8bf0863f76f08308f7f07f3fb6f06eaf5bf051b6ccf04aee02f04a31b4f041ca4af004d4ccefff2637eff7d852eff38b30efddd089efd579e7efc6617befc0bf40efaea7f3efa883a9ef9dbfeeef96a41eef90b81eef8babcaef47fe51ef2c4ba9ef0d5c4beed0b7eeeecb9e3deeca2755eec814edeeb6dd60ee9bbfdbee821566ee7d1e82ee52e4ccee3d4a61ee35464fee0eca88ee041b99edfbb6caeddee45bedbccfdbedb91fe0edb7ab4cedb29d47eda00ea3ed94eefbed83200ded7ad4c9ed61353aed447022ed35ceb2ed2a42d4ed1bf61decfae360eccad0e1eca090deec9ca7ccec960803ec8a687dec8835f3ec6d350c
  | 7, 53 => 0xf542695ff53103aaf50cc7bcf50592fff4fb3c5bf4ef4994f4d38af1f4b8a790f4b58167f4b2b50ef4ae60f1f497acbbf48bb7f5f4775148f46c2485f4659731f45771e4f4402698f40563c6f3ddf8d3f3dcb59bf381ed9ff33ad38ff31f1eb1f312e32ff30e0e9af2fb6128f2f5bd37f2e4351df2d638e0f2d0e0ebf2cb3e35f2c86e05f2c3b26ef2b1d04bf2ae52d9f2a6b244f2a2f1a6f29ccda5f2859af5f2709a19f2658af6f2656209f2454f69f244a56af2296efcf22632c4f21fce06f21df3d3f1f45d19f1d3962af1d1e2bff1cba906f1ab8e89f195ffdcf178de23f1752124f15f40c2f11eabd6f10673ccf0fb4212f0f361fdf0e9225ff0c0495b
  | 7, 54 => 0xf9199c7bf916f814f9145973f9034649f8c55a14f8bba07ef8a07337f89a4ad0f8963f0bf887abe2f87718f0f85a25f9f8583d27f80a7535f802b2b3f7ff2431f7eb04c8f7e316d2f7db0388f7d7be87f7d51a86f7c0f4dcf7ab6860f7aafeebf7649430f75c9586f7549ea1f752ef7bf747eaa9f73998c9f72e9558f729b79ef72722b6f6ee7f71f6e38728f6df16f7f6cb9ebcf6cb91e2f6b4664cf6addce7f6accfe8f6a7d353f699840ff68cd995f6596642f658d84bf64029f5f6379f03f6356f7ef5febc7af5eca00ef5e76cfaf5e0df01f5df8decf5cfddf5f5c1e1c3f5af0fc3f59f7145f598b56cf58a9ed3f58a0b83f563ad77f55cd6adf54819ad
  | 7, 55 => 0xfe840161fe7af69dfe6c91c6fe48eeb8fe328d70fe3060fefdfda1a6fdf1cc73fdb15ba6fdae57f8fd90e0f1fd8c2e70fd7c4177fd5bd256fd5bb043fd54c0acfd417886fd046c4dfd02ae43fcf79e4ffcdb0634fcd51d46fccef0d4fcbd7447fcb4cda1fca68050fc792d8dfc743836fc6ff27afc60347efc532d62fc286f90fc227e24fc1ff13dfc0fa8d7fc0dbef9fc0bf24afbe7c6c7fb9e52a6fb9b3cf5fb4e1c47fb3d569bfb11536afaeea425fadc30dcfad1e36cfac16430faa84002fa76edd7fa593347fa276652fa17a253f9d9b14ef9af3512f9a273bff989a930f97ff8e6f97a0892f96a2a05f959820ff9586b22f9581c61f956c54af9357504
  | 7, 56 => 0xfff79207ffec7379ffea91a6ff948cb3ff7064bdff644d9aff56ce4fff3f047eff389837ff23fc6aff08b58aff080a6afecee4fdfebe3caffe86355e
  | 8, 0 => 0x8f86c7308b60375089539ba087a92bd0872c606085e12720836a7ac0824f23507d8f0f307c1deb40793278c0771061307332d7c06d4a10706b5d233069d9c63068f62ed06716fb1066a8eaf0644431b0637949306198fcc0617e63905e9753405bdf18305495f9e0540acdc050a336704fe9eb404cbdecd04bf360b049d6dc804904645046d7978046b90e8043f37c40414db55033be0eb032e794b032b33c20321720c02d2deaa02b61992028c0c5702883e7f026d3d8302545a1202432c680238056b020de1b80189e0420158bbbb01045c7a00ebb82900de250d00cd92f600c1da4c00b899dd00731478005c7b770046e71f0037ac000018dd2c0002033f
  | 8, 1 => 0x13c7bef81386f6e3135b70b11350c6a7132c00b9131c22af1310d67013104e3e12db873b12a84d06127c0d19126fdcc2125528501211f22111d01b4311a2a764118ff68a11137f021101c41e10b02d28108c261710409b260ff901c40f74b3680f4e20ea0f3e57700f2798d30f2134290ef2c3240eacb4e20e8372e60e7644990e417f3f0e3bbc5e0e24d1280de931140daf32000d76c7680d6516340d3be56b0cffca580cf4bbe50ce3a1940cc041780c9921440c859f6e0c7c5c2c0c5049be0bd00dad0bb3c2ec0ba1486e0b64fd180b4a6f780b41c5200b172fa80af0fb1a0ad60ace09facd5b09fa9e2a0971c0a80950012509162607090ad98d08f960ef
  | 8, 2 => 0x1e956fe91e342a0d1e32c8bd1e0782221dfa53131dcbe20e1d9b03cf1d7eef7d1d7e0a4a1d625d581d2354dc1d068fc41cd92ebb1cd1a3d41c8006ca1c7609331c59441b1c4fe6521c25709f1c1d05681c0587e81be8d94a1bcc21c51bbb5a841b2a1b441b28d11a1a73de0c1a68275a1a67b98d19f04e9219c6c4dc19ac1cc9195342a318d54444189fb1a11884d96617fc49a717e28e5a17d98272179cf8941757bc72174287f917419b011722cc2d17004fd616e7228116e6f0031663104316358f3816091848158359ff15777e8b1567d7e415490910154661ab154374e0151e44ce14f566e31462bca9145f7d22145468ef1419cbc61412badf13e35251
  | 8, 3 => 0x29120b74290dad4228b524ff28aa56f72874f1de284791a428166d1d27928d5d27738537275e4f8b2759b5592738039f271ff69f2675dec5265fbc962625bb4825f302ce25f123b925ca34cb25998c78252a7312251bebd52506e67f24e2373224e197352440c928242c3cd824188f442410105423cfd49523c969c623af8a2f23a59b9b237910ba23725f632353ef8e23372a7623292a74231d76192300b10122e9eb6b22cd8fd322cc87d822b0cabb2239d3432209d19c21f4908c21c9c5022163d27c2147529c211dff0c20ead85220d7c70520b115b52083192e207c9eca20644a5a203da2e6201dca422017e1021fef64261f4f14e61ee4195c1eae64c4
  | 8, 4 => 0x32a2a9f7321183ae3211652731e092cf31b3a4e731a832a4319a6640316c405d31695f9d30fae6fb30dc582130c4797b30270e303020a33c2fe0b9ca2fc44b4a2ee6632b2eb09cc82e97843b2e61ab732e0b513b2e06a5692dc694ce2da7f7322d90117c2d6562bd2d61a0772d4211c82d3476db2d21dd342d17b1c32d0605d62cfe8baa2ce940be2ce5cc8a2ca5f3622c87e8562c7b3ab82c6534b12c2ea6ad2c0239052bf899752bf09ce82be5a4bb2b9cfffe2b8df1b82b8a0a1a2b6d45022b3a2f9d2afe8f892af6f96c2af4fe912aedf6af2a9d5e432a6796f42a60d84a2a2be57a29d4001429b7434b299086d8298bea7129860cfb2971b804292a725a
  | 8, 5 => 0x3c0c633c3bfdefc83bfafc1e3bdf20f43bb6621b3b871b053b7d958c3b6c5e193b66303d3b38d1943af1b8743a944df23a5fe96c3a38b3513a2d2dad3a27b2b73a1bee393a08e3e33a05752039f6b43839d9d41139a6cdf239662b7b396050563953baa63939be7b39126c7e38e726bc388dcca5383f06d13827ee0d37d8cd5637b3d72f37a329a037a253e13797dc023751041d372c3fc837256cb3364e2af035c19ef13504ed1c34ce7dfc34b0a7fc34a4f2d0347c53183477f59b347272a9345b5df9341c5afa33ff95e233fc92fb33f2621c33e7513633d7e4a3338d7836334f4752333e00b93316b08e32f9421c32f7e1ba32e1276332ce0f3132cb2fb3
  | 8, 6 => 0x46d85e8846abdce9465818dd462b12df4618a1c045fbdd3f45c1b375452200974510a4ff440db4fa4404551e43e16da443df43f54396e01d437bd12c435d0258431eface43078f8a42e6806942e3220142dbd62342d1e15342c705a1429b4c3942868dda4279d604425576684243f38c41b954a341a420be418ae39e416f468741696c3a41557511410dc2ff40d1e0f140b0974a408cc3d14070ae344058195240233f1b400ee7e24003b0793ff3b1183ff34fdf3fc26b603fbe1d0e3f6e3bb83f1cb1063f15bd663ed789053e9009083e75c25d3e3f48e83e3944cd3e3190923e1548593de670fd3daf50223d70ba303cd7defb3cb865853c7b23013c184fef
  | 8, 7 => 0x509dfff5507a085d5022823a4fc6e7994faac7224faa22814f96a1804f7777b04f66692a4f3e2dc94f3bf3b74ef289aa4ee2bc574ebd91194eac42e24e94a4f84e5c5c9c4e0880db4d5ee8f14d1e16e64d08f93a4cd27fc54cbc5d704cb984ea4c9d8e9c4c98e63c4c8dec6b4c82997f4c72a3bd4c6f1d974c58ec8d4c58b0ad4c45d5dd4c4488a44bbe377f4b90ba874b351fe64b185ace4af599194af321db4ab0cd164aad6eae4a76d9e44a4f86e14a36c10049e94c6949b3f3ec49037f754900857748b221a548a9effc48a138c248939e91485649aa4827d8a54804d5fc47e94ede4798003a475c30d84747e3be472e7e7747283cfd4726c7da46f3dea7
  | 8, 8 => 0x5aa291025a9be19e5a583a115a53c1d359ffe03c59fbe69559c6087659c22dac59b785a359a1cb125990cfb459868d98595b672e58ffb6e558ca6a1f58c343a458bb519858b6f05458b5df255894d29f58808de45855796558243a84580f5fc2580dde4e57edc10f57db691a579ddac9578b0a865766865b5718d6e35704611556f1b81f56e9808756bb0f825633740755b01864555a86205539458554b93f23549ad25f549420bb546ba13c543b020353fd039a53f6f41853cb4be353a4418f53909961537264d15351cf4e533f63ac52ec2ba852df7c0652cf27075228b7ef51f39fd251bc40eb517b26a45152bc355147c329514654295122e7135111f170
  | 8, 9 => 0x64622438645cca88644bc561643090c86425cba36410b2bd640412ce63f1bd7363f19f8563edbcfd63d9eb8963d4f62763b8310f63b6c3346373ede5636ca9f06332ef67631ce29262a76eed6264b51e6231f3bb620e5e056204c1d162024a2361d650cc6190b62a617824c86151ff546131a82e6127509560fb2eb960f664b360e46fcf60df28fb60d99f9b60d8ddd860a201046097cf70607c86716079009c603f2df25fb9fdae5fb8ce375fab27c35f9b69385f7d64a05f4728b05f3bbf1d5ee8150d5ebbab095e97f68d5e0cadce5dfabd505dfa4c645dd164a65c51b5f85c31bbaa5bcd77f65b945d275b160aa25b0e05c35b010d7c5aff28a95ab618ce
  | 8, 10 => 0x6e0f76f86e0c18906e09454e6db70c7b6da2b07c6d3f51516d1abf656cfcf5106cef759b6c8e6f886c89e82c6c6a5c636c4845716c0f35376bfda4656bf843bb6bf6a3996bd1d05a6baab2a46b98395b6b8e49d56b6efd486b122f7b6aeaedb26ae3be766abd067b6ab7d1e46a8f7eed6a8dd1136a8d91556a81586f6a6fc41c6a27a2076a0cf10a699b0e9a6967c2ba6941c9a7692d72af691c4c0168eca5f068c0b16068a3ec4868906bd4688bdf69686e0220686d10956847e02167ec173a67c29c5a672e5f96670c5de267082afa66a025b86656f2b56637286665c7801a65a7f1b46568cfe1652528ee6502caa064c26bc464b99d7b648737326462b50a
  | 8, 11 => 0x7ae6790d7aae34467a97de4a79f3cd2a79a6637a797bf145797593ea79544009793ff9c278dbb979788a64f77859d3ef783b872478166bf177ffad0777ea4f6177dded8477cfa2d277b7dfe277a41266779f56d97796625a77809a9977623a57773e5d8b76d9ba5776d19d5e76c3ecaf769b9c9b757b427b74ec57d074ea2992749859317469e82c743f0c27739f111e73971f03736fb8407332229672edec70723fed65721f221d7212fac571fa139a71c8d40d71a5651771925a9871869643717bdfe47179741c714f526b713dd40870f3e5f970de5ed77099da54708e54b0705ab8816fbb95ee6f4ece2e6f1918b96f08fe476f07e27d6ed286146e15d1b3
  | 8, 12 => 0x844c6c5983f8944c83e2842f83bfafce83a8ae0683a7478f83a0e0fa839a5b0b83530d0e8339980b82a0e46782913f79827d5e6182703ded825e8f8d8206b93781ff527c81a8ce8d819c95a78193b2e7818c5bf2817e227c811e8cb680f3754e80d3927180a60626807e4b488077f7d080697ac6805f7c74805ec424805b32b880537a4580494b6a8034919580056adc7fabefdb7f99ef7f7f599c087f2258ab7efc41e87e174a9b7e0f74597dfb273f7dec1d2a7d7f986b7d51b0c97d5127667d458f287d20d78e7d10b4f17ce5377a7ccece6f7c1837827c05a95d7ba95b5a7b9e67467b803d507b7aea557b65c4107b55b4627b493b557b1cf2827af43a03
  | 8, 13 => 0x912dd936912708dd910f0a6290c4e42490b0c62f906cd1d1903509b78f63c2f08f5cd0bc8f08bce68ed411f98ea41f158e8c43ab8da4a0398da08ca58d89ffd38d7205bb8cc7c5708c96af358c9399528c91e9898c85317c8c7af5e38c65284d8c5c0e938c1f5b428c02962a8be55dee8b4f7ecd8b4562e58aab6e5f8a83d4e18a319f478a225a3f8a00cbd889723275893a5f558912d88688e3b4d688c5758988ad97d0889f072c884897f5884555a28813bdbe8753a08e8706f82d86e8295986aff2b3865afeb9864bd7ce85f0f54b85ef373885cbfaf585b5c98c85480ab084fd79cf84cf08ca84a2e5e68497328f847e8d6784677c8a84639289845d7ec6
  | 8, 14 => 0x9b8041769b4e3c859b352d7d9b29c0c89b13d1849ae4f72e9adfc0409a7e89479a7ced2e9a2d69a29a035dad99fc660d99fac0f599b818a899aa0465999d6ed39997d5c89982eaf0995c7e07994f1a64993fb8ef9913df4a9905bc3798a5411d9838f0c698226551981755e49802775197b2910b979e5bba975135ef972ac9ef97233a1f96e546a696bfda8e96100360960fd34d95c6afa995341da39525ea32950f3b3b94fcd59894c3cbe194b67a0194512496944f7e29944f481693c2b97093b9626392e9030392e66b1392dbf52d9299023c928bb8239276b2049275bb0c923cdc0f920856149205fc569201b64591aa61b5918d9c9d915b0a6b913dc06e
  | 8, 15 => 0xa46a4ffca4517c53a427e2a9a36c5929a363b16da330d7a2a315ebbba2fe22daa2f89961a2a63d0ca268a012a25e27d1a25bdda7a2197813a1f99f92a1eb070ea1b2aec7a1943298a1649e54a123079da0d2b4e7a0ac8890a0a4390aa06fd39ba06f0b52a05d76a8a02d00bfa02b8822a0108010a002903a9ff6874a9fe10f919fe0b6309fb5a3069fa6f5999fa6a1049f68a8679f1b9f6c9f19213d9f161c089ed41d539e62666b9e5a9d419e3bcc189e27089f9e0f73929de1a3179db0f2129d90fc569d73e40d9d463d239d43c23b9d40370f9cfae44c9cd4a2cb9ccc07609cb1a1679c9d53ed9c8e39ce9c76cc119bfe879b9be095859bd9afbe9b99ca9f
  | 8, 16 => 0xaff810b7afefb97fafbc3e86af734e11af6b4932af686133af49d023af1db489af1d0939ae913105ae78da55ae6cc2dcae219d89adf24027ade15bcfad1a20d3aca85e22ac3eaf1eac08488cac06c499aba5264aab724194ab5c56b6ab4651e4ab38d87dab203577aab81ef7aa3fce94aa2d017caa14397aaa0d880ca9fa4a78a9df1707a96eb707a946866da9100cf8a9015c32a8c026b2a8839fd4a86fa92ba8667fefa85a4709a856acc2a84de9a8a83ca4a7a83a5d7fa8140e8aa7ed4b39a78fea8da740fcbaa70358c4a6c1f16da6aacc1fa6a32299a69e6a00a670b501a6698fc9a63c6279a62f3f7da603838ba4c9dc0ca4a602daa472c40ca46e416b
  | 8, 17 => 0xbafdfe12badf4a12bada7169bacfcfa2bac284faba779e57ba1e7fb7ba0ef1d9b9e80642b9b91e99b9b116d9b9981ffcb90bd2f0b8f31f33b8bf67a7b8777ed1b81f6c9eb7dee2b4b7ca3328b7ae280bb7990ce3b73595dfb711c482b5d464eeb5b50a7ab5b1ac12b54842c6b5303672b4f7d0abb482eac9b476c6dbb44f9fd4b42bd361b3efe003b3ede505b3ce74f9b3afa625b340995cb3270dbab326933db2f89cb5b2d2d6a2b2c84d3db2b407ceb249daa6b2142c42b1de8627b17ca0f9b1418643b132484ab1137976b0f56c2bb0e88e97b0dea830b0a205ccb079e8efb06ee884b06e6befb061f29cb035bc26b0354eefb02493b6b020f96faffc86db
  | 8, 18 => 0xc3ff0704c3d7592cc3d095ffc396ebb0c34a362ac32b6756c328bebec31187b3c2c75249c29e5fdac2738eeec26c78aac1fff3ebc1f11431c1e8a94dc1d182e6c149ce2ac13753f0c0efa638c0a0eae3c089b454c055872ac053e708c03029d0c02b4a30c01a211ebff50283bfe9b94bbfe5cb00bfe0fc02bfc24c01bf993866bf90143abee42264bec66fd8bea81983be8a94b9be71a00ebe55b070be21b9c8be17ca27bde201dfbd87fe90bd829587bd757dc6bd392e7ebd2c63efbd0f9ed7bce2d9c6bcdf3112bc87d7f0bc873f25bc6a7a0dbc23e9e1bba33fefbb9df91bbb7ddf0abb664d64bb60d124bb5f6b61bb477f8abb3ae4b3bb2a57afbb2052a9
  | 8, 19 => 0xcf1de1b2cf043061ceecdc4fcecd1a51cea57d58ce62e738ce4d24e7ce2cc8fdce234b17cd9f8b86cd9e00d8cd80bcb2cc9ff8cacc293c90cbecae11cb3e456ecaee856bcae6eb23caa1a423ca91dff1c9fd13e2c9f2e714c9ca4098c95bff45c93977c0c9351a77c90a99a6c900372dc8f2feb0c8e7d80ac8cefa8cc8b8ae38c8b6410cc8988117c8951f6ec888a0d0c85a2fcbc8489ad1c80e3117c7dbda26c7bd4eb2c7a84479c78b1d3ec74d3fa8c6de340fc6c56eabc6b6a2edc67aacabc5c03c17c56a7703c5415871c512e76cc4f615b3c4eb4ad0c4abe8d1c4963d96c48acafcc47e9c4fc4776ec2c476d9c7c46b9e18c452ae14c425493cc404dde1
  | 8, 20 => 0xd98f96bbd93e8c61d90e440bd905b277d8f342b7d8ce4479d8c3b196d8b9f75fd84e36bed840fac4d8327811d8184186d81296aad7852c68d76a8646d73a36a7d6bd07fdd6622fb0d5efb305d5db65ebd5b97e78d58cdd46d561d31cd556ae6ad53dd31cd537e7d6d511b8b5d4b4c805d477408fd4208965d405a20ed3c4eec4d3b929aed3a829acd3833d98d3607d44d32d3fffd2be7d27d2af81d9d28110d4d279f976d2781cf6d262e286d2609a95d255b044d2491cbdd2461d6ed24594e7d2189b56d1b141b7d186c1d0d131ccc8d127b6c5d103437ad0c31960d0b224b7d07e75c4d0362e71cffd0e34cfdf21a2cf881a55cf7084efcf6427dacf3ad4e5
  | 8, 21 => 0xe491aff4e46a47cce4435d46e439958fe4308936e3e85e36e396119de37248aae342017ce3016284e2d24b33e2c20372e2871892e2590957e24bfa0be23c1d7be217ac61e1ffb00fe1f99565e1cb557be1bce15be1bbdfc0e1adf2dee192a532e16a250ce1597fcfe1531603e0c0605de0ae0758e0ad8df9e084ee8ce0624180e03f03e7e01f4634dfd71a47dfd53b32dfb3be4fdf7577acdee2234fde6312c3de545d02de2c994edddcb308ddcf75e4ddab8c32dda5b298dd17c87bdc957bb0dc9233fddc78aa70dc59db9cdc480f84dc0f25badbb64e08db975fd1db21a509daad9165da943fc1da905ee0da6a469cda4861d3da41b0e6da3fc912d99765f8
  | 8, 22 => 0xec0e68d9ebef9a05ebd223c1ebc412aeebb2ee0febb2ce38eb960920eb93ff64eb83b444eb773a4ceb6f964feb391cdaeb258a25eb1b118eeb02e355eae93694ea9e2ce3ea73f7f8ea6ea30aea4bb160ea43cb30ea3d7e83ea066a28e9ed983de9e891b9e9c78d06e9763f82e97364a9e93c20a5e8bb30b8e89d74d2e84d09e5e849cc8ce8439a10e8160beee815290be8081a6ee7d3c92fe7d16286e7cae9a3e7b2ef8fe7a85513e79cd046e77a5f36e74cba72e732a277e72ff55ae70ad7efe6e8fb92e6e7c04ee6e16d9be6ca4e6ce69177c2e68949dbe66e16dbe65118bbe63c48d1e5ccaf69e599c291e57c90a2e53efb9de4bf9bf8e4bda4a7e49264a9
  | 8, 23 => 0xf9034649f8e435c4f8e3b4b4f8bd02b2f8b36c64f8a07337f7c0f4dcf6499dc9f63adbedf606c43af5c1e1c3f55cf908f5597891f5501d9cf547d686f541f297f53d9a00f521ac97f4bf6639f4babccef4b8a790f49da91ff4547f45f4260e40f419416bf40d7125f40563c6f3d45af6f39e85fbf398bae2f38e5f5bf34cd559f2e325eaf2cb3e35f2b3f0edf2aa1284f2857fe8f227466ef1fcaee5f1cbfa47f191ebe5f1578a1bf146191bf12580fbf109842cf100cc95f0b02ae4f04a7ac4efd60c0cef2b7e2fef10c195eefcef24eee6c193eece37fceeb3483feea04ff0ee85de92ee85c37eee4528b4ee1bda18edb29d47ed84b555ec6d350cec53250e
  | 8, 24 => 0xfffe3a8afffcb939ffeb6acaffccff60ffc21532ff8b4189ff53bb8dff3d1675ff29201cff10122aff08b58afef63af0fe6c91c6fe62c681fe25f891fdfe216cfdf1cc73fdf1af4ffdc5851dfda2f005fd96a945fd8c2e70fd79f870fd68515efd5efd7cfd510901fc4a8ea8fc3801bbfc375eecfc37445ffc17ec32fc00e577fbe1d7bdfbd1983afbb4247afb4d83b3fb3d9e85fb3c6364fb10e99bfb0a1c8ffaeb5780fab4de0bfa9f8650f9f8dd78f9dc023ff976364bf949de1cf9430052f9196d61
  | 9, 0 => 0xfc4a8ea8f9034649f7c0f4dce6e8fb92ddcf75e4d5db65ebb8bf67a7af6b4932a85a47099ed41d5395c6afa98c85317c8aab6e5f77cfa2d2757b427b6151ff5460f664b360d99f9b51bc40eb42e3220139d9d411388dcca529120b7428166d1d1c0587e806716fb1
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x18851481b1aa210062504204
  | 5, 0 => 0xca9884098941081000a208060504206a410840f953108129042100d2084202c0a0840d482108171a421010014810200180202005104029042103e4544200c8a90404005104029042103e35482064210040b4842081e9042102e54c4204c0a0840c8420081712a210000104104ca98840800410413028210361151207a410840f895108020842101d2084207caa0840f8d52081a9042103e54c4204002082098053481a8842101800c0107ca9884094421080f08a6900000c0101a410840f9531081000a208052084207c4a084098851480a9042102e54c4204000000080031041290421038014410000188209482108140082081d2084202
  | 5, 1 => 0x70029020200410410000000100144100c221240d4821081c0062082654c0201c6a88401953108129042100e44c0203
  | 6, 0 => 0xa41084020041041f2a05100c1084201002122080000001000000025208420100100209903048040082080801041040029020b4421080c00a6883640842010020820a00000010000000151084203c21924060041041c0000003800000090018820b84324804008008280000009000000100000002400a4083800c410500000008c92108040000002000000070000000e003104132a03100000c41040020820c003104150240101801001010020820800000010008208265109203c8a8040600310410000000200000003821084060052041c008208300000006a4108402005204169042100801041060028820600000023004290000000000
  | 6, 1 => 0xc22124060000000b2a4010051084203c6a884000000001320609008008010500208207954108071a8010061101202a410840e0053440000000020000000000188208004104132a40102324c820100288206000000130864901e50c1203c620240600314400004208280148107c818a4000000002982601008000000200000009482108080000002800c010382180403482108040000000520842020020820e0000000800000020010410400188209843248040042880000c4104001882099150080f1a40100000c5102002082080000002b2860901800841070020020ac130080c0000002000000050029020b95310810000000480104105
  | 6, 2 => 0x20820e00310413128210000084105a22084020000000000a4083324c8203002902040040041720609000014410042908400005104000082881000000080000000e0000001000a2080000c410400000008000000160842101801041040018020f0421080f2a03100001041040018020381410808008008280000006a410840e00520407106090063544200ca9004094441080c000000200108108000000134421080c0000001000c0101000000034821080400400826308120100188208c421080c0000001000000020000000c003104119264101e10c9203a4208405950288060842100e54c0202000000018d5108000082080c1084202
  | 6, 3 => 0x4090040600410410008208200000008c8a8040600410410000000152084202a22084060000000a9060100e50c12030029020584324804000000052104202a42024040000001d0240101000841050020820e0000001c0060080e54802040000000f4421080c0082082520802010000000400000010006208263544200a210840600000020000000000000006a410840400410410000000180100101c4202406000000228842101d2084201000000098d510800008208300000000a21084060021041c0000000e3484202002082050421080c000000200148105c8980406004104040000002801041040000000f8d2108080000003e5406200
  | 6, 4 => 0x28820790210804000000351084203a21084060030041f1a40100640c9201000000059440480c00a2881000c4105a41084020000000e8842101800000096098040395028808000000100104104002922080000000c006008380000006208804018d21080800840828000000400208202005104000000003800c41040029020a005104029042103e44c0203001882080041041308849010010410600000015902148028842101e21452020000000c00510400008488361480200000000080000002000a4083e44c020300000013893008098260101c1084203a21084060041041f0864901000000004090040184324804000000480144100
  | 6, 5 => 0x14002144031a8010000000007000000120031041000a408380000004002082020000001c0000004800c41040029020a0030040c0082082801481020010820a004004040000001404412020021020a00510400000000400080104c620240789300807204090031084203c42024060041040d804210080084102c42024014441080400000010000000100000010000000240000003d20842020029020a000000100082082e00c9203c010a400004104070840900a1080201ca2024070421080c0082082001441000000000e004104100062082410842030029020e0000002b2a40102001041040000000f9430480e8842101e40c1200
  | 6, 6 => 0x821084060052041c0000000e2101203000000120000000e0842101801041060018020e002104140000002800000070028820748410804004008241084202ca988408005204180000000000c5100c6a8840000520404006208200000004002882000000002400a4080800c41050020820b9150080c00800828000000500000006000000240000003801041040000000e0000002800000030010410400188208002104040062880520842010010820f0421080c00a40828000000782108406005104031060900000000080028820600410410008208280144100000000000000000000000040010410400188208003104132240100000c0101
  | 6, 7 => 0x18820a0000001c0000004d2084201c81924020000001000a6883001481070021020a0040440800a6883000000060020020200000018004208380000002000000014821081c004208380144100ca0824000031041000620828014810200288200000000200000000000c4104000000040000000800000025210420140900401913008098260100d10842030020a20189410813288090180101102000000000030041f2a40102000c41040028820190204800004208380104107002082080021040c000000300000007000000110421080c008208100000004a4200402000000271aa2100001481050018820800410410000000000100101
  | 6, 8 => 0xa42104039530080400a208000000000000000059030480000820830014d1000018820a0000002b204090052084202429084000000000800000028000000900202204003144000082082640c12000029020f4421080e0842101801001050029a20d8c40480b1260100e4540203c2192402004244180042083e5101203c41824000000000e004210080000004ca8144050421080a8842101d2084207a210840600410414008208200148101c2212406000000000080082e11492010000001395310812082010180000006a210840600000000008208380104104a4108403844248080000001800c4105002902020031041000a208180000000
  | 6, 9 => 0xa410840e0041041400000030014d106c69084040000000688421018010810500188208005104000000005000000020020020a0000001c000000251084203a4202405903148020820101a14842000020820a85210800006208251084203c81924020000001728609018000000000208208004104140060083801481050010a200004104100000001e5480204a41084040000001c0000002635442000000000e004104100000000620c120000288200c421080e88421018014410000108206411008000000003800c410500000012c421080c0000000000801040000000c0030041c00a408300104104ca80c4014421080c000000100104104
  | 6, 10 => 0x139440480c00a408280085100c0a08405803248040084082800c410440900401952008100000004800c41040020820b483008072a6010100000009000000000000000c000000000000002002022054421080c000000451084203a2108406000000080082082635442000000000e000000169042100b04c02030000000f0421080c006288000000007000000118440480a90421028000000a409004038d5208080082083410842020020820d84324804006288000000008000000070421080c000000200000008002082080031041000a408300000004000000000000000b08649010010810500000001043008072a03100650c9203
  | 6, 11 => 0x10820e0052041e9042103801041020020020a000000100000002800c4104a4108402000000140042083e40c5200000000074841080800a4081000000060000000b912008000060080d10842030020820d4821081c0082082000000010021021000200410000000500084107ca2124070421080c008208380104105000000040041041400820824108420300208208004104132260101801481070029020a00520408000000000104107c2102403482108070a40100000c410400000010411008000042880210802050018820800400414008408280084105a4108404003104100000004a1080201000000098141080a084210180104105
  | 6, 12 => 0xc0052041400000026548020400000008000000080000001d20842020000001400410416888210080084102000000080041041400a4083001481072088040000000018000000380144100c8108402000000080000005000000060000000800000025084010290440200002922099130080f2a03100000000080018820b80214803188090180000000000000100000001000000020010410400000014000000160820101800000026210840600410412084210180084107821084060000001c0000001640c12000000000a0000001e9080901644842000029020e000000100060083e50c1203ca81440400520414000000100000006
  | 6, 13 => 0xa4108403444108040082082d10842030000000a0052041a8842101e348020000290205803248040082083a04802010000000e005144199242100801481050029020cc932080800a4083e54c4204c4a0840000210414000000161109202a420040200000020000000063101203c8182402003104100082083610c9202c69004000031041318809016548020000208208c130080800a40810014d1000028820195300806084210180104104a4108403482108040062082204802000020020a0041041400a4083e540a201c29004019031480000820820000000800000004000000010240100800c4104000000079440480c006208200104107
  | 6, 14 => 0x18820800300404000000480144100000000150421080690421008008410500208208000000180000001800000030018020200200410000000480000002a2108406003104140000004800000040000000f04210807108090180104105a41084054421080c000000341084201a4108403893008040082082800000050029020f845048060842101801041040000000ec93208040000003800000020020020b4821080a084210080104103a21084074821081400a40836354420000000015482108080000004e0085200a4108402000000240082083000c4104000000138d21080a08421016540a202a410840f84324804000000300000004
  | 6, 15 => 0x100000000400820824108420300208202000000100000002001041040000000e411008031a82100d10842030020820a004104140000000800000008210840581410818000000100148106001802060052040a0842101a1080201821084060020041000a40828000000a0029a20c000000140080082801441030000001200000008000000052104202002a220e41100803288090180000004a41084034421080c0000004635002000000000a000000080000002000000080000000400420422884210180100105001882080000001000840838000000800208205802148000000001000c410400000008002104140000003304c0203
  | 6, 16 => 0x208804000000001f086490080148102002082080021041c0000003000000000010020a0000001f1aa210000000001c2212407843248040000000e548020000000014000000040000000000c4104000000000041041c0000001000000050018020e0000001b0042900001091040020820f903048040000002e3544200c2212406004004140000003800c4104002082050421080c0000003d20842010000000c0000001a0842101801011020020820b4421080c00a208180104105000000080031041000a208000000000001882080041041f188090180000004a41084020021041c0082082001041040020820b9430480c000000100104107
  | 6, 17 => 0x28000000000208209803248040000000324c82010000000c0000001c00000050000000960980407943248040082080d2084201a21084079021480300a69030000000a0000000e0040041400820818014810700000007844248080040082e14802000020820ec421080c006208261109202
  | 7, 0 => 0x100200005244100000003800000050000000e00058408000000280000005002082020051440000000038008110000000000000000180000003000401030000000a0000001800a4080800000040000c20000410408004088000002100002902020000001000a20800000a10000182200000000080000003304c0201c690040000000010000000300000008000000080010440000000028000a103002002018432480a88421018010d103c62024040000001000a088100000002002882060000001c00820818000000400000010000000100082083000000080000000a0051040c00000000000000a0000000e00000028006208280000005
  | 7, 1 => 0x10220200048407084090080000007ca1924060020040c00820808000000400288200000000200082081800000000000000a0000001c8220100001481030029020a00000020000908180040100001882080000001c004208180000006000000000000000400a08800000000700192206000000200000002800021000000000200000010000000000000004c819240200000000000708180012100649904040000001c00a4880634802000000000600000008000000300000000000000040051040c000000200012102002082060000001400000046110920200188208005104000000002000000050000000c0000001c000000400000004
  | 7, 2 => 0xa00204400000000300000005000000080000001c008208100080100000142000052041400808810000000500000014004104040000003801481010000000800000014000000280000001000000040041040c0000004001411020000000e003104100000000800000040020820200410414000000180000000002882060000000000a408080000006c2192406c130080800000028014810200000015902048032062900000000070000001200504400000000280000007000000140052440000000038000000900000009950288080042081000801040029020c000000080082080801481070000000c000000080000000a0480202
  | 7, 3 => 0x18930080c00a008180000003000000060002840e88421018014d100609804020000000800a6880801011030010a200002004100000003e20c12000000001200000010000000200002102000142060000840000a20800000000600288206004004140000002800121000000001000000024000908080040103000000159130080c0000001000021030000000800000000000000380000006001002019020480000820820008410100290202002104040000004800000010000000a000000100000000000c01010000000e0000000c004008080000004000000100005840c00620820000000800188206003104140000000000c1103
  | 7, 4 => 0x10820a00048404000000280000003000000020000001c00000050000e103002882000002840800a088000148106c221240400000010008088121484200002082040000002000a4083800000000010a2000000001000a408280006103c41824000000002000a28800000000000004206003144000020080800000070000000e000000100000002000401010000000c0000001000000040000000500004206005044000082083000000040000420180324808000000280104104c220240600000014000000500000005002882060052041c00000048010410500288206000000030042900000c4103000802000000000800000048000a101
  | 7, 5 => 0x8000000180060880000000030000000a000000040001080001411020000000200000010004208080000007000000020000000800000038000000a002802060000001c008088000104105000000010421080c00420800000000700014206005204080000002000000010018a2000041040c00a68800000210000208200000000140000002e50c120300000004000000000000002000000020010820e00510400000000200000007001082020041041000000020000e101002882068120080400000000000000a0029020a00000024000000100144103002882000020440400a0081800000080000000a00214400000108080000004
  | 7, 6 => 0x18c40480c00000048000000a0000000c000000000000004001041060000000c000000140020880001481020000000c003044080000002e540620000188206000000080000002800000040029a20000000000000000200104106000000140021040000a2080001041040028820600000020000000300000005002902040000001000a88806408520000182206000000040042081654c0202000000020021040c00000040008110000102206002104140000003e54c02020000420400310408000000500000005ca81440400210408000000200041102000000080000001000a208000000005c81824000000001d0a4210020480200
  | 7, 7 => 0xc003104040000003000000010000000a0000000c000000180104101000000080042440c00420808000000400000008000000100000003000000050010220000000028006208280000008c0192403042108080084080e51012030029020e0000002800000008014510000000006812008040001080800c110300000012005204180000005000121000020820400008404004208100000002002022060000001f2884901800000090020820400000020008408000000006002882060021040400a2080000c4103409004040001840000a2081801091020000000e0000000800010800014d1010000000c00000013086490100104105
  | 7, 8 => 0x1882020000000c000308080000004001882080000002800a2081800000060028820000000024000000480000007001822000000002800608800000e10200000006000000080003080800000080000000a0000001000010810000000400000004000000080000002001041060000000e004104130a401000000a1000000000000104400000000380000005000000020000001800a608180084100000000019432480c004008000080105002882060000001000620820014410300000002001004000000004000000080020820e0052040b1260101800000010021a2060000001c0000001800c41050020820600000024000000000000004
  | 7, 9 => 0x20820c0002840800a408380000006c0192402000084000000003801481010029020a004204000000005000000030000c200000084000062082001481010000000e000084040082081800000030010820200510400000000380000005000000040053440a0842101801041040000000e000000100000000000000040000000a000000080000002001491000000000400314400004208180148102000000000000001000a2080000c010300288200000000100000000800c81030000000c005204080000004000000040000000e000000100000003000000070029020e0021040c000000300144100000000094421080c000000080000005
  | 7, 10 => 0x42060000001800000040000a1000029020200000028000000480040101002082060000001400000010000000540900402004144000003080000c8103c69004000002840c0000003000000070000000e000000200000002000000080029a200000000180000001624c02030028820600000024000000500148105a4108402000000280000000000000070000000c0041040c0064881000000070000000a000484032064900800000070000001200410418000000200000005000000020052041400000020010410700000008000000240000001650c1203002902020041041c0007081d20842010000000e00038400000000400000004
  | 7, 11 => 0x821084040000001f2062900000000060020020200000010000000080144103c2192406005104000000004631012030002c201042108080000003e11492010000000a0000840c00808800000000860980402000000080000002000000020000000c000000140062082800000020021a20400524408000b0808000000a0000000e0051040c00a208180104105000000000000000800820820010410100000000000284000000003800841030029020c00000014000b081800000090001c2040030040c000000500104102000000080000002800a68800000000a00000002000000200000003e44c02020000001000000010000000400000009
  | 7, 12 => 0x649904060041040c0060081800c510200108206000000100082081801041020000000400000008000000180000009002122000031041708849018000e1030001c207893008040080881800000060000000800430404000000080104102a410840200000018000000000000009001902020010440000000018014d100002882060000840000000000014c103409004000000001c0064880800841010029a200000000100000002001041040000000600018400000508180000003000042020041041c000000200000009002922000000001400000010000e1000018a200000000000000002000000050000c2020043440c000000200000001
  | 7, 13 => 0xe00000014000108000000007c6a00400000000132884901801511000000000a0000001400000030000000000080200000084040000000800c0101000142074421080c004088000000006000142000003840000a48820000e1030000000e0041041000640808000210200000014000000172060900000811020002c2000000001400400828000e100000000080052041400000030000000a0000000800200414000000380000007000000020000001c00a00818000000a0000000600104400000000380084101000000000000002800a408100000005000000140001840c00a0881000161000000000e00200404000000100000000
  | 7, 14 => 0xc0000002400000020000000600208202004044080000002800000030002c20600000000000b080800000040000000a00000016084210180148102c498040400000023086490163101202001002080052041400a20818010410300208202000000280000003800000040010a201903048000000002620c12000000000a000084000000003801041060000000000000000000308000080100002082020041040c00a408380000001001882080003840c000000320480202002082084110080000600808000000a002982060021040c0000003801481070000000e0041041400000010000000a0000000590324804000000300000007
  | 7, 15 => 0x1c2060020440000a208080000005000000120000001c000000352080201000000080000001400000048000000464990404005104000000003d2084201ca9004000052041c0082082001441000000000a00000024000000200000007429084000040440c008208080148101c2212404000000180000001800000050000000c0051040c00000038000000a000000140000000c0000002000c010300000004000000080062880001041050010020200000024006208200000009000000020001840400000020000000a0000000a0051040000000010000000100292208004104140000002801441030000000e0001840000a408380016101
  | 7, 16 => 0xa005204080000002800401030000000e0002840c006088000104103001082060041040c0062082800000090000000c00008404004208080084101000000079030480400000030000000300000004000000200020080000000040000000a0000840800000038000000aca202406000000200042081600c92020000000e000000240020881640c120100208208000000180000002000021020000c2019501880000000008008010500000000000000200000005000c110200000014005104000062081e24c02010000000c000484000000003801041030000000e0000000800000028000000a0000000b902148000000005304c0202
  | 7, 17 => 0x80000001000640818000000600000010004104000000002800000090000000e002104140000002610c92010002c202005104000000003000000060000000c0000001000820818000a102001882060031041000a408300104102000000120000000000000038000000700208204000184000000002000000050000000000000000000000200000004000000140020041000000038000000100210202000000240000003800000000010820e00000010008408080085100000000080051040c000000380104104000000020005840000000040014010300108206004044080000001800000070000001200544408000000000149102
  | 7, 18 => 0x128120080c006208200085100000000120002840400000020000000a0000000ac93208040000001000000040000000c000000000080881000000090000000f48210808000000200144100000000040000001f22a0101801041030000000c000584000082080800021030000000400520414000000300000001000000120000840800000020000000600000008000000200000000800000060000000e0000002000408800000000900282204000000200000002800401000000000400000018000000080000007000000080051040c000708180000006000000080040040400a4083800000040010020a0000001b0a4010000000007
  | 7, 19 => 0xca81440304210804000000400000004000000100021040c000108180000004000000040000000400000028014410300000008004204040000000800000090000000a0000000c0042080800c410400000012005204080000002a0480200000000079530080400420818000000000208202003044000062082801481010002c200003244080000004800000060000000800000010000b08080000006002882000000840000000038000000800108202005044000060081800000080000000c0052040a084210180000005001022000000002800090818000000600102202000000100000001800000050000000600000010000000000000002
  | 7, 20 => 0x29020e00000018006488080000006000000100030041f2a0510080000006001822060041040c0000000000000000000000800000018000000000000006000000020001840000a2081800c1100000000080000001902401000000210042100402005104000000000800c4105002082060041041c00200818000000a002902020052040690841008000000200000010000184000000004800000040000000e0000001800a60818000000482108403843248040000005000000050000000c003244000000000000000040000c2040000002000820818010410500080200000000100000005000000070000000400000004000708000000006
  | 7, 21 => 0x8210840400204400000000480000007000000000032440400050800000000a00000008000000280042081800c8102000000100040440c0080082800000050001c20000000014000000080000004000000020000002400400820004010000000003953008080000002800000040000000e0000000400000048000a10000000002000000040000002800000030000000600038400004208080016100c01924060052041400820828000e1030000000c004204000000002801041040000000ec9320804000000200000007002882019440480c0003081801081010002c200005104000040880800841020029020c00410414000000200016101
  | 7, 22 => 0x29a2000030040f226010120480203001002060000000f22601010014d100000000080000001400000050000000300290202004204040000003801041060000000800524404004288000104102002082060000001800620820000000760980406000000100000003800061000002c20600000004000108180000001000000060052041c000000280000004001802040032040c000000000101103000000040043440c000000200000007000000120000001000a2081800000090029020e0051040c0001080800000080000000600200400000000200000002002902020021040c000000180000008ca8144020021041c00a208000000007
  | 7, 23 => 0x12005104000001080801041030020820c0003840c00a68808000000900100208003204040000002800000040000000800000020000708180144100a210840600000010000b081000000010000000a4110080000a28810014810100000008000000100060080800000060000000c0000000800000030014510000004200000000240000002000000040000000f8442480c000000152084201c6a00400000284080042082800841010000000e0000002400010818000000a000000020000001000000028000000500288206005204140003080000c410100208204004044080020080000000030000000000000014000000300148102
  | 7, 24 => 0x1c0001080001411000018a2000000001e908210100000005000000080000002000a4081000000040000000e00000010000000280002100000000100051040c0000003000061030001c204000000040082080001041020010a20000000020000000100000000000000080000002400000040000000100000012000000000000004000000080000000c0000001000a208180000002000142000052040400a4080801441030000000e0000001c0082082800000010028a2000031040c0000002000841070000001000000018000000300000004000000000000000c00a4081000000080021020a00048408000508180148103
  | 7, 25 => 0x10020a0000000c0000000801041050000000a000000240000002000811030002c204000000240000004800000080000000d802148000000002800000060000000a000284000000004000000090000000e0000000000000018000000700288200002144000000003000c11020000c200000000280064880000c41050000000c8120080c0000003e00c92030029a20400000008008488100000004002082039150080f2a05100c10842010000000200000018000708180081102002182020000002000000038000a10100000004005244072a40100001481020000001200510400000000300000001000000060000001400a408080000005
  | 7, 26 => 0x40000001800820810000e1020020820800000010006208200144103000242000000840c008008280040103000000080000001c000000200084101000000080000001f18809010000000300000008000000130864901000c41050000000000000024000000280000005c62024040000002000000050000000a0000000e0052040800000028000e101002902040000002400a4083001041010000000e00000020008208080000008001882020010040c000000080000005000242040000001c0000002801401030000000c0000001000030800014410300208202005144000000003800c91030000000a00000008000000080000004
  | 7, 27 => 0x2822019130080c00000028000000400208208004004040082082e00c920300208206002004040082081800801040000000c0000000c00400818004010200000008c9320808000000200141100000000080000000400000030008510000000006000000040007081800000060028820600000004000000280000000000000080000840c00400818000a100409004020041041400648808000000000202204005204170884901000c5100001082040021440000000040004110000024206000000180000003000000090000000a0000001000600818000000900000000001004000000003800000050000001000104400000000000000007
  | 7, 28 => 0x10000000140042080801511020000000a000000100082083800000060029020a0000002400070808000000700004206000000100020080000061000000000c000000080000003000c1103a42084040005840c00a488000000004000000080021040800000028014410000000008000000172a05101000841020000000795018800000000380000008000042060000000000628800000000800000002000000180020081800c91030000000c00524404008208280000003000142040051040000000040000000200290202000184000042082800000050000000a00410410000000100084100c498040400000018000000480104102
  | 7, 29 => 0x10820e0041040c00820810000a1000000000a0000001f006490080000002002882060031041400a6880000841030000000000000010000000380000004002022060005840c00820830010410600004202c921080400a208180000000c810a401903048040064081800000060000001000000011024010100000009000000060051040000a208000104101ca2124060003840c0082083001041040021a20600000018000000300000006001022000000840c00a4080801041040000000c00000008000000380148106000000080005840c00000038000000600000000000000128842101800000060020820600000008006408080104104
  | 7, 30 => 0x1184324804000000300000002000000120000001800000010000000000000010000000040000002000121030020820c000000180000000000000080021020a0000002800000018008510000000004000000040000002000c8103000042040000001800000016408520000282200000384040040082800000010000000e0041040c0080080801481060000000a00000018000000480000002000000000000001c0000001800000030000000a004104100000000001041036098040400400404000000100040102000142039430480c0020880001451000028220281200800000000000000002000000000000000c000000200000007
  | 7, 31 => 0xc20400000024000b080000000040000420780324808000000200000006000000120000001c000000100144100001002080000000c00070818000000300288200004104070a40100000c9100000000038450480400a2880000000070000001200000020000000400109100c219240600410404000000380000006c62024060000002400400800000000800000008000000040000002001481010000000f9520080000200818000a100000000100054440800000040014d1060000420600520418000000200000003000000080000001c000000300006100000000140000000c0082083800000000029a20081200804000000000000007
  | 7, 32 => 0x60000001400a8880000841030000000000520404000000300002100001802020000001000400818000000700000014004104030a4010000000006002922000001840c000000200000002649904060000002400000020000000a00182206005004040062082001041010000000c00504404000000200104105c6900400004104140000003000000040000000e000000100000002800c4103c22124060050440800000000000e1000000000e00504404000000480104104002882000000001c0000003324c8201000000040052040f226010180144100000000120000000c0084880000000050000000200304408000000280000008
  | 7, 33 => 0x108206002104000000002800000050020820a005204040062082e0085200000042020000001c0080881b04c020100014206003104140064080e00c92010000001000000024000000000000005000000040000001000010800010410400288200002044000000002000c11020000000a0000000000a6081800000040010a200000000280082083000000050000000400000020000108000000005000000000000001800000020000000a20880400005204040000005000000040029020e0000840b2a05100c108420100288206002104080082080801011020000000a0040040400000028000000a0001c2000000001c000000500000005
  | 7, 34 => 0x10020600000020000000080000000821084060052041f204090000000004000000060003840f226010180100103000000000000001000820820000000200000004005344000000002000000010000001000018408000000152084202000000100000001800050800000000400000000003104100003080410842020000000a0000002000a2081800000080020820200314400000000200000000000000080000001000000040000000700108202000000140000000d2084201002082020000001d826010080000004002902020005840c00a4080800c1101001802020000000c00000030014810100290202005344000000005000c4104
  | 7, 35 => 0xc010a40000000014000308000104107000000080000000c000000200148105002082080000000c0000000000801050020820e000000200000002000000090000000c0000000c0000002800000020000000e0041040c0042081800000070018020795300808008408080084101000000080000001c0086080801001000000000e003244040000003640c5200000000040000002000000010010c101000142020010040c0040880000000080000000e000000140000003000000060018820800210404000000280000000000000000041040400000018000000300290204004104100000000634022010000000800410404000000080144100
  | 7, 36 => 0xa000000280082081000000030000000c0000001c0000000800000040000000c000084040000002e40c1200000000080021440000000020010410600288200000000100000003e40c5200c418240000520408000000200000004000000060000001000620818010410200288206000000040001080800000020000000a0000001c000000400000005609804020000002400a488000084103000000060000001c00a20818000000a000000080000000000a488000000003c219240600000004000000380148105c62024060000002728609018014110100000004000000000001081001481050008020600028400000000400104107
  | 7, 37 => 0x29020c0000000c0000001800000040000000e000000000000002000000050029a202005104000040080000000040002c2060000001c0000003800000050000000e00410418000000380104105a42084020003840c0000003801481010018a2000042040400820828010410100182206000000159264101800801030000000a0000000c00a4080800000000021a200000000240000005650c12030000000c00000000000000400100101c2212406005244080000003800000040000000e0000001c00000000014810100100206000000280000004800000000000000800000018000000200000007000000040051040c00820820000e101
  | 7, 38 => 0x400000010000000380000005000000138432480c00a408100000006ca80c4018c40480c0000000001481020020820a000000240082080801441000000000c0005840800620820000000a001922020000840c00000030000000a002882060051040000000040000a1030010820e0043440c0000001000841030018a20000000028000000400000001000000120000001c0000002650c92030018820a0000001c0000000800000070000000e0052041c0082081001441000000000e000000040000004611092020029020e000000040082082001441000000000e000000140000001d210420100282200000484000005080a1484200
  | 7, 39 => 0x2082020052041d92641018000610300000010000000200000003000801030000000a0000002000000020000000700000006004104100042080800c01030000000e00520404006408080000009002082080031041000a40828001210300288200002044030884901800000010029a20c0000840c00a40830014110000000014000000180000003800121000020820c0000000000000038000e10100282202000384040000004000000070000000f9030480400000048000000800004206000000200000002800801020028220000520418000000500000004002922000000001c0000002000121020000000800000024000000000000003
  | 7, 40 => 0x10000000180000004800401030000000a00000008000b080000c4104000000154421080f0864900800000020000000c0032040f10809018000000400014202000000200042081800841030000000800410410006088180006100ca900400000000280003081800000040000000e002004040000001000000040020020000000010000000000000000000000120000002000a6881000000090000000e0000002000a2081800000010000000a0010040400000008000000a00000008004104040000000000000050020820a0000000800a40828000000800290204000000100000003800000090018820a0000000c0000003e3500200
  | 7, 41 => 0x142060000001000a408080149100002082080041040c000000480000006002082040052041c000000000000007000000128120080d92641008010d1030000000800028403288090180000005001082020000001c006208264540203002082080000000800000030000000400004200000000180000001801411000000000e000484080000003800000080000000a00000004000000400000009000802000010040800000030000000800218202005104000000000800061000000000a00028404004208380000008002082020000000800000038000000a00000008000584080000003800c0101002882000021040c0000000000c4103
  | 7, 42 => 0x290202002104140001080e00c92020000000b8520080000050808000000600202200000000100082082e40c12010002420200000010000000300006100c219240400000020000000300000004ca8144020030040c000508080000005000000080000001c0000003800000080000000a0030440c0000000800000050000000c00000010000000100000003000000140000001c0000002000000020020820600310410000000080000004001022000003840400a8881000000000000001200314408008208380000007000000080051040000a4083800c410400000010000000200000001801041030000000a0053040c000000400000004
  | 7, 43 => 0x1c2020000001400000040000000a000142040000001400a4081324c8202821084060000001c0000001801051000000000a8120080800070800000000700000004000000100000003000000060028820000410408008208080000007ca21240600000018006208200000007000802060054440000a2081800000040001c206000584000000002000c010100288200000000140000002000000000029a2020000001c00a0081800841070010820e0032040c000000500100105001922000000840d826010100148102c498040400008400000000280000006a4208402000000200000003b04c0202002082020000001c000000400084100
  | 7, 44 => 0x140000001c0000000000000050000c20195028808004208100000006000000020000000c000000380000004000822040000002400a2081800000050021020a0000002400a4880800000090029a202005104000000002000000030000c2060030040c000000480148101000000080000000c000308000148103001882080050440800000034108420100000015903248040060880e10c92010000000c004304040000003001091030029020e00204408008208180080105001082060052041800000020000000a000000080000001400000018000210200000007953008040000002800000030020820800000014000000400104105
  | 7, 45 => 0x298206000284000060080800000040000000e000000000000000800000060020820000304400000708180000004001802060051040c00820820000a10000082200000000080062082800401000000000a0000000c00a6081800000040001c2020041041800a4081000c4104000000000050040c0003081000c0101649904020000001c00600808014410300000008000000180000004800000090000001200038408006208200000005002082080000001a9042100e214120100000002004104040082082000000020020820e0000001400a2080000000030000000400314400000000500000004c81024000000001c000708080000006
  | 7, 46 => 0x40000002400000020001210300000002000000000000002000000040020820800524408000000200000001002922000000001400a2080000c510000004200000000100000003800841020000000e0000000f1260100801481020029a202000000180001081800c410200290204005104000080080800851000000000b0421080c00000030000a10382108402000000140040081800000000000000e0000001c00a2080640c12000000000e0000001c004208280104106c01924040000000000a2080000000020000000a0000001800000020000a10100000008003104100000002801481050010220200000004000000300000002
  | 7, 47 => 0x28820000000008000308180000001000000020052041c0000000a04802020029020e000000200000002000000050010820600310410000000100000000c229a4000000001c00000020000000000000010411008010a4210000000007000802060000001000000030000000800000004001044031a801000000000400000008003104100000003001041020000000e000000280005081800000020000000e0051040c000000000000004000000080000000c00a208000000000000042000031041400820838010410600108202000000080000004000000070001420400510400000000480000009000000000000001c00a008180012100
  | 7, 48 => 0xac421080c000000180000007002082000000002400a20808000000820880400000000230864900800000060028a200000000140000000800000090000000400000024000000280000005ca80c400000000100000002800000010000001200000004000000300100100c6a00400000000172880901800000030000000000000020000708100144103000000040021041c00000038000000500000008000000140005080001001010000000e005104000000002304c0203000000020051040c000000380000004002882060054440800070808000000700000008005204140000002801481020000000000000008000308000000001
  | 7, 49 => 0xe0000001c0000005000000050018820a000000140000003800000040000000c00018400002088000000004002882000051040c00420828014410300082200000284080007080001041020000000800000010008208080000002000000040052440800000040000000400192204000000131a40100001481020000000a000000000000004800c010300000014000000280001081800000040000000e0000000c0000002800000090000000600410410000000400148101001902060000002000a4082800c01070029020e00000010000000500000004000000100000001f1260100801481020000000e004044000020080d2084202
  | 7, 50 => 0x290202000000100060080800000070000000a0000001c0000002800000050000000a00310410000000100000008002022040000001c0000003e45402030020820a0000000b2060900800000070010a2000053040c00a088000000002000142060000002800a40828008010100000008000000100082082000021030020820600000018000000500000000000000014821080400000048000000300000008000000040000004800000050000000995200800000000200000004001082020000000c0000003e00852000000000a000000240000002000c11010000000a0000001c0000002800000040021020a00000018000000380000004
  | 7, 51 => 0x242040051040400420818014410300108206000000280003081801041040021a20400000024000000280000000000042020000000800000020000000600100200000000000000003800161020029020c004244080000001800c91000028a200000000100020880000000090000000a004104080000002800000040000000c0000001720409000000000400188206000000180082080800000060020820800000020000000180006100000000040052040800000040000000700000006000000180003081000000070000000e0005840c0042081801481030018820b484108040009081e008520000000002000000140060881800c0101
  | 7, 52 => 0x18220200000004004208180000005000000080000000c0082081e20c12000002420241100800008208280002103000042000000002a90421010010410240900400000000080000003800c11000020820c0051040000a488000144100000000140051040c0000000001041040000000c0041041000000028000000600000002000000140000002800c4104002822000000000400000030000210300208202c130080c0000000000c410400000008002104080000002000000060000000800000010000000052104202002882000000001400820808000000700100204000000280084880000c8103002022060032040c00a408080000004
  | 7, 53 => 0x29020200520418004288000000003002882000000001c00000020000000700000013953008040000004000000040000000ac130080c0000002001041040000420400000014000000200000002000000120000001400a20800000000a002882060000001c000000200000002000000060041041000a2881000000040000001400410410000908000040101000000040020440000408800000000a0000001200214400006008180000004000000040000001000a4083000000050000000e000000000000003800c11010029020200400414000000080006101002922000000001f2260101000000030000000200520416904210100084101
  | 7, 54 => 0x8c130080c000000400000002000000080000840c000000000148102000000020000002400420828008410100000008000000100000002800c1102000042000000002800000030000a1020000000e0000000000000038000000200000012000000280000002000411000008020600000010006088000104104000042060021040c000000080012103001922000003840c0082082800000030028a2000051440000030800000210000000008000000100042080800841070029820795300804000000380016100000000020000001000000030000000000208206000000240000004001481060000001200520414004208180000001
  | 7, 55 => 0xe005104000000001800c01030000000e000000180080080800000030000000c000000240000003800000050021020600000000000000200104107000000140000001c00000008014510000000010002004100000005001081000000000800028400000000300148102c49804058442480c0000002801041010029a204004104100000003000000080001c20600000020000000080012101000822000041040c00000028000000800280206000000200009080800000090000000a00000014008408280040100000000100021041c0000002000000010000000e005204180000003801411010000000a00000020000000200000000
  | 7, 56 => 0x1400820810000000400190206002044000042081800811010000000e00510400000000300000006ca98040200000020000000280000006
  | 8, 0 => 0x80206000000180062081800000040000001000000000000908000000000000000060000001400000008004010200290206000000240000002000000030029a2000000000c0040881000c1103000000040000001800a688080000001000000080000001000000010000a101000000040053440400000020000000100100204005204040000005000000040010020000000010000000100000005002902020000000800800800010d103000000020000000c000508100016102000000000003840400000020000610000000000000000100000000000000050001c20200000008000708080000001000000000000000400a488080000004
  | 8, 1 => 0x4000000100000003000c11020000000a000000100000000800000030010a200000584000000002000000060010220000100408000508080000000000000040000001000648818000000000000008004204040000001000000000000000e0000001c00000018014d101000000020000001c000000180000005000042000030040c00000040000210100000008005204040000002000000050001c20200504408000000200012100002822040000001000a08800000000800000000000384040040080800000050000000c0000001c00070808000000600202206000000000000003000000020028820600000008000000100000000
  | 8, 2 => 0x40000000c0001081000000040000000a00000004008208080002102000000040000000400010810000210000000008000000100003081800c81020000000a005204040005080800c9103000000060000000c0020880000000010000000a003104080042080800000010000000a00000014000000100140103000000000000000400000050008110200000012004044080000001001511020000001000104400006488000145100000000000005840c00608800000000600004206000384040000002000000020021a2060000000c0000000800000040000000c001004000000002800000050000000e0000001400000038000a101
  | 8, 3 => 0x400028400000000400000001000000060000000800000000000000600000000000000040000003800000010000000a000000040000002800000000000000800000004000000280006102001922020000001000000048000000500000010000000100020081000c11010000000a0000002000000000000000200000006000000100000001800000020000000a0041040800050810000610000000000004104080060880800000000018820200000010000000080000006000000100021040c00a08808000000000210202000000180086881800000050000000600008404000000400000006000000000000840800a208180000001
  | 8, 4 => 0x60000001c000000200000002000000020000002000200818000e1000000420400320404006008100000005000042000000001c0040080000161000000000c003244080000001801001000000000c000000080000001800000070029a204005344040000002000000030029a204003044040000004801091020029a20000314400000000080000004000000040005840c00000020000000200000006000000140000001000000040000000e0000000000a40810014410000000008000284040000003000000000000000a00000018000000000084102002082000000002000a888100000001000000040003840800a48808000e102
  | 8, 5 => 0x140000002800000040000000a0020440c0000003801041010000000a00000000000000300000004000000000002840800a6081800000010000c2000000000c00400818000a10300000002000000000000001800121030000000200000000000708180000004000000020000000400a08800010c1010000c2040050040c0005080800000040000000000000010000000180000003001922020000001000000028000210000000000000000140007081000000000000000a0003840800000028000210300000000000000000000001800000010019020600000010000000080000003002922040000001c004208180000007
  | 8, 6 => 0x4206000000100000002800c81030000000800000014000000100006103000042060000000c000000280000003002122060000001000000008014510000100204000000240000002800000010000000a0000001c00000028000000600000008000484080000000800000060029a20200300404000000080000001000000060000001000000010001610200200202000000040000002000c010100000002005204040007081800000060000000c000000000000003800000050000000e002144000001081800000000000000a00000010000000400000005000000040051040c0007080800841020000001200410404004208100000000
  | 8, 7 => 0xa000000080080881001011020000000600304400000000300000007000042000000001400a40818000000500210200000284040003080000000050000000000000018000000280000006000000040002840c000000480000003000000060000001c000000080104103000000120000001000000020000000400000008000000140000001000c110200182204000000240007081800000030000000a0030040400a088080012101000000040021040c0000003800121010000000c0000840000000000000e10100102204000000240000002000841000000000800104400000000380000004000000100000000c000000280000000
  | 8, 8 => 0x10004004000000000800c810100000000000000080000001800000080018820400000010000000380000005000000080000000c00a68800014910000000008000000100000003000c5100000802000000000800a6081800811010000000a0002840c000708000104103002082020000000000a208000000001000000060000000c008488180016100000000040000001000400810000a10000208202000484080001081800401020028220400100400000000400000005000000080000000c0007080000000000002c2040003840c0000002800000040000420600000004000000000000001002002020032040c00000028000a103
  | 8, 9 => 0x2822000000001c0000000800000020000000a00000004000000280000005000000060002840c00640810000000200000000001004040000002000000010000000600000000004008180081101000242020030440c00000018001210300212206000000100001081000000020021820200000004000508080000002000000040000000000000000000000700000004003244000001080000000040000000e0030440400000000000a100000000000021040c000000380000005000000000000001c0000002000000030001c2060000001000070818000000900000008000000180000001001411010000000600008404000000200006103
  | 8, 10 => 0x100010040400000020010410000000006003244080000003800000060000000a0000001000420810000000600000008000000000000002800000030000001400000014002008000002101000000000000000000a6880800c8101000000020000002400000010000000000000002000000100005081000000020000000400000008000000300148101000000020041040000600810000e1030018020400000014000000000000005000000080000000c0000000800000040000c2040000000800000008000e10100202206000000240000002800061000000000a000000140000000800401010000000800000000000108100000000
  | 8, 11 => 0xc20000000000000000380000003000000060040440c0000002800000020018820600000014000308080104101000000100002840400000010000000000290206000000000080080000000020001c2020004840c0000003800000080000c2020000001c0000001800811000000000e000000040001080000c11030029a204000000040042080000000050000000200000010000000280148102000042020001840000000010000e10100218202004344080005080801491020000000800000010000908000081101000042020000000c00000028000e1020000000a000000240000000800000000001420600000010000000180000007
  | 8, 12 => 0x8020000000010000000280000009000000020003840000a488100000005002882000000000000428800000e10100192200000000040000001800000010002c20000000010000508100006101000000060050440000000028000a1000000000800000014000000080081102000000000000000c0000001800411000000000a000000080000003000c1103002802060030040c00000048000000500000004002144000000003800000000000000a000000140042080800000040000001000000020000000080040101000000020000001000420808000000300000008000384080000000800c11030018220000008404008408000000008
  | 8, 13 => 0x21a2060000000c0000001800000020000000400018404000000080000000000000080000000800620818000000a0000000a0000000400000038000000200290206000000100000001800000030000000a00000000002008100000004000000020010040800000000000a10000000006000000140000001000000040000000800008404000000380000003000000080030440400000018000000200014202000000000000002800161030000000c000000140064880001451000000000800210404000000280012101002882060000001c00000030008010200292200000000040009081001011030000000800000014000000380000005
  | 8, 14 => 0xa0000000c000000080000004000000080000000000000010000000200000004000000180000000800021030000000c000084080060880801001000000000800000008000108100000005000042000000001000000028014410300210200000000080000003800000040000000000000008004088180000001000000080000001c000000200000005001002020000000c0042080800000050000000a002044040040080800000070000000200200400000000080016101000000000000000c0000002800000040018220400504408000b080800c01030000000c0000840000a888100006100002a220400534400000000200000005
  | 8, 15 => 0x20000000000000006000000140001081000811000000000000000004006408100000005001922060052440000000040000000400000000000000140000001800000020000000e0000000c000000400000004000000080000000c00000028000000100000004000184080005081800000040000000000000000000308100104103000000100000000c004008080000000000000000000000c000000380000001002002000002840000000000000000600180206000000140000001800801020000000e000484000000002000161010000000c000000140000000800021010000000000310408000000200000004
  | 8, 16 => 0x1800000038000000100000002003244080009080800000040001c2040051040c0000003000851000000000a0020040400010808000000300188202000000240000000000411000002c2020000001000620808010810100000004000000240000000000000020010220600000000000000180108101002122060000000400000010000a102000142000041040800000018000000200000006000000040000002001401030000000c00000010000000100141100000000020000000000000028010d103001082060000000c006008080000001000000020005840c0000000800000050000000800504408000000380084102
  | 8, 17 => 0x4000584080082081000000040002c2000000000000840800000e1020000c200000000200000002800000000000000a00210404000000000002100000000040000000c00420800000000000000000003004040005081800401030000000a003104040040881800021020000000a000000140000002000000020000c2020000001000010800010d102000000060021040000a6881000000050021220400324400000000080145100002082020000000c0000002801481020000000a000000040000001800000050000000c0000000000000008000000400000004000000080000005000021030000000400300408000000280000007
  | 8, 18 => 0x6000000100062880001481020000000200524404008408080002103000000100000840c000000200000006000000060032040c0000003000000010000420600038408002008180000009001002000000000c0000001000000040001420400204400000508000000005000000020004840400000018000000300000008003244040000001001081000000000e000184000040880800000000000000000000020000000200000004000000020053440000400810004010000024204000000180060880800121020001c200000000140000001000000000000000a000000140000001000000030000000000058408000508100000007
  | 8, 19 => 0x14000000100040880800000070001c2060000001400000028000210300108206000000040000000801491010020220600000014000000480000003000000040002840000000020000000300000000000000080000002800061030019220200048400000000000000003000000040000001400a608180000005000000000002840c0000001001491000018a2000041040c0000002800811020000000a0000000c00000000000000400288200000000100000003000000030000000a0000001800000048010910200000006000084000060880000000010000000a00028400000000200000005000000080000001c00a208180000000
  | 8, 20 => 0xa0021040c000000080000005000000080000001c00000048000000000000008001044000000004000000030000000a0032040c0000002000021010000000a00000000000000380000000002022040001840000000038000000700000008000000100000004000000030000c206003104080040081800c4102002822000000000000200810001210300000010000000080000001800000040000000200000004000000100000001000000020000000400820800000a102000000060000002000000008000000200182204000184000000002000000050000000c000000000000000000000050000000200028400000b08080000004
  | 8, 21 => 0x1902040000001000010800000e103002822020000000000420800000000600000012000000000000003800000000000000e005344000000000000000000000000e002044000082080800000050000000800000018000000300000006000000060000000000000020000210200288206004104040000000800000040000000e00000004000000200000001000000080000001000000000014c103000000020002840c0082081800000030000000a00200400000000400000004000000000000000400a48808000000200000002004004040000001800000010000000800100404000000280100101000000060000000000000028000e103
  | 8, 22 => 0x21a204000000100042081000000050000000800434408000000480149102000000040051440000000010000a10200000002003044000000003801041020000000000000008000508100000001000000080001840000000028000000000108202000000080000003000000010029020600100400000000280000001001882020000000c0007080001091030000000e004044080001080800000050000000000000010000000000000005001922040000001800000048000610200000004004204040040081800000080018220000204400000b0800001210000024206000000080000002801411010000420400000008000000100000001
  | 8, 23 => 0x40000000400000018001610100000008000000000000000000000000000000e00008404000000000000004001902020000000c00050818010110300000002004244080000002000021010000000e0000000400a4880000c510000000006003204040000002800000080000000a004004040000002800000050010820200000010000000180144100000000020000000c004008180000004000000000004840c000708100002100000000060000000400608818000a100000000000003840c0000004000000050000000a000000040060081000000020028220200000010000b081800061010000000800000010000000200000004
  | 8, 24 => 0x3000000080000000c00000028000000900100200000000000000003800000000000420200000018000000200000003001902020032440c000000180000003002082000000000c0000004000000020000000a0031040c000000100141101001022060000000000070810010c10100000000000000080005080800000020019220200000018000000180000007000142000000000000400808010c10100014202000000000000001001041010000001000000004000000380000007
  | 9, 0 => 0x2000000000000000800000018000000000000000000000040000001000000010000000600000000000000180000003000000020000000800000010000000000000002000000040000000800000010000000400000000000000180000003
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
  | 3 => 1
  | 4 => 45
  | 5 => 132
  | 6 => 337
  | 7 => 902
  | 8 => 527
  | 9 => 34
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 3
  | 5 => 77
  | 6 => 1118
  | 7 => 3599
  | 8 => 1585
  | 9 => 26
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 8), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 8), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 8), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 8), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 7), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 7), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 7), (Restriction29.dom, Restriction29.roots, Restriction29.goal, 7), (Restriction31.dom, Restriction31.roots, Restriction31.goal, 6), (Restriction33.dom, Restriction33.roots, Restriction33.goal, 6), (Restriction34.dom, Restriction34.roots, Restriction34.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 407, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction29.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction31.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction33.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction34.lower⟩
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
private theorem tagChecked_396 : ∀ i, 396 ≤ i → i < 407 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 396 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 407 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36)) (range_split (range_split tagChecked_48 tagChecked_60) (range_split tagChecked_72 tagChecked_84))) (range_split (range_split (range_split tagChecked_96 tagChecked_108) (range_split tagChecked_120 tagChecked_132)) (range_split (range_split tagChecked_144 tagChecked_156) (range_split tagChecked_168 (range_split tagChecked_180 tagChecked_192))))) (range_split (range_split (range_split (range_split tagChecked_204 tagChecked_216) (range_split tagChecked_228 tagChecked_240)) (range_split (range_split tagChecked_252 tagChecked_264) (range_split tagChecked_276 tagChecked_288))) (range_split (range_split (range_split tagChecked_300 tagChecked_312) (range_split tagChecked_324 tagChecked_336)) (range_split (range_split tagChecked_348 tagChecked_360) (range_split tagChecked_372 (range_split tagChecked_384 tagChecked_396))))))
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
private theorem z4_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_36 : ∀ i, 36 ≤ i → i < 45 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 9 36 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 45 → dat.check 4 i = true := (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 132 → dat.check 5 i = true := (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 (range_split z5_36 z5_48))) (range_split (range_split z5_60 (range_split z5_72 z5_84)) (range_split z5_96 (range_split z5_108 z5_120))))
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
private theorem z6_336 : ∀ i, 336 ≤ i → i < 337 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 336 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 337 → dat.check 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split (range_split z6_36 z6_48) (range_split z6_60 z6_72))) (range_split (range_split z6_84 (range_split z6_96 z6_108)) (range_split (range_split z6_120 z6_132) (range_split z6_144 z6_156)))) (range_split (range_split (range_split z6_168 (range_split z6_180 z6_192)) (range_split (range_split z6_204 z6_216) (range_split z6_228 z6_240))) (range_split (range_split (range_split z6_252 z6_264) (range_split z6_276 z6_288)) (range_split (range_split z6_300 z6_312) (range_split z6_324 z6_336)))))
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
private theorem z7_660 : ∀ i, 660 ≤ i → i < 672 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 660 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 684 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_684 : ∀ i, 684 ≤ i → i < 696 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 684 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_696 : ∀ i, 696 ≤ i → i < 708 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_708 : ∀ i, 708 ≤ i → i < 720 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 708 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 732 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_732 : ∀ i, 732 ≤ i → i < 744 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 732 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_744 : ∀ i, 744 ≤ i → i < 756 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_756 : ∀ i, 756 ≤ i → i < 768 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 756 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 780 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_780 : ∀ i, 780 ≤ i → i < 792 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 780 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_792 : ∀ i, 792 ≤ i → i < 804 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_804 : ∀ i, 804 ≤ i → i < 816 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 804 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 828 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_828 : ∀ i, 828 ≤ i → i < 840 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 828 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_840 : ∀ i, 840 ≤ i → i < 852 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_852 : ∀ i, 852 ≤ i → i < 864 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 852 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 876 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_876 : ∀ i, 876 ≤ i → i < 888 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 876 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_888 : ∀ i, 888 ≤ i → i < 900 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_900 : ∀ i, 900 ≤ i → i < 902 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 2 900 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 902 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 z7_36)) (range_split (range_split z7_48 z7_60) (range_split z7_72 (range_split z7_84 z7_96)))) (range_split (range_split (range_split z7_108 z7_120) (range_split z7_132 (range_split z7_144 z7_156))) (range_split (range_split z7_168 z7_180) (range_split z7_192 (range_split z7_204 z7_216))))) (range_split (range_split (range_split (range_split z7_228 z7_240) (range_split z7_252 z7_264)) (range_split (range_split z7_276 z7_288) (range_split z7_300 (range_split z7_312 z7_324)))) (range_split (range_split (range_split z7_336 z7_348) (range_split z7_360 (range_split z7_372 z7_384))) (range_split (range_split z7_396 z7_408) (range_split z7_420 (range_split z7_432 z7_444)))))) (range_split (range_split (range_split (range_split (range_split z7_456 z7_468) (range_split z7_480 z7_492)) (range_split (range_split z7_504 z7_516) (range_split z7_528 (range_split z7_540 z7_552)))) (range_split (range_split (range_split z7_564 z7_576) (range_split z7_588 (range_split z7_600 z7_612))) (range_split (range_split z7_624 z7_636) (range_split z7_648 (range_split z7_660 z7_672))))) (range_split (range_split (range_split (range_split z7_684 z7_696) (range_split z7_708 z7_720)) (range_split (range_split z7_732 z7_744) (range_split z7_756 (range_split z7_768 z7_780)))) (range_split (range_split (range_split z7_792 z7_804) (range_split z7_816 (range_split z7_828 z7_840))) (range_split (range_split z7_852 z7_864) (range_split z7_876 (range_split z7_888 z7_900)))))))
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
private theorem z8_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_372 : ∀ i, 372 ≤ i → i < 384 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 396 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_396 : ∀ i, 396 ≤ i → i < 408 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_408 : ∀ i, 408 ≤ i → i < 420 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_420 : ∀ i, 420 ≤ i → i < 432 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 444 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_444 : ∀ i, 444 ≤ i → i < 456 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_456 : ∀ i, 456 ≤ i → i < 468 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_468 : ∀ i, 468 ≤ i → i < 480 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 492 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_492 : ∀ i, 492 ≤ i → i < 504 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_504 : ∀ i, 504 ≤ i → i < 516 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_516 : ∀ i, 516 ≤ i → i < 527 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 11 516 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 527 → dat.check 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_12) (range_split z8_24 (range_split z8_36 z8_48))) (range_split (range_split z8_60 (range_split z8_72 z8_84)) (range_split z8_96 (range_split z8_108 z8_120)))) (range_split (range_split (range_split z8_132 z8_144) (range_split z8_156 (range_split z8_168 z8_180))) (range_split (range_split z8_192 (range_split z8_204 z8_216)) (range_split z8_228 (range_split z8_240 z8_252))))) (range_split (range_split (range_split (range_split z8_264 z8_276) (range_split z8_288 (range_split z8_300 z8_312))) (range_split (range_split z8_324 (range_split z8_336 z8_348)) (range_split z8_360 (range_split z8_372 z8_384)))) (range_split (range_split (range_split z8_396 z8_408) (range_split z8_420 (range_split z8_432 z8_444))) (range_split (range_split z8_456 (range_split z8_468 z8_480)) (range_split z8_492 (range_split z8_504 z8_516))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_24 : ∀ i, 24 ≤ i → i < 34 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 10 24 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 34 → dat.check 9 i = true := (range_split z9_0 (range_split z9_12 z9_24))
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
def target (x : Fin 7 → Bool) : Bool := (317524101396768837690807761206991956480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [2, 6]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 11]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115193

theorem PEqualNP.Outside.L_meta_115193 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 317524101396768837690807761206991956480 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 317524101396768837690807761206991956480 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 317524101396768837690807761206991956480 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (317524101396768837690807761206991956480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115193.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 6]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 11]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
