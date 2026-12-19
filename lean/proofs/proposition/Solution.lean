import Target

private def complex378F {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V) :
    ℕ → Finset (Finset V)
  | 0 => {{v0}}
  | s + 1 =>
    complex378F v0 lbl s ∪
      (complex378F v0 lbl s).biUnion (fun parent =>
        parent.powerset.image (fun face => insert (lbl (s + 1) parent) face))

private lemma complex378F_eq_rec {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    (n : ℕ) :
    complex378F v0 lbl n =
      Nat.rec (motive := fun _ => Finset (Finset V)) {{v0}}
        (fun s prev =>
          prev ∪ prev.biUnion (fun parent =>
            parent.powerset.image (fun face => insert (lbl (s + 1) parent) face))) n := by
  induction n with
  | zero => rfl
  | succ s ih => simp [complex378F, ih]

private def newFaces378F {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    (s : ℕ) : Finset (Finset V) :=
  (complex378F v0 lbl s).biUnion (fun parent =>
    parent.powerset.image (fun face => insert (lbl (s + 1) parent) face))

private lemma complex378F_succ {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    (s : ℕ) :
    complex378F v0 lbl (s + 1) = complex378F v0 lbl s ∪ newFaces378F v0 lbl s := rfl

private lemma complex378F_mono {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    {s t : ℕ} (h : s ≤ t) :
    complex378F v0 lbl s ⊆ complex378F v0 lbl t := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih => exact Finset.Subset.trans ih Finset.subset_union_left

private lemma vertex_origin_378F {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    (s : ℕ) {f : Finset V} (hf : f ∈ complex378F v0 lbl s) {x : V} (hx : x ∈ f) :
    x = v0 ∨ ∃ t ≤ s, ∃ p, 1 ≤ t ∧ x = lbl t p := by
  induction s generalizing f with
  | zero =>
    simp only [complex378F, Finset.mem_singleton] at hf
    subst hf
    simp only [Finset.mem_singleton] at hx
    exact Or.inl hx
  | succ s ih =>
    simp only [complex378F, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_powerset] at hf
    rcases hf with hf | ⟨parent, hp, face, hfp, rfl⟩
    · rcases ih hf hx with rfl | ⟨t, ht, p, h1, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨t, Nat.le_succ_of_le ht, p, h1, rfl⟩
    · simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hxf
      · exact Or.inr ⟨s + 1, le_rfl, parent, Nat.succ_pos s, rfl⟩
      · rcases ih hp (hfp hxf) with rfl | ⟨t, ht, p, h1, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨t, Nat.le_succ_of_le ht, p, h1, rfl⟩

private lemma lbl_not_mem_of_le_378F {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0)
    {s t : ℕ} (hst : s < t) (p : Finset V) {f : Finset V}
    (hf : f ∈ complex378F v0 lbl s) :
    lbl t p ∉ f := by
  intro hmem
  rcases vertex_origin_378F v0 lbl s hf hmem with heq | ⟨u, hu, q, _, heq⟩
  · exact h0 t p heq
  · have hpair : (t, p) = (u, q) := hinj heq
    have : t = u := congrArg Prod.fst hpair
    omega

private lemma lbl_succ_not_mem_378F {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0)
    (s : ℕ) (p : Finset V) {f : Finset V} (hf : f ∈ complex378F v0 lbl s) :
    lbl (s + 1) p ∉ f :=
  lbl_not_mem_of_le_378F v0 lbl hinj h0 (Nat.lt_succ_self s) p hf

private lemma disjoint_complex_newFaces_378F {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0) (s : ℕ) :
    Disjoint (complex378F v0 lbl s) (newFaces378F v0 lbl s) := by
  rw [Finset.disjoint_left]
  intro f hf hnew
  simp only [newFaces378F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset] at hnew
  rcases hnew with ⟨parent, _, face, _, rfl⟩
  exact lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hf (Finset.mem_insert_self _ _)

private lemma mem_insert_lbl_parent_eq_378F {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0) (s : ℕ)
    {p1 p2 face : Finset V} (hp2 : p2 ∈ complex378F v0 lbl s) (hfp : face ⊆ p2)
    (hmem : lbl (s + 1) p1 ∈ insert (lbl (s + 1) p2) face) :
    p1 = p2 := by
  simp only [Finset.mem_insert] at hmem
  rcases hmem with heq | hxf
  · exact congrArg Prod.snd (hinj (show Function.uncurry lbl (s + 1, p1) = Function.uncurry lbl (s + 1, p2) from heq))
  · exact False.elim (lbl_succ_not_mem_378F v0 lbl hinj h0 s p1 hp2 (hfp hxf))

private def topFace378F {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V) :
    ℕ → Finset V
  | 0 => {v0}
  | s + 1 => insert (lbl (s + 1) (topFace378F v0 lbl s)) (topFace378F v0 lbl s)

private lemma topFace378F_mem {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    (s : ℕ) : topFace378F v0 lbl s ∈ complex378F v0 lbl s := by
  induction s with
  | zero => simp [topFace378F, complex378F]
  | succ s ih =>
    simp only [topFace378F, complex378F, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_powerset]
    exact Or.inr ⟨topFace378F v0 lbl s, ih, topFace378F v0 lbl s, Finset.Subset.refl _, rfl⟩

private lemma topFace378F_card {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0) (s : ℕ) :
    (topFace378F v0 lbl s).card = s + 1 := by
  induction s with
  | zero => simp [topFace378F]
  | succ s ih =>
    simp only [topFace378F]
    rw [Finset.card_insert_of_notMem
      (lbl_succ_not_mem_378F v0 lbl hinj h0 s _ (topFace378F_mem v0 lbl s)), ih]

private lemma card_le_succ_378F {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0) (s : ℕ) {f : Finset V} (hf : f ∈ complex378F v0 lbl s) :
    f.card ≤ s + 1 ∧ (f.card = s + 1 → f = topFace378F v0 lbl s) := by
  induction s generalizing f with
  | zero =>
    simp only [complex378F, Finset.mem_singleton] at hf
    subst hf
    exact ⟨by simp, fun _ => rfl⟩
  | succ s ih =>
    simp only [complex378F, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_powerset] at hf
    rcases hf with hf | ⟨parent, hp, face, hfp, rfl⟩
    · have hle := (ih hf).1
      exact ⟨Nat.le_succ_of_le hle, fun h => by omega⟩
    · have hnot : lbl (s + 1) parent ∉ face :=
        fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hp (hfp hm)
      rw [Finset.card_insert_of_notMem hnot]
      have hfc : face.card ≤ parent.card := Finset.card_le_card hfp
      have ⟨hpc, hpeq⟩ := ih hp
      refine ⟨by omega, fun heq => ?_⟩
      have hp_top : parent = topFace378F v0 lbl s := hpeq (by omega)
      have hfeq : face = parent := Finset.eq_of_subset_of_card_le hfp (by omega)
      subst hfeq
      subst hp_top
      rfl

private def vec378F (r : ℕ) : ℕ → ℕ := fun k => Nat.choose r k

private def stepT378F (N : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => v 0
  | k + 1 => v (k + 1) + ∑ j ∈ Finset.range (N + 1), v j * Nat.choose j k

private lemma stepT378F_mono (N : ℕ) {u v : ℕ → ℕ} (h : ∀ k, u k ≤ v k) (k : ℕ) :
    stepT378F N u k ≤ stepT378F N v k := by
  cases k with
  | zero => exact h 0
  | succ k =>
    simp only [stepT378F]
    exact Nat.add_le_add (h (k + 1))
      (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (h j))

private lemma stepT378F_strict_one (N : ℕ) {u v : ℕ → ℕ} (h : ∀ k, u k ≤ v k)
    (h1 : u 1 < v 1) :
    stepT378F N u 1 < stepT378F N v 1 := by
  simp only [stepT378F]
  exact Nat.add_lt_add_of_lt_of_le h1
    (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (h j))

private lemma iter_stepT378F_mono (N m : ℕ) {u v : ℕ → ℕ} (h : ∀ k, u k ≤ v k) (k : ℕ) :
    (stepT378F N)^[m] u k ≤ (stepT378F N)^[m] v k := by
  induction m generalizing k with
  | zero => exact h k
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact stepT378F_mono N ih k

private lemma iter_stepT378F_strict_one (N m : ℕ) {u v : ℕ → ℕ} (h : ∀ k, u k ≤ v k)
    (h1 : u 1 < v 1) :
    (stepT378F N)^[m] u 1 < (stepT378F N)^[m] v 1 := by
  induction m with
  | zero => exact h1
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact stepT378F_strict_one N (iter_stepT378F_mono N m h) ih

private lemma vec378F_mono {r1 r2 : ℕ} (h : r1 ≤ r2) (k : ℕ) :
    vec378F r1 k ≤ vec378F r2 k :=
  Nat.choose_le_choose k h

private lemma stepT378F_vec_zero (N : ℕ) :
    stepT378F N (vec378F 0) = vec378F 1 := by
  funext k
  cases k with
  | zero => simp [stepT378F, vec378F]
  | succ k =>
    simp only [stepT378F, vec378F]
    have hsum : ∑ j ∈ Finset.range (N + 1), Nat.choose 0 j * Nat.choose j k =
        Nat.choose 0 0 * Nat.choose 0 k := by
      rw [Finset.sum_eq_single 0]
      · intro j _ hj
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj), zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (Nat.succ_pos N)))
    rw [hsum]
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]

private lemma stepT378F_vec_ge (N r : ℕ) (k : ℕ) (hr : r ≤ N) :
    vec378F (r + 1) k ≤ stepT378F N (vec378F r) k := by
  cases k with
  | zero => simp [stepT378F, vec378F]
  | succ k =>
    simp only [stepT378F, vec378F]
    rw [Nat.choose_succ_succ, Nat.add_comm]
    apply Nat.add_le_add_left
    by_cases hk : k ≤ r
    · have hkmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun j => Nat.choose r j * Nat.choose j k)
        (fun _ _ => Nat.zero_le _) hkmem
      simpa using hle
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _

private lemma stepT378F_vec_strict_one (N r : ℕ) (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    vec378F (r + 1) 1 < stepT378F N (vec378F r) 1 := by
  simp only [stepT378F, vec378F, Nat.choose_one_right, Nat.choose_zero_right, mul_one]
  have h0mem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have h1mem : 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (N + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum : Nat.choose r 0 + Nat.choose r 1 ≤
      ∑ j ∈ Finset.range (N + 1), Nat.choose r j := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => Nat.choose r j) hsub (fun _ _ _ => Nat.zero_le _)
    simpa [Finset.sum_pair] using this
  simp only [Nat.choose_zero_right, Nat.choose_one_right] at hsum
  have hc1 : r.choose (0 + 1) = r := by simp
  omega

private lemma iter_vec_step_strict (N m r : ℕ) (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    (stepT378F N)^[m] (vec378F (r + 1)) 1 <
      (stepT378F N)^[m + 1] (vec378F r) 1 := by
  rw [Function.iterate_succ_apply]
  exact iter_stepT378F_strict_one N m (fun k => stepT378F_vec_ge N r k hrN)
    (stepT378F_vec_strict_one N r hr1 hrN)

private lemma iter_vec_descent (N a b r : ℕ) (hr1 : 1 ≤ r) (hab : a < b) (hbN : r + b ≤ N) :
    (stepT378F N)^[a] (vec378F (r + (b - a))) 1 <
      (stepT378F N)^[b] (vec378F r) 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction t generalizing a r with
  | zero =>
    have hsub : a + 1 - a = 1 := by omega
    rw [hsub]
    exact iter_vec_step_strict N a r hr1 (by omega)
  | succ t ih =>
    have hstep : (stepT378F N)^[a] (vec378F (r + (a + (t + 1) + 1 - a))) 1 <
        (stepT378F N)^[a + 1] (vec378F (r + (a + (t + 1) + 1 - (a + 1)))) 1 := by
      have h1 : r + (a + (t + 1) + 1 - a) = (r + (a + (t + 1) + 1 - (a + 1))) + 1 := by omega
      rw [h1]
      exact iter_vec_step_strict N a _ (by omega) (by omega)
    have hrest := ih (a + 1) r hr1 (by omega) (by omega)
    have h2 : a + 1 + t + 1 = a + (t + 1) + 1 := by omega
    rw [h2] at hrest
    exact lt_trans hstep hrest

private def excessCount378F {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    (s : ℕ) (f : Finset V) (k : ℕ) : ℕ :=
  ((complex378F v0 lbl s).filter (fun p => f ⊆ p ∧ p.card = f.card + k)).card

private lemma card_sub_filter_choose {V : Type} [DecidableEq V] (f p : Finset V)
    (hfp : f ⊆ p) (k : ℕ) :
    (p.powerset.filter (fun face => f ⊆ face ∧ face.card = f.card + k)).card =
      Nat.choose (p.card - f.card) k := by
  have hbij :
      (p.powerset.filter (fun face => f ⊆ face ∧ face.card = f.card + k)).card =
        ((p \ f).powersetCard k).card := by
    apply Finset.card_bij (fun face _ => face \ f)
    · intro face hmem
      simp only [Finset.mem_filter, Finset.mem_powerset] at hmem
      rcases hmem with ⟨hsub, hfsub, hcard⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff hsub (Finset.Subset.refl _), ?_⟩
      rw [Finset.card_sdiff_of_subset hfsub, hcard]
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_powerset] at ha hb
      calc a = (a \ f) ∪ f := (Finset.sdiff_union_of_subset ha.2.1).symm
        _ = (b \ f) ∪ f := by rw [hab]
        _ = b := Finset.sdiff_union_of_subset hb.2.1
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      refine ⟨t ∪ f, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.union_subset (Finset.Subset.trans ht.1 Finset.sdiff_subset) hfp,
          Finset.subset_union_right, ?_⟩
        have hdisj : Disjoint t f :=
          Finset.disjoint_of_subset_left ht.1 Finset.sdiff_disjoint
        rw [Finset.card_union_of_disjoint hdisj, ht.2, Nat.add_comm]
      · have hdisj : Disjoint t f :=
          Finset.disjoint_of_subset_left ht.1 Finset.sdiff_disjoint
        exact Finset.union_sdiff_cancel_right hdisj
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hfp]

private lemma excessCount378F_step {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0)
    (N s : ℕ) (hsN : s + 1 ≤ N) {f : Finset V} (hf : f ∈ complex378F v0 lbl s) (k : ℕ) :
    excessCount378F v0 lbl (s + 1) f k =
      stepT378F N (excessCount378F v0 lbl s f) k := by
  unfold excessCount378F
  rw [complex378F_succ, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (disjoint_complex_newFaces_378F v0 lbl hinj h0 s))]
  cases k with
  | zero =>
    simp only [stepT378F, Nat.add_zero]
    have hempty :
        ((newFaces378F v0 lbl s).filter (fun p => f ⊆ p ∧ p.card = f.card)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp ⟨hfp, hcard⟩
      have heq : p = f := (Finset.eq_of_subset_of_card_le hfp (le_of_eq hcard)).symm
      subst heq
      exact Finset.disjoint_left.mp (disjoint_complex_newFaces_378F v0 lbl hinj h0 s) hf hp
    omega
  | succ k =>
    simp only [stepT378F]
    congr 1
    -- Decompose newFaces filter by parent in complex s
    have hdisj_parents :
        Set.PairwiseDisjoint (↑(complex378F v0 lbl s) : Set (Finset V))
          (fun parent =>
            (parent.powerset.image (fun face => insert (lbl (s + 1) parent) face)).filter
              (fun p => f ⊆ p ∧ p.card = f.card + (k + 1))) := by
      intro p1 hp1 p2 hp2 hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset] at hg1 hg2
      rcases hg1.1 with ⟨f1, _, rfl⟩
      rcases hg2.1 with ⟨f2, hf2p, heq⟩
      have hmem : lbl (s + 1) p1 ∈ insert (lbl (s + 1) p2) f2 := by
        rw [heq]; exact Finset.mem_insert_self _ _
      exact hne (mem_insert_lbl_parent_eq_378F v0 lbl hinj h0 s hp2 hf2p hmem)
    have hfilt_biUnion :
        (newFaces378F v0 lbl s).filter (fun p => f ⊆ p ∧ p.card = f.card + (k + 1)) =
          (complex378F v0 lbl s).biUnion (fun parent =>
            (parent.powerset.image (fun face => insert (lbl (s + 1) parent) face)).filter
              (fun p => f ⊆ p ∧ p.card = f.card + (k + 1))) := by
      ext p
      simp only [newFaces378F, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨a, ha, hp⟩, h1, h2⟩; exact ⟨a, ha, hp, h1, h2⟩
      · rintro ⟨a, ha, hp, h1, h2⟩; exact ⟨⟨a, ha, hp⟩, h1, h2⟩
    rw [hfilt_biUnion, Finset.card_biUnion hdisj_parents]
    -- Compute each parent's contribution
    have hparent_card : ∀ parent ∈ complex378F v0 lbl s,
        ((parent.powerset.image (fun face => insert (lbl (s + 1) parent) face)).filter
          (fun p => f ⊆ p ∧ p.card = f.card + (k + 1))).card =
          if f ⊆ parent then Nat.choose (parent.card - f.card) k else 0 := by
      intro parent hparent
      split_ifs with hfp
      · rw [← card_sub_filter_choose f parent hfp k]
        apply Finset.card_bij (fun p _ => p.erase (lbl (s + 1) parent))
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset] at hp ⊢
          rcases hp with ⟨⟨face, hfacep, rfl⟩, hfs, hcard⟩
          have hnot : lbl (s + 1) parent ∉ face :=
            fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hparent (hfacep hm)
          rw [Finset.erase_insert hnot]
          refine ⟨hfacep, ?_, ?_⟩
          · intro x hx
            have hx' := hfs hx
            simp only [Finset.mem_insert] at hx'
            rcases hx' with rfl | hxface
            · exact False.elim (lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hf hx)
            · exact hxface
          · rw [Finset.card_insert_of_notMem hnot] at hcard
            omega
        · intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset] at ha hb
          rcases ha.1 with ⟨fa, hfa, rfl⟩
          rcases hb.1 with ⟨fb, hfb, rfl⟩
          have hna : lbl (s + 1) parent ∉ fa :=
            fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hparent (hfa hm)
          have hnb : lbl (s + 1) parent ∉ fb :=
            fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hparent (hfb hm)
          rw [Finset.erase_insert hna, Finset.erase_insert hnb] at hab
          rw [hab]
        · intro face hface
          simp only [Finset.mem_filter, Finset.mem_powerset] at hface
          have hnot : lbl (s + 1) parent ∉ face :=
            fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hparent (hface.1 hm)
          refine ⟨insert (lbl (s + 1) parent) face, ?_, Finset.erase_insert hnot⟩
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
          refine ⟨⟨face, hface.1, rfl⟩,
            Finset.Subset.trans hface.2.1 (Finset.subset_insert _ _), ?_⟩
          rw [Finset.card_insert_of_notMem hnot, hface.2.2]
          omega
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp ⟨hfs, _⟩
        simp only [Finset.mem_image, Finset.mem_powerset] at hp
        rcases hp with ⟨face, hfacep, rfl⟩
        apply hfp
        intro x hx
        have hx' := hfs hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hxface
        · exact False.elim (lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hf hx)
        · exact hfacep hxface
    rw [Finset.sum_congr rfl hparent_card, ← Finset.sum_filter]
    -- Partition parents containing f by j = parent.card - f.card
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := (complex378F v0 lbl s).filter (fun p => f ⊆ p))
      (t := Finset.range (N + 1))
      (g := fun p => p.card - f.card)
      (f := fun p => Nat.choose (p.card - f.card) k)
      (by
        intro p hp
        simp only [Finset.mem_filter] at hp
        have hpc := (card_le_succ_378F v0 lbl hinj h0 s hp.1).1
        exact Finset.mem_range.mpr (by omega))
    rw [← hfiber]
    apply Finset.sum_congr rfl
    intro j _
    have hconst :
        ∑ x ∈ ((complex378F v0 lbl s).filter (fun p => f ⊆ p)).filter
            (fun p => p.card - f.card = j), Nat.choose (x.card - f.card) k =
          (((complex378F v0 lbl s).filter (fun p => f ⊆ p)).filter
            (fun p => p.card - f.card = j)).card * Nat.choose j k := by
      rw [Finset.sum_congr rfl (fun x hx => by
        simp only [Finset.mem_filter] at hx
        rw [hx.2])]
      simp
    rw [hconst]
    congr 1
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, hfp⟩, hsub⟩
      have hle : f.card ≤ p.card := Finset.card_le_card hfp
      exact ⟨hp, hfp, by omega⟩
    · rintro ⟨hp, hfp, hcard⟩
      exact ⟨⟨hp, hfp⟩, by omega⟩

private lemma excessCount378F_iter {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0)
    (N b n : ℕ) (hbn : b ≤ n) (hnN : n ≤ N) {f : Finset V}
    (hf : f ∈ complex378F v0 lbl b) :
    excessCount378F v0 lbl n f =
      (stepT378F N)^[n - b] (excessCount378F v0 lbl b f) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hbn
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub : b + (m + 1) - b = (b + m - b) + 1 := by omega
    rw [hsub, Function.iterate_succ_apply']
    funext k
    have hfm : f ∈ complex378F v0 lbl (b + m) :=
      complex378F_mono v0 lbl (Nat.le_add_right b m) hf
    rw [← Nat.add_assoc, excessCount378F_step v0 lbl hinj h0 N (b + m) (by omega) hfm k,
      ih (by omega) (by omega)]

private lemma excessCount378F_birth_zero {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V) :
    excessCount378F v0 lbl 0 {v0} = vec378F 0 := by
  funext k
  unfold excessCount378F vec378F
  cases k with
  | zero => simp [complex378F, Finset.filter_singleton]
  | succ k => simp [complex378F]

private lemma excessCount378F_birth_succ {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0)
    (s : ℕ) {parent face : Finset V}
    (hp : parent ∈ complex378F v0 lbl s) (hfp : face ⊆ parent) :
    excessCount378F v0 lbl (s + 1) (insert (lbl (s + 1) parent) face) =
      vec378F (parent.card - face.card) := by
  funext k
  unfold excessCount378F vec378F
  set f := insert (lbl (s + 1) parent) face
  have hnot : lbl (s + 1) parent ∉ face :=
    fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hp (hfp hm)
  have hfcard : f.card = face.card + 1 := Finset.card_insert_of_notMem hnot
  rw [← card_sub_filter_choose face parent hfp k]
  apply Finset.card_bij (fun p _ => p.erase (lbl (s + 1) parent))
  · intro p hp_mem
    simp only [Finset.mem_filter] at hp_mem
    rcases hp_mem with ⟨hp_comp, hfsub, hcard⟩
    rw [complex378F_succ, Finset.mem_union] at hp_comp
    rcases hp_comp with hp_old | hp_new
    · exact False.elim (lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hp_old
        (hfsub (Finset.mem_insert_self _ _)))
    · simp only [newFaces378F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset] at hp_new
      rcases hp_new with ⟨p2, hp2, face2, hf2p, rfl⟩
      have hp_eq : parent = p2 :=
        mem_insert_lbl_parent_eq_378F v0 lbl hinj h0 s hp2 hf2p
          (hfsub (Finset.mem_insert_self _ _))
      subst hp_eq
      have hnot2 : lbl (s + 1) parent ∉ face2 :=
        fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hp (hf2p hm)
      rw [Finset.erase_insert hnot2]
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨hf2p, ?_, ?_⟩
      · intro x hx
        have hx' := hfsub (Finset.mem_insert_of_mem hx)
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx2
        · exact False.elim (hnot hx)
        · exact hx2
      · rw [Finset.card_insert_of_notMem hnot2, hfcard] at hcard
        omega
  · intro a ha b hb hab
    simp only [Finset.mem_filter] at ha hb
    have hma : lbl (s + 1) parent ∈ a := ha.2.1 (Finset.mem_insert_self _ _)
    have hmb : lbl (s + 1) parent ∈ b := hb.2.1 (Finset.mem_insert_self _ _)
    calc a = insert (lbl (s + 1) parent) (a.erase (lbl (s + 1) parent)) :=
          (Finset.insert_erase hma).symm
      _ = insert (lbl (s + 1) parent) (b.erase (lbl (s + 1) parent)) := by rw [hab]
      _ = b := Finset.insert_erase hmb
  · intro face2 hface2
    simp only [Finset.mem_filter, Finset.mem_powerset] at hface2
    have hnot2 : lbl (s + 1) parent ∉ face2 :=
      fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hp (hface2.1 hm)
    refine ⟨insert (lbl (s + 1) parent) face2, ?_, Finset.erase_insert hnot2⟩
    simp only [Finset.mem_filter]
    refine ⟨?_, ?_, ?_⟩
    · rw [complex378F_succ, Finset.mem_union]
      right
      simp only [newFaces378F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
      exact ⟨parent, hp, face2, hface2.1, rfl⟩
    · exact Finset.insert_subset_insert _ hface2.2.1
    · rw [Finset.card_insert_of_notMem hnot2, hfcard, hface2.2.2]
      omega

private lemma birth_decomp_378F {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V) (n : ℕ) {f : Finset V} (hf : f ∈ complex378F v0 lbl n) :
    f = {v0} ∨
      ∃ s < n, ∃ parent ∈ complex378F v0 lbl s, ∃ face ⊆ parent,
        f = insert (lbl (s + 1) parent) face := by
  induction n with
  | zero =>
    simp only [complex378F, Finset.mem_singleton] at hf
    exact Or.inl hf
  | succ n ih =>
    rw [complex378F_succ, Finset.mem_union] at hf
    rcases hf with hf | hnew
    · rcases ih hf with rfl | ⟨s, hsn, p, hp, face, hfp, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨s, Nat.lt_succ_of_lt hsn, p, hp, face, hfp, rfl⟩
    · simp only [newFaces378F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset] at hnew
      rcases hnew with ⟨p, hp, face, hfp, rfl⟩
      exact Or.inr ⟨n, Nat.lt_succ_self n, p, hp, face, hfp, rfl⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ v0 lbl hinj h0 d n hdn
  dsimp only
  rw [← complex378F_eq_rec v0 lbl n]
  set N := n + 1
  set complex := complex378F v0 lbl n
  set faces := complex.filter (fun face => face.card = d + 1)
  set upperDegree := fun face : Finset V =>
    (complex.filter (fun coface => face ⊆ coface ∧ coface.card = face.card + 1)).card
  set degreeValues := faces.image upperDegree
  have hud_eq : ∀ f : Finset V, upperDegree f = excessCount378F v0 lbl n f 1 := fun _ => rfl
  set largest : ℕ := (stepT378F N)^[n - d] (vec378F 0) 1
  set second : ℕ := (stepT378F N)^[n - d - 2] (vec378F 2) 1
  have hlargest_eq : largest = (stepT378F N)^[n - d - 1] (vec378F 1) 1 := by
    have hnd : n - d = (n - d - 1) + 1 := by omega
    change (stepT378F N)^[n - d] (vec378F 0) 1 = (stepT378F N)^[n - d - 1] (vec378F 1) 1
    conv_lhs => rw [hnd, Function.iterate_succ_apply, stepT378F_vec_zero]
  have hsec_lt_larg : second < largest := by
    rw [hlargest_eq]
    have hnd1 : n - d - 1 = (n - d - 2) + 1 := by omega
    rw [hnd1]
    exact iter_vec_step_strict N (n - d - 2) 1 (le_rfl) (by omega)
  -- The candidate set of faces achieving upperDegree = second
  set top1 := topFace378F v0 lbl (d + 1)
  have htop1_mem : top1 ∈ complex378F v0 lbl (d + 1) := topFace378F_mem v0 lbl (d + 1)
  have htop1_card : top1.card = d + 2 := topFace378F_card v0 lbl hinj h0 (d + 1)
  set S_second : Finset (Finset V) :=
    (top1.powersetCard d).image (fun face => insert (lbl (d + 2) top1) face)
  have hS_card : S_second.card = (d + 1) * (d + 2) / 2 := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, htop1_card]
      have hch : Nat.choose (d + 2) d = Nat.choose (d + 2) 2 := by
        rw [← Nat.choose_symm (by omega : d ≤ d + 2)]
        congr 1
        omega
      rw [hch, Nat.choose_two_right]
      have hm : (d + 2) * (d + 2 - 1) = (d + 1) * (d + 2) := by
        have : d + 2 - 1 = d + 1 := by omega
        rw [this, Nat.mul_comm]
      rw [hm]
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at ha hb
      have hna : lbl (d + 2) top1 ∉ a :=
        fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 (d + 1) top1 htop1_mem (ha.1 hm)
      have hnb : lbl (d + 2) top1 ∉ b :=
        fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 (d + 1) top1 htop1_mem (hb.1 hm)
      have := congrArg (fun s => s.erase (lbl (d + 2) top1)) hab
      simpa [Finset.erase_insert hna, Finset.erase_insert hnb] using this
  have hS_sub_faces : S_second ⊆ faces := by
    intro f hf
    simp only [S_second, Finset.mem_image, Finset.mem_powersetCard] at hf
    rcases hf with ⟨face, ⟨hfp, hfc⟩, rfl⟩
    simp only [faces, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · apply complex378F_mono v0 lbl hdn
      rw [complex378F_succ, Finset.mem_union]
      right
      simp only [newFaces378F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
      exact ⟨top1, htop1_mem, face, hfp, rfl⟩
    · have hnot : lbl (d + 2) top1 ∉ face :=
        fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 (d + 1) top1 htop1_mem (hfp hm)
      rw [Finset.card_insert_of_notMem hnot, hfc]
  have hS_ud : ∀ f ∈ S_second, upperDegree f = second := by
    intro f hf
    simp only [S_second, Finset.mem_image, Finset.mem_powersetCard] at hf
    rcases hf with ⟨face, ⟨hfp, hfc⟩, rfl⟩
    rw [hud_eq]
    have hmem : insert (lbl (d + 2) top1) face ∈ complex378F v0 lbl (d + 2) := by
      rw [complex378F_succ, Finset.mem_union]
      right
      simp only [newFaces378F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
      exact ⟨top1, htop1_mem, face, hfp, rfl⟩
    rw [excessCount378F_iter v0 lbl hinj h0 N (d + 2) n hdn (by omega) hmem,
      excessCount378F_birth_succ v0 lbl hinj h0 (d + 1) htop1_mem hfp]
    have hdiff : top1.card - face.card = 2 := by omega
    have hsub : n - (d + 2) = n - d - 2 := by omega
    rw [hdiff, hsub]
  -- Classification of every face in faces
  have hclassify : ∀ f ∈ faces,
      upperDegree f = largest ∨
      (upperDegree f = second ∧ f ∈ S_second) ∨
      upperDegree f < second := by
    intro f hf
    simp only [faces, Finset.mem_filter] at hf
    rcases hf with ⟨hf_comp, hf_card⟩
    rcases birth_decomp_378F v0 lbl n hf_comp with rfl | ⟨s, hsn, parent, hparent, face, hfp, rfl⟩
    · -- Born at step 0: f = {v0}, so d = 0
      have hd0 : d = 0 := by simp at hf_card; omega
      left
      rw [hud_eq, excessCount378F_iter v0 lbl hinj h0 N 0 n (Nat.zero_le n) (by omega)
        (by simp [complex378F]), excessCount378F_birth_zero]
      simp [largest, hd0]
    · -- Born at step b = s + 1
      have hnot : lbl (s + 1) parent ∉ face :=
        fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hparent (hfp hm)
      have hfc : face.card = d := by
        rw [Finset.card_insert_of_notMem hnot] at hf_card
        omega
      have hpc_le : parent.card ≤ s + 1 := (card_le_succ_378F v0 lbl hinj h0 s hparent).1
      have hfc_le : face.card ≤ parent.card := Finset.card_le_card hfp
      set r := parent.card - face.card
      have hr_le : r ≤ s + 1 - d := by omega
      have hsd : d ≤ s + 1 := by omega
      have hmem_s1 : insert (lbl (s + 1) parent) face ∈ complex378F v0 lbl (s + 1) := by
        rw [complex378F_succ, Finset.mem_union]
        right
        simp only [newFaces378F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
        exact ⟨parent, hparent, face, hfp, rfl⟩
      have hud_val : upperDegree (insert (lbl (s + 1) parent) face) =
          (stepT378F N)^[n - (s + 1)] (vec378F r) 1 := by
        rw [hud_eq, excessCount378F_iter v0 lbl hinj h0 N (s + 1) n (by omega) (by omega) hmem_s1,
          excessCount378F_birth_succ v0 lbl hinj h0 s hparent hfp]
      rw [hud_val]
      by_cases hb0 : s + 1 = d
      · have hr0 : r = 0 := by omega
        left
        rw [hb0, hr0]
      · by_cases hb1 : s + 1 = d + 1
        · by_cases hr1 : r = 1
          · left
            rw [hb1, hr1, hlargest_eq]
            have hsub : n - (d + 1) = n - d - 1 := by omega
            rw [hsub]
          · have hr0 : r = 0 := by omega
            right; right
            rw [hb1, hr0]
            have hsub : n - (d + 1) = (n - d - 2) + 1 := by omega
            rw [hsub, Function.iterate_succ_apply, stepT378F_vec_zero]
            exact iter_stepT378F_strict_one N (n - d - 2) (vec378F_mono (by omega)) (by simp [vec378F])
        · by_cases hb2 : s + 1 = d + 2
          · by_cases hr2 : r = 2
            · right; left
              have hs_eq : s = d + 1 := by omega
              subst hs_eq
              have hp_top : parent = top1 :=
                (card_le_succ_378F v0 lbl hinj h0 (d + 1) hparent).2 (by omega)
              subst hp_top
              refine ⟨?_, ?_⟩
              · have hsub : n - (d + 1 + 1) = n - d - 2 := by omega
                rw [hr2, hsub]
              · simp only [S_second, Finset.mem_image, Finset.mem_powersetCard]
                exact ⟨face, ⟨hfp, hfc⟩, rfl⟩
            · have hr1 : r ≤ 1 := by omega
              right; right
              have hsub : n - (s + 1) = n - d - 2 := by omega
              rw [hsub]
              exact iter_stepT378F_strict_one N (n - d - 2) (vec378F_mono (by omega))
                (by simp [vec378F]; omega)
          · -- s + 1 >= d + 3
            right; right
            have hle1 : (stepT378F N)^[n - (s + 1)] (vec378F r) 1 ≤
                (stepT378F N)^[n - (s + 1)] (vec378F (s + 1 - d)) 1 :=
              iter_stepT378F_mono N (n - (s + 1)) (vec378F_mono hr_le) 1
            have hlt2 : (stepT378F N)^[n - (s + 1)] (vec378F (s + 1 - d)) 1 <
                (stepT378F N)^[n - d - 2] (vec378F 2) 1 := by
              have hrew : s + 1 - d = 2 + ((n - d - 2) - (n - (s + 1))) := by omega
              rw [hrew]
              exact iter_vec_descent N (n - (s + 1)) (n - d - 2) 2 (by omega) (by omega) (by omega)
            exact lt_of_le_of_lt hle1 hlt2
  -- Show largest in degreeValues using topFace d
  have htopd_mem_faces : topFace378F v0 lbl d ∈ faces := by
    simp only [faces, Finset.mem_filter]
    exact ⟨complex378F_mono v0 lbl (by omega) (topFace378F_mem v0 lbl d),
      topFace378F_card v0 lbl hinj h0 d⟩
  have htopd_ud : upperDegree (topFace378F v0 lbl d) = largest := by
    cases d with
    | zero =>
      rw [hud_eq]
      simp only [topFace378F]
      rw [excessCount378F_iter v0 lbl hinj h0 N 0 n (Nat.zero_le n) (by omega)
        (by simp [complex378F]), excessCount378F_birth_zero]
    | succ d' =>
      rw [hud_eq]
      rw [excessCount378F_iter v0 lbl hinj h0 N (d' + 1) n (by omega) (by omega)
        (topFace378F_mem v0 lbl (d' + 1))]
      simp only [topFace378F]
      rw [excessCount378F_birth_succ v0 lbl hinj h0 d' (topFace378F_mem v0 lbl d')
        (Finset.Subset.refl _)]
      simp [largest]
  have hlarg_mem : largest ∈ degreeValues :=
    Finset.mem_image.mpr ⟨topFace378F v0 lbl d, htopd_mem_faces, htopd_ud⟩
  -- Show second in degreeValues since S_second is nonempty
  have hS_nonempty : S_second.Nonempty := by
    rw [← Finset.card_pos, hS_card]
    have : 2 ≤ (d + 1) * (d + 2) := by nlinarith
    omega
  have hsec_mem : second ∈ degreeValues := by
    rcases hS_nonempty with ⟨f0, hf0⟩
    exact Finset.mem_image.mpr ⟨f0, hS_sub_faces hf0, hS_ud f0 hf0⟩
  -- Assemble the final existential
  refine ⟨second, largest, hsec_mem, hlarg_mem, hsec_lt_larg, ?_, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨f, hf, rfl⟩
    rcases hclassify f hf with h1 | ⟨h2, _⟩ | h3
    · exact le_of_eq h1
    · exact le_of_lt (h2.symm ▸ hsec_lt_larg)
    · exact le_of_lt (lt_trans h3 hsec_lt_larg)
  · intro k hk hlt
    rcases Finset.mem_image.mp hk with ⟨f, hf, rfl⟩
    rcases hclassify f hf with h1 | ⟨h2, _⟩ | h3
    · exact False.elim (lt_irrefl _ (h1 ▸ hlt))
    · exact le_of_eq h2
    · exact le_of_lt h3
  · have hfilt_eq : faces.filter (fun face => upperDegree face = second) = S_second := by
      ext f
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hf, hud⟩
        rcases hclassify f hf with h1 | ⟨_, hmem⟩ | h3
        · exact False.elim (ne_of_lt hsec_lt_larg (hud.symm.trans h1))
        · exact hmem
        · exact False.elim (lt_irrefl _ (hud ▸ h3))
      · intro hf
        exact ⟨hS_sub_faces hf, hS_ud f hf⟩
    rw [hfilt_eq, hS_card]
