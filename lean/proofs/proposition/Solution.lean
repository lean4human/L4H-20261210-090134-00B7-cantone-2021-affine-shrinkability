import Target

universe u

private lemma convexGeom_ground {α : Type*} [DecidableEq α]
    {ground : Finset α} {closed : Finset α → Prop}
    (hcg : affineShrinkConvexGeometry ground closed) : closed ground := by
  have hstep : ∀ k : ℕ, ∀ A : Finset α, closed A → (ground \ A).card = k → closed ground := by
    intro k
    induction k with
    | zero =>
      intro A hA hk
      have hsub : A ⊆ ground := hcg.2.1 A hA
      have heq : A = ground := by
        apply Finset.Subset.antisymm hsub
        intro x hx
        by_contra hnx
        have hmem : x ∈ ground \ A := Finset.mem_sdiff.mpr ⟨hx, hnx⟩
        have hpos : 0 < (ground \ A).card := Finset.card_pos.mpr ⟨x, hmem⟩
        omega
      rwa [← heq]
    | succ k ih =>
      intro A hA hk
      have hne : A ≠ ground := by
        intro heq
        subst heq
        simp at hk
      obtain ⟨x, hxG, hnxA, hcl⟩ := hcg.2.2.2 A hA hne
      apply ih (insert x A) hcl
      have hsdiff : ground \ insert x A = (ground \ A).erase x := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      rw [hsdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hxG, hnxA⟩), hk]
      simp
  exact hstep (ground \ ∅).card ∅ hcg.1 rfl

private def convexClosed {E : Type u} [AddCommGroup E] [Module ℝ E] (Z A : Finset E) : Prop :=
  A ⊆ Z ∧ ∀ z ∈ Z, z ∈ convexHull ℝ (A : Set E) → z ∈ A

private noncomputable def convexCl {E : Type u} [AddCommGroup E] [Module ℝ E] (Z A : Finset E) : Finset E :=
  by classical exact Z.filter (fun z => z ∈ convexHull ℝ (A : Set E))

private lemma mem_convexCl {E : Type u} [AddCommGroup E] [Module ℝ E] {Z A : Finset E} {z : E} :
    z ∈ convexCl Z A ↔ z ∈ Z ∧ z ∈ convexHull ℝ (A : Set E) := by
  classical
  simp [convexCl]

private lemma subset_convexCl {E : Type u} [AddCommGroup E] [Module ℝ E] {Z A : Finset E} (hAZ : A ⊆ Z) : A ⊆ convexCl Z A := by
  intro x hx
  rw [mem_convexCl]
  exact ⟨hAZ hx, subset_convexHull ℝ (A : Set E) hx⟩

private lemma convexCl_subset {E : Type u} [AddCommGroup E] [Module ℝ E] {Z A : Finset E} : convexCl Z A ⊆ Z := by
  intro x hx
  exact (mem_convexCl.mp hx).1

private lemma convexCl_closed {E : Type u} [AddCommGroup E] [Module ℝ E] (Z A : Finset E) : convexClosed Z (convexCl Z A) := by
  refine ⟨convexCl_subset, ?_⟩
  intro z hz hmem
  rw [mem_convexCl]
  refine ⟨hz, ?_⟩
  have hsub : (convexCl Z A : Set E) ⊆ convexHull ℝ (A : Set E) := by
    intro x hx
    exact (mem_convexCl.mp hx).2
  exact convexHull_min hsub (convex_convexHull ℝ (A : Set E)) hmem

private lemma convexClosed_singleton {E : Type u} [AddCommGroup E] [Module ℝ E] {Z : Finset E} {x : E} (hx : x ∈ Z) :
    convexClosed Z {x} := by
  refine ⟨Finset.singleton_subset_iff.mpr hx, ?_⟩
  intro z _ hz
  simpa [convexHull_singleton] using hz

private lemma exists_minimalSupport {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {Z A : Finset E} {r : E}
    (hrZ : r ∈ Z) (hAZ : A ⊆ Z) (hrA : r ∉ A) (hmem : r ∈ convexHull ℝ (A : Set E)) :
    ∃ C ⊆ A, affineShrinkMinimalSupport Z r C := by
  have haux : ∀ k : ℕ, ∀ B : Finset E, B.card = k → B ⊆ A → r ∈ convexHull ℝ (B : Set E) →
      ∃ C ⊆ B, affineShrinkMinimalSupport Z r C := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro B hBk hBA hrB
      by_cases hmin : ∀ D : Finset E, D ⊆ B → D ≠ B → r ∉ convexHull ℝ (D : Set E)
      · refine ⟨B, Finset.Subset.rfl, hrZ, hBA.trans hAZ, ?_, hrB, hmin⟩
        exact fun h => hrA (hBA h)
      · push Not at hmin
        obtain ⟨D, hDB, hDne, hrD⟩ := hmin
        have hlt : D.card < k := by
          rw [← hBk]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hDB, hDne⟩)
        obtain ⟨C, hCD, hC⟩ := ih D.card hlt D rfl (hDB.trans hBA) hrD
        exact ⟨C, hCD.trans hDB, hC⟩
  exact haux A.card A rfl Finset.Subset.rfl hmem

private lemma exists_extreme_not_mem {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {Z A A' : Finset E}
    (hA : convexClosed Z A) (hA'Z : A' ⊆ Z) (hAA' : A ⊂ A') :
    ∃ w ∈ A', w ∉ A ∧ w ∉ convexHull ℝ ((A'.erase w : Finset E) : Set E) := by
  classical
  let P : Finset E → Prop := fun C => C ⊆ A' ∧ (A' : Set E) ⊆ convexHull ℝ (C : Set E)
  let cands := A'.powerset.filter P
  have hA'_in : A' ∈ cands := by
    simp only [cands, Finset.mem_filter, Finset.mem_powerset, P]
    exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, subset_convexHull ℝ (A' : Set E)⟩
  obtain ⟨C, hC_mem, hC_min⟩ := Finset.exists_min_image cands Finset.card ⟨A', hA'_in⟩
  simp only [cands, Finset.mem_filter, Finset.mem_powerset, P] at hC_mem
  obtain ⟨hCA', _, hA'subC⟩ := hC_mem
  have hC_not_sub : ¬ C ⊆ A := by
    intro hCA
    have h1 : (A' : Set E) ⊆ convexHull ℝ (A : Set E) :=
      hA'subC.trans (convexHull_mono (Finset.coe_subset.mpr hCA))
    have h2 : A' ⊆ A := fun x hx => hA.2 x (hA'Z hx) (h1 hx)
    exact (Finset.ssubset_iff_subset_ne.mp hAA').2
      (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hAA').1 h2)
  obtain ⟨w, hwC, hwnA⟩ := Finset.not_subset.mp hC_not_sub
  refine ⟨w, hCA' hwC, hwnA, ?_⟩
  intro hw_hull
  rw [Finset.convexHull_eq] at hw_hull
  obtain ⟨α, hα0, hα1, hαsum⟩ := hw_hull
  have hβ_exists : ∀ x ∈ A'.erase w,
      ∃ β : E → ℝ, (∀ c ∈ C, 0 ≤ β c) ∧ (∑ c ∈ C, β c = 1) ∧ C.centerMass β id = x := by
    intro x hx
    have hxH : x ∈ convexHull ℝ (C : Set E) := hA'subC (Finset.mem_of_mem_erase hx)
    rw [Finset.convexHull_eq] at hxH
    exact hxH
  choose β hβ0 hβ1 hβsum using hβ_exists
  have hβw_lt : ∀ x (hx : x ∈ A'.erase w), β x hx w < 1 := by
    intro x hx
    have hle : β x hx w ≤ 1 := by
      have h1 : β x hx w ≤ ∑ c ∈ C, β x hx c :=
        Finset.single_le_sum (fun c hc => hβ0 x hx c hc) hwC
      linarith [hβ1 x hx]
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hzero : ∀ c ∈ C.erase w, β x hx c = 0 := by
        have hsum_er : ∑ c ∈ C.erase w, β x hx c = 0 := by
          have hadd := Finset.add_sum_erase C (β x hx) hwC
          linarith [hβ1 x hx]
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun c hc => hβ0 x hx c (Finset.mem_of_mem_erase hc))).mp hsum_er
      have hx_eq_w : x = w := by
        have hcm : ∑ c ∈ C, β x hx c • c = x := by
          simpa [id] using (Finset.centerMass_eq_of_sum_1 C id (hβ1 x hx)).symm.trans (hβsum x hx)
        rw [← Finset.add_sum_erase C (fun c => β x hx c • c) hwC] at hcm
        have hrest : ∑ c ∈ C.erase w, β x hx c • c = 0 :=
          Finset.sum_eq_zero (fun c hc => by rw [hzero c hc, zero_smul])
        rw [hrest, add_zero, heq, one_smul] at hcm
        exact hcm.symm
      exact (Finset.ne_of_mem_erase hx) hx_eq_w
  let β' : E → E → ℝ := fun x c => if hx : x ∈ A'.erase w then β x hx c else 0
  have hβ'_eq : ∀ x (hx : x ∈ A'.erase w) c, β' x c = β x hx c := by
    intro x hx c
    dsimp only [β']
    split_ifs
    rfl
  let t : ℝ := ∑ x ∈ A'.erase w, α x * β' x w
  have ht_lt : t < 1 := by
    have hpos_ex : ∃ x ∈ A'.erase w, 0 < α x := by
      by_contra hall
      push Not at hall
      have h0 : ∑ x ∈ A'.erase w, α x = 0 :=
        Finset.sum_eq_zero (fun x hx => le_antisymm (hall x hx) (hα0 x hx))
      linarith
    obtain ⟨x₀, hx₀, hαx₀⟩ := hpos_ex
    have hlt : ∑ x ∈ A'.erase w, α x * β' x w < ∑ x ∈ A'.erase w, α x * 1 := by
      apply Finset.sum_lt_sum
      · intro x hx
        have h1 : β' x w ≤ 1 := by
          rw [hβ'_eq x hx w]
          exact le_of_lt (hβw_lt x hx)
        exact mul_le_mul_of_nonneg_left h1 (hα0 x hx)
      · refine ⟨x₀, hx₀, ?_⟩
        rw [hβ'_eq x₀ hx₀ w]
        exact mul_lt_mul_of_pos_left (hβw_lt x₀ hx₀) hαx₀
    simpa [t, hα1] using hlt
  have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt
  let γ : E → ℝ := fun c => (∑ x ∈ A'.erase w, α x * β' x c) / (1 - t)
  have hγ0 : ∀ c ∈ C.erase w, 0 ≤ γ c := by
    intro c hc
    apply div_nonneg _ (le_of_lt h1mt)
    apply Finset.sum_nonneg
    intro x hx
    rw [hβ'_eq x hx c]
    exact mul_nonneg (hα0 x hx) (hβ0 x hx c (Finset.mem_of_mem_erase hc))
  have hγ1 : ∑ c ∈ C.erase w, γ c = 1 := by
    simp only [γ, ← Finset.sum_div]
    rw [div_eq_one_iff_eq (ne_of_gt h1mt)]
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ A'.erase w, ∑ c ∈ C.erase w, α x * β' x c = α x * (1 - β' x w) := by
      intro x hx
      rw [← Finset.mul_sum]
      congr 1
      have hadd := Finset.add_sum_erase C (β' x) hwC
      have hsum1 : ∑ c ∈ C, β' x c = 1 := by
        have hcongr : ∑ c ∈ C, β' x c = ∑ c ∈ C, β x hx c :=
          Finset.sum_congr rfl (fun c _ => hβ'_eq x hx c)
        rw [hcongr]
        exact hβ1 x hx
      linarith
    rw [Finset.sum_congr rfl hinner]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hα1, t]
  have hγsum : (C.erase w).centerMass γ id = w := by
    rw [Finset.centerMass_eq_of_sum_1 (C.erase w) id hγ1]
    have hαsum' : ∑ x ∈ A'.erase w, α x • x = w := by
      simpa [id] using (Finset.centerMass_eq_of_sum_1 (A'.erase w) id hα1).symm.trans hαsum
    have hcomb : w = t • w + ∑ c ∈ C.erase w, (∑ x ∈ A'.erase w, α x * β' x c) • c := by
      have hrep : ∀ x ∈ A'.erase w, α x • x =
          (α x * β' x w) • w + ∑ c ∈ C.erase w, (α x * β' x c) • c := by
        intro x hx
        have hcm : ∑ c ∈ C, β x hx c • c = x := by
          simpa [id] using (Finset.centerMass_eq_of_sum_1 C id (hβ1 x hx)).symm.trans (hβsum x hx)
        have hsplit : x = β x hx w • w + ∑ c ∈ C.erase w, β x hx c • c := by
          calc x = ∑ c ∈ C, β x hx c • c := hcm.symm
            _ = β x hx w • w + ∑ c ∈ C.erase w, β x hx c • c :=
                (Finset.add_sum_erase C (fun c => β x hx c • c) hwC).symm
        calc α x • x = α x • (β x hx w • w + ∑ c ∈ C.erase w, β x hx c • c) :=
              congrArg (α x • ·) hsplit
          _ = (α x * β x hx w) • w + ∑ c ∈ C.erase w, (α x * β x hx c) • c := by
              rw [smul_add, Finset.smul_sum, smul_smul]
              congr 1
              apply Finset.sum_congr rfl
              intro c _
              rw [smul_smul]
          _ = (α x * β' x w) • w + ∑ c ∈ C.erase w, (α x * β' x c) • c := by
              rw [hβ'_eq x hx w]
              congr 1
              apply Finset.sum_congr rfl
              intro c _
              rw [hβ'_eq x hx c]
      calc w = ∑ x ∈ A'.erase w, α x • x := hαsum'.symm
        _ = ∑ x ∈ A'.erase w, ((α x * β' x w) • w + ∑ c ∈ C.erase w, (α x * β' x c) • c) :=
            Finset.sum_congr rfl hrep
        _ = (∑ x ∈ A'.erase w, (α x * β' x w) • w) +
            ∑ x ∈ A'.erase w, ∑ c ∈ C.erase w, (α x * β' x c) • c := Finset.sum_add_distrib
        _ = t • w + ∑ c ∈ C.erase w, (∑ x ∈ A'.erase w, α x * β' x c) • c := by
            rw [← Finset.sum_smul, Finset.sum_comm]
            congr 1
            apply Finset.sum_congr rfl
            intro c _
            rw [← Finset.sum_smul]
    have hsub_eq : (1 - t) • w = ∑ c ∈ C.erase w, (∑ x ∈ A'.erase w, α x * β' x c) • c := by
      rw [sub_smul, one_smul]
      exact (eq_sub_of_add_eq' hcomb.symm).symm
    have hinv : (1 - t)⁻¹ • ((1 - t) • w) = w := by
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt h1mt), one_smul]
    have hgoal : ∑ c ∈ C.erase w, γ c • c = w := by
      calc ∑ c ∈ C.erase w, γ c • c
          = ∑ c ∈ C.erase w, (1 - t)⁻¹ • ((∑ x ∈ A'.erase w, α x * β' x c) • c) := by
            apply Finset.sum_congr rfl
            intro c _
            simp only [γ, div_eq_inv_mul, smul_smul]
        _ = (1 - t)⁻¹ • ∑ c ∈ C.erase w, (∑ x ∈ A'.erase w, α x * β' x c) • c := by
            rw [← Finset.smul_sum]
        _ = (1 - t)⁻¹ • ((1 - t) • w) := by rw [← hsub_eq]
        _ = w := hinv
    simpa [id] using hgoal
  have hw_er : w ∈ convexHull ℝ ((C.erase w : Finset E) : Set E) := by
    rw [Finset.convexHull_eq]
    exact ⟨γ, hγ0, hγ1, hγsum⟩
  have hC_sub_hull : (C : Set E) ⊆ convexHull ℝ ((C.erase w : Finset E) : Set E) := by
    intro c hc
    by_cases hcw : c = w
    · rwa [hcw]
    · exact subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hcw, hc⟩)
  have hA'_sub_er : (A' : Set E) ⊆ convexHull ℝ ((C.erase w : Finset E) : Set E) :=
    hA'subC.trans (convexHull_min hC_sub_hull (convex_convexHull ℝ _))
  have her_in : C.erase w ∈ cands := by
    simp only [cands, Finset.mem_filter, Finset.mem_powerset, P]
    exact ⟨(Finset.erase_subset w C).trans hCA', (Finset.erase_subset w C).trans hCA', hA'_sub_er⟩
  have hle := hC_min (C.erase w) her_in
  have hlt := Finset.card_erase_lt_of_mem hwC
  omega

private lemma convexClosed_convexGeometry {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E] (Z : Finset E) :
    affineShrinkConvexGeometry Z (convexClosed Z) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨Finset.empty_subset Z, ?_⟩
    intro z _ hz
    simp at hz
  · intro A hA
    exact hA.1
  · intro A B hA hB
    refine ⟨Finset.inter_subset_left.trans hA.1, ?_⟩
    intro z hz hmem
    rw [Finset.mem_inter]
    exact ⟨hA.2 z hz (convexHull_mono (by simp) hmem),
           hB.2 z hz (convexHull_mono (by simp) hmem)⟩
  · intro A hA hAne
    let cands := Z.powerset.filter (fun B => convexClosed Z B ∧ A ⊂ B)
    have hZ_in : Z ∈ cands := by
      simp only [cands, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.Subset.rfl, ⟨Finset.Subset.rfl, fun z hz _ => hz⟩, ?_⟩
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hA.1, hAne⟩
    obtain ⟨A', hA'_mem, hA'_min⟩ := Finset.exists_min_image cands Finset.card ⟨Z, hZ_in⟩
    simp only [cands, Finset.mem_filter, Finset.mem_powerset] at hA'_mem
    obtain ⟨hA'Z, hA'cl, hAA'⟩ := hA'_mem
    obtain ⟨w, hwA', hwnA, hwnhull⟩ := exists_extreme_not_mem hA hA'Z hAA'
    have her_cl : convexClosed Z (A'.erase w) := by
      refine ⟨(Finset.erase_subset w A').trans hA'Z, ?_⟩
      intro z hz hmem
      have hzA' : z ∈ A' := hA'cl.2 z hz (convexHull_mono (by simp) hmem)
      exact Finset.mem_erase.mpr ⟨fun hzw => hwnhull (hzw ▸ hmem), hzA'⟩
    have hA_sub_er : A ⊆ A'.erase w := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxw => hwnA (hxw ▸ hx), (Finset.ssubset_iff_subset_ne.mp hAA').1 hx⟩
    have hA_eq_er : A = A'.erase w := by
      by_contra hne
      have her_in : A'.erase w ∈ cands := by
        simp only [cands, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨her_cl.1, her_cl, Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub_er, hne⟩⟩
      have hle := hA'_min (A'.erase w) her_in
      have hlt := Finset.card_erase_lt_of_mem hwA'
      omega
    have hA'_eq : insert w A = A' := by
      rw [hA_eq_er, Finset.insert_erase hwA']
    exact ⟨w, hA'Z hwA', hwnA, hA'_eq.symm ▸ hA'cl⟩

private lemma convexHull_exchange {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {C : Finset E} {r s : E}
    (hr : r ∈ convexHull ℝ (C : Set E)) (hs : s ∈ convexHull ℝ (C : Set E))
    (hne : r ≠ s) (hsC : s ∉ C)
    (hmin : ∀ D : Finset E, D ⊆ C → D ≠ C → r ∉ convexHull ℝ (D : Set E)) :
    ∃ v ∈ C, r ∈ convexHull ℝ ((insert s (C.erase v) : Finset E) : Set E) := by
  classical
  rw [Finset.convexHull_eq] at hr hs
  obtain ⟨α, hα0, hα1, hαsum⟩ := hr
  obtain ⟨β, hβ0, hβ1, hβsum⟩ := hs
  have hαsum' : ∑ c ∈ C, α c • c = r := by
    simpa [id] using (Finset.centerMass_eq_of_sum_1 C id hα1).symm.trans hαsum
  have hβsum' : ∑ c ∈ C, β c • c = s := by
    simpa [id] using (Finset.centerMass_eq_of_sum_1 C id hβ1).symm.trans hβsum
  have hα_pos : ∀ c ∈ C, 0 < α c := by
    intro c hc
    rcases lt_or_eq_of_le (hα0 c hc) with hlt | heq
    · exact hlt
    · exfalso
      have hsum1 : ∑ x ∈ C.erase c, α x = 1 := by
        have hadd := Finset.add_sum_erase C α hc
        linarith
      have hmem_er : r ∈ convexHull ℝ ((C.erase c : Finset E) : Set E) := by
        rw [Finset.convexHull_eq]
        refine ⟨α, fun x hx => hα0 x (Finset.mem_of_mem_erase hx), hsum1, ?_⟩
        rw [Finset.centerMass_eq_of_sum_1 (C.erase c) id hsum1]
        have hadd := Finset.add_sum_erase C (fun x => α x • x) hc
        rw [← heq, zero_smul, zero_add] at hadd
        simpa [id] using hadd.trans hαsum'
      exact hmin (C.erase c) (Finset.erase_subset c C) (Finset.erase_ne_self.mpr hc) hmem_er
  let Spos := C.filter (fun c => 0 < β c)
  have hSpos_ne : Spos.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : ∑ c ∈ C, β c = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      have hnot : c ∉ Spos := by simp [hempty]
      simp only [Spos, Finset.mem_filter, not_and, not_lt] at hnot
      exact le_antisymm (hnot hc) (hβ0 c hc)
    linarith
  obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image Spos (fun c => α c / β c) hSpos_ne
  simp only [Spos, Finset.mem_filter] at hvS
  obtain ⟨hvC, hβv⟩ := hvS
  let t : ℝ := α v / β v
  have ht_pos : 0 < t := div_pos (hα_pos v hvC) hβv
  have hs_nmem : s ∉ C.erase v := fun h => hsC (Finset.mem_of_mem_erase h)
  let γ : E → ℝ := fun x => if x = s then t else α x - t * β x
  have hγ0 : ∀ x ∈ insert s (C.erase v), 0 ≤ γ x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_er
    · simp [γ, le_of_lt ht_pos]
    · have hxs : x ≠ s := fun h => hs_nmem (h ▸ hx_er)
      simp only [γ, ite_eq_right_iff.mpr (fun h => absurd h hxs)]
      have hxC : x ∈ C := Finset.mem_of_mem_erase hx_er
      by_cases hβx : 0 < β x
      · have hxS : x ∈ Spos := Finset.mem_filter.mpr ⟨hxC, hβx⟩
        have hle : t ≤ α x / β x := hvmin x hxS
        have hmul : t * β x ≤ α x := (le_div_iff₀ hβx).mp hle
        linarith
      · push Not at hβx
        have hβx0 : β x = 0 := le_antisymm hβx (hβ0 x hxC)
        rw [hβx0, mul_zero, sub_zero]
        exact hα0 x hxC
  have htβv : t * β v = α v := div_mul_cancel₀ (α v) (ne_of_gt hβv)
  have hγ1 : ∑ x ∈ insert s (C.erase v), γ x = 1 := by
    rw [Finset.sum_insert hs_nmem]
    have hγs : γ s = t := by simp [γ]
    rw [hγs]
    have hcongr : ∑ x ∈ C.erase v, γ x = ∑ x ∈ C.erase v, (α x - t * β x) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxs : x ≠ s := fun h => hs_nmem (h ▸ hx)
      simp [γ, hxs]
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hα_er : ∑ x ∈ C.erase v, α x = 1 - α v := by
      have hadd := Finset.add_sum_erase C α hvC
      linarith
    have hβ_er : ∑ x ∈ C.erase v, β x = 1 - β v := by
      have hadd := Finset.add_sum_erase C β hvC
      linarith
    rw [hα_er, hβ_er]
    linarith
  have hγsum : (insert s (C.erase v)).centerMass γ id = r := by
    rw [Finset.centerMass_eq_of_sum_1 (insert s (C.erase v)) id hγ1]
    have hgoal : ∑ x ∈ insert s (C.erase v), γ x • x = r := by
      rw [Finset.sum_insert hs_nmem]
      have hγs : γ s = t := by simp [γ]
      rw [hγs]
      have hcongr : ∑ x ∈ C.erase v, γ x • x = ∑ x ∈ C.erase v, (α x - t * β x) • x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxs : x ≠ s := fun h => hs_nmem (h ▸ hx)
        simp [γ, hxs]
      rw [hcongr]
      have hsplit_sub : ∑ x ∈ C.erase v, (α x - t * β x) • x =
          (∑ x ∈ C.erase v, α x • x) - t • (∑ x ∈ C.erase v, β x • x) := by
        simp only [sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
      rw [hsplit_sub]
      have hα_er : ∑ x ∈ C.erase v, α x • x = r - α v • v := by
        have hadd := Finset.add_sum_erase C (fun x => α x • x) hvC
        rw [hαsum'] at hadd
        exact eq_sub_of_add_eq' hadd
      have hβ_er : ∑ x ∈ C.erase v, β x • x = s - β v • v := by
        have hadd := Finset.add_sum_erase C (fun x => β x • x) hvC
        rw [hβsum'] at hadd
        exact eq_sub_of_add_eq' hadd
      rw [hα_er, hβ_er, smul_sub, smul_smul, htβv]
      abel
    simpa [id] using hgoal
  refine ⟨v, hvC, ?_⟩
  rw [Finset.convexHull_eq]
  exact ⟨γ, hγ0, hγ1, hγsum⟩

private lemma not_mem_convexHull_swap {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {D : Finset E} {r s : E}
    (hrD : r ∉ convexHull ℝ (D : Set E))
    (hrs : r ∈ convexHull ℝ ((insert s D : Finset E) : Set E))
    (hne : r ≠ s) (hr_nmem : r ∉ D) (hs_nmem : s ∉ D) :
    s ∉ convexHull ℝ ((insert r D : Finset E) : Set E) := by
  intro hsr
  rw [Finset.convexHull_eq] at hrs hsr
  obtain ⟨α, hα0, hα1, hαsum⟩ := hrs
  obtain ⟨β, hβ0, hβ1, hβsum⟩ := hsr
  have hαsum' : α s • s + ∑ d ∈ D, α d • d = r := by
    have h1 : ∑ x ∈ insert s D, α x • x = r := by
      simpa [id] using (Finset.centerMass_eq_of_sum_1 (insert s D) id hα1).symm.trans hαsum
    rwa [Finset.sum_insert hs_nmem] at h1
  have hβsum' : β r • r + ∑ d ∈ D, β d • d = s := by
    have h1 : ∑ x ∈ insert r D, β x • x = s := by
      simpa [id] using (Finset.centerMass_eq_of_sum_1 (insert r D) id hβ1).symm.trans hβsum
    rwa [Finset.sum_insert hr_nmem] at h1
  have hα1' : α s + ∑ d ∈ D, α d = 1 := by rwa [Finset.sum_insert hs_nmem] at hα1
  have hβ1' : β r + ∑ d ∈ D, β d = 1 := by rwa [Finset.sum_insert hr_nmem] at hβ1
  have hαs0 : 0 ≤ α s := hα0 s (Finset.mem_insert_self s D)
  have hβr0 : 0 ≤ β r := hβ0 r (Finset.mem_insert_self r D)
  have hαs1 : α s ≤ 1 := by
    have hsum0 : 0 ≤ ∑ d ∈ D, α d :=
      Finset.sum_nonneg (fun d hd => hα0 d (Finset.mem_insert_of_mem hd))
    linarith
  have hβr1 : β r ≤ 1 := by
    have hsum0 : 0 ≤ ∑ d ∈ D, β d :=
      Finset.sum_nonneg (fun d hd => hβ0 d (Finset.mem_insert_of_mem hd))
    linarith
  have hprod_lt : α s * β r < 1 := by
    have hle : α s * β r ≤ 1 := by nlinarith
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hαs_eq : α s = 1 := by nlinarith
      have hsum_zero : ∑ d ∈ D, α d = 0 := by linarith
      have hall0 : ∀ d ∈ D, α d = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun d hd => hα0 d (Finset.mem_insert_of_mem hd))).mp hsum_zero
      have hrest : ∑ d ∈ D, α d • d = 0 :=
        Finset.sum_eq_zero (fun d hd => by rw [hall0 d hd, zero_smul])
      rw [hrest, add_zero, hαs_eq, one_smul] at hαsum'
      exact hne hαsum'.symm
  have hden : 0 < 1 - α s * β r := sub_pos.mpr hprod_lt
  let γ : E → ℝ := fun d => (α s * β d + α d) / (1 - α s * β r)
  have hγ0 : ∀ d ∈ D, 0 ≤ γ d := by
    intro d hd
    apply div_nonneg _ (le_of_lt hden)
    have h1 := hβ0 d (Finset.mem_insert_of_mem hd)
    have h2 := hα0 d (Finset.mem_insert_of_mem hd)
    nlinarith
  have hγ1 : ∑ d ∈ D, γ d = 1 := by
    simp only [γ, ← Finset.sum_div]
    rw [div_eq_one_iff_eq (ne_of_gt hden)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hDβ : ∑ d ∈ D, β d = 1 - β r := by linarith
    have hDα : ∑ d ∈ D, α d = 1 - α s := by linarith
    rw [hDβ, hDα]
    ring
  have hγsum : D.centerMass γ id = r := by
    rw [Finset.centerMass_eq_of_sum_1 D id hγ1]
    have hcomb : (1 - α s * β r) • r = ∑ d ∈ D, (α s * β d + α d) • d := by
      have hsub : r = (α s * β r) • r + ∑ d ∈ D, (α s * β d + α d) • d := by
        calc r = α s • s + ∑ d ∈ D, α d • d := hαsum'.symm
          _ = α s • (β r • r + ∑ d ∈ D, β d • d) + ∑ d ∈ D, α d • d := by rw [← hβsum']
          _ = (α s * β r) • r + (∑ d ∈ D, (α s * β d) • d + ∑ d ∈ D, α d • d) := by
              rw [smul_add, smul_smul, Finset.smul_sum, add_assoc]
              congr 2
              apply Finset.sum_congr rfl
              intro d _
              rw [smul_smul]
          _ = (α s * β r) • r + ∑ d ∈ D, (α s * β d + α d) • d := by
              rw [← Finset.sum_add_distrib]
              congr 1
              apply Finset.sum_congr rfl
              intro d _
              rw [add_smul]
      rw [sub_smul, one_smul]
      exact (eq_sub_of_add_eq' hsub.symm).symm
    have hgoal : ∑ d ∈ D, γ d • d = r := by
      calc ∑ d ∈ D, γ d • d
          = ∑ d ∈ D, (1 - α s * β r)⁻¹ • ((α s * β d + α d) • d) := by
            apply Finset.sum_congr rfl
            intro d _
            simp only [γ, div_eq_inv_mul, smul_smul]
        _ = (1 - α s * β r)⁻¹ • ∑ d ∈ D, (α s * β d + α d) • d := by rw [← Finset.smul_sum]
        _ = (1 - α s * β r)⁻¹ • ((1 - α s * β r) • r) := by rw [← hcomb]
        _ = r := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hden), one_smul]
    simpa [id] using hgoal
  apply hrD
  rw [Finset.convexHull_eq]
  exact ⟨γ, hγ0, hγ1, hγsum⟩


theorem wishpool_solution : wishpool_target_prop := by
  intro E _ _ _ Z S _hZ hSZ
  constructor
  · -- Direction (→): affineShrinkable Z S → RHS
    rintro ⟨hS1, n, project, base, fibres, hn1, hbase_cg, hfib_ne, hfib_cg, ⟨b0, hb0⟩, hiff⟩
    have hproj_S : ∀ x ∈ S, project x = b0 := by
      intro x hx
      rw [← hb0] at hx
      exact (Finset.mem_filter.mp hx).2
    have hmem_S_of_proj : ∀ x ∈ Z, project x = b0 → x ∈ S := by
      intro x hxZ hpx
      rw [← hb0]
      exact Finset.mem_filter.mpr ⟨hxZ, hpx⟩
    have hclosed_iff : ∀ A : Finset E, A ⊆ Z →
        (convexClosed Z A ↔ affineShrinkResolutionClosed Z A project base fibres) := by
      intro A hAZ
      exact ⟨fun h => (hiff A hAZ).mp h.2, fun h => ⟨hAZ, (hiff A hAZ).mpr h⟩⟩
    have hSZlt : S.card < Z.card := by
      have hex_b : ∃ b1 : Fin n, b1 ≠ b0 := by
        by_cases h0 : (⟨0, by omega⟩ : Fin n) = b0
        · exact ⟨⟨1, hn1⟩, fun h => by
            have := congrArg Fin.val (h.trans h0.symm)
            simp at this⟩
        · exact ⟨⟨0, by omega⟩, h0⟩
      obtain ⟨b1, hb1⟩ := hex_b
      obtain ⟨z1, hz1⟩ := hfib_ne b1
      simp only [affineShrinkFibre, Finset.mem_filter] at hz1
      have hz1_nS : z1 ∉ S := fun h => hb1 (hz1.2.symm.trans (hproj_S z1 h))
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hSZ, fun heq => hz1_nS (heq ▸ hz1.1)⟩)
    have hswap_S : ∀ A F : Finset E, convexClosed Z A →
        (A ∩ S).Nonempty → ¬ S ⊆ A → F.Nonempty → F ⊆ S → fibres b0 F →
        convexClosed Z ((A \ S) ∪ F) := by
      intro A F hAcl hAS_ne hSnA hF_ne hFS hF_fib
      have hresA := (hclosed_iff A hAcl.1).mp hAcl
      have hsub_new : (A \ S) ∪ F ⊆ Z :=
        Finset.union_subset (Finset.sdiff_subset.trans hAcl.1) (hFS.trans hSZ)
      have hproj_eq : ((A \ S) ∪ F).image project = A.image project := by
        ext b
        simp only [Finset.mem_image, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨x, (⟨hxA, _⟩ | hxF), rfl⟩
          · exact ⟨x, hxA, rfl⟩
          · obtain ⟨a, ha⟩ := hAS_ne
            rw [Finset.mem_inter] at ha
            exact ⟨a, ha.1, (hproj_S a ha.2).trans (hproj_S x (hFS hxF)).symm⟩
        · rintro ⟨x, hxA, rfl⟩
          by_cases hxS : x ∈ S
          · obtain ⟨f, hfF⟩ := hF_ne
            exact ⟨f, Or.inr hfF, (hproj_S f (hFS hfF)).trans (hproj_S x hxS).symm⟩
          · exact ⟨x, Or.inl ⟨hxA, hxS⟩, rfl⟩
      have hb0_not_cl : ¬ (∀ B, base B → (A.image project).erase b0 ⊆ B → b0 ∈ B) := by
        intro hcl
        obtain ⟨a, ha⟩ := hAS_ne
        rw [Finset.mem_inter] at ha
        have hb0_in : b0 ∈ A.image project :=
          Finset.mem_image.mpr ⟨a, ha.1, hproj_S a ha.2⟩
        have hsub_S := hresA.2.2 b0 hb0_in hcl
        exact hSnA (hb0 ▸ hsub_S)
      rw [hclosed_iff _ hsub_new]
      refine ⟨?_, ?_, ?_⟩
      · rw [hproj_eq]
        exact hresA.1
      · intro b hb
        rw [hproj_eq] at hb
        by_cases hbb0 : b = b0
        · subst hbb0
          have hinter : ((A \ S) ∪ F) ∩ affineShrinkFibre Z project b = F := by
            rw [hb0]
            ext x
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨(⟨_, hxnS⟩ | hxF), hxS⟩
              · exact absurd hxS hxnS
              · exact hxF
            · intro hxF
              exact ⟨Or.inr hxF, hFS hxF⟩
          rw [hinter]
          exact hF_fib
        · have hinter : ((A \ S) ∪ F) ∩ affineShrinkFibre Z project b =
              A ∩ affineShrinkFibre Z project b := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, affineShrinkFibre,
              Finset.mem_filter]
            constructor
            · rintro ⟨(⟨hxA, _⟩ | hxF), hxZ, hxb⟩
              · exact ⟨hxA, hxZ, hxb⟩
              · exact absurd (hxb.symm.trans (hproj_S x (hFS hxF))) hbb0
            · rintro ⟨hxA, hxZ, hxb⟩
              have hxnS : x ∉ S := fun hxS => hbb0 (hxb.symm.trans (hproj_S x hxS))
              exact ⟨Or.inl ⟨hxA, hxnS⟩, hxZ, hxb⟩
          rw [hinter]
          exact hresA.2.1 b hb
      · intro b hb hcl
        rw [hproj_eq] at hb hcl
        by_cases hbb0 : b = b0
        · subst hbb0
          exact absurd hcl hb0_not_cl
        · have hsubA : affineShrinkFibre Z project b ⊆ A := hresA.2.2 b hb hcl
          intro x hx
          have hxA := hsubA hx
          have hxnS : x ∉ S := fun hxS =>
            hbb0 ((Finset.mem_filter.mp hx).2.symm.trans (hproj_S x hxS))
          exact Finset.mem_union_left F (Finset.mem_sdiff.mpr ⟨hxA, hxnS⟩)
    have hunion_S : ∀ A : Finset E, convexClosed Z A → (A ∩ S).Nonempty →
        convexClosed Z (A ∪ S) := by
      intro A hAcl hAS_ne
      by_cases hSnA : S ⊆ A
      · have heq : A ∪ S = A := Finset.union_eq_left.mpr hSnA
        rwa [heq]
      · have hS_fib : fibres b0 S := hb0 ▸ convexGeom_ground (hfib_cg b0)
        have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
        have hres := hswap_S A S hAcl hAS_ne hSnA hS_ne Finset.Subset.rfl hS_fib
        have heq : (A \ S) ∪ S = A ∪ S := Finset.sdiff_union_self_eq_union
        rwa [heq] at hres
    have hfib_single : ∀ s ∈ S, fibres b0 {s} := by
      intro s hs
      have hcl : convexClosed Z {s} := convexClosed_singleton (hSZ hs)
      have hres := (hclosed_iff {s} hcl.1).mp hcl
      have hb0_in : b0 ∈ ({s} : Finset E).image project := by
        simp [hproj_S s hs]
      have h1 := hres.2.1 b0 hb0_in
      have hinter : ({s} : Finset E) ∩ affineShrinkFibre Z project b0 = {s} := by
        rw [hb0]
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hs⟩⟩
      rwa [hinter] at h1
    refine ⟨hS1, hSZlt, ?_, ?_⟩
    · -- Clause 3: r ∈ S → C ⊆ S
      intro r C hmin hrS
      obtain ⟨hrZ, hCZ, hrnC, hrC, hCmin⟩ := hmin
      by_contra hnotSub
      by_cases hCS : (C ∩ S).Nonempty
      · obtain ⟨s1, hs1⟩ := hCS
        rw [Finset.mem_inter] at hs1
        have hs1_ne_r : s1 ≠ r := fun h => hrnC (h ▸ hs1.1)
        have hr_not_er : r ∉ convexHull ℝ ((C.erase s1 : Finset E) : Set E) :=
          hCmin (C.erase s1) (Finset.erase_subset s1 C) (Finset.erase_ne_self.mpr hs1.1)
        have hr_in_ins : r ∈ convexHull ℝ ((insert s1 (C.erase s1) : Finset E) : Set E) := by
          rwa [Finset.insert_erase hs1.1]
        have hs1_not_ins : s1 ∉ convexHull ℝ ((insert r (C.erase s1) : Finset E) : Set E) :=
          not_mem_convexHull_swap hr_not_er hr_in_ins hs1_ne_r.symm
            (fun h => hrnC (Finset.mem_of_mem_erase h)) (Finset.notMem_erase s1 C)
        let A1 := convexCl Z (insert r (C.erase s1))
        have hA1_cl : convexClosed Z A1 := convexCl_closed Z _
        have hA1_sub : insert r (C.erase s1) ⊆ Z :=
          Finset.insert_subset hrZ ((Finset.erase_subset s1 C).trans hCZ)
        have hrA1 : r ∈ A1 := subset_convexCl hA1_sub (Finset.mem_insert_self r _)
        have hs1nA1 : s1 ∉ A1 := fun h => hs1_not_ins (mem_convexCl.mp h).2
        have hA1S_ne : (A1 ∩ S).Nonempty := ⟨r, Finset.mem_inter.mpr ⟨hrA1, hrS⟩⟩
        have hSnA1 : ¬ S ⊆ A1 := fun h => hs1nA1 (h hs1.2)
        let F := convexCl Z (C ∩ S) ∩ S
        have hCS_sub_Z : C ∩ S ⊆ Z := Finset.inter_subset_left.trans hCZ
        have hs1_in_F : s1 ∈ F :=
          Finset.mem_inter.mpr ⟨subset_convexCl hCS_sub_Z (Finset.mem_inter.mpr hs1), hs1.2⟩
        have hF_fib : fibres b0 F := by
          have hclCS : convexClosed Z (convexCl Z (C ∩ S)) := convexCl_closed Z _
          have hresCS := (hclosed_iff _ hclCS.1).mp hclCS
          have hb0_in : b0 ∈ (convexCl Z (C ∩ S)).image project :=
            Finset.mem_image.mpr ⟨s1, (Finset.mem_inter.mp hs1_in_F).1, hproj_S s1 hs1.2⟩
          have h1 := hresCS.2.1 b0 hb0_in
          rwa [hb0] at h1
        have hAnew_cl := hswap_S A1 F hA1_cl hA1S_ne hSnA1 ⟨s1, hs1_in_F⟩
          Finset.inter_subset_right hF_fib
        have hC_sub_Anew : C ⊆ (A1 \ S) ∪ F := by
          intro x hxC
          by_cases hxS : x ∈ S
          · exact Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨subset_convexCl hCS_sub_Z (Finset.mem_inter.mpr ⟨hxC, hxS⟩), hxS⟩)
          · have hxs1 : x ≠ s1 := fun h => hxS (h ▸ hs1.2)
            have hxA1 : x ∈ A1 := subset_convexCl hA1_sub
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxs1, hxC⟩))
            exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA1, hxS⟩)
        have hr_in_Anew : r ∈ (A1 \ S) ∪ F :=
          hAnew_cl.2 r hrZ (convexHull_mono (Finset.coe_subset.mpr hC_sub_Anew) hrC)
        have hr_in_F : r ∈ F := by
          rcases Finset.mem_union.mp hr_in_Anew with h | h
          · exact absurd hrS (Finset.mem_sdiff.mp h).2
          · exact h
        have hr_in_hullCS : r ∈ convexHull ℝ ((C ∩ S : Finset E) : Set E) :=
          (mem_convexCl.mp (Finset.mem_inter.mp hr_in_F).1).2
        have hCS_ne_C : C ∩ S ≠ C := fun h => hnotSub (h ▸ Finset.inter_subset_right)
        exact hCmin (C ∩ S) Finset.inter_subset_left hCS_ne_C hr_in_hullCS
      · have hCS_empty : ∀ c ∈ C, c ∉ S := fun c hc hS =>
          hCS ⟨c, Finset.mem_inter.mpr ⟨hc, hS⟩⟩
        obtain ⟨s2, hs2S, hs2_ne_r⟩ : ∃ s2 ∈ S, s2 ≠ r := by
          have hcard : 0 < (S.erase r).card := by
            rw [Finset.card_erase_of_mem hrS]
            omega
          obtain ⟨s2, hs2⟩ := Finset.card_pos.mp hcard
          exact ⟨s2, Finset.mem_of_mem_erase hs2, Finset.ne_of_mem_erase hs2⟩
        by_cases hs2C : s2 ∈ convexHull ℝ (C : Set E)
        · obtain ⟨v, hvC, hr_ex⟩ := convexHull_exchange hrC hs2C hs2_ne_r.symm
            (fun h => hCS_empty s2 h hs2S) hCmin
          have hr_not_er : r ∉ convexHull ℝ ((C.erase v : Finset E) : Set E) :=
            hCmin (C.erase v) (Finset.erase_subset v C) (Finset.erase_ne_self.mpr hvC)
          have hs2_not_ins : s2 ∉ convexHull ℝ ((insert r (C.erase v) : Finset E) : Set E) :=
            not_mem_convexHull_swap hr_not_er hr_ex hs2_ne_r.symm
              (fun h => hrnC (Finset.mem_of_mem_erase h))
              (fun h => hCS_empty s2 (Finset.mem_of_mem_erase h) hs2S)
          let A1 := convexCl Z (insert r (C.erase v))
          have hA1_cl : convexClosed Z A1 := convexCl_closed Z _
          have hA1_sub : insert r (C.erase v) ⊆ Z :=
            Finset.insert_subset hrZ ((Finset.erase_subset v C).trans hCZ)
          have hrA1 : r ∈ A1 := subset_convexCl hA1_sub (Finset.mem_insert_self r _)
          have hs2nA1 : s2 ∉ A1 := fun h => hs2_not_ins (mem_convexCl.mp h).2
          have hAnew_cl := hswap_S A1 {s2} hA1_cl ⟨r, Finset.mem_inter.mpr ⟨hrA1, hrS⟩⟩
            (fun h => hs2nA1 (h hs2S)) ⟨s2, Finset.mem_singleton_self s2⟩
            (Finset.singleton_subset_iff.mpr hs2S) (hfib_single s2 hs2S)
          have hins_sub : insert s2 (C.erase v) ⊆ (A1 \ S) ∪ {s2} := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx_er
            · exact Finset.mem_union_right _ (Finset.mem_singleton_self x)
            · have hxA1 : x ∈ A1 := subset_convexCl hA1_sub (Finset.mem_insert_of_mem hx_er)
              exact Finset.mem_union_left _
                (Finset.mem_sdiff.mpr ⟨hxA1, hCS_empty x (Finset.mem_of_mem_erase hx_er)⟩)
          have hr_in_Anew : r ∈ (A1 \ S) ∪ {s2} :=
            hAnew_cl.2 r hrZ (convexHull_mono (Finset.coe_subset.mpr hins_sub) hr_ex)
          rcases Finset.mem_union.mp hr_in_Anew with h | h
          · exact absurd hrS (Finset.mem_sdiff.mp h).2
          · exact hs2_ne_r (Finset.mem_singleton.mp h).symm
        · let A1 := convexCl Z C
          have hA1_cl : convexClosed Z A1 := convexCl_closed Z C
          have hrA1 : r ∈ A1 := mem_convexCl.mpr ⟨hrZ, hrC⟩
          have hs2nA1 : s2 ∉ A1 := fun h => hs2C (mem_convexCl.mp h).2
          have hresA1 := (hclosed_iff A1 hA1_cl.1).mp hA1_cl
          have hb0_in : b0 ∈ A1.image project :=
            Finset.mem_image.mpr ⟨r, hrA1, hproj_S r hrS⟩
          have hb0_not_cl : ¬ (∀ B, base B → (A1.image project).erase b0 ⊆ B → b0 ∈ B) := by
            intro hcl
            have hSsub := hresA1.2.2 b0 hb0_in hcl
            exact hs2nA1 (hSsub (hb0.symm ▸ hs2S))
          push Not at hb0_not_cl
          obtain ⟨B, hBbase, hBsub, hb0nB⟩ := hb0_not_cl
          let D := Z.filter (fun z => project z ∈ B)
          have hD_proj : D.image project = B := by
            ext b
            simp only [D, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨z, ⟨_, hzb⟩, rfl⟩
              exact hzb
            · intro hb
              obtain ⟨z, hz⟩ := hfib_ne b
              simp only [affineShrinkFibre, Finset.mem_filter] at hz
              exact ⟨z, ⟨hz.1, hz.2.symm ▸ hb⟩, hz.2⟩
          have hD_cl : convexClosed Z D := by
            rw [hclosed_iff D (Finset.filter_subset _ Z)]
            refine ⟨hD_proj.symm ▸ hBbase, ?_, ?_⟩
            · intro b hb
              rw [hD_proj] at hb
              have hinter : D ∩ affineShrinkFibre Z project b = affineShrinkFibre Z project b := by
                ext z
                simp only [D, affineShrinkFibre, Finset.mem_inter, Finset.mem_filter]
                exact ⟨fun h => h.2, fun ⟨hzZ, hzb⟩ => ⟨⟨hzZ, hzb.symm ▸ hb⟩, hzZ, hzb⟩⟩
              rw [hinter]
              exact convexGeom_ground (hfib_cg b)
            · intro b hb _
              rw [hD_proj] at hb
              intro z hz
              simp only [D, affineShrinkFibre, Finset.mem_filter] at hz ⊢
              exact ⟨hz.1, hz.2.symm ▸ hb⟩
          have hC_sub_D : C ⊆ D := by
            intro c hc
            have hcA1 : c ∈ A1 := subset_convexCl hCZ hc
            have hcb0 : project c ≠ b0 := fun h => hCS_empty c hc (hmem_S_of_proj c (hCZ hc) h)
            have hpc_in : project c ∈ (A1.image project).erase b0 :=
              Finset.mem_erase.mpr ⟨hcb0, Finset.mem_image.mpr ⟨c, hcA1, rfl⟩⟩
            exact Finset.mem_filter.mpr ⟨hCZ hc, hBsub hpc_in⟩
          have hrD : r ∈ D := hD_cl.2 r hrZ (convexHull_mono (Finset.coe_subset.mpr hC_sub_D) hrC)
          exact hb0nB ((hproj_S r hrS) ▸ (Finset.mem_filter.mp hrD).2)
    · -- Clause 4: r ∉ S, (C ∩ S).Nonempty
      intro r C hmin hrnS hCS_ne
      obtain ⟨hrZ, hCZ, hrnC, hrC, hCmin⟩ := hmin
      obtain ⟨s, hs⟩ := hCS_ne
      rw [Finset.mem_inter] at hs
      have hCS_eq : C ∩ S = {s} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxC, hxS⟩
          by_contra hxs
          let A1 := convexCl Z (C.erase x)
          have hA1_cl : convexClosed Z A1 := convexCl_closed Z _
          have hEr_sub : C.erase x ⊆ Z := (Finset.erase_subset x C).trans hCZ
          have hsA1 : s ∈ A1 :=
            subset_convexCl hEr_sub (Finset.mem_erase.mpr ⟨Ne.symm hxs, hs.1⟩)
          have hA1S_cl := hunion_S A1 hA1_cl ⟨s, Finset.mem_inter.mpr ⟨hsA1, hs.2⟩⟩
          have hC_sub : C ⊆ A1 ∪ S := by
            intro y hyC
            by_cases hyx : y = x
            · exact Finset.mem_union_right _ (hyx ▸ hxS)
            · exact Finset.mem_union_left _
                (subset_convexCl hEr_sub (Finset.mem_erase.mpr ⟨hyx, hyC⟩))
          have hr_in : r ∈ A1 ∪ S :=
            hA1S_cl.2 r hrZ (convexHull_mono (Finset.coe_subset.mpr hC_sub) hrC)
          rcases Finset.mem_union.mp hr_in with hrA1 | hrS
          · exact hCmin (C.erase x) (Finset.erase_subset x C) (Finset.erase_ne_self.mpr hxC)
              (mem_convexCl.mp hrA1).2
          · exact hrnS hrS
        · rintro rfl
          exact hs
      refine ⟨s, hCS_eq, ?_⟩
      intro t htS
      by_contra hr_not
      let A1 := convexCl Z (insert t (C.erase s))
      have hA1_cl : convexClosed Z A1 := convexCl_closed Z _
      have hins_sub : insert t (C.erase s) ⊆ Z :=
        Finset.insert_subset (hSZ htS) ((Finset.erase_subset s C).trans hCZ)
      have htA1 : t ∈ A1 := subset_convexCl hins_sub (Finset.mem_insert_self t _)
      have hA1S_cl := hunion_S A1 hA1_cl ⟨t, Finset.mem_inter.mpr ⟨htA1, htS⟩⟩
      have hC_sub : C ⊆ A1 ∪ S := by
        intro y hyC
        by_cases hys : y = s
        · exact Finset.mem_union_right _ (hys ▸ hs.2)
        · exact Finset.mem_union_left _
            (subset_convexCl hins_sub (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hys, hyC⟩)))
      have hr_in : r ∈ A1 ∪ S :=
        hA1S_cl.2 r hrZ (convexHull_mono (Finset.coe_subset.mpr hC_sub) hrC)
      rcases Finset.mem_union.mp hr_in with hrA1 | hrS
      · exact hr_not (mem_convexCl.mp hrA1).2
      · exact hrnS hrS
  · -- Direction (←): RHS → affineShrinkable Z S
    rintro ⟨hS1, hSZlt, hInS, hOutS⟩
    refine ⟨hS1, ?_⟩
    classical
    let R := Z \ S
    have hR_pos : 0 < R.card := by
      have hcard : R.card + S.card = Z.card := Finset.card_sdiff_add_card_eq_card hSZ
      omega
    let m := R.card
    let n := m + 1
    let e : Fin m ≃ ↥R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
    let b0 : Fin n := Fin.last m
    let project : E → Fin n := fun z =>
      if hz : z ∈ R then (e.symm ⟨z, hz⟩).castSucc else b0
    have hproj_R : ∀ z (hz : z ∈ R), project z = (e.symm ⟨z, hz⟩).castSucc := by
      intro z hz
      simp [project, hz]
    have hproj_nR : ∀ z, z ∉ R → project z = b0 := by
      intro z hz
      simp [project, hz]
    have hproj_S : ∀ z ∈ S, project z = b0 := fun z hz =>
      hproj_nR z (fun h => (Finset.mem_sdiff.mp h).2 hz)
    have hproj_inj_R : ∀ a ∈ R, ∀ z ∈ R, project a = project z → a = z := by
      intro a ha z hz hpa
      rw [hproj_R a ha, hproj_R z hz] at hpa
      have heq : (⟨a, ha⟩ : ↥R) = ⟨z, hz⟩ := e.symm.injective (Fin.castSucc_injective m hpa)
      exact congrArg Subtype.val heq
    have hfib_b0 : affineShrinkFibre Z project b0 = S := by
      ext z
      simp only [affineShrinkFibre, Finset.mem_filter]
      constructor
      · rintro ⟨hzZ, hproj⟩
        by_cases hzR : z ∈ R
        · rw [hproj_R z hzR] at hproj
          exact absurd hproj (Fin.castSucc_ne_last _)
        · simp only [R, Finset.mem_sdiff, not_and, not_not] at hzR
          exact hzR hzZ
      · intro hzS
        exact ⟨hSZ hzS, hproj_S z hzS⟩
    have hfib_cast : ∀ i : Fin m, affineShrinkFibre Z project i.castSucc = {(e i).val} := by
      intro i
      ext z
      simp only [affineShrinkFibre, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hproj⟩
        by_cases hzR : z ∈ R
        · rw [hproj_R z hzR] at hproj
          have heq : e.symm ⟨z, hzR⟩ = i := Fin.castSucc_injective m hproj
          have hsub : (⟨z, hzR⟩ : ↥R) = e i := (Equiv.symm_apply_eq e).mp heq
          exact congrArg Subtype.val hsub
        · rw [hproj_nR z hzR] at hproj
          exact absurd hproj.symm (Fin.castSucc_ne_last _)
      · rintro rfl
        have hzR : (e i).val ∈ R := (e i).property
        refine ⟨(Finset.mem_sdiff.mp hzR).1, ?_⟩
        rw [hproj_R _ hzR]
        simp
    have hfib_ne : ∀ b : Fin n, (affineShrinkFibre Z project b).Nonempty := by
      intro b
      refine Fin.lastCases ?_ ?_ b
      · rw [hfib_b0]
        exact Finset.card_pos.mp (by omega)
      · intro i
        rw [hfib_cast i]
        exact Finset.singleton_nonempty _
    let lift : Finset (Fin n) → Finset E := fun B => Z.filter (fun z => project z ∈ B)
    have hlift_proj : ∀ B : Finset (Fin n), (lift B).image project = B := by
      intro B
      ext b
      simp only [lift, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨z, ⟨_, hzb⟩, rfl⟩
        exact hzb
      · intro hb
        obtain ⟨z, hz⟩ := hfib_ne b
        simp only [affineShrinkFibre, Finset.mem_filter] at hz
        exact ⟨z, ⟨hz.1, hz.2.symm ▸ hb⟩, hz.2⟩
    let base : Finset (Fin n) → Prop := fun B => convexClosed Z (lift B)
    let fibres : Fin n → Finset E → Prop := fun b F => convexClosed (affineShrinkFibre Z project b) F
    have hbase_cg : affineShrinkConvexGeometry Finset.univ base := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [base]
        have h0 : lift ∅ = ∅ := by simp [lift]
        rw [h0]
        exact (convexClosed_convexGeometry Z).1
      · intro B _
        exact Finset.subset_univ B
      · intro B1 B2 hB1 hB2
        dsimp only [base]
        have hinter : lift (B1 ∩ B2) = lift B1 ∩ lift B2 := by
          ext z
          simp only [lift, Finset.mem_filter, Finset.mem_inter]
          tauto
        rw [hinter]
        exact (convexClosed_convexGeometry Z).2.2.1 (lift B1) (lift B2) hB1 hB2
      · intro B hB hBne
        have hlift_ne : lift B ≠ Z := by
          intro heq
          apply hBne
          rw [← hlift_proj B, heq]
          ext b
          simp only [Finset.mem_univ, iff_true, Finset.mem_image]
          obtain ⟨z, hz⟩ := hfib_ne b
          simp only [affineShrinkFibre, Finset.mem_filter] at hz
          exact ⟨z, hz.1, hz.2⟩
        obtain ⟨x, hxZ, hxnB, hcl_ins⟩ :=
          (convexClosed_convexGeometry Z).2.2.2 (lift B) hB hlift_ne
        have hpx_nB : project x ∉ B := fun h => hxnB (Finset.mem_filter.mpr ⟨hxZ, h⟩)
        refine ⟨project x, Finset.mem_univ _, hpx_nB, ?_⟩
        by_cases hxR : x ∈ R
        · have hlift_ins : lift (insert (project x) B) = insert x (lift B) := by
            ext z
            simp only [lift, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hzZ, hpx | hzB⟩
              · left
                by_cases hzR : z ∈ R
                · exact hproj_inj_R z hzR x hxR hpx
                · exfalso
                  rw [hproj_nR z hzR, hproj_R x hxR] at hpx
                  exact Fin.castSucc_ne_last _ hpx.symm
              · exact Or.inr ⟨hzZ, hzB⟩
            · rintro (rfl | ⟨hzZ, hzB⟩)
              · exact ⟨hxZ, Or.inl rfl⟩
              · exact ⟨hzZ, Or.inr hzB⟩
          dsimp only [base]
          rw [hlift_ins]
          exact hcl_ins
        · have hxS : x ∈ S := by
            simp only [R, Finset.mem_sdiff, not_and, not_not] at hxR
            exact hxR hxZ
          have hpx_b0 : project x = b0 := hproj_nR x hxR
          have hlift_ins : lift (insert (project x) B) = lift B ∪ S := by
            rw [hpx_b0]
            ext z
            simp only [lift, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro ⟨hzZ, hzb0 | hzB⟩
              · exact Or.inr (hfib_b0 ▸ Finset.mem_filter.mpr ⟨hzZ, hzb0⟩)
              · exact Or.inl ⟨hzZ, hzB⟩
            · rintro (⟨hzZ, hzB⟩ | hzS)
              · exact ⟨hzZ, Or.inr hzB⟩
              · exact ⟨hSZ hzS, Or.inl (hproj_S z hzS)⟩
          dsimp only [base]
          rw [hlift_ins]
          refine ⟨Finset.union_subset (Finset.filter_subset _ Z) hSZ, ?_⟩
          intro r hrZ hr_hull
          by_contra hr_nmem
          obtain ⟨C, hCsub, hCmin⟩ := exists_minimalSupport hrZ
            (Finset.union_subset (Finset.filter_subset _ Z) hSZ) hr_nmem hr_hull
          have hrnB : r ∉ lift B := fun h => hr_nmem (Finset.mem_union_left S h)
          have hrnS : r ∉ S := fun h => hr_nmem (Finset.mem_union_right (lift B) h)
          have hCS_ne : (C ∩ S).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hC_sub_B : C ⊆ lift B := by
              intro c hc
              rcases Finset.mem_union.mp (hCsub hc) with h | h
              · exact h
              · exfalso
                have : c ∈ C ∩ S := Finset.mem_inter.mpr ⟨hc, h⟩
                rw [hempty] at this
                exact Finset.notMem_empty c this
            exact hrnB (hB.2 r hrZ (convexHull_mono (Finset.coe_subset.mpr hC_sub_B) hCmin.2.2.2.1))
          obtain ⟨s, hs_eq, hrep⟩ := hOutS r C hCmin hrnS hCS_ne
          have hr_ins_hull := hrep x hxS
          have hsub_ins : insert x (C.erase s) ⊆ insert x (lift B) := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy_er
            · exact Finset.mem_insert_self y _
            · apply Finset.mem_insert_of_mem
              rcases Finset.mem_union.mp (hCsub (Finset.mem_of_mem_erase hy_er)) with h | h
              · exact h
              · exfalso
                have hy_in : y ∈ C ∩ S :=
                  Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hy_er, h⟩
                rw [hs_eq, Finset.mem_singleton] at hy_in
                exact (Finset.ne_of_mem_erase hy_er) hy_in
          have hr_in_ins := hcl_ins.2 r hrZ (convexHull_mono (Finset.coe_subset.mpr hsub_ins) hr_ins_hull)
          rcases Finset.mem_insert.mp hr_in_ins with rfl | hrB
          · exact hrnS hxS
          · exact hrnB hrB
    refine ⟨n, project, base, fibres, by omega, hbase_cg, hfib_ne,
      fun b => convexClosed_convexGeometry _, ⟨b0, hfib_b0⟩, ?_⟩
    intro A hAZ
    let P := A.image project
    have hlift_P : lift P = if b0 ∈ P then A ∪ S else A := by
      split_ifs with hb0P
      · ext z
        simp only [lift, P, Finset.mem_filter, Finset.mem_image, Finset.mem_union]
        constructor
        · rintro ⟨hzZ, a, haA, hpa⟩
          by_cases hzS : z ∈ S
          · exact Or.inr hzS
          · left
            have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨hzZ, hzS⟩
            have haR : a ∈ R := by
              by_contra ha_nR
              have hpa_b0 : project a = b0 := hproj_nR a ha_nR
              have hpz_cast : project z = (e.symm ⟨z, hzR⟩).castSucc := hproj_R z hzR
              exact Fin.castSucc_ne_last _ (hpz_cast.symm.trans (hpa.symm.trans hpa_b0))
            have : a = z := hproj_inj_R a haR z hzR hpa
            rwa [← this]
        · rintro (hzA | hzS)
          · exact ⟨hAZ hzA, z, hzA, rfl⟩
          · obtain ⟨a, haA, hpa⟩ := Finset.mem_image.mp hb0P
            exact ⟨hSZ hzS, a, haA, hpa.trans (hproj_S z hzS).symm⟩
      · ext z
        simp only [lift, P, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hzZ, a, haA, hpa⟩
          have hzS : z ∉ S := fun hzS =>
            hb0P (Finset.mem_image.mpr ⟨a, haA, hpa.trans (hproj_S z hzS)⟩)
          have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨hzZ, hzS⟩
          have haR : a ∈ R := by
            by_contra ha_nR
            exact hb0P (Finset.mem_image.mpr ⟨a, haA, hproj_nR a ha_nR⟩)
          have : a = z := hproj_inj_R a haR z hzR hpa
          rwa [← this]
        · intro hzA
          exact ⟨hAZ hzA, z, hzA, rfl⟩
    constructor
    · -- (→) convexClosed Z A → affineShrinkResolutionClosed
      intro hAcl
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [base]
        rw [hlift_P]
        split_ifs with hb0P
        · refine ⟨Finset.union_subset hAZ hSZ, ?_⟩
          intro r hrZ hr_hull
          by_contra hr_nmem
          obtain ⟨C, hCsub, hCmin⟩ := exists_minimalSupport hrZ
            (Finset.union_subset hAZ hSZ) hr_nmem hr_hull
          have hrnA : r ∉ A := fun h => hr_nmem (Finset.mem_union_left S h)
          have hrnS : r ∉ S := fun h => hr_nmem (Finset.mem_union_right A h)
          have hCS_ne : (C ∩ S).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hC_sub_A : C ⊆ A := by
              intro c hc
              rcases Finset.mem_union.mp (hCsub hc) with h | h
              · exact h
              · exfalso
                have : c ∈ C ∩ S := Finset.mem_inter.mpr ⟨hc, h⟩
                rw [hempty] at this
                exact Finset.notMem_empty c this
            exact hrnA (hAcl r hrZ (convexHull_mono (Finset.coe_subset.mpr hC_sub_A) hCmin.2.2.2.1))
          obtain ⟨s, hs_eq, hrep⟩ := hOutS r C hCmin hrnS hCS_ne
          obtain ⟨t, htA, hpt⟩ := Finset.mem_image.mp hb0P
          have htS : t ∈ S := hfib_b0 ▸ Finset.mem_filter.mpr ⟨hAZ htA, hpt⟩
          have hr_ins_hull := hrep t htS
          have hsub_A : insert t (C.erase s) ⊆ A := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy_er
            · exact htA
            · rcases Finset.mem_union.mp (hCsub (Finset.mem_of_mem_erase hy_er)) with h | h
              · exact h
              · exfalso
                have hy_in : y ∈ C ∩ S :=
                  Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hy_er, h⟩
                rw [hs_eq, Finset.mem_singleton] at hy_in
                exact (Finset.ne_of_mem_erase hy_er) hy_in
          exact hrnA (hAcl r hrZ (convexHull_mono (Finset.coe_subset.mpr hsub_A) hr_ins_hull))
        · exact ⟨hAZ, hAcl⟩
      · intro b _
        refine ⟨Finset.inter_subset_right, ?_⟩
        intro z hz hmem
        have hzZ : z ∈ Z := (Finset.mem_filter.mp hz).1
        have hzA : z ∈ A := hAcl z hzZ (convexHull_mono (by simp) hmem)
        exact Finset.mem_inter.mpr ⟨hzA, hz⟩
      · intro b hb hcl
        refine Fin.lastCases ?_ ?_ b hb hcl
        · intro _ hcl_b0
          exfalso
          let D := convexCl Z (A \ S)
          have hDS_disj : ∀ z ∈ D, z ∉ S := by
            intro z hzD hzS
            have hz_hull : z ∈ convexHull ℝ ((A \ S : Finset E) : Set E) := (mem_convexCl.mp hzD).2
            have hznAS : z ∉ A \ S := fun h => (Finset.mem_sdiff.mp h).2 hzS
            obtain ⟨C, hCsub, hCmin⟩ := exists_minimalSupport (hSZ hzS)
              (Finset.sdiff_subset.trans hAZ) hznAS hz_hull
            have hCS : C ⊆ S := hInS z C hCmin hzS
            have hCempty : C = ∅ := by
              ext c
              simp only [Finset.notMem_empty, iff_false]
              intro hc
              exact (Finset.mem_sdiff.mp (hCsub hc)).2 (hCS hc)
            have hz_empty := hCmin.2.2.2.1
            rw [hCempty] at hz_empty
            simp at hz_empty
          have hD_lift : lift (D.image project) = D := by
            ext z
            simp only [lift, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨hzZ, d, hdD, hpd⟩
              have hdS : d ∉ S := hDS_disj d hdD
              have hdR : d ∈ R := Finset.mem_sdiff.mpr ⟨convexCl_subset hdD, hdS⟩
              have hzR : z ∈ R := by
                by_contra hz_nR
                have hpz_b0 : project z = b0 := hproj_nR z hz_nR
                have hpd_cast : project d = (e.symm ⟨d, hdR⟩).castSucc := hproj_R d hdR
                exact Fin.castSucc_ne_last _ (hpd_cast.symm.trans (hpd.trans hpz_b0))
              have : d = z := hproj_inj_R d hdR z hzR hpd
              rwa [← this]
            · intro hzD
              exact ⟨convexCl_subset hzD, z, hzD, rfl⟩
          have hB_base : base (D.image project) := by
            dsimp only [base]
            rw [hD_lift]
            exact convexCl_closed Z (A \ S)
          have hP_sub : P.erase b0 ⊆ D.image project := by
            intro x hx
            obtain ⟨hxb0, hxP⟩ := Finset.mem_erase.mp hx
            obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hxP
            have hanS : a ∉ S := fun haS => hxb0 (hproj_S a haS)
            have haD : a ∈ D := subset_convexCl (Finset.sdiff_subset.trans hAZ)
              (Finset.mem_sdiff.mpr ⟨haA, hanS⟩)
            exact Finset.mem_image.mpr ⟨a, haD, rfl⟩
          have hb0_in := hcl_b0 (D.image project) hB_base hP_sub
          obtain ⟨d, hdD, hpd⟩ := Finset.mem_image.mp hb0_in
          exact hDS_disj d hdD (hfib_b0 ▸ Finset.mem_filter.mpr ⟨convexCl_subset hdD, hpd⟩)
        · intro i hi _
          rw [hfib_cast i]
          obtain ⟨a, haA, hpa⟩ := Finset.mem_image.mp hi
          have ha_in : a ∈ affineShrinkFibre Z project i.castSucc :=
            Finset.mem_filter.mpr ⟨hAZ haA, hpa⟩
          rw [hfib_cast i, Finset.mem_singleton] at ha_in
          rw [Finset.singleton_subset_iff]
          rwa [← ha_in]
    · -- (←) affineShrinkResolutionClosed → convexClosed Z A
      rintro ⟨hbaseP, hfibP, _⟩
      intro r hrZ hr_hull
      dsimp only [base] at hbaseP
      rw [hlift_P] at hbaseP
      split_ifs at hbaseP with hb0P
      · have hr_in : r ∈ A ∪ S :=
          hbaseP.2 r hrZ (convexHull_mono (by simp) hr_hull)
        by_cases hrA : r ∈ A
        · exact hrA
        · have hrS : r ∈ S := by
            rcases Finset.mem_union.mp hr_in with h | h
            · exact absurd h hrA
            · exact h
          obtain ⟨C, hCsub, hCmin⟩ := exists_minimalSupport hrZ hAZ hrA hr_hull
          have hCS : C ⊆ S := hInS r C hCmin hrS
          have hC_inter : C ⊆ A ∩ affineShrinkFibre Z project b0 := by
            rw [hfib_b0]
            exact Finset.subset_inter hCsub hCS
          have hfib_b0_cl := hfibP b0 hb0P
          have hr_fib : r ∈ affineShrinkFibre Z project b0 := hfib_b0.symm ▸ hrS
          have hr_mem := hfib_b0_cl.2 r hr_fib
            (convexHull_mono (Finset.coe_subset.mpr hC_inter) hCmin.2.2.2.1)
          exact (Finset.mem_inter.mp hr_mem).1
      · exact hbaseP.2 r hrZ hr_hull
