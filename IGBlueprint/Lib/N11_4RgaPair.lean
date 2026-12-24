import IGBlueprint.Lib.N11_4RgaDsk
import IGBlueprint.Lib.N72_5FinRie

/-!
# Node 11.4, the uniform gate: the disc chart between two sets

`exists_dsk`: `T` compact connected with the point `0`, `W` closed connected with the point `∞` and a finite point, both
in the closed upper half plane and disjoint. Then there is a symmetric chart `L` of the disc whose image misses `W` and
holds `T` over a smaller disc, and beyond every circle its image is joined to `∞`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N11_4Rga

open Lib.N11_4 Lib.N11_4FrG

theorem im_cl' {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := N6_3Fin.closure_half_coe h

/-- The finite part of a closed connected set with the point `∞` has no bounded component. -/
theorem comp_unbdd {W : Set Sph} (hW : IsClosed W) (hWc : IsPreconnected W) (hWp : pole ∈ W) {b : ℂ} (hb : pt b ∈ W) :
    ¬ Bornology.IsBounded (connectedComponentIn (pt ⁻¹' W) b) := by
  intro hbd
  obtain ⟨K, hK, hKc, hbK, hF⟩ := InteractingSLE.exists_isCompact_isClosed_diff_of_isBounded_connectedComponentIn
    (hW.preimage OnePoint.continuous_coe) (a := b) hb hbd
  have h1 : IsClosed (pt '' K) := (hKc.image OnePoint.continuous_coe).isClosed
  have h2 : IsClosed (insert pole (pt '' (pt ⁻¹' W \ K))) := by
    have e : insert pole (pt '' (pt ⁻¹' W \ K)) = (pt '' (pt ⁻¹' W \ K)ᶜ)ᶜ := by
      ext p
      induction p using OnePoint.rec with
      | infty => exact ⟨fun _ ⟨w, _, e⟩ => OnePoint.coe_ne_infty _ e, fun _ => Or.inl rfl⟩
      | coe z =>
        constructor
        · rintro (h | ⟨w, hw, e⟩) ⟨v, hv, e'⟩
          · exact OnePoint.coe_ne_infty _ h
          · obtain rfl := OnePoint.coe_injective e
            obtain rfl := OnePoint.coe_injective e'
            exact hv hw
        · exact fun h => Or.inr ⟨z, by_contra fun k => h ⟨z, k, rfl⟩, rfl⟩
    rw [e]
    exact (OnePoint.isOpenMap_coe _ hF.isOpen_compl).isClosed_compl
  have hcov : W ⊆ pt '' K ∪ insert pole (pt '' (pt ⁻¹' W \ K)) := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => exact Or.inr (Or.inl rfl)
    | coe z =>
      by_cases k : z ∈ K
      · exact Or.inl ⟨z, k, rfl⟩
      · exact Or.inr (Or.inr ⟨z, ⟨hp, k⟩, rfl⟩)
  obtain ⟨p, -, ⟨w, hw, e⟩, h⟩ := isPreconnected_closed_iff.1 hWc _ _ h1 h2 hcov ⟨pt b, hb, b, hbK, rfl⟩
    ⟨pole, hWp, Or.inl rfl⟩
  rcases h with h | ⟨v, hv, e'⟩
  · exact OnePoint.coe_ne_infty w (e.trans h)
  · exact hv.2 (OnePoint.coe_injective (e.trans e'.symm) ▸ hw)

/-- The points which are off `W` together with their conjugates. -/
def offs (W : Set Sph) : Set ℂ := {w | pt w ∉ W ∧ pt (conj w) ∉ W}

theorem offs_open {W : Set Sph} (hW : IsClosed W) : IsOpen (offs W) :=
  (hW.isOpen_compl.preimage OnePoint.continuous_coe).inter
    (hW.isOpen_compl.preimage (OnePoint.continuous_coe.comp continuous_conj))

theorem offs_conj {W : Set Sph} (w : ℂ) : conj w ∈ offs W ↔ w ∈ offs W := by
  simp only [offs, mem_ofPred_eq, conj_conj, and_comm]

theorem offs_sc {W : Set Sph} (hW : IsClosed W) (hWc : IsPreconnected W) (hWp : pole ∈ W) (hWn : ∃ w : ℂ, pt w ∈ W)
    (h0 : (0 : ℂ) ∈ offs W) : IsSimplyConnected (connectedComponentIn (offs W) 0) := by
  refine InteractingSLE.isSimplyConnected_of_forall_not_isBounded (offs_open hW).connectedComponentIn
    (isConnected_connectedComponentIn_iff.2 h0) fun a ha hb => ?_
  obtain ⟨w, hw⟩ := hWn
  obtain ⟨b, h1, h2⟩ := N72_5Fin.exists_out (offs_open hW) ⟨w, fun h => h.1 hw⟩ ha
  have hsub : ∀ B : Set ℂ, IsPreconnected B → B ⊆ (offs W)ᶜ → b ∈ B → Bornology.IsBounded B := fun B hB hBs hbB => by
    refine hb.subset ?_
    show B ⊆ connectedComponentIn (connectedComponentIn (offs W) 0)ᶜ a
    rw [connectedComponentIn_eq h2]
    exact hB.subset_connectedComponentIn hbB (hBs.trans (compl_subset_compl.2 (connectedComponentIn_subset _ _)))
  by_cases h3 : pt b ∈ W
  · exact comp_unbdd hW hWc hWp h3 (hsub _ isPreconnected_connectedComponentIn
      (fun v hv h => h.1 (connectedComponentIn_subset (pt ⁻¹' W) _ hv)) (mem_connectedComponentIn h3))
  · have h4 : pt (conj b) ∈ W := by by_contra h; exact h1 ⟨h3, h⟩
    refine comp_unbdd hW hWc hWp h4 ?_
    have h5 := hsub (conj '' connectedComponentIn (pt ⁻¹' W) (conj b))
      (isPreconnected_connectedComponentIn.image _ continuous_conj.continuousOn)
      (by rintro _ ⟨v, hv, rfl⟩ h; exact h.2 (by rw [conj_conj]; exact connectedComponentIn_subset (pt ⁻¹' W) _ hv))
      ⟨_, mem_connectedComponentIn h4, conj_conj b⟩
    obtain ⟨R, hR⟩ := h5.exists_norm_le
    exact isBounded_iff_forall_norm_le.2 ⟨R, fun w hw => by simpa using hR _ ⟨w, hw, rfl⟩⟩

theorem exists_dsk {T W : Set Sph} (hT : IsCompact T) (hTc : IsPreconnected T) (h0 : pt 0 ∈ T) (hTh : T ⊆ closure half)
    (hTp : pole ∉ T) (hW : IsClosed W) (hWc : IsPreconnected W) (hWp : pole ∈ W) (hWh : W ⊆ closure half)
    (hWn : ∃ w : ℂ, pt w ∈ W) (hd : Disjoint T W) :
    ∃ L : ℂ → ℂ, Dsk L ∧ Disjoint W (lsph L '' ball 0 1) ∧
      (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ q ∈ T, ∃ w : ℂ, 0 ≤ w.im ∧ ‖w‖ ≤ r ∧ lsph L w = q) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ C : Set Sph, IsPreconnected C ∧ pole ∈ C ∧ C ⊆ closure half ∧
        Disjoint C (lsph L '' {w | 0 ≤ w.im ∧ ‖w‖ = ρ}) ∧ lsph L '' sec ρ 1 ⊆ C := by
  -- a point of `T` and its conjugate are off `W`
  have hoff : ∀ w : ℂ, pt w ∈ T → w ∈ offs W := fun w hw => by
    refine ⟨fun h => disjoint_left.1 hd hw h, fun h => ?_⟩
    have h1 := im_cl' (hTh hw)
    have h2 := im_cl' (hWh h)
    rw [conj_im] at h2
    have h3 : conj w = w := conj_eq_iff_im.2 (by linarith)
    exact disjoint_left.1 hd hw (h3 ▸ h)
  have h00 := hoff 0 h0
  set D := connectedComponentIn (offs W) 0 with hD
  have hDo : IsOpen D := (offs_open hW).connectedComponentIn
  have hDs : D ⊆ offs W := connectedComponentIn_subset _ _
  have hD0 : (0 : ℂ) ∈ D := mem_connectedComponentIn h00
  have hTD : pt ⁻¹' T ⊆ D := by
    refine IsPreconnected.subset_connectedComponentIn (hTc.preimage_of_isOpenMap OnePoint.coe_injective
      OnePoint.isOpenMap_coe fun p hp => ?_) h0 hoff
    induction p using OnePoint.rec with
    | infty => exact absurd hp hTp
    | coe z => exact ⟨z, rfl⟩
  obtain ⟨w0, hw0⟩ := hWn
  obtain ⟨L, hL, hLd, hL0, hLp, hLs⟩ := N62_4.symmetric_disk hDo isPreconnected_connectedComponentIn
    (offs_sc hW hWc hWp ⟨w0, hw0⟩ h00) (fun h => (hDs (h ▸ mem_univ w0)).1 hw0) hD0
    (fun w hw => N72_5Fin.conj_comp offs_conj h00 w hw)
  have hup := N62_4.symmetric_disk_upper hLd hL.injOn hLp hLs
  have hreal : ∀ w ∈ ball (0 : ℂ) 1, w.im = 0 → (L w).im = 0 := fun w hw hi => by
    have he := hLs w hw
    rw [conj_eq_iff_im.mpr hi] at he
    exact conj_eq_iff_im.mp he.symm
  have hlow : ∀ w ∈ ball (0 : ℂ) 1, w.im < 0 → (L w).im < 0 := fun w hw hi => by
    have hw' : conj w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_conj]; exact mem_ball_zero_iff.1 hw
    have h := hup ⟨hw', show 0 < (conj w).im by rw [conj_im]; linarith⟩
    rw [hLs w hw] at h
    have h' : 0 < (conj (L w)).im := h
    rw [conj_im] at h'
    linarith
  have hdsk : Dsk L := ⟨hLd, hL.injOn, hL0, fun w hw => ⟨fun h => ?_, fun h => hup ⟨hw, h⟩⟩, fun w hw hi => ?_⟩
  rotate_left
  · by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with k | k
    · linarith [hlow w hw k]
    · linarith [hreal w hw k]
  · rcases hi.lt_or_eq with k | k
    · exact le_of_lt (hup ⟨hw, k⟩)
    · exact (hreal w hw k.symm).ge
  have hWD : Disjoint W (lsph L '' ball 0 1) := by
    refine disjoint_left.2 ?_
    rintro _ hq ⟨w, hw, rfl⟩
    exact (hDs (hL.mapsTo hw)).1 hq
  refine ⟨L, hdsk, hWD, ?_, fun ρ hρ hρ1 => ?_⟩
  · -- the compact set over a smaller disc
    have hTC : IsCompact (pt ⁻¹' T) := by
      refine (OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_preimage_iff ?_).2 hT
      intro p hp
      induction p using OnePoint.rec with
      | infty => exact absurd hp hTp
      | coe z => exact ⟨z, rfl⟩
    have hmono : ∀ {x y : ℝ}, x ≤ y → L '' ball 0 x ⊆ L '' ball 0 y := fun h => image_mono (ball_subset_ball h)
    have hcov : pt ⁻¹' T ⊆ ⋃ x : Ioo (0 : ℝ) 1, L '' ball 0 x := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := hL.surjOn (hTD hz)
      have hw1 := mem_ball_zero_iff.1 hw
      obtain ⟨x, hx, hx1⟩ := exists_between hw1
      exact mem_iUnion.2 ⟨⟨x, (norm_nonneg w).trans_lt hx, hx1⟩, w, mem_ball_zero_iff.2 hx, rfl⟩
    have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
    obtain ⟨x, hx⟩ := hTC.elim_directed_cover (fun x : Ioo (0 : ℝ) 1 => L '' ball 0 x)
      (fun x => QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hLd hL.injOn isOpen_ball (ball_subset_ball x.2.2.le)) hcov
      (Monotone.directed_le fun x y h => hmono h)
    refine ⟨x, x.2.1, x.2.2, fun q hq => ?_⟩
    induction q using OnePoint.rec with
    | infty => exact absurd hq hTp
    | coe z =>
      obtain ⟨w, hw, rfl⟩ := hx hq
      have hw1 := ball_subset_ball x.2.2.le hw
      refine ⟨w, not_lt.1 fun k => ?_, (mem_ball_zero_iff.1 hw).le, rfl⟩
      exact absurd (im_cl' (hTh hq)) (not_le.2 (hlow w hw1 k))
  · -- a limit point over the unit circle
    have hn : ∀ n : ℕ, 1 - (1 - ρ) / ((n : ℝ) + 2) ∈ Ioo ρ 1 := fun n => by
      have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      constructor
      · have : (1 - ρ) / ((n : ℝ) + 2) < 1 - ρ := div_lt_self (by linarith) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        linarith
      · have : 0 < (1 - ρ) / ((n : ℝ) + 2) := div_pos (by linarith) h2
        linarith
    set v : ℕ → ℂ := fun n => ((1 - (1 - ρ) / ((n : ℝ) + 2) : ℝ) : ℂ) * I with hv
    have hvn : ∀ n, ‖v n‖ = 1 - (1 - ρ) / ((n : ℝ) + 2) := fun n => by
      rw [hv]
      simp only [norm_mul, norm_I, mul_one, norm_real]
      exact Real.norm_of_nonneg (hρ.trans (hn n).1).le
    have hvs : ∀ n, v n ∈ sec ρ 1 := fun n => by
      refine ⟨?_, by rw [hvn]; exact (hn n).1, by rw [hvn]; exact (hn n).2⟩
      show 0 < (((1 - (1 - ρ) / ((n : ℝ) + 2) : ℝ) : ℂ) * I).im
      rw [im_ofReal_mul, I_im, mul_one]
      exact hρ.trans (hn n).1
    have hvl : Tendsto (fun n => ‖v n‖) atTop (𝓝 1) := by
      simp only [hvn]
      have h1 : Tendsto (fun n : ℕ => (1 - ρ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      simpa using h1.const_sub 1
    have hsb : sec ρ 1 ⊆ ball 0 1 := fun w hw => mem_ball_zero_iff.2 hw.2.2
    obtain ⟨p, -, hp⟩ := isCompact_univ (X := Sph).exists_mapClusterPt (f := atTop) (u := fun n => lsph L (v n)) (by simp)
    have hpc : p ∈ closure (lsph L '' sec ρ 1) :=
      mem_closure_iff_clusterPt.2 (ClusterPt.mono hp (le_principal_iff.2
        (Filter.mem_map.2 (Eventually.of_forall fun n => mem_image_of_mem _ (hvs n)))))
    have hpD : p ∉ lsph L '' ball 0 1 := by
      rintro ⟨w, hw, rfl⟩
      obtain ⟨x, hx, hx1⟩ := exists_between (mem_ball_zero_iff.1 hw)
      have h1 : lsph L '' ball 0 x ∈ 𝓝 (lsph L w) :=
        (lsph_open hdsk isOpen_ball (ball_subset_ball hx1.le)).mem_nhds ⟨w, mem_ball_zero_iff.2 hx, rfl⟩
      obtain ⟨n, h2, h3⟩ := ((hp.frequently h1).and_eventually (hvl.eventually (lt_mem_nhds hx1))).exists
      obtain ⟨u, hu, e⟩ := h2
      have := lsph_inj hdsk ((mem_ball_zero_iff.1 hu).trans hx1) (hvs n).2.2 e
      rw [this] at hu
      exact lt_asymm h3 (mem_ball_zero_iff.1 hu)
    have hsh : lsph L '' sec ρ 1 ⊆ closure half := by
      rintro _ ⟨w, hw, rfl⟩
      exact lsph_mem_cl hdsk hw.2.2 hw.1.le
    have hph : p ∈ closure half := closure_minimal hsh isClosed_closure hpc
    have hpW : p ∈ W := by
      by_contra hpW
      induction p using OnePoint.rec with
      | infty => exact hpW hWp
      | coe z =>
        have hz0 := im_cl' hph
        have hzo : z ∈ offs W := ⟨hpW, fun h => by
          have h2 := im_cl' (hWh h)
          rw [conj_im] at h2
          exact hpW ((conj_eq_iff_im.2 (by linarith) : conj z = z) ▸ h)⟩
        have hzc : z ∈ closure D := by
          have h1 : pt z ∈ closure (pt '' D) := closure_mono (by
            rintro _ ⟨w, hw, rfl⟩
            exact ⟨L w, hL.mapsTo (hsb hw), rfl⟩) hpc
          rw [mem_closure_iff_nhds] at h1 ⊢
          intro t ht
          obtain ⟨_, ⟨w, hw, rfl⟩, ⟨w', hw', e⟩⟩ := h1 _ (OnePoint.isOpenMap_coe.image_mem_nhds ht)
          exact ⟨w, hw, OnePoint.coe_injective e ▸ hw'⟩
        have h2 : insert z D ⊆ D := (isPreconnected_connectedComponentIn.subset_closure (subset_insert z D)
          (insert_subset hzc subset_closure)).subset_connectedComponentIn (mem_insert_of_mem _ hD0) (insert_subset hzo hDs)
        obtain ⟨w, hw, e⟩ := hL.surjOn (h2 (mem_insert z D))
        exact hpD ⟨w, hw, congrArg pt e⟩
    refine ⟨insert p (lsph L '' sec ρ 1) ∪ W, ?_, Or.inr hWp, ?_, ?_, fun q hq => Or.inl (Or.inr hq)⟩
    · refine IsPreconnected.union p (mem_insert _ _) hpW ?_ hWc
      exact ((sec_preconnected hρ.le).image _ ((lsph_cont hdsk).mono hsb)).subset_closure (subset_insert _ _)
        (insert_subset hpc subset_closure)
    · exact union_subset (insert_subset hph hsh) hWh
    · refine disjoint_left.2 ?_
      rintro q ((rfl | ⟨w, hw, rfl⟩) | hq) ⟨u, ⟨-, hu⟩, e⟩
      · exact hpD ⟨u, mem_ball_zero_iff.2 (hu ▸ hρ1), e⟩
      · have := lsph_inj hdsk (hu ▸ hρ1) hw.2.2 e
        rw [this] at hu
        exact hw.2.1.ne' hu
      · exact disjoint_left.1 hWD hq ⟨u, mem_ball_zero_iff.2 (hu ▸ hρ1), e⟩

end IGBlueprint.Lib.N11_4Rga
