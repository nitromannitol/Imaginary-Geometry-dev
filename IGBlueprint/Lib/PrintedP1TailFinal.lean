import IGBlueprint.Lib.PrintedP1TailSubseq
import IGBlueprint.Lib.PrintedP1TailMember
import IGBlueprint.Lib.PrintedP1TailHarm
import IGBlueprint.Lib.N26_2Hvalue

/-!
# The values of the mean given the whole path, away from the later part of the path

The harmonic representative of the mean given the whole path differs from that of the grounded mean at
the exit of a window, cut off away from the later part of the path, by a member of the zero boundary
space of the complement of the closure of the path. The Caccioppoli inequality enters as a premise.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
  QuantumZipper QuantumZipper.K3 LQGMetric
open scoped NNReal Real ContDiff ENNReal

namespace IGBlueprint.PrintedIV.Tail

open IGBlueprint.Lib IGBlueprint.Lib.N22_1 IGBlueprint.PrintedIV.Exhaust
  IGBlueprint.PrintedIV.UpTo IGBlueprint.Lib.N22_1Fin

variable {U : Window}

/-- **The values on the event that a stopping time is past every exit time**, on the Caccioppoli
inequality. -/
theorem printedTailValuesEnd (hC : CaccioppoliStmt) (p : Seed) (hp : p.good) (hfl : flowing p.q)
    (U : Window) (m : ℂ → ℝ) (hU : properData U m) (W : ℕ → Window) (hW : Exhausts U W)
    (J : Measure (MaxPair U)) (hJ : PrintedMaximal p m W J) (σ : Ray → WithTop ℝ)
    (F : MaxPair U → ℕ → ℝ × PlaneRay) (Mi : ℕ → MaxPair U → Fld U) (M : MaxPair U → Fld U)
    (hlaw : LawUpToClosure p m W J σ F Mi M) (hlift : ExitLiftsEnd p m W J σ F) :
    ∀ᵐ x ∂J, (∀ j, ((x.1 j).exitTime (W j) : WithTop ℝ) ≤ σ x.1) →
      let A := points U \ closure (⋃ i, (F x i).2.trace (F x i).1)
      ∀ i, ∀ χ : ℂ → ℝ, smooth χ → HasCompactSupport χ →
        Disjoint (tsupport χ)
          (closure (⋃ j, (x.1 j).η '' Icc ((x.1 i).exitTime (W i)) ((x.1 j).exitTime (W j)))) →
        dirichletMember (win A) (fun z => χ z * (hvalue (M x) z - hvalue (Mi i x) z)) := by
  have hharm := IGBlueprint.PrintedIV.Whole.printed_stop_closure_harmonic σ p hp hfl U m hU W hW J
    hJ F Mi M hlaw
  obtain ⟨-, hstep, htend, -⟩ := hlaw
  have hF : ∀ᵐ x ∂J, (∀ j, ((x.1 j).exitTime (W j) : WithTop ℝ) ≤ σ x.1) →
      ∀ i, (F x i).1 = (x.1 i).exitTime (W i) ∧
      (F x (i+1)).2.absolute (F x i).1 = (F x i).2 ∧ (F x i).2.grounded p m (F x i).1 (Mi i x) := by
    filter_upwards [hstep] with x hx hσ i
    have h := (hx i).1
    rw [min_eq_right (hσ i)] at h
    exact ⟨by exact_mod_cast h, (hx i).2.2⟩
  have hbumps : ∀ᵐ x ∂J, ∀ (a b : ℚ) (n : ℕ),
      Tendsto (fun i => Mi i x (bumpTest U ⟨a, b⟩ (1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (M x (bumpTest U ⟨a, b⟩ (1 / ((n : ℝ) + 1))))) :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun b => ae_all_iff.2 fun n => htend _
  have hsub : ∀ᵐ x ∂J, (∀ j, ((x.1 j).exitTime (W j) : WithTop ℝ) ≤ σ x.1) →
      ∀ (i : ℕ) (s : Finset (ℚ × ℚ × ℚ)), (∀ b ∈ s, (0 : ℝ) < b.2.2) →
      (∀ b ∈ s, Disjoint (closedBall (⟨b.1, b.2.1⟩ : ℂ) (2 * b.2.2))
        (⋃ j, (x.1 j).η '' Icc ((x.1 i).exitTime (W i)) ((x.1 j).exitTime (W j)))) →
      ∀ g : ℕ → ℂ → ℝ,
        (∀ k, IGBlueprint.Harmonic (points U \ (x.1 k).trace ((x.1 k).exitTime (W k))) (g k) ∧
          Represents (Mi k x) (points U \ (x.1 k).trace ((x.1 k).exitTime (W k))) (g k)) →
        ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, ∀ b ∈ s,
          ∫⁻ w in (points U \ (x.1 i).trace ((x.1 i).exitTime (W i)))
              ∩ ball (⟨b.1, b.2.1⟩ : ℂ) b.2.2,
            ENNReal.ofReal ((g (i + φ n) w - g i w) ^ 2) ≤ B := by
    have key : ∀ᵐ x ∂J, ∀ (i : ℕ) (s : Finset (ℚ × ℚ × ℚ)), 
        (∀ j, ((x.1 j).exitTime (W j) : WithTop ℝ) ≤ σ x.1) → (∀ b ∈ s, (0 : ℝ) < b.2.2) →
        (∀ b ∈ s, Disjoint (closedBall (⟨b.1, b.2.1⟩ : ℂ) (2 * b.2.2))
          (⋃ j, (x.1 j).η '' Icc ((x.1 i).exitTime (W i)) ((x.1 j).exitTime (W j)))) →
        ∀ g : ℕ → ℂ → ℝ,
          (∀ k, IGBlueprint.Harmonic (points U \ (x.1 k).trace ((x.1 k).exitTime (W k))) (g k) ∧
            Represents (Mi k x) (points U \ (x.1 k).trace ((x.1 k).exitTime (W k))) (g k)) →
          ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, ∀ b ∈ s,
            ∫⁻ w in (points U \ (x.1 i).trace ((x.1 i).exitTime (W i)))
                ∩ ball (⟨b.1, b.2.1⟩ : ℂ) b.2.2,
              ENNReal.ofReal ((g (i + φ n) w - g i w) ^ 2) ≤ B := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun s => ?_
      by_cases hs : ∀ b ∈ s, (0 : ℝ) < b.2.2
      · exact (ae_exists_subseq p hp U m hU W hW J hJ F Mi σ hF hlift i s hs).mono
          fun x hx hσ _ => hx hσ
      · exact Eventually.of_forall fun x _ h => absurd h hs
    exact key.mono fun x hx hσ i s => hx i s hσ
  filter_upwards [hstep, hF, hharm, hbumps, hsub, maximal_adm hJ, hJ.2.1]
    with x hx hxFσ hxhσ hxb hxsσ ha hcons hσ
  have hxF := hxFσ hσ
  have hxh := hxhσ hσ
  have hxs := hxsσ hσ
  intro A i χ hχ hχc hχd
  set T : ℕ → ℝ := fun j => (x.1 j).exitTime (W j) with hT
  set Γ : ℕ → Set ℂ := fun j => (x.1 j).trace (T j) with hΓ
  set L : Set ℂ := closure (⋃ j, (x.1 j).η '' Icc (T i) (T j)) with hLdef
  have hL : IsClosed L := isClosed_closure
  have hc : ∀ j, Continuous (x.1 j).η := fun j =>
    (continuous_stopped_plane (ha j).1 (ha j).2.1).1.2
  have hΓc : ∀ j, IsCompact (Γ j) := fun j =>
    IGBlueprint.PrintedIV.Same.isCompact_trace_cont (ha j).continuous_η (ha j).tendsto _
  have hΓU : ∀ j, Γ j ⊆ points U := fun j =>
    (IGBlueprint.Lib.N22_1Fin.Adm.trace_subset (ha j) (hW.1 j).1.1 le_rfl).trans
      (hW.1 j).1.2.2.2
  have hF1 : ∀ j, (F x j).1 = T j := fun j => (hxF j).1
  have htr : ∀ j, (F x j).2.trace (F x j).1 = Γ j := fun j => by
    obtain ⟨n, hn⟩ := (hx j).2.1
    rw [hn, hF1 j]
    show insert (0 : ℂ) ((fun s => (x.1 j).η (min (T j) s)) '' Iic (T j)) =
      insert 0 ((x.1 j).η '' Iic (T j))
    exact congrArg (insert (0 : ℂ)) (image_congr fun s (hs : s ≤ T j) => by rw [min_eq_right hs])
  -- the closure of the path is the trace of `W i` and the later part
  have hΓle : ∀ k, i ≤ k → T i ≤ T k := fun k hk => (read_earlier hW hcons ha hk).2.2
  have hηik : ∀ j k, j ≤ k → ∀ u ≤ T j, (x.1 j).η u = (x.1 k).η u := fun j k hjk u hu => by
    obtain ⟨h1, -, -⟩ := read_earlier hW hcons ha hjk
    conv_lhs => rw [h1]
    show (x.1 k).η (min (T j) u) = _
    rw [min_eq_right hu]
  have hclos : closure (⋃ k, (F x k).2.trace (F x k).1) = Γ i ∪ L := by
    rw [iUnion_congr htr]
    apply Subset.antisymm
    · refine closure_minimal (iUnion_subset fun k => ?_) ((hΓc i).isClosed.union hL)
      rintro z (rfl | ⟨u, hu, rfl⟩)
      · exact Or.inl (mem_insert _ _)
      rcases le_total k i with hki | hik
      · refine Or.inl (mem_insert_of_mem _ ⟨u, ?_, (hηik k i hki u hu).symm⟩)
        exact le_trans (show u ≤ T k from hu) (read_earlier hW hcons ha hki).2.2
      rcases le_or_gt u (T i) with h | h
      · exact Or.inl (mem_insert_of_mem _ ⟨u, h, hηik i k hik u h⟩)
      · exact Or.inr (subset_closure (mem_iUnion.2 ⟨k, u, ⟨h.le, hu⟩, rfl⟩))
    · refine union_subset ((subset_iUnion Γ i).trans subset_closure) (closure_mono ?_)
      exact iUnion_mono fun j => (image_mono Icc_subset_Iic_self).trans (subset_insert _ _)
  have hAA : points (win A) = points U \ (Γ i ∪ L) := by
    have hAo : IsOpen A := U.isOpen.sdiff isClosed_closure
    show interior A = _
    rw [hAo.interior_eq]
    show points U \ closure (⋃ k, (F x k).2.trace (F x k).1) = _
    rw [hclos]
  set D : Window := win A with hD
  have hDU : points D ⊆ points U := hAA ▸ sdiff_subset
  have hZ : ∀ B : Window, points B ⊆ points U → ZBAdmissible B := fun B hB =>
    InteractingSLE.GFF.zbAdmissible_mono (show B ≤ U from hB) hU.1.2
  -- the harmonic representatives
  have hrep : ∀ k, ∃ g : ℂ → ℝ, IGBlueprint.Harmonic (points U \ Γ k) g ∧
      Represents (Mi k x) (points U \ Γ k) g := fun k => by
    let E : Window := ⟨points U \ Γ k, U.isOpen.sdiff (hΓc k).isClosed⟩
    exact IGBlueprint.Lib.N22_1.grounded_represents_harmonic (D := E) p (F x k).1 hU.1.2
      (show E ≤ U from sdiff_subset) (by rw [htr k]; rfl) hU.2.2.2.2 (by rw [htr k]; exact hΓc k)
      (by rw [htr k]; exact hΓU k) (hxF k).2.2
  choose g hg hgr using hrep
  obtain ⟨gM, hgM, hgMr⟩ := hxh
  have hDA : points D = A := (U.isOpen.sdiff isClosed_closure).interior_eq
  rw [show (points U \ closure (⋃ k, (F x k).2.trace (F x k).1)) = points D from hDA.symm]
    at hgM hgMr
  have hDi : points D ⊆ points U \ Γ i := hAA ▸ sdiff_subset_sdiff_right subset_union_left
  -- it is enough to treat the representatives
  have hv : EqOn (fun z => χ z * (gM z - g i z))
      (fun z => χ z * (hvalue (M x) z - hvalue (Mi i x) z)) (points D) := fun z hz => by
    have h1 := IGBlueprint.Lib.N26_2.hvalue_eq D.isOpen hDU hgM hgMr hz
    have h2 := IGBlueprint.Lib.N26_2.hvalue_eq (T := Mi i x)
      (U.isOpen.sdiff (hΓc i).isClosed) sdiff_subset (hg i) (hgr i) (hDi hz)
    show χ z * (gM z - g i z) = χ z * (hvalue (M x) z - hvalue (Mi i x) z)
    rw [h1, h2]
  refine dirichletMember_congr hv ?_
  rcases (points D).eq_empty_or_nonempty with hne | hne
  · refine ⟨0, le_rfl, fun φ => ?_⟩
    have h : ∀ z, φ z = 0 := fun z => image_eq_zero_of_notMem_tsupport (f := (φ : ℂ → ℝ)) fun h => by
      have h' : z ∈ points D := φ.tsupport_subset h
      rw [hne] at h'
      exact h'
    simp [h]
  -- the cover and the subsequence
  have hχL : Disjoint (tsupport χ) L := hχd
  obtain ⟨s, hs, hcover⟩ := exists_cover hχc.isCompact hL hχL
  obtain ⟨B, hB, φ, hφ, hbound⟩ := hxs i s (fun b hb => (hs b hb).1)
    (fun b hb => (hs b hb).2.mono_right subset_closure) g (fun k => ⟨hg k, hgr k⟩)
  have hij : ∀ n, i ≤ i + φ n := fun n => Nat.le_add_right _ _
  have hDj : ∀ j, i ≤ j → points D ⊆ points U \ Γ j := fun j hj z hz => by
    have hz' : z ∈ points U \ (Γ i ∪ L) := hAA ▸ hz
    refine ⟨hz'.1, fun h => hz'.2 ?_⟩
    rw [← hclos, iUnion_congr htr]
    exact subset_closure (mem_iUnion.2 ⟨j, h⟩)
  -- Poincaré
  have hP : ∀ k, ∀ (e : PlaneRay) (t : ℝ), Continuous e.η → Tendsto e.η atBot (𝓝 0) →
      e.η t ∉ points (W k) → ∀ (c : ℂ) (R : ℝ), ∃ Cp : ℝ, ∀ f ∈ zeroSpace (points U \ e.trace t),
        ∫ x in ball c R, f x ^ 2 ≤ Cp * ∫ x, ‖fderiv ℝ f x‖ ^ 2 := by
    intro k e t hec het hex c R
    obtain ⟨s₀, hs₀, hsW⟩ := Metric.isOpen_iff.1 (W k).isOpen 0 (hW.1 k).1.1
    exact ⟨_, poincare_off_trace (D := points U) (V' := W k) (t := t) (c := c) (R := R)
      hs₀ hsW het hec hex⟩
  have hexit : ∀ k, (x.1 k).η (T k) ∉ points (W k) := fun k =>
    (IGBlueprint.Lib.N22_1Fin.Adm.leaves_sub (ha k) (hW.1 k).1.1 subset_rfl).1
  have hPD : ∀ (c : ℂ) (R : ℝ), ∃ Cp : ℝ, ∀ f ∈ zeroSpace (points D),
      ∫ x in ball c R, f x ^ 2 ≤ Cp * ∫ x, ‖fderiv ℝ f x‖ ^ 2 := fun c R => by
    obtain ⟨Cp, hCp⟩ := hP i (x.1 i) (T i) (hc i) (ha i).tendsto (hexit i) c R
    exact ⟨Cp, fun f hf => hCp f ⟨hf.1, hf.2.1, hf.2.2.trans hDi⟩⟩
  -- the members along the subsequence
  have hmem : ∀ χ' : ℂ → ℝ, ContDiff ℝ ∞ χ' → HasCompactSupport χ' → Disjoint (tsupport χ') L →
      ∀ n, dirichletMember D (fun z => χ' z * (g (i + φ n) z - g i z)) := by
    intro χ' hχ' hχ'c hχ'L n
    set j := i + φ n with hj
    obtain ⟨k, hk⟩ := (hx j).2.1
    set e : PlaneRay := (F x j).2 with he
    have hek : e = liftRay ((x.1 j).noLift (T j)) k := by rw [hk, hF1 j]
    have h12 : T i ≤ T j := hΓle j (hij n)
    have hgeo : e.geometricTo (T j) := hek ▸ liftRay_geometric
      (IGBlueprint.Lib.N26_1.geometricTo_noLift (ha j).2.1.1) k
    have hco : e.coherentTo (T j) := by
      rw [hek]
      refine IGBlueprint.PrintedIV.Same.coherentTo_liftRay ?_ k
      rw [IGBlueprint.Lib.N26_1.noLift_eq_absolute_addIndex]
      exact IGBlueprint.Lib.N26_1Fin.coherentTo_addIndex _ _
        (coherentTo_absolute (ha j).2.1.2 le_rfl)
    have heη : e.η = fun v => (x.1 j).η (min (T j) v) := by
      rw [hek]
      rfl
    have hec : Continuous e.η := heη ▸ (hc j).comp (continuous_const.min continuous_id)
    have hFabs : ∀ n, i ≤ n → (F x n).2.absolute (T i) = (F x i).2 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        have h := (hxF i).2.1
        rw [hF1 i] at h
        rw [← h, UpTo.absolute_absolute, min_self]
      | succ n hn ih =>
        have h := (hxF n).2.1
        rw [hF1 n] at h
        rw [← ih, ← h, UpTo.absolute_absolute, min_eq_right (hΓle n hn)]
    have habs : e.absolute (T i) = (F x i).2 := hFabs j (hij n)
    have htj : e.trace (T j) = Γ j := by rw [he, ← hF1 j, htr j]
    have hti : e.trace (T i) = Γ i := by
      have h : (e.absolute (T i)).trace (T i) = Γ i := by rw [habs, ← hF1 i, htr i]
      rwa [trace_absolute, min_self] at h
    have hMi : (e.absolute (T i)).grounded p m (T i) (Mi i x) := by
      rw [habs, ← hF1 i]
      exact (hxF i).2.2
    have hMj : e.grounded p m (T j) (Mi j x) := by
      rw [he, ← hF1 j]
      exact (hxF j).2.2
    have hLs : e.η '' Icc (T i) (T j) ⊆ L := by
      rintro z ⟨v, hv, rfl⟩
      refine subset_closure (mem_iUnion.2 ⟨j, v, hv, ?_⟩)
      rw [heη]
      show _ = (x.1 j).η (min (T j) v)
      rw [min_eq_right hv.2]
    have hei : e.η (T i) = (x.1 i).η (T i) := by
      rw [heη]
      show (x.1 j).η (min (T j) (T i)) = _
      rw [min_eq_right h12, hηik i j (hij n) _ le_rfl]
    have hej : e.η (T j) = (x.1 j).η (T j) := by
      rw [heη]
      show (x.1 j).η (min (T j) (T j)) = _
      rw [min_self]
    refine dirichletMember_diff hU hp h12 hgeo hco hec (htj ▸ hΓU j) hMi hMj (gi := g i)
      (gj := g j) (by rw [hti]; exact hg i) (by rw [hti]; exact hgr i) (by rw [htj]; exact hg j)
      (by rw [htj]; exact hgr j) hL hLs D (by rw [hti]; exact hAA) (fun t ht => ?_) hχ' hχ'c hχ'L
    rcases ht with rfl | rfl
    · exact hP i e (T i) hec hgeo.1 (by rw [hei]; exact hexit i)
    · exact hP j e (T j) hec hgeo.1 (by rw [hej]; exact hexit j)
  -- the convergence at the rational points
  have hrat : ∀ a b : ℚ, (⟨a, b⟩ : ℂ) ∈ points D →
      Tendsto (fun n => g (i + φ n) ⟨a, b⟩ - g i ⟨a, b⟩) atTop
        (𝓝 (gM ⟨a, b⟩ - g i ⟨a, b⟩)) := by
    intro a b hz
    refine Tendsto.sub_const ?_ _
    set z : ℂ := ⟨a, b⟩ with hzdef
    obtain ⟨δ, hδ, hδD⟩ := nhds_basis_closedBall.mem_iff.1 (D.isOpen.mem_nhds hz)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    set r : ℝ := 1 / ((n : ℝ) + 1) with hr
    have hr0 : 0 < r := by positivity
    have hcl : closedBall z r ⊆ points D := (closedBall_subset_closedBall hn.le).trans hδD
    have hzU : closedBall z r ⊆ points U := hcl.trans hDU
    have hsupp : tsupport (bumpTest U z r) ⊆ points D := by
      rw [coe_bumpTest hr0 hzU]
      exact (tsupport_ringBump z hr0).trans hcl
    have hM : M x (bumpTest U z r) = gM z := by
      rw [hgMr _ hsupp, coe_bumpTest hr0 hzU]
      exact integral_mul_ringBump D.isOpen hgM hr0 hcl
    have hMj : ∀ j, i ≤ j → Mi j x (bumpTest U z r) = g j z := fun j hj => by
      rw [hgr j _ (hsupp.trans (hDj j hj)), coe_bumpTest hr0 hzU]
      exact integral_mul_ringBump (U.isOpen.sdiff (hΓc j).isClosed) (hg j) hr0
        (hcl.trans (hDj j hj))
    rw [← hM]
    refine ((hxb a b n).comp (tendsto_atTop_mono (fun n => ?_) hφ.tendsto_atTop)).congr
      fun n => hMj _ (hij n)
    exact Nat.le_add_left _ _
  have huh : ∀ n, IGBlueprint.Harmonic (points D) (fun z => g (i + φ n) z - g i z) :=
    fun n z hz => (hg (i + φ n) z (hDj _ (hij n) hz)).sub (hg i z (hDi hz))
  have hvh : IGBlueprint.Harmonic (points D) (fun z => gM z - g i z) :=
    fun z hz => (hgM z hz).sub (hg i z (hDi hz))
  refine dirichletMember_of_local hC (hZ D hDU) hne hPD huh hvh hL hmem s hB
    (fun n b hb => ?_) hrat hχ hχc hχL hcover
  exact (lintegral_mono_set (inter_subset_inter_left _ hDi)).trans (hbound n b hb)

/-- **The second half of the values of the mean given the whole path**, on the Caccioppoli
inequality. -/
theorem printedTailValuesClosure (hC : CaccioppoliStmt) : PrintedTailValuesClosureStmt := by
  intro p hp hfl U m hU W hW J hJ F Mi M hlaw hlift
  have h : ExitLiftsEnd p m W J (fun _ => ⊤) F := fun i => by
    obtain ⟨N, h1, h2⟩ := hlift i
    exact ⟨N, h1, h2.mono fun x h _ => h⟩
  filter_upwards [printedTailValuesEnd hC p hp hfl U m hU W hW J hJ _ F Mi M hlaw h] with x hx
  exact hx fun _ => le_top

end IGBlueprint.PrintedIV.Tail
