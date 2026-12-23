import IGBlueprint.Lib.N37_4FinTipFib
import IGBlueprint.Lib.N37_4FinGrpMst
import IGBlueprint.Lib.N30_5FinMk

/-!
# Node 37.4: the field given the second ray up to a time, in the fibres

`Tl U l t q = min t (exit of q from its level l)`, `Rc`: the ray up to this time, in codes. `kernel_times`: for almost every first ray the
conditional law of the field given `Rc` has the Green form of the complement of both rays, with a harmonic mean, for all levels and all
rational times. `cov_times`: this Green form is continuous and nonincreasing in the time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

/-- A time, stopped at the exit from the level `l`. -/
def Tl (U : Window) (l : ℕ) (t : ℝ) (q : Ray) : ℝ := min t (Ray.endTime U q l)

/-- The second ray up to the time `Tl U l t`, in codes. -/
def Rc (U : Window) (l : ℕ) (t : ℝ) (y : MaxPair U) : ℝ × N28_2Fin.RayStd :=
  (Tl U l t y.1, N28_2Fin.encR ((RayCut.cut (Tl U l t y.1)).sample y.1))

/-- The complement of the first ray and of the second ray up to a time. -/
def Wn (U : Window) (a q : Ray) (τ : ℝ) : Window := win (points U \ (Ray.rangeAt U 0 a ∪ (RayCut.cut τ).pointsSeen U 0 q))

theorem Wn_le {U : Window} {a q : Ray} {τ : ℝ} : Wn U a q τ ≤ U := fun _ hz => (interior_subset hz).1

variable {p : Seed} {U : Window} {θ : Fin 2 → ℝ} {m : ℂ → ℝ} {Q : Measure (Spc U)}

/-- The cut of the second ray. -/
def cutAt (U : Window) (l : ℕ) (t : ℝ) (z : Spc U) : RayCut := .cut (Tl U l t z.2.1)

theorem obs_t (hd : (can U p θ).valid Q m) (l : ℕ) (t : ℝ) : N30_5Fin.Obs Q (N37_2Fin.rn (can U p θ) m (cutAt U l t)) := by
  refine ⟨N37_2Fin.samples_sv hd, ?_, N37_2Fin.escapes_rn hd⟩
  obtain ⟨hγ, hrg⟩ := N30_2FinG.ae_rays (N37_2Fin.samples_sv hd)
  refine N30_5FinMk.adapted_fixed hγ hrg (N37_2Fin.adapted_rn (S := fun _ => .seed) hd (stop_seed (can U p θ) Q)) 1 (fun x k hk => ?_) fun k hk => ?_
  · have : k = 0 := Fin.ext (Nat.lt_one_iff.1 hk)
    subst this; rfl
  · have : k = 1 := Fin.ext (le_antisymm (Nat.lt_succ_iff.1 k.2) hk)
    subst this
    refine ⟨1, cutAt U l t, Or.inr ⟨t, l, fun x => ?_⟩, fun x => rfl⟩
    show RayCut.cut _ = RayCut.cut _
    congr 1
    show min t _ = min t _
    congr 1
    show Ray.endTime U x.2.1 l = Ray.endTime (around (N37_2Fin.sv (can U p θ) m).b.U ((N37_2Fin.sv (can U p θ) m).z 1)) x.2.1 l
    rw [N37_2Fin.around_z]

theorem compl_t (hd : (can U p θ).valid Q m) (l : ℕ) (t : ℝ) : ∀ᵐ z ∂Q,
    (N37_2Fin.rn (can U p θ) m (cutAt U l t)).complement z = Wn U z.1 z.2.1 (Tl U l t z.2.1) ∧
    points (Wn U z.1 z.2.1 (Tl U l t z.2.1)) =
      points U \ (Ray.rangeAt U 0 z.1 ∪ (RayCut.cut (Tl U l t z.2.1)).pointsSeen U 0 z.2.1) := by
  filter_upwards [N30_5Fin.ae_rel (N30_5Fin.closedFull _ _) (obs_t hd l t)] with x H
  have h1 : (⋃ j, ((N37_2Fin.rn (can U p θ) m (cutAt U l t)).s x j).seen (N37_2Fin.sv (can U p θ) m).b.U (N37_2Fin.sv (can U p θ) m).z
      ((N37_2Fin.rn (can U p θ) m (cutAt U l t)).γ x)) =
      Ray.rangeAt U 0 x.1 ∪ (RayCut.cut (Tl U l t x.2.1)).pointsSeen U 0 x.2.1 := by
    ext w; simp only [mem_iUnion, Fin.exists_fin_two]; rfl
  have h2 := H.compl
  rw [h1] at h2
  have h3 : points (Wn U x.1 x.2.1 (Tl U l t x.2.1)) =
      points U \ (Ray.rangeAt U 0 x.1 ∪ (RayCut.cut (Tl U l t x.2.1)).pointsSeen U 0 x.2.1) := by
    have ho : IsOpen (points ((N37_2Fin.rn (can U p θ) m (cutAt U l t)).complement x)) := (TopologicalSpace.Opens.isOpen _)
    rw [h2] at ho
    exact ho.interior_eq
  exact ⟨SetLike.coe_injective (h2.trans h3.symm), h3⟩

theorem aem_rc (hd : (can U p θ).valid Q m) (l : ℕ) (t : ℝ) : AEMeasurable (fun z : Spc U => Rc U l t z.2) Q := by
  obtain ⟨hγ, hrg⟩ := N30_2FinG.ae_rays (N37_2Fin.samples_sv hd)
  have h1 : AEMeasurable (fun z : Spc U => Tl U l t z.2.1) Q := by
    have h2 := N30_5FinMk.aemeasurable_et hγ hrg 1 l
    refine aemeasurable_const.min (h2.congr (ae_of_all _ fun x => ?_))
    show Ray.endTime (around (N37_2Fin.sv (can U p θ) m).b.U ((N37_2Fin.sv (can U p θ) m).z 1)) x.2.1 l = _
    rw [N37_2Fin.around_z]
  have h3 : AEMeasurable (cutAt U l t) Q := N25_1Fin.measurable_cutOf.comp_aemeasurable h1
  have h4 := N37_2Fin.aem_shown hd 1 h3
  refine h1.prodMk (N28_2Fin.measurable_encR.comp_aemeasurable (h4.congr (ae_of_all _ fun x => ?_)))
  show N37_2Fin.shown _ (.cut _) = _
  exact ite_eq_right (by simp)

/-- **The Green form given the second ray up to a time.** -/
theorem green_t (hd : (can U p θ).valid Q m) (l : ℕ) (t : ℝ) : ∃ M : Spc U → Fld U,
    (∀ᵐ z ∂Q, HarmonicDist (M z) (points (Wn U z.1 z.2.1 (Tl U l t z.2.1)))) ∧
    GreenGiven Q (readSigma Q fun z => (z.1, Rc U l t z.2)) (fun z => z.2.2) M fun z => points (Wn U z.1 z.2.1 (Tl U l t z.2.1)) := by
  have hQ := isProb hd
  set r := N37_2Fin.rn (can U p θ) m (cutAt U l t) with hr
  have ho := obs_t hd l t
  obtain ⟨M, hM1, hM2, hM3⟩ := N30_5FinMk.marked_core ho.1 ho.2.1 (ae_of_all _ fun x => ⟨0, by show RayCut.full ≠ .seed; simp⟩)
  have hesc : ∀ᵐ x ∂Q, x ∈ N30_5Fin.esc r := by
    filter_upwards [N37_2Fin.ae_escapes hd] with x hx
    exact Or.inr fun j _ => hx _
  have hfield : r.field = fun z => z.2.2 := funext fun x => by
    have ho : r.origin x = 0 := N37_2Fin.origin_zero (N37_2Fin.ne_top hd) _ _ _
    show shift _ (-(r.origin x : ℝ) * p.r) = _
    rw [ho, Int.cast_zero, neg_zero, zero_mul, N21_2Fin.shift_zero]; rfl
  have hsig : readSigma Q r.R = readSigma Q fun z : Spc U => (z.1, Rc U l t z.2) := by
    refine N24_3Fin.readSigma_eq
      (G := fun L : Reports 2 => ((N30_2Rec.entry L 0).2.2.2, (N30_2Meas.tcv (N30_2Rec.entry L 1).2.1, N28_2Fin.encR (N30_2Rec.entry L 1).2.2.2)))
      (G' := fun y : Ray × ℝ × N28_2Fin.RayStd => [(0, .full, true, y.1), (1, .cut y.2.1, true, N28_2Fin.decR y.2.2)]) ?_ ?_ ?_ ?_
    · have h0 : ∀ j, Measurable fun L : Reports 2 => (N30_2Rec.entry L j).2 := fun j => measurable_snd.comp (N30_2Rec.measurable_entry j)
      exact (measurable_snd.comp (measurable_snd.comp (h0 0))).prodMk ((N30_2Meas.measurable_tcv.comp (measurable_fst.comp (h0 1))).prodMk
        (N28_2Fin.measurable_encR.comp (measurable_snd.comp (measurable_snd.comp (h0 1)))))
    · exact N30_4FinCur.measurable_two (f := fun y : Ray × ℝ × N28_2Fin.RayStd => ((0, RayCut.full, true, y.1) : N30_2Rec.Entry 2))
        (g := fun y => (1, RayCut.cut y.2.1, true, N28_2Fin.decR y.2.2))
        (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_fst)))
        (measurable_const.prodMk ((N25_1Fin.measurable_cutOf.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_const.prodMk
          (N28_2Fin.measurable_decR.comp (measurable_snd.comp measurable_snd)))))
    · refine ae_of_all _ fun x => ?_
      rw [hr, N37_2Fin.record_eq hd]
      show (x.1, Tl U l t x.2.1, N28_2Fin.encR ((RayCut.cut (Tl U l t x.2.1)).sample x.2.1)) =
        (x.1, Tl U l t x.2.1, N28_2Fin.encR (if RayCut.cut (Tl U l t x.2.1) = .seed then default else _))
      rw [ite_eq_right (by simp)]; rfl
    · filter_upwards [(N37_2Fin.ae_rg hd).2] with x hx
      rw [hr, N37_2Fin.record_eq hd]
      have e := N28_2Fin.decR_encR (γ := (RayCut.cut (Tl U l t x.2.1)).sample x.2.1) fun n => N22_1Fin.good_absolute (((hx 1).adm n).good) _
      show [(0, RayCut.full, true, x.1), (1, cutAt U l t x, true, if cutAt U l t x = .seed then default else (cutAt U l t x).sample x.2.1)] =
        [(0, RayCut.full, true, x.1), (1, RayCut.cut (Tl U l t x.2.1), true,
          N28_2Fin.decR (N28_2Fin.encR ((RayCut.cut (Tl U l t x.2.1)).sample x.2.1)))]
      rw [e, ite_eq_right (by unfold cutAt; simp)]
      rfl
  have hc := compl_t hd l t
  refine ⟨M, ?_, ?_, ?_, fun φ => ?_⟩
  · filter_upwards [hM2, hesc, hc] with x h1 h2 h3
    rw [← h3.1]; exact h1 h2
  · obtain ⟨h1, f, hf, hfe⟩ := hM1
    exact (hf.comp_aemeasurable h1).congr hfe
  · obtain ⟨h1, f, hf, hfe⟩ := hM1
    intro B hB
    rw [← hsig]
    refine ⟨(fun x => f (h1.mk r.R x)) ⁻¹' B, N30_2Fin.meas_mk h1 hf hB, ?_⟩
    filter_upwards [hfe, h1.ae_eq_mk] with x h2 h3
    show M x ∈ B ↔ f (h1.mk r.R x) ∈ B
    rw [← h3, h2]
  · filter_upwards [hM3 φ, hesc, hc] with x h1 h2 h3
    rw [← hsig, ← h3.1]
    have := h1 h2
    rw [hfield] at this
    exact this

/-- **The Green form along the second ray** is continuous and nonincreasing up to each exit. -/
theorem cov_times (hd : (can U p θ).valid Q m) : ∀ᵐ z ∂Q, ∀ (φ : Test U) (l : ℕ),
    (Continuous fun t => greenCov (points (Wn U z.1 z.2.1 (Tl U l t z.2.1))) φ φ) ∧
    ∀ t t', t ≤ t' → 0 ≤ greenCov (points (Wn U z.1 z.2.1 (Tl U l t' z.2.1))) φ φ ∧
      greenCov (points (Wn U z.1 z.2.1 (Tl U l t' z.2.1))) φ φ ≤ greenCov (points (Wn U z.1 z.2.1 (Tl U l t z.2.1))) φ φ := by
  have hrel : ∀ᵐ z ∂Q, points U ∩ closure (Ray.rangeAt U 0 z.1) ⊆ Ray.rangeAt U 0 z.1 := by
    filter_upwards [N30_5Fin.ae_rel (N30_5Fin.closedFull _ _) (obs_t hd 0 0)] with x H
    exact H.closed 0
  filter_upwards [N30_5Fin.cutCov (N37_2Fin.sv (can U p θ) m) Q _ _ (N37_2Fin.samples_sv hd), N37_2Fin.ae_escapes hd, hrel,
    (N37_2Fin.ae_rg hd).2] with z h1 h2 h3 h4 φ l
  let s₀ : Schedule 2 2 := ![⟨0, .full, true⟩, ⟨1, .seed, true⟩]
  have h5 := h1 2 s₀ 1 (fun j => by fin_cases j <;> trivial) (Or.inr fun k _ => h2 _) φ
  have key : ∀ t, points (Schedule.outside (N37_2Fin.sv (can U p θ) m).b.U (N37_2Fin.sv (can U p θ) m).z ((can U p θ).γ z)
      (Function.update s₀ 1 ⟨1, .cut (Tl U l t z.2.1), true⟩)) = points (Wn U z.1 z.2.1 (Tl U l t z.2.1)) := fun t => by
    have hT : IsClosed ((RayCut.cut (Tl U l t z.2.1)).pointsSeen U 0 z.2.1) :=
      (N30_2FinE.seen_compact (U := U) (w := 0) (c := .cut (Tl U l t z.2.1)) (by rw [N25_6Fin.around_zero]; exact h4 1)
        (show Ray.live (around U 0) _ _ by rw [N25_6Fin.around_zero]; exact ⟨l, min_le_right _ _⟩) (by simp)).isClosed
    have hR : points U \ closure (Ray.rangeAt U 0 z.1) = points U \ Ray.rangeAt U 0 z.1 :=
      Subset.antisymm (sdiff_subset_sdiff_right subset_closure) fun w hw => ⟨hw.1, fun h => hw.2 (h3 ⟨hw.1, h⟩)⟩
    have e1 : points U \ (Ray.rangeAt U 0 z.1 ∪ (RayCut.cut (Tl U l t z.2.1)).pointsSeen U 0 z.2.1) =
        points U \ (closure (Ray.rangeAt U 0 z.1) ∪ (RayCut.cut (Tl U l t z.2.1)).pointsSeen U 0 z.2.1) := by
      rw [← sdiff_sdiff, ← sdiff_sdiff, hR]
    have e2 : points (Wn U z.1 z.2.1 (Tl U l t z.2.1)) =
        points U \ (closure (Ray.rangeAt U 0 z.1) ∪ (RayCut.cut (Tl U l t z.2.1)).pointsSeen U 0 z.2.1) := by
      show interior _ = _
      rw [e1]
      exact (U.isOpen.sdiff (isClosed_closure.union hT)).interior_eq
    rw [N30_5FinMkCov.points_upd, e2]
    show points U \ (_ ∪ closure ((RayCut.cut (Tl U l t z.2.1)).pointsSeen U 0 z.2.1)) = _
    rw [hT.closure_eq]
    have e3 : (⋃ k ∈ {k : Fin 2 | k ≠ 1}, (s₀ k).seen U (N37_2Fin.sv (can U p θ) m).z ((can U p θ).γ z)) = Ray.rangeAt U 0 z.1 := by
      ext w
      simp only [mem_iUnion, exists_prop, Fin.exists_fin_two, mem_ofPred_eq]
      constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact h
        · exact absurd rfl h
      · exact fun h => Or.inl ⟨by decide, h⟩
    exact congrArg (fun S => points U \ (closure S ∪ (RayCut.cut (Tl U l t z.2.1)).pointsSeen U 0 z.2.1)) e3
  have hv : ∀ t, greenCov (points (Schedule.outside (N37_2Fin.sv (can U p θ) m).b.U (N37_2Fin.sv (can U p θ) m).z ((can U p θ).γ z)
      (Function.update s₀ 1 ⟨1, .cut (min t (Ray.endTime (around (N37_2Fin.sv (can U p θ) m).b.U ((N37_2Fin.sv (can U p θ) m).z 1)) z.2.1 l)),
        true⟩))) φ φ = greenCov (points (Wn U z.1 z.2.1 (Tl U l t z.2.1))) φ φ := fun t => by
    rw [N37_2Fin.around_z]
    exact congrArg (fun S => greenCov S φ φ) (key t)
  refine ⟨(h5.1 l).congr fun t => hv t, fun t t' htt => ?_⟩
  have h6 := h5.2.1 l t t' htt
  rw [← hv t, ← hv t']
  exact h6

/-- **The kernel at a time, for one first ray `a` and the conditional law `J`.** -/
def KerT (U : Window) (a : Ray) (J : Measure (MaxPair U)) (l : ℕ) (t : ℝ) : Prop :=
  ∃ κ : ℝ × N28_2Fin.RayStd → Measure (Fld U), Given J (Rc U l t) Prod.snd κ ∧ ∀ᵐ y ∂J,
    points (Wn U a y.1 (Tl U l t y.1)) = points U \ (Ray.rangeAt U 0 a ∪ (RayCut.cut (Tl U l t y.1)).pointsSeen U 0 y.1) ∧
    ∃ M : Fld U, HarmonicDist M (points (Wn U a y.1 (Tl U l t y.1))) ∧ Gau (Wn U a y.1 (Tl U l t y.1)) (κ (Rc U l t y)) id M

/-- **The kernels at all rational times.** -/
theorem kernel_times {K : Ray → Measure (MaxPair U)} (hd : (can U p θ).valid Q m) (hK : Given Q Prod.fst Prod.snd K) :
    ∀ᵐ z ∂Q, ∀ (l : ℕ) (t : ℚ), KerT U z.1 (K z.1) l t := by
  have hQ := isProb hd
  have hU : LQGMetric.ZBAdmissible U := hd.2.2.1.1.2
  have : Nonempty (MaxPair U) := ⟨(default, 0)⟩
  have : Nonempty (Fld U) := ⟨0⟩
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  refine ae_all_iff.2 fun l => ae_all_iff.2 fun t => ?_
  obtain ⟨M, hM1, hM2⟩ := green_t hd l t
  have hR := aem_rc hd l (t : ℝ)
  have hF : AEMeasurable (fun z : Spc U => (z.1, Rc U l t z.2)) Q := measurable_fst.aemeasurable.prodMk hR
  have hG : AEMeasurable (fun z : Spc U => z.2.2) Q := (measurable_snd.comp measurable_snd).aemeasurable
  have h1 := given_condDistrib (P := Q) hF hG
  set κ := condDistrib (fun z : Spc U => z.2.2) (fun z : Spc U => (z.1, Rc U l t z.2)) Q with hκ
  have h2 := given_fib hK (R := fun z : Spc U => Rc U l t z.2) (G := fun z : Spc U => z.2.2) hR h1
  have hc := compl_t hd l t
  have h3 := N27_3K1.fib_char hU h1 (ae_of_all _ fun z => ⟨TopologicalSpace.Opens.isOpen _, Wn_le (U := U) (a := z.1) (q := z.2.1)⟩) hM2
  have h4 : ∀ᵐ z ∂Q, points (Wn U z.1 z.2.1 (Tl U l t z.2.1)) =
      points U \ (Ray.rangeAt U 0 z.1 ∪ (RayCut.cut (Tl U l t z.2.1)).pointsSeen U 0 z.2.1) ∧
      ∃ M : Fld U, HarmonicDist M (points (Wn U z.1 z.2.1 (Tl U l t z.2.1))) ∧
        Gau (Wn U z.1 z.2.1 (Tl U l t z.2.1)) (κ (z.1, Rc U l t z.2)) id M := by
    filter_upwards [hc, h3, hM1] with z k1 k2 k3
    exact ⟨k1.2, M z, k3, fun φ => k2 φ⟩
  have h5 := ae_fib hK h4
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2, ae_of_ae_map measurable_fst.aemeasurable h5] with z k1 k2
  exact ⟨fun r => κ (z.1, r), k1, k2⟩

/-- **The Green form along the second ray in the fibres.** -/
def CovT (U : Window) (a q : Ray) : Prop := ∀ (φ : Test U) (l : ℕ),
    (Continuous fun t => greenCov (points (Wn U a q (Tl U l t q))) φ φ) ∧
    ∀ t t', t ≤ t' → 0 ≤ greenCov (points (Wn U a q (Tl U l t' q))) φ φ ∧
      greenCov (points (Wn U a q (Tl U l t' q))) φ φ ≤ greenCov (points (Wn U a q (Tl U l t q))) φ φ

theorem cov_fib {K : Ray → Measure (MaxPair U)} (hd : (can U p θ).valid Q m) (hK : Given Q Prod.fst Prod.snd K) :
    ∀ᵐ z ∂Q, ∀ᵐ y ∂K z.1, CovT U z.1 y.1 := by
  have hQ := isProb hd
  exact fibre_can hK (R := fun z => CovT U z.1 z.2.1) (cov_times hd)

end IGBlueprint.Lib.N37_4Fin
