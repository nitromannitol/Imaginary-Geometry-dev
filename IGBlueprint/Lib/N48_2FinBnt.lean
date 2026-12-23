import IGBlueprint.Lib.N48_2FinBdv
import IGBlueprint.Lib.N48_2FinKer

/-!
# Node 48.2: the boundary values for the two disks

`bnd_gen`: the field in the chart of the disk of a mark has the plain law. The disk is read from the rays, thus the mean of the field given the rays
has the plain boundary values in the chart. `bnd₀`: the disk of the mark `i`. `bnd₁`: the disks of the mark `m` for the field with exchanged colors.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Good Ker Reads gfld)
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N36_2Fin (swp law_swp measurable_swp prj arl)
open IGBlueprint.Lib.N36_2Fin.Fie (rw' tr' bas cell fit_len given_prod comp_closed)
open IGBlueprint.Lib.N48_1Fin (Turn)

section Rec
variable {Ω X Y B : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P P' : Measure Ω}

theorem rec_ac {f : Ω → X} {g : Ω → Y} (h : Recovers P f g) (hac : P' ≪ P) : Recovers P' f g := by
  obtain ⟨h1, a, ha, h2⟩ := h
  exact ⟨h1.mono_ac hac, a, ha, hac.ae_le h2⟩

theorem reads_ac {Q : Ω → X} {f : Ω → B} (h : Reads P Q f) (hac : P' ≪ P) : Reads P' Q f := by
  obtain ⟨S, _, hS, g, D, h1, h2, h3⟩ := h
  exact ⟨S, _, hS, g, D, rec_ac h1 hac, hac.ae_le h2, h3⟩

end Rec

/-- The section of the field with exchanged colors. -/
theorem turn_sec {k : ℝ} {F : WPField (sd k).r → PlaneRay} {z : ℂ} {L R : PlaneField → Ray} {h : PlaneField} (g : Good k F z L R h) (t : Turn k z L R h) :
    wallSection k L id (swp k h) = shift h ((((R h).groundIndex - 1 : ℤ) : ℝ) * (sd k).r + π * chi k) := by
  obtain ⟨A, B, N, hA, hB, h1, -, h3⟩ := t.walls
  obtain ⟨b, hb⟩ := g.right
  have n2 := g.world.nR z Good.mem_z
  have e1 : (R h).addIndex (L h).groundIndex = (B.addIndex N).sequence := (Prod.mk.inj h1).2
  have e2 : (R h).addIndex (L h).groundIndex = ((rays F (-π / 2) h z).addIndex (b + (L h).groundIndex)).sequence := by
    rw [hb, PlaneTurn.sequence_addIndex (PlaneRay.addIndex _ b), PlaneTurn.addIndex_addIndex]
  have e3 := congrArg Ray.groundIndex (e1.symm.trans e2)
  rw [N29_7Fin.groundIndex_sequence hB, N29_7Fin.groundIndex_sequence n2] at e3
  have e4 : (R h).groundIndex = -b := by rw [hb]; exact N29_7Fin.groundIndex_sequence n2 b
  rw [h3]
  show shift (shift h (((L h).groundIndex : ℝ) * (sd k).r)) _ = _
  rw [N25_2Pin.shift_shift, e4, show N = b + (L h).groundIndex by omega]
  congr 1
  push_cast; ring

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

namespace Env
variable (E : Env K G F q L R)
include E

/-- The law of the field of the disk. -/
theorem raw_law (a j : ℕ) : (lawAt (dual K) (q a) q j).map (rw' (dual K) (q a) q L R j) = plaw (sd (dual K)) (act (dual K) (q a) q j) • (plainHeights K).law := by
  have := N34_5FinDsk.fin_lawAt (E.base a) j
  have hd : dual (dual K) = K := N18_1Fin.dual_dual E.pos
  have h1 := cell (E.base a) j
  have hp := N34_5FinDsk.prob_plain (dual K)
  have h2 := congrArg (Measure.map Prod.snd) (given_prod h1)
  rw [Measure.map_snd_prod, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (h1.1.prodMk h1.2.1), Measure.map_apply_of_aemeasurable h1.1 .univ] at h2
  rw [hd] at h2
  have h3 : lawAt (dual K) (q a) q j univ = plaw (sd (dual K)) (act (dual K) (q a) q j) := Measure.restrict_apply_univ _
  rw [preimage_univ, h3] at h2
  exact h2

theorem lens_ok (a j : ℕ) : ∀ᵐ h ∂plaw (sd (dual K)), h ∈ act (dual K) (q a) q j → (len (dual K) (q a) q L R j h).valid ∧
    IsConformalBijection (prj (len (dual K) (q a) q L R j h) (q j)) (hWin : Set ℂ) ((len (dual K) (q a) q L R j h).window (q j) : Set ℂ) ∧
    IsComp (points ((ctr (dual K) h).openSide (q j) .right)) (points ((len (dual K) (q a) q L R j h).window (q j))) := by
  filter_upwards [(E.base a).geo] with h G₀ ha
  have hF := fit_len (E.base a).sites G₀ ha
  have hv := hF.1.1.1
  have h1 := N43_5Fin.conf_of_ext (N36_2Fin.disk_data G₀ hF.1).1
  have he : ∀ w ∈ H, localCoord ((len (dual K) (q a) q L R j h).chartAt (q j)) w = prj (len (dual K) (q a) q L R j h) (q j) w := fun w hw => prj_eq hv hw
  exact ⟨hv, ⟨prj_diff hv, h1.2.congr he⟩, G₀.prj_comp j hF.1⟩

/-- **The boundary values in the disk of a mark.** -/
theorem bnd_gen (i m : ℕ) {Y : Type} [MeasurableSpace Y] {Q : PlaneField → Y} {M : PlaneField → PlaneField} {O : PlaneField → Window}
    (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) (hK : Ker (plaw (sd (dual K))) Q (gfld (dual K) (L i)) M O)
    (hharm : ∀ᵐ h ∂plaw (sd (dual K)), HarmonicDist (M h) (points (O h))) (a j : ℕ) {τ : PlaneField → PlaneField} (hτ : Measurable τ)
    (hτl : (plaw (sd (dual K))).map τ = plaw (sd (dual K))) {c : PlaneField → ℝ} (hcm : AEMeasurable c (plaw (sd (dual K))))
    (hsec : ∀ᵐ h ∂plaw (sd (dual K)), wallSection (dual K) (L j) id (τ h) = shift (gfld (dual K) (L i) h) (c h))
    (hdet : ∃ D : Set PlaneField, (∀ᵐ h ∂plaw (sd (dual K)), h ∈ D) ∧ ∀ x ∈ D, ∀ y ∈ D, rc K F q L R i m x = rc K F q L R i m y →
      wal L R j (τ x) = wal L R j (τ y) ∧ c x = c y)
    (hO : ∀ᵐ h ∂plaw (sd (dual K)), points (O h) ⊆ points ((ctr (dual K) (τ h)).openSide (q j) .left) ∪ points ((ctr (dual K) (τ h)).openSide (q j) .right)) :
    ∀ᵐ h ∂plaw (sd (dual K)), τ h ∈ act (dual K) (q a) q j → Bnd K (Sx (len (dual K) (q a) q L R j (τ h)) (q j) (points (O h)))
      ((len (dual K) (q a) q L R j (τ h)).unsigned (dual K) (q j) (shift (M h) (c h))) := by
  have hP := E.prob
  have hk0 : 0 < dual K := by have := E.wide; linarith
  have B := E.base a
  have tr : ∀ {p : PlaneField → Prop}, (∀ᵐ h ∂plaw (sd (dual K)), p h) → ∀ᵐ h ∂plaw (sd (dual K)), p (τ h) := fun {p} hp =>
    ae_of_ae_map hτ.aemeasurable (by rwa [hτl])
  have hmp : MeasurePreserving τ (plaw (sd (dual K))) (plaw (sd (dual K))) := ⟨hτ, hτl⟩
  let l : PlaneField → Lens := fun h => len (dual K) (q a) q L R j (τ h)
  set E₀ : Set PlaneField := τ ⁻¹' act (dual K) (q a) q j with hE₀
  have hAn : NullMeasurableSet (act (dual K) (q a) q j) (plaw (sd (dual K))) := null_act B j
  have hEn : NullMeasurableSet E₀ (plaw (sd (dual K))) := hAn.preimage hmp.quasiMeasurePreserving
  have hac : (plaw (sd (dual K))).restrict E₀ ≪ plaw (sd (dual K)) := Measure.restrict_le_self.absolutelyContinuous
  have hmap : ((plaw (sd (dual K))).restrict E₀).map τ = lawAt (dual K) (q a) q j := by
    obtain ⟨A, -, hA, hAe⟩ := hAn.exists_measurable_superset_ae_eq
    have h1 : (τ ⁻¹' A : Set PlaneField) =ᵐ[plaw (sd (dual K))] E₀ := hmp.quasiMeasurePreserving.preimage_ae_eq hAe
    unfold lawAt
    rw [← Measure.restrict_congr_set h1, ← Measure.restrict_congr_set hAe]
    conv_rhs => rw [← hτl]
    rw [Measure.restrict_map hτ hA]
  have hstd : ∀ {μ : Measure PlaneField}, μ ≪ plaw (sd (dual K)) → N22_1Fin.StdAe μ := fun {μ} hμ => by
    obtain ⟨S, x, y, c, d, h1, h2, h3⟩ := N32_3Fin.std_plaw (dual K)
    exact ⟨S, x, y, c, d, h1, h2, hμ.ae_le h3⟩
  -- the determined quantities
  obtain ⟨D, hD, hDd⟩ := hdet
  obtain ⟨D₁, hD₁, hDd₁⟩ := E.side_eq j
  have hlens := tr (E.lens_ok a j)
  have hd1 : ∀ᵐ h ∂plaw (sd (dual K)), h ∈ D ∩ (τ ⁻¹' D₁ ∩ {h | Geo (dual K) q (L · (τ h)) (R · (τ h)) (ctr (dual K) (τ h))}) := by
    filter_upwards [hD, tr hD₁, tr B.geo] with h h1 h2 h3 using ⟨h1, h2, h3⟩
  have hknown : Known (plaw (sd (dual K))) (readSigma (plaw (sd (dual K))) Q) E₀ := by
    refine (N32_3Fin.known_iff_recovers hK.mean.1).2 (Reads.recovers measurable_id measurable_id (fun _ => rfl) (N32_3Fin.std_plaw _) hQ
      (N32_3Fin.aem_decide hEn) hd1 fun x hx y hy hxy => ?_)
    have h1 := (hDd x hx.1 y hy.1 hxy).1
    have h2 := hDd₁ _ hx.2.1 _ hy.2.1 h1 .right
    have p1 : τ x ∈ act (dual K) (q a) q j ↔ q a ∈ points ((ctr (dual K) (τ x)).openSide (q j) .right) := hx.2.2.prj_act B.sites j
    have p2 : τ y ∈ act (dual K) (q a) q j ↔ q a ∈ points ((ctr (dual K) (τ y)).openSide (q j) .right) := hy.2.2.prj_act B.sites j
    refine decide_eq_decide.2 ?_
    show τ x ∈ act (dual K) (q a) q j ↔ τ y ∈ act (dual K) (q a) q j
    rw [p1, p2, h2]
  have hcode : AEMeasurable (fun h => (l h).chartCode) ((plaw (sd (dual K))).restrict E₀) :=
    AEMeasurable.comp_measurable (g := fun h => (len (dual K) (q a) q L R j h).chartCode) (by rw [hmap]; exact E.code_meas a j) hτ
  have hval : ∀ᵐ h ∂(plaw (sd (dual K))).restrict E₀, (l h).valid := (ae_restrict_iff'₀ hEn).2 (hlens.mono fun h h1 h2 => (h1 h2).1)
  have hl : ∀ x ∈ D, ∀ y ∈ D, rc K F q L R i m x = rc K F q L R i m y → l x = l y ∧ c x = c y := fun x hx y hy hxy => by
    obtain ⟨h1, h2⟩ := hDd x hx y hy hxy
    refine ⟨?_, h2⟩
    show diskAt _ (wal L R j (τ x)) _ _ = diskAt _ (wal L R j (τ y)) _ _
    rw [h1]
  have hsec' : ∀ᵐ h ∂plaw (sd (dual K)), h ∈ E₀ → ∀ T : PlaneField, (l h).unsigned (dual K) (q j) (shift T (c h)) =
      pullAdd hWin (prj (l h) (q j)) (fun w => -chi (dual K) * arl (l h) w + c h) T := by
    filter_upwards [hlens] with h h1 h2 T
    obtain ⟨hv, hf, -⟩ := h1 h2
    have hin : InjOn (l h).project H := fun w hw v hv e => hf.2.injOn hw hv (congrArg (· + q j) e)
    rw [N36_2Fin.uns_eq hk0 hv hin]
    exact pull_shift hf.1 hf.2.injOn (continuousOn_const.mul (prj_lift (z := 0) hv).1) T (c h)
  have hH : AEMeasurable (gfld (dual K) (L i)) (plaw (sd (dual K))) :=
    (N32_3Fin.kernelStep E.flow E.ver (q i) (L i) (R i) (B.left i).2 (B.right i).2).1
  have key := bnd_fib (P := plaw (sd (dual K))) (E := E₀) (ψ := fun h => prj (l h) (q j)) (β := fun h w => -chi (dual K) * arl (l h) w + c h) (K := K) hH hK hharm
    hknown hEn ?_ ?_ ?_ ?_
  · filter_upwards [key, hsec'] with h h1 h2 h3
    rw [h2 h3]
    exact h1 h3
  · filter_upwards [hlens, hO, tr B.geo] with h h1 h2 h3 h4
    obtain ⟨hv, hf, hcomp⟩ := h1 h4
    refine ⟨_, hf, ?_, fun p hp hpc => ?_⟩
    · exact (InteractingSLE.Impl.harmonicOnNhd_const_mul (-chi (dual K)) (N43_3Fin.Rst.lift_harm hf.1 (prj_lift (z := q j) hv))).add
        fun _ _ => InnerProductSpace.harmonicAt_const _
    · rcases h2 hp with h5 | h5
      · exfalso
        obtain ⟨p', h6, h7⟩ := mem_closure_iff.1 hpc _ ((ctr (dual K) (τ h)).openSide (q j) .left).isOpen h5
        exact disjoint_left.1 (h3.prj_disj B.sites j) h6 (SphereTopology.isComp_subset hcomp h7)
      · exact comp_closed hcomp h5 hpc
  · exact fun w hw => Reads.recovers measurable_id measurable_id (fun _ => rfl) (hstd hac) (reads_ac hQ hac) (prj_meas hcode hval (q j) hw) (hac.ae_le hD)
      fun x hx y hy hxy => by rw [(hl x hx y hy hxy).1]
  · exact fun w hw => Reads.recovers measurable_id measurable_id (fun _ => rfl) (hstd hac) (reads_ac hQ hac)
      (((arl_meas hcode hval hw).const_mul _).add (hcm.mono_ac hac)) (hac.ae_le hD) fun x hx y hy hxy => by
        rw [(hl x hx y hy hxy).1, (hl x hx y hy hxy).2]
  · have h1 : (fun h => rw' (dual K) (q a) q L R j (τ h)) =ᵐ[(plaw (sd (dual K))).restrict E₀]
        fun h => pullAdd hWin (prj (l h) (q j)) (fun w => -chi (dual K) * arl (l h) w + c h) (gfld (dual K) (L i) h) := by
      refine (ae_restrict_iff'₀ hEn).2 ?_
      filter_upwards [hsec', hsec] with h h1 h2 h3
      rw [← h1 h3, ← h2]; rfl
    rw [← Measure.map_congr h1]
    have h2 := (cell B j).2.1
    rw [← hmap] at h2
    have h3 := AEMeasurable.map_map_of_aemeasurable h2 hτ.aemeasurable
    rw [hmap] at h3
    refine h3.symm.trans ?_
    rw [E.raw_law a j, hmp.measure_preimage hAn]

/-- The complement of the rays is in the sides of the contour. -/
theorem off_sub (i m : ℕ) : ∀ᵐ h ∂plaw (sd (dual K)), points (off4 F (q i) (q m) h) =
    (points ((ctr (dual K) h).openSide (q i) .left) ∪ points ((ctr (dual K) h).openSide (q i) .right)) ∩
      (points ((ctr (dual K) h).openSide (q m) .left) ∪ points ((ctr (dual K) h).openSide (q m) .right)) := by
  filter_upwards [E.good i, E.good m] with h h1 h2 using off4_eq h1 h2

/-- The constant for the field with exchanged colors. -/
def _root_.IGBlueprint.Lib.N48_2Fin.c₁ (K : ℝ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : ℝ :=
  (((R m h).groundIndex - (L i h).groundIndex - 1 : ℤ) : ℝ) * period (dual K) + π * chi (dual K)

variable {i m : ℕ} {Y : Type} [MeasurableSpace Y] {Q : PlaneField → Y} {M : PlaneField → PlaneField}

/-- **The boundary values in the disk of the mark `i`.** -/
theorem bnd₀ (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) (hK : Ker (plaw (sd (dual K))) Q (gfld (dual K) (L i)) M (off4 F (q i) (q m)))
    (hharm : ∀ᵐ h ∂plaw (sd (dual K)), HarmonicDist (M h) (points (off4 F (q i) (q m) h))) (b : ℕ) :
    ∀ᵐ h ∂plaw (sd (dual K)), h ∈ act (dual K) (q b) q i → Bnd K (Sx (lE K b q L R i h) (q i) (points (off4 F (q i) (q m) h)))
      ((lE K b q L R i h).unsigned (dual K) (q i) (M h)) := by
  obtain ⟨D, hD, h1⟩ := E.det_rec i i m
  have h := E.bnd_gen i m hQ hK hharm b i measurable_id Measure.map_id (c := fun _ => 0) aemeasurable_const
    (ae_of_all _ fun h => (N25_2Pin.shift_zero _).symm) ⟨D, hD, fun x hx y hy hxy => ⟨(h1 x hx y hy hxy).1.1, rfl⟩⟩
    ((E.off_sub i m).mono fun h h2 => by rw [h2]; exact inter_subset_left)
  filter_upwards [h] with h h2 h3
  have h4 := h2 h3
  rw [N25_2Pin.shift_zero] at h4
  exact h4

/-- **The boundary values in the disks of the mark `m`** for the field with exchanged colors. -/
theorem bnd₁ (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) (hK : Ker (plaw (sd (dual K))) Q (gfld (dual K) (L i)) M (off4 F (q i) (q m)))
    (hharm : ∀ᵐ h ∂plaw (sd (dual K)), HarmonicDist (M h) (points (off4 F (q i) (q m) h))) :
    ∀ᵐ h ∂plaw (sd (dual K)), ∀ a, swp (dual K) h ∈ act (dual K) (q a) q m →
      Bnd K (Sx (len (dual K) (q a) q L R m (swp (dual K) h)) (q m) (points (off4 F (q i) (q m) h)))
        ((len (dual K) (q a) q L R m (swp (dual K) h)).unsigned (dual K) (q m) (shift (M h) (c₁ K L R i m h))) := by
  obtain ⟨D, hD, h1⟩ := E.det_rec i i m
  refine ae_all_iff.2 fun a => ?_
  have hc : AEMeasurable (c₁ K L R i m) (plaw (sd (dual K))) := by
    have m1 : AEMeasurable (fun h => (R m h).groundIndex) (plaw (sd (dual K))) :=
      N48_1Fin.ground_aem ((E.base a).right m).1.aemeasurable ((E.good m).mono fun h g => ⟨_, g.right.choose, g.world.nR _ Good.mem_z, g.right.choose_spec⟩)
    have m2 : AEMeasurable (fun h => (L i h).groundIndex) (plaw (sd (dual K))) :=
      N48_1Fin.ground_aem ((E.base a).left i).1.aemeasurable ((E.good i).mono fun h g => ⟨_, g.left.choose, g.world.nL _ Good.mem_z, g.left.choose_spec⟩)
    exact (((measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp_aemeasurable ((m1.sub m2).sub_const 1)).mul_const _).add_const _
  refine E.bnd_gen i m hQ hK hharm a m (measurable_swp E.flow) (law_swp E.flow) hc ?_ ?_ ?_
  · filter_upwards [E.good m, E.turn m] with h g t
    rw [turn_sec g t]
    show _ = shift (shift h (((L i h).groundIndex : ℝ) * (sd (dual K)).r)) _
    rw [N25_2Pin.shift_shift, c₁, show period (dual K) = (sd (dual K)).r from (sd_r E.flow).symm]
    congr 1
    push_cast; ring
  · refine ⟨D, hD, fun x hx y hy hxy => ⟨(h1 x hx y hy hxy).1.2.2, ?_⟩⟩
    unfold c₁; rw [(h1 x hx y hy hxy).2.1.2]
  · have hP := E.prob
    have g' : ∀ᵐ h ∂plaw (sd (dual K)), Turn (dual K) (q m) (L m) (R m) (swp (dual K) h) :=
      ae_of_ae_map (measurable_swp E.flow).aemeasurable (by rw [law_swp E.flow]; exact E.turn m)
    filter_upwards [E.off_sub i m, E.turn m, g'] with h h2 t t'
    have h3 := t'.opn
    rw [N48_1Fin.ctr_two E.flow] at h3
    rw [h2, ← t.opn, h3]
    exact inter_subset_right.trans (union_comm _ _).subset

end Env
end IGBlueprint.Lib.N48_2Fin
