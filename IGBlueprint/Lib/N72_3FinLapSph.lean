import IGBlueprint.Lib.N72_3FinLapUni
import IGBlueprint.Lib.N72_3FinTop

/-!
# Node 72.3: the disks of a band in the coordinate of the cover

`dn w = exchange (pt w)`, `cu` its inverse off `pt 0`. `wal W s` is the wall `s` in this coordinate. `bank_par`: the chart of a disk of a band runs along the
side `s` of the disk from the exit to the entrance, so with increasing parameter of the wall.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_3Fin.Lap

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (between_arc mem_arc arc_split prec_iff run_mem trace_ends)
open IGBlueprint.Lib.N57_2Fin (rim_of band_closed disk_rim)

def dn (w : ℂ) : Sph := exchange (pt w)
def cu (x : Sph) : ℂ := value (exchange x)

theorem dn_cont : Continuous dn := N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe

theorem cu_dn (w : ℂ) : cu (dn w) = w := by unfold cu dn; rw [N3_2.exchange_exchange]; rfl

theorem dn_inj : Function.Injective dn := fun w w' h => by rw [← cu_dn w, h, cu_dn]

theorem dn_cu {x : Sph} (hx : x ≠ pt 0) : dn (cu x) = x := by
  unfold cu dn
  rw [N59_2Fin.exchange_eq hx, N59_2Fin.value_pt, ← N59_2Fin.exchange_eq hx, N3_2.exchange_exchange]

theorem dn_ne (w : ℂ) : dn w ≠ pt 0 := fun h => by
  have h1 := congrArg exchange h
  unfold dn at h1
  rw [N3_2.exchange_exchange, N33_1Fin.exchange_zero] at h1
  exact OnePoint.coe_ne_infty _ h1

theorem cu_inj {x y : Sph} (hx : x ≠ pt 0) (hy : y ≠ pt 0) (h : cu x = cu y) : x = y := by rw [← dn_cu hx, h, dn_cu hy]

theorem cu_cont {x : Sph} (hx : x ≠ pt 0) : ContinuousAt cu x := by
  refine ContinuousAt.comp (g := value) (N59_2Fin.continuousAt_value' ?_) N17_2Rev.continuous_exchange.continuousAt
  rw [N59_2Fin.exchange_eq hx]; exact OnePoint.coe_ne_infty _

theorem cu_pole : cu pole = 0 := by unfold cu; rw [N33_1Fin.exchange_pole]; rfl

theorem dn_north : dn (-Complex.I) = north (-1) := by
  unfold dn north
  rw [N33_1Fin.exchange_pt (neg_ne_zero.2 Complex.I_ne_zero)]
  congr 1; simp

/-- The points of the filling of a curve are separated from the lower half-plane. -/
theorem cl_fl {J : Set ℂ} {x : Sph} (hJ : ∀ z ∈ J, 0 ≤ z.im) (h : x ∈ coverFill (dn '' J)) (hx : x ≠ pt 0) : cu x ∈ fl J := fun h1 => by
  apply h
  have h2 : IsPreconnected (dn '' connectedComponentIn Jᶜ (-Complex.I)) := isPreconnected_connectedComponentIn.image _ dn_cont.continuousOn
  rw [← dn_north]
  have h3 : (-Complex.I) ∈ Jᶜ := fun h => absurd (hJ _ h) (by simp)
  refine h2.subset_connectedComponentIn ⟨_, mem_connectedComponentIn h3, rfl⟩ ?_ ⟨_, h1, dn_cu hx⟩
  rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
  exact connectedComponentIn_subset _ _ hw (dn_inj e ▸ hw')

/-- The time of a point on a simple curve is continuous. -/
theorem time_cont {c : Curve} (hc : c.Simple) {G : ℝ → Sph} {β : ℝ → ℝ} {S : Set ℝ} (hG : ContinuousOn G S) (hβ : ∀ y ∈ S, β y ∈ Icc (0 : ℝ) 1)
    (h : ∀ y ∈ S, c.run (β y) = G y) : ContinuousOn β S := by
  let κ : Icc (0 : ℝ) 1 → Sph := fun t => c.run t
  have h1 : Continuous κ := (N17_2Window.continuous_run c).comp continuous_subtype_val
  have h2 : Function.Injective κ := fun t t' e => Subtype.ext (hc t.2 t'.2 e)
  have h3 := (h1.isClosedEmbedding h2).isInducing
  let U : S → Icc (0 : ℝ) 1 := fun y => ⟨β y, hβ y y.2⟩
  have h4 : Continuous U := h3.continuous_iff.2 (by
    have e : κ ∘ U = S.domRestrict G := funext fun y => h y y.2
    rw [e]; exact hG.domRestrict)
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h4)

/-- The wall in the coordinate of the cover. -/
def wal (W : BankPair) (s : Side) (t : ℝ) : ℂ := cu ((W s).run t)

theorem wal_mem {W : BankPair} {s : Side} (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (W s).run t ∈ W.closed := Or.inr (rim_of (run_mem _ ht))

variable {W : BankPair} {X : Curve} {C : Chamber} {f : SphereMap} {s : Side}

theorem sgn_ne (s : Side) : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
theorem sgn_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

/-- **The side of a disk runs with the wall.** -/
theorem bank_par (h : W.ordered X) (hC : C ∈ W.disks) (hf : W.fits C f) (s : Side) : ∃ β : ℝ → ℝ, StrictMonoOn β (Ioi 0) ∧ (∀ x > 0, β x ∈ Icc (0 : ℝ) 1) ∧
    ∀ x > 0, f (realPt (s.sign * x)) = (W s).run (β x) := by
  have hs := (h.1 s).1
  have hpr := hC.2.2.1 s
  have hne : C.leave ≠ C.enter := N47_2Fin.disk_ne hC
  have hray : ∀ x > 0, s.sign * x ∈ s.ray := fun x hx => by
    show 0 < s.sign * (s.sign * x); rw [← mul_assoc, sgn_sq, one_mul]; exact hx
  have h1 : ∀ x > 0, f (realPt (s.sign * x)) ∈ (W.across C s).openTrace := fun x hx => by
    rw [← hf.2 s]; exact ⟨_, ⟨_, hray x hx, rfl⟩, rfl⟩
  have h0 : f (realPt (s.sign * 0)) = C.leave := by rw [mul_zero]; exact hf.1.1.2.1
  have h2 : ∀ x ≥ 0, f (realPt (s.sign * x)) ∈ (W s).trace := fun x hx => by
    rcases (show (0 : ℝ) ≤ x from hx).eq_or_lt with e | e
    · rw [← e, h0]; exact hpr.1
    · have h3 : f (realPt (s.sign * x)) ∈ (W.across C s).trace := by rw [trace_ends]; exact Or.inr (Or.inr (h1 x e))
      exact ((mem_arc hs hpr).1 h3).1.2.1
  choose! β hβ hβ' using h2
  have hlt : ∀ x > 0, β 0 < β x := fun x hx => by
    obtain ⟨h3, h4, -⟩ := (arc_split hs hpr hne).1 (h1 x hx)
    have h5 := ((mem_arc hs hpr).1 h3).1
    rw [← h0, ← hβ' 0 le_rfl, ← hβ' x hx.le, prec_iff hs (hβ 0 le_rfl) (hβ x hx.le)] at h5
    refine lt_of_le_of_ne h5 fun e => h4 ?_
    rw [← hβ' x hx.le, ← e, hβ' 0 le_rfl, h0]
  have hr : Continuous fun x : ℝ => (realPt (s.sign * x) : Sph) := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have hG : Continuous fun x : ℝ => f (realPt (s.sign * x)) := hf.1.1.1.2.comp_continuous hr fun x => N9_8.realPt_mem_closure_half _
  have hbc : ContinuousOn β (Ici 0) := time_cont hs hG.continuousOn (fun y hy => hβ y hy) fun y hy => hβ' y hy
  have hbi : InjOn β (Ici 0) := fun x hx y hy e => by
    have h3 : f (realPt (s.sign * x)) = f (realPt (s.sign * y)) := by rw [← hβ' x hx, ← hβ' y hy, e]
    have h4 := hf.1.2 (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _) h3
    have h5 : s.sign * x = s.sign * y := Complex.ofReal_injective (OnePoint.coe_injective h4)
    exact mul_left_cancel₀ (sgn_ne s) h5
  refine ⟨β, fun x hx y hy hxy => ?_, fun x hx => hβ x (le_of_lt hx), fun x hx => (hβ' x (le_of_lt hx)).symm⟩
  have hy0 : (0 : ℝ) < y := hy
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hy0.le (hbc.mono Icc_subset_Ici_self) (hbi.mono Icc_subset_Ici_self) with h3 | h3
  · exact h3 ⟨le_of_lt hx, hxy.le⟩ ⟨hy0.le, le_rfl⟩ hxy
  · exact absurd (h3 ⟨le_rfl, hy0.le⟩ ⟨hy0.le, le_rfl⟩ hy0) (not_lt.2 (hlt y hy0).le)

/-- The chart of a disk in the coordinate of the cover. -/
def cha (f : SphereMap) (w : ℂ) : ℂ := cu (f (pt w))

section
variable (hf : StripChart f C.U C.leave C.enter) (hU : C.U ⊆ half)
include hf hU

theorem cha_mem {w : ℂ} (hw : w ∈ QuantumZipper.H) : f (pt w) ∈ C.U := hf.1.1.1.2.2.1.mapsTo ⟨w, hw, rfl⟩

omit hf hU in
theorem half_ne {x : Sph} (hx : x ∈ half) : x ≠ pt 0 := by
  rintro rfl
  obtain ⟨z, hz, e⟩ := hx
  have : z = 0 := OnePoint.coe_injective e
  rw [this] at hz; exact lt_irrefl _ (show (0:ℝ) < (0 : ℂ).im from hz)

theorem cha_diff : DifferentiableOn ℂ (cha f) QuantumZipper.H := by
  have e : C.U = pt '' (pt ⁻¹' C.U) := (image_preimage_eq_of_subset fun x hx => by obtain ⟨z, -, rfl⟩ := hU hx; exact ⟨z, rfl⟩).symm
  have h1 : Extended f half (pt '' (pt ⁻¹' C.U)) := by rw [← e]; exact hf.1.1
  have h2 := N43_5Fin.conf_of_ext h1
  have h3 : MapsTo (localCoord f) QuantumZipper.H QuantumZipper.H := fun w hw => by
    obtain ⟨z, hz, e⟩ := hU (h2.2.mapsTo hw : pt (localCoord f w) ∈ C.U)
    exact OnePoint.coe_injective e ▸ hz
  refine (N60_1Fin.exchange_hol.comp h2.1 h3).congr fun w hw => ?_
  obtain ⟨z, -, e⟩ := hU (cha_mem hf hU hw)
  show value (exchange (f (pt w))) = value (exchange (pt (value (f (pt w)))))
  rw [← e]; rfl

theorem cha_inj : InjOn (cha f) QuantumZipper.H := fun w hw w' hw' e =>
  OnePoint.coe_injective (hf.1.1.1.2.2.1.injOn ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩ (cu_inj (half_ne (hU (cha_mem hf hU hw))) (half_ne (hU (cha_mem hf hU hw'))) e))

omit hU in
theorem cha_tend (x : ℝ) (h : f (realPt x) ≠ pt 0) : Tendsto (cha f) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (cu (f (realPt x)))) := by
  have h1 : Tendsto (fun w : ℂ => (pt w : Sph)) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝[closure half] (realPt x)) := by
    refine tendsto_inf.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, tendsto_principal.2 ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw using subset_closure ⟨w, hw, rfl⟩
  exact (cu_cont h).tendsto.comp ((hf.1.1.2 _ (N9_8.realPt_mem_closure_half x)).tendsto.comp h1)

end

end IGBlueprint.Lib.N72_3Fin.Lap
