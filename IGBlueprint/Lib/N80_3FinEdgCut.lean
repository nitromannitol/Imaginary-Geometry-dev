import IGBlueprint.Lib.N80_3FinEdgLift
import IGBlueprint.Lib.N80_3FinDet
import IGBlueprint.Lib.N77_4FinChtDsk

/-!
# Node 80.3: the map of an annular cut in planar words

`Pl I w` is the point of the plane which the cut reads at `w` in the strip. `outer_uni`: the disk coordinate is `exp (-F (modulus - w))` with a map `F`
as in the edge lemma. `edgeStep : EdgeStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Edg

open N77_4Cht (openStrip Equiv' inv_mem mem_disc)

local notation "per" => N77_4Cht.period

theorem value_ne {y : Sph} (h : y ≠ pole) : pt (value y) = y := by
  obtain ⟨z, rfl⟩ : ∃ z, pt z = y := OnePoint.ne_infty_iff_exists.1 h
  rfl

/-- The point read at `w`. -/
def Pl (I : AnnularCut) (w : ℂ) : ℂ := value (I.logPoint w)

/-- The chart of the outer region in the plane. -/
def Xm (M : OuterObservation) : ℂ → ℂ := localCoord M.diskChart

theorem region_ne_pole {M : OuterObservation} (hM : M.good) {x : Sph} (hx : x ∈ M.region) : x ≠ pole := by
  rintro rfl
  refine connectedComponentIn_subset _ _ hx (Or.inl ?_)
  rw [← hM.1]
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

section Outer

variable {M : OuterObservation} (hM : M.good)
include hM

theorem ext_disk : Extended M.diskChart disc M.region := hM.2.2.2.1

theorem pt_Xm {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : pt (Xm M z) = M.diskChart (pt z) ∧ pt (Xm M z) ∈ M.region := by
  have h1 : M.diskChart (pt z) ∈ M.region := (ext_disk hM).1.2.2.1.mapsTo (mem_disc.2 hz)
  have h2 : pt (Xm M z) = M.diskChart (pt z) := value_ne (region_ne_pole hM h1)
  exact ⟨h2, h2 ▸ h1⟩

theorem dif_Xm : DifferentiableOn ℂ (Xm M) (ball 0 1) := fun z hz =>
  ((ext_disk hM).1.2.2.2.2 z (mem_disc.2 hz) (by rw [← (pt_Xm hM hz).1]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt

theorem inj_Xm : InjOn (Xm M) (ball 0 1) := fun z hz z' hz' e => by
  have h1 := congrArg pt e
  rw [(pt_Xm hM hz).1, (pt_Xm hM hz').1] at h1
  exact OnePoint.coe_injective ((ext_disk hM).1.2.2.1.injOn (mem_disc.2 hz) (mem_disc.2 hz') h1)

/-- The disk coordinate of a point of the region. -/
theorem disk_spec {p : ℂ} (hp : pt p ∈ M.region) :
    localCoord (InverseOn M.diskChart disc) p ∈ ball (0 : ℂ) 1 ∧ Xm M (localCoord (InverseOn M.diskChart disc) p) = p := by
  obtain ⟨⟨u, hu, e1⟩, h2⟩ := inv_mem (ext_disk hM) hp
  have e : localCoord (InverseOn M.diskChart disc) p = u := by
    show value (InverseOn M.diskChart disc (pt p)) = u
    rw [← e1]; rfl
  rw [e]
  refine ⟨hu, ?_⟩
  show value (M.diskChart (pt u)) = p
  rw [e1, h2]; rfl

theorem disk_left {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : localCoord (InverseOn M.diskChart disc) (Xm M z) = z := by
  have := disk_spec hM (pt_Xm hM hz).2
  exact inj_Xm hM this.1 hz this.2

theorem dif_disk : DifferentiableOn ℂ (localCoord (InverseOn M.diskChart disc)) {p | pt p ∈ M.region} := by
  have := SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball (dif_Xm hM) (inj_Xm hM) fun z hz => disk_left hM hz
  exact this.mono fun p hp => ⟨_, (disk_spec hM hp).1, (disk_spec hM hp).2⟩

end Outer

section Cut

variable {I : AnnularCut} (hI : I.marked)
include hI

theorem ext_map : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1

omit hI in
theorem ring_mem {w : ℂ} (hw : w ∈ openStrip I.modulus) : exp (w - (I.modulus : ℂ)) ∈ AnnularCut.ring I.modulus := by
  have h := mem_strip.1 hw
  constructor
  · rw [norm_exp]; apply Real.exp_lt_exp.2; simp; linarith
  · rw [norm_exp, Real.exp_lt_one_iff]; simp; linarith

theorem zero_fill : pt 0 ∈ I.fill := by
  obtain ⟨-, -, -, -, -, -, -, ⟨e, he, hst, -⟩, -⟩ := hI
  have h1 : pt 0 ∈ I.stub.trace := by
    have h2 : (0 : ℂ) ∈ (e.prefixTo I.time).finiteTrace := by
      rw [N26_1Fin.finiteTrace_prefix (he I.time)]
      exact mem_insert _ _
    rw [hst]; exact h2
  exact fun h => connectedComponentIn_subset _ _ h h1

theorem pt_Pl {w : ℂ} (hw : w ∈ openStrip I.modulus) : pt (Pl I w) = I.logPoint w ∧ pt (Pl I w) ∈ I.region := by
  have h1 : I.logPoint w ∈ I.region := (ext_map hI).1.2.2.1.mapsTo ⟨_, ring_mem hw, rfl⟩
  have h2 : pt (Pl I w) = I.logPoint w := value_ne (region_ne_pole hI.1 h1.1)
  exact ⟨h2, h2 ▸ h1⟩

omit hI in
theorem Pl_per (w : ℂ) : Pl I (w + per) = Pl I w := by
  unfold Pl AnnularCut.logPoint
  rw [show w + per - (I.modulus : ℂ) = w - I.modulus + per by ring, exp_add, N77_4Cht.exp_period, mul_one]

omit hI in
theorem Pl_int (k : ℤ) (w : ℂ) : Pl I (w + k * per) = Pl I w := by
  unfold Pl AnnularCut.logPoint
  rw [show w + k * per - (I.modulus : ℂ) = w - I.modulus + k * per by ring, exp_add, exp_int, mul_one]

theorem dif_Pl : DifferentiableOn ℂ (Pl I) (openStrip I.modulus) := by
  intro w hw
  have h1 : DifferentiableAt ℂ (localCoord I.map) (exp (w - (I.modulus : ℂ))) :=
    (ext_map hI).1.2.2.2.2 _ ⟨_, ring_mem hw, rfl⟩ (region_ne_pole hI.1 ((ext_map hI).1.2.2.1.mapsTo ⟨_, ring_mem hw, rfl⟩).1)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => exp (w - (I.modulus : ℂ))) w := by fun_prop
  exact (h1.comp w h2).differentiableWithinAt

theorem sep_Pl {w w' : ℂ} (hw : w ∈ openStrip I.modulus) (hw' : w' ∈ openStrip I.modulus) (e : Pl I w = Pl I w') :
    ∃ k : ℤ, w' = w + k * per := by
  have h1 := congrArg pt e
  rw [(pt_Pl hI hw).1, (pt_Pl hI hw').1] at h1
  have h2 := OnePoint.coe_injective ((ext_map hI).1.2.2.1.injOn ⟨_, ring_mem hw, rfl⟩ ⟨_, ring_mem hw', rfl⟩ h1)
  have h3 : exp (w' - w) = 1 := by
    have : w' - w = (w' - (I.modulus : ℂ)) - (w - (I.modulus : ℂ)) := by ring
    rw [this, exp_sub, ← h2, div_self (exp_ne_zero _)]
  obtain ⟨k, hk⟩ := exp_eq_one h3
  exact ⟨k, by rw [← hk]; ring⟩

theorem surj_Pl {p : ℂ} (hp : pt p ∈ I.region) : ∃ w ∈ openStrip I.modulus, Pl I w = p := by
  obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := (ext_map hI).1.2.2.1.surjOn hp
  have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz.1)
  refine ⟨log z + I.modulus, ?_, ?_⟩
  · have h1 := Real.log_lt_log (Real.exp_pos _) hz.1
    rw [Real.log_exp] at h1
    have h2 := Real.log_neg (norm_pos_iff.2 hz0) hz.2
    rw [mem_strip]; simp only [add_re, log_re, ofReal_re]
    constructor <;> linarith
  · unfold Pl AnnularCut.logPoint
    rw [add_sub_cancel_right, exp_log hz0, h]; rfl

/-- The modulus of the disk coordinate goes to 1 at the outer edge. -/
theorem diskLog_edge (y : ℝ) : ∃ a : ℝ, Tendsto I.diskLog (𝓝[openStrip I.modulus] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (cis a)) := by
  obtain ⟨h1, -, h3⟩ := hI.2.2.2.2.2.2.2.2
  have h0 : ∀ t ∈ Ico 0 (2 * π), ∃ a : ℝ, Tendsto I.diskLog (𝓝[openStrip I.modulus] ((I.modulus : ℂ) + t * Complex.I)) (𝓝 (cis a)) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · refine ⟨0, ?_⟩
      rw [← h]; simp only [cis, ofReal_zero, zero_mul, add_zero, exp_zero]; exact h1
    · obtain ⟨a, -, ha⟩ := h3 t ⟨h, by unfold fullTurn; exact ht.2⟩
      exact ⟨a, ha⟩
  obtain ⟨t, ht, e⟩ := N80_3Fin.turn_split 0 y
  obtain ⟨a, ha⟩ := h0 t (by simpa [fullTurn] using ht)
  set k : ℤ := ⌊(y - 0) / fullTurn⌋
  refine ⟨a, ?_⟩
  have h4 : Tendsto (fun w : ℂ => w + ((-k : ℤ) : ℂ) * per) (𝓝[openStrip I.modulus] ((I.modulus : ℂ) + y * Complex.I))
      (𝓝[openStrip I.modulus] ((I.modulus : ℂ) + t * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have e2 : (I.modulus : ℂ) + t * Complex.I = (I.modulus : ℂ) + y * Complex.I + ((-k : ℤ) : ℂ) * per := by
        rw [e, per_eq]; unfold fullTurn; push_cast; ring
      rw [e2]
      exact ((by fun_prop : Continuous fun w : ℂ => w + ((-k : ℤ) : ℂ) * per).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using strip_add _ hw
  refine (ha.comp h4).congr fun w => ?_
  show localCoord (InverseOn I.outer.diskChart disc) (Pl I _) = localCoord (InverseOn I.outer.diskChart disc) (Pl I w)
  rw [Pl_int]

/-- The disk coordinate of a point read by the cut is in the punctured disc. -/
theorem diskLog_mem {w : ℂ} (hw : w ∈ openStrip I.modulus) : I.diskLog w ≠ 0 ∧ ‖I.diskLog w‖ < 1 := by
  have h1 := (pt_Pl hI hw).2
  have h2 := disk_spec hI.1 h1.1
  refine ⟨fun h => h1.2 ?_, mem_ball_zero_iff.1 h2.1⟩
  have h3 : Xm I.outer 0 = Pl I w := by rw [← h2.2]; exact congrArg _ h.symm
  rw [← h3, (pt_Xm hI.1 (mem_ball_self one_pos)).1, hI.1.2.2.1]
  exact zero_fill hI

omit hI in
theorem flip_mem {m : ℝ} {w : ℂ} (hw : w ∈ openStrip m) : (m : ℂ) - w ∈ openStrip m := by
  have := mem_strip.1 hw
  rw [mem_strip]; simp only [sub_re, ofReal_re]; constructor <;> linarith

omit hI in
theorem flip_tendsto {m : ℝ} (y : ℝ) : Tendsto (fun w : ℂ => (m : ℂ) - w) (𝓝[openStrip m] ((y : ℂ) * Complex.I))
    (𝓝[openStrip m] ((m : ℂ) + (-y : ℝ) * Complex.I)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have e : (m : ℂ) + (-y : ℝ) * Complex.I = m - y * Complex.I := by push_cast; ring
    rw [e]
    exact ((by fun_prop : Continuous fun w : ℂ => (m : ℂ) - w).tendsto _).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have := mem_strip.1 hw
    rw [mem_strip]; simp only [sub_re, ofReal_re]; constructor <;> linarith

/-- **The disk coordinate, read from the outer edge, is as in the edge lemma.** -/
theorem outer_uni (hm : 1 ≤ I.modulus) : ∃ F : ℂ → ℂ, Uni I.modulus F ∧
    ∀ w ∈ openStrip I.modulus, exp (-F w) = I.diskLog ((I.modulus : ℂ) - w) := by
  refine exists_uni hm (h := fun w => I.diskLog ((I.modulus : ℂ) - w)) ?_ ?_ ?_ (fun w hw => diskLog_mem hI (flip_mem hw)) ?_
  · exact ((dif_disk hI.1).comp (dif_Pl hI) fun w hw => (pt_Pl hI hw).2.1).comp (by fun_prop) fun w hw => flip_mem hw
  · intro w _
    show localCoord (InverseOn I.outer.diskChart disc) (Pl I _) = localCoord (InverseOn I.outer.diskChart disc) (Pl I _)
    have e : (I.modulus : ℂ) - w = (I.modulus - (w + per)) + per := by ring
    rw [e, Pl_per]
  · intro w hw w' hw' e
    have h1 := (disk_spec hI.1 (pt_Pl hI (flip_mem hw)).2.1).2
    have h2 := (disk_spec hI.1 (pt_Pl hI (flip_mem hw')).2.1).2
    have h3 : Pl I (I.modulus - w) = Pl I (I.modulus - w') := by rw [← h1, ← h2]; exact congrArg _ e
    obtain ⟨k, hk⟩ := sep_Pl hI (flip_mem hw) (flip_mem hw') h3
    refine ⟨-k, ?_⟩
    push_cast
    linear_combination -hk
  · intro y
    obtain ⟨a, ha⟩ := diskLog_edge hI (-y)
    have := (ha.comp (flip_tendsto y)).norm
    rwa [show ‖cis a‖ = 1 from norm_exp_ofReal_mul_I a] at this

end Cut

end IGBlueprint.Lib.N80_3Fin.Edg
