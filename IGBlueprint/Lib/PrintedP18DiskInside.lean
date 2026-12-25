import IGBlueprint.Lib.PrintedP4DiskStay

/-!
# The flow line of a travel disk stays in its disk

The flow line of angle `θ` from `w` of the travel disk `D`, read from one field of the plane or of a
proper domain, is a stopped trace of a ray which stays in `D` until it is stopped
(`ae_disk_inside`). In the plane it is the ray up to its exit from `D`; the property passes to the
field of a proper domain by local absolute continuity on the collar.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4 IGBlueprint.Lib.N28_2Fin
  IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin

open private collar_inside from IGBlueprint.Lib.PrintedP4DiskStay

/-- The trace `c`, read from `w`, is a stopped trace which is in `W` before it is stopped. -/
def StaysIn (w : ℂ) (W : Window) (c : Curve) : Prop :=
  ∃ (e : PlaneRay) (T : ℝ), Stp e T c ∧ ∀ s < T, e.η s + w ∈ points W

/-- Then every reading of `c` as a stopped trace is in `W`. -/
theorem StaysIn.all {w : ℂ} {W : Window} {c : Curve} (h : StaysIn w W c) {e : PlaneRay} {T : ℝ}
    (hS : Stp e T c) {s : ℝ} (hs : s < T) : e.η s + w ∈ points W := by
  obtain ⟨e', T', hS', h'⟩ := h
  obtain ⟨g, hg⟩ := hS.iso hS' w
  have h1 : g ⟨s, hs.le⟩ < g ⟨T, mem_Iic.2 le_rfl⟩ :=
    g.strictMono (show (⟨s, hs.le⟩ : Iic T) < ⟨T, mem_Iic.2 le_rfl⟩ from hs)
  have h2 : ((g ⟨s, hs.le⟩ : Iic T') : ℝ) < T' :=
    lt_of_lt_of_le (show ((g ⟨s, hs.le⟩ : Iic T') : ℝ) < g ⟨T, mem_Iic.2 le_rfl⟩ from h1)
      (g ⟨T, mem_Iic.2 le_rfl⟩).2
  have h3 : e'.η (g ⟨s, hs.le⟩) + w = e.η s + w := (hg s hs).pos
  rw [← h3]
  exact h' _ h2

/-- A ray is in a bounded window around its start before it leaves it. -/
theorem staysIn_exit {e : PlaneRay} (n : Nice e) {D : TravelDisk} {w : ℂ}
    (hw : w ∈ points D.inside) : StaysIn w D.inside (e.exitPath (around D.inside w)) := by
  have hi : points D.inside = Metric.ball D.z D.r := Metric.isOpen_ball.interior_eq
  have h0 : (0 : ℂ) ∈ points (around D.inside w) := mem_around.2 (by rwa [zero_add])
  have hb : Bornology.IsBounded (points (around D.inside w)) := by
    refine (Metric.isBounded_ball (x := D.z - w) (r := D.r)).subset fun u hu => ?_
    have h1 : u + w ∈ Metric.ball D.z D.r := hi ▸ mem_around.1 hu
    rw [Metric.mem_ball, dist_eq_norm] at h1 ⊢
    rwa [show u - (D.z - w) = u + w - D.z by ring]
  have ht : N29_1.TipProps e := ⟨n.cont, (n.full.can.2 0).1.1, n.top⟩
  exact ⟨e, _, stp_of_nice n _, fun s hs => mem_around.1 ((N29_1.exitTime_spec ht h0 hb).2 s hs)⟩

/-- **The flow line of a travel disk stays in the disk.** -/
theorem ae_disk_inside {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ}
    (hk : flowing k) {b : Background} (hfit : b.fits (sd k)) {h : Ω → Fld b.U}
    (hh : HasLawOn P h b.law) (θ : ℝ) (D : TravelDisk)
    (hD : 0 < D.r ∧ ratPoint D.z ∧ (∃ q : ℚ, D.r = q) ∧ insideCompactly D.outer b.U)
    {w : ℂ} (hw : w ∈ points D.inside) :
    ∀ᵐ x ∂P, StaysIn w D.inside (diskLine D k θ w (h x)) := by
  obtain ⟨hPG, ⟨F, hF⟩, -⟩ := graph28_3 @IGBlueprint.n27_5 @IGBlueprint.n28_2 hk
  have hr := IGBlueprint.Lib.N21_2.seed_r_pos (good hk)
  set z : Fin 2 → ℂ := ![w, w] with hz
  set B : Fin 2 → Window := ![around D.collar w, around D.collar w] with hB
  have hI : ∀ i, insideCompactly (B i) (around b.U (z i)) := by
    intro i; fin_cases i
    exacts [collar_inside hD.1 hD.2.2.2 w, collar_inside hD.1 hD.2.2.2 w]
  set O := uw z B with hOdef
  have hO : insideCompactly O b.U := inside_uw hI
  have hOU : O ≤ b.U := subset_closure.trans hO.2
  have hm0 : ∀ u ∈ points (around D.collar w), u + w ∈ points O := maps_uw z B 0
  have hcol : (0:ℂ) ∈ points (around D.collar w) := by
    refine mem_around.2 ?_
    rw [zero_add]
    have hi : points D.inside = Metric.ball D.z D.r := Metric.isOpen_ball.interior_eq
    have hc : points D.collar = Metric.ball D.z (2 * D.r) := Metric.isOpen_ball.interior_eq
    rw [hi] at hw; rw [hc]
    exact Metric.ball_subset_ball (by linarith [hD.1]) hw
  have hne : (points O).Nonempty := ⟨0 + w, hm0 0 hcol⟩
  -- the property of the field on the collar
  set p : Fld O → Prop := fun H => StaysIn w D.inside
    (D.graph k w (rd k (around D.collar w) w (θ * (sd k).σ) H)) with hp
  have hrat : ∀ (E : TravelDisk), 0 < E.r → ratPoint E.z → (∃ q : ℚ, E.r = q) →
      ∀ v ∈ points E.inside, ∀ g : PlaneField, Gr F θ v g →
        E.graph k v ((nf (sd k).r v (θ * (sd k).σ) g).part (around E.collar v))
          = (ray F θ v g).exitPath (around E.inside v) := by
    rintro ⟨c, ρ⟩ hρ ⟨qx, qy, hc⟩ ⟨q, hq⟩ v hv g hg
    have hc' : c = ratC (qx, qy) := by
      rw [show c = (qx : ℂ) + (qy : ℂ) * Complex.I from hc]
      apply Complex.ext <;> simp [ratC]
    have hq' : ρ = (q : ℝ) := hq
    subst hc' hq'
    exact hg 0 (qx, qy) q hρ hv
  have key : ∀ᵐ g ∂plaw (sd k), p (pf k O g) := by
    filter_upwards [ae_ray hk hF θ w, ae_gr hk hPG hF θ w] with g g1 g2
    have e0 : rd k (around D.collar w) w (θ * (sd k).σ) (pf k O g)
        = (nf (sd k).r w (θ * (sd k).σ) g).part (around D.collar w) := by
      rw [part_nf hr]
      exact rd_pf hk hne le_top le_top (maps_top w) hm0 g
    simp only [hp]
    rw [e0, hrat D hD.1 hD.2.1 hD.2.2.1 w hw g g2]
    exact staysIn_exit g1 hw
  have hback : ∀ H : Fld b.U, p (pf k O H) → StaysIn w D.inside (diskLine D k θ w H) := by
    intro H hH
    have e0 : rd k (around D.collar w) w (θ * (sd k).σ) (pf k O H)
        = reduceField (sd k).r (moveField (around D.collar w) w (θ * (sd k).σ) H) := by
      rw [rd_pf (V := around D.collar w) (U := b.U) hk hne hOU le_rfl
        (fun u hu => hOU (hm0 u hu)) hm0 H, IGBlueprint.Lib.N21_2.restrictField_self]
    simp only [hp] at hH
    rw [e0] at hH
    exact hH
  rcases IGBlueprint.Lib.N25_1Fin.bg_cases hfit with ⟨hUt, U, m, rfl, hG, hm, -⟩ | ⟨-, rfl⟩
  · have hh' : HasLawOn P h (gffLaw U m) := by
      have h1 : (Background.proper U m).law = gffLaw U m := ite_eq_right hUt
      rwa [h1] at hh
    have h2 := ae_local hk hG hm hO hne (p := p) key
    rw [← hh'.2] at h2
    filter_upwards [ae_of_ae_map hh'.1 h2] with x hx
    exact hback _ hx
  · have h2 : ∀ᵐ g ∂(plaw (sd k)), StaysIn w D.inside (diskLine (U := ⊤) D k θ w g) := by
      filter_upwards [key] with g hg
      exact hback g hg
    have hh' : HasLawOn P h (plaw (sd k)) := hh
    rw [← hh'.2] at h2
    exact ae_of_ae_map hh'.1 h2

end IGBlueprint.PrintedIV
