import IGBlueprint.Lib.N72_8FinTtcGap
import IGBlueprint.Lib.N72_8FinTtcCrc

/-!
# Node 72.8, `TurnCone`: the stage on the right of the lap

`cap_slit`: all clauses of `CapSlit` for the chart `Γ`, for the gap `gapOf p s m N` and the heights `hgts p`. `land_real`: the landing goes to a point of the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ttc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_8Fin.Tsn

theorem shift_half_iff (m : ℤ) (z : ℝ) : coverShift m (realPt z) ∉ half := by
  rintro ⟨w, hw, e⟩
  have h1 := N59_2Fin.coverShift_neg m (realPt z)
  rw [← e, N59_2Fin.shift_H (-m) hw] at h1
  exact (N4_5B.realPt_mem_frontier z).2 (h1 ▸ ⟨_, N59_2Fin.sh_mem (-m) hw, rfl⟩)

variable {D : Dat} {r₁ : ℝ} {m : ℤ} {Γ : ℂ → ℂ} {n : ℝ → ℝ} {a : ℂ → ℝ}

/-- A reading on a smaller interval. -/
theorem open_mono {w : Word} {s : Side} {J I : Set ℝ} {b : ℝ} (h : OpenReading w s J b) (hI : I ⊆ J) (h1 : IsOpen I) (h2 : IsConnected I) : OpenReading w s I b :=
  ⟨h1, h2, hI.trans h.2.2.1, fun x hx => h.2.2.2 x (hI hx)⟩

/-- The landing on the base ahead. -/
theorem Dat.Ok.land_at (h : D.Ok) : ∃ y₀ < 0, D.Y.path.run (D.σ D.t) = realPt y₀ ∧ (∀ ρ : ℝ, (∀ o ∈ Icc 0 (D.σ D.r), ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < ρ ∧ D.Y.path.run o = pt z) → |y₀| < ρ) ∧
    D.R.F (realPt y₀) = D.X.run D.t := by
  obtain ⟨y₀, ⟨-, h1⟩, h2⟩ := h.st.at_
  obtain ⟨t0, t1, t2, -⟩ := h.st.time
  rw [h.sl] at h1
  have h1' : 0 < (-1 : ℝ) * y₀ := h1
  refine ⟨y₀, by linarith, h2, fun ρ hρ => ?_, ?_⟩
  · obtain ⟨z, -, z2, z3⟩ := hρ (D.σ D.t) ⟨(h.st.maps ⟨t1.le, t2.le⟩).1.le, h.st.mono.monotoneOn ⟨t1.le, t2.le⟩ ⟨(t1.trans t2).le, le_rfl⟩ t2.le⟩
    have e : z = (y₀ : ℂ) := OnePoint.coe_injective (z3.symm.trans h2)
    rwa [e, Complex.norm_real, Real.norm_eq_abs] at z2
  · have := (h.st.run D.t ⟨t1.le, t2.le⟩).2
    rwa [show D.Y.path.run (D.σ D.t) = realPt y₀ from h2] at this

namespace Geo

/-- **The landing goes to the line.** -/
theorem land_real (g : Geo D r₁ m Γ n) (h : D.Ok) {y₀ : ℝ} (hy : y₀ ∈ Ioo (-r₁) 0) (e : D.R.F (realPt y₀) = D.X.run D.t) : (Γ y₀).im = 0 := by
  have hy' : y₀ ∈ Ioo (-r₁) r₁ := ⟨hy.1, hy.2.trans g.rad⟩
  by_contra hne
  have h1 : pt (Γ y₀) ∈ half := ⟨_, lt_of_le_of_ne (g.im _ (real_in hy').1 (real_in hy').2) (Ne.symm hne), rfl⟩
  have h2 : D.f (D.Z (pt (Γ y₀))) ∈ half := h.sub (h.chart.1.1.2.2.1.mapsTo (h.Z_off h1).1)
  rw [g.key _ (real_in hy').1 (real_in hy').2] at h2
  obtain ⟨z, hz, -⟩ := h.land
  rw [show D.R.F (pt ((y₀ : ℝ) : ℂ)) = realPt z from e.trans hz] at h2
  exact shift_half_iff m z h2

theorem cap_slit (g : Geo D r₁ m Γ n) (h : D.Ok) (ha : Lift (halfDisk r₁) Γ a) (h0 : ∀ x ∈ Ioo 0 r₁, Tendsto a (𝓝[H] (x : ℂ)) (𝓝 0)) {gp : ℝ}
    (hf : restrictField (hCap r₁) D.g = coordField (hCap r₁) Γ a (chi (dual D.p.K)) (shift D.h (-gp))) {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r₁)
    (hs : ∀ o ∈ Icc 0 (D.σ D.r), ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < ρ ∧ D.Y.path.run o = pt z) {y₀ : ℝ} (hy : y₀ ∈ Ioo (-r₁) 0) (hy1 : D.Y.path.run (D.σ D.t) = realPt y₀)
    (hy2 : D.R.F (realPt y₀) = D.X.run D.t) :
    CapSlit (dual D.p.K) gp (hgts D.p) D.w₁ D.X₁ D.h D.w D.Y D.g Γ a r₁ D.q (D.κ (n (-r₁))) (D.σ D.t) (D.σ D.r) y₀ fun x => D.κ (n x) := by
  have r0 := g.rad
  obtain ⟨c1, c2, c3⟩ := g.clk h
  obtain ⟨t0, t1, t2, -⟩ := h.st.time
  have hb := h.base_eq
  have hbl : Ioo (-r₁) 0 ⊆ D.R.base ∩ Side.left.ray := fun x hx => ⟨by rw [hb]; exact ⟨by linarith [hx.1, g.lt], by linarith [hx.2, h.st.rad]⟩, by show 0 < (-1 : ℝ) * x; linarith [hx.2]⟩
  have hbr : Ioo 0 r₁ ⊆ D.R.base ∩ Side.right.ray := fun x hx => ⟨by rw [hb]; exact ⟨by linarith [hx.1, h.st.rad], hx.2.trans g.lt⟩, by show 0 < (1 : ℝ) * x; linarith [hx.1]⟩
  have m0 : (0 : ℝ) ∈ Icc (-r₁) 0 := ⟨by linarith, le_rfl⟩
  have m1 : -r₁ ∈ Icc (-r₁) 0 := ⟨le_rfl, by linarith⟩
  have hT : D.κ (n (-r₁)) ∈ Ioo (0 : ℝ) 1 := ⟨by rw [← c3]; exact c2 m1 m0 (by linarith), (h.run_Z (g.n_ahead m1)).1.2⟩
  have onto : (fun x => D.κ (n x)) '' Ioo (-r₁) 0 = Ioo 0 (D.κ (n (-r₁))) := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨by rw [← c3]; exact c2 (Ioo_subset_Icc_self hx) m0 hx.2, c2 m1 (Ioo_subset_Icc_self hx) hx.1⟩
    · have h1 := intermediate_value_Ioo' (by linarith : -r₁ ≤ 0) c1
      simp only [c3] at h1; exact h1
  have f1 := h.st.fwd
  have f2 := h.st.back
  rw [h.sl] at f1 f2
  refine {
    rad := r0, opening := h.rest.opening, low := h.st.low, fwd := open_mono f1 hbl isOpen_Ioo (isConnected_Ioo (by linarith)),
    back := open_mono f2 hbr isOpen_Ioo (isConnected_Ioo r0), cont := g.cont, inj := g.inj h, diff := g.diff, maps := g.maps, lift := ha, fld := hf, zero := g.zero h, time := hT,
    off := ?_, behind := fun x hx => ⟨g.real_behind h hx, g.pos h hx, h0 x hx, g.flank h hx⟩, clk := c1.mono Ioc_subset_Icc_self, anti := c2.mono Ioc_subset_Icc_self,
    start := c3, onto := onto, ahead := fun x hx => g.ahead h x ⟨hx.1, hx.2.le⟩, circ := ?_, stay := ?_, land := ⟨hy, hy1, g.land_real h hy hy2⟩ }
  · intro z hz o ho e
    have h1 := intermediate_value_Icc' (by linarith : -r₁ ≤ 0) c1
    simp only [c3] at h1
    obtain ⟨x, hx, rfl⟩ := h1 ho
    have h2 := (h.run_Z (g.n_ahead hx)).2.2
    have h3 := g.nmaps ⟨hx.1, hx.2.trans r0.le⟩
    refine (g.off z hz).2 ?_
    rw [← e, h2]
    exact ⟨n x, ⟨h.hq₀.trans h3.1.le, h3.2.le.trans h.hw₀⟩, rfl⟩
  · intro o ho y e
    rw [← onto] at ho
    obtain ⟨x, hx, rfl⟩ := ho
    have h1 := g.ahead h x ⟨hx.1, hx.2.le⟩
    exact g.circ h hx (OnePoint.coe_injective (h1.symm.trans e))
  · exact ⟨(h.st.maps ⟨t1.le, t2.le⟩).1, h.st.mono ⟨t1.le, t2.le⟩ ⟨(t1.trans t2).le, le_rfl⟩ t2, (h.st.maps ⟨(t1.trans t2).le, le_rfl⟩).2, ρ, ⟨hρ, hρr⟩, hs⟩

end Geo

end IGBlueprint.Lib.N72_8Fin.Ttc
