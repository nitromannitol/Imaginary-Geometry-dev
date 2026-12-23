import IGBlueprint.Lib.N69_1FinMat

/-!
# Node 69.1: a middle line in a chamber

`Mid`: a line between the two lines of the banks. `Grm.chord`: in a chamber near the target the middle line is an arc between the two ends of the chamber, and
it is every simple arc between these ends which contains its points in the open chamber.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N69_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (pk continuous_pk lineArc Cell Below)
open IGBlueprint.Lib.N29_8Geo (il il_mem lt_il il_mono)
open IGBlueprint.Lib.N48_4Fin (Cof)

variable {u : ℂ} {Z : BankPair} {X : Curve} {a c : Passage} {m : ℤ} {b T T' : ℝ} {κ : Side → ℝ → ℝ} {C : Chamber} {l e : Side → ℝ} {f : SphereMap}
  {j : Lens} {ϑ : ℝ → ℂ}

/-- **A line between two lines**, without common arcs. -/
structure Mid (a c : Passage) (ϑ : ℝ → ℂ) : Prop where
  lk : ProperLine ϑ
  ak : Below a.pos ϑ
  kc : Below ϑ c.pos
  fr : ∀ x₁ x₂ : ℝ, x₁ < x₂ → ∃ x ∈ Ioo x₁ x₂, ϑ x ∉ range a.pos ∧ ϑ x ∉ range c.pos

/-- The image of the logarithmic plane in the cover. -/
def Fi (u : ℂ) (ζ : ℂ) : Sph := pt (Mm u ζ)

theorem fi_cont (hu : u ∈ H) : ContinuousOn (Fi u) (Om u) := OnePoint.continuous_coe.comp_continuousOn (mm_diff hu).continuousOn

theorem fi_inj (hu : u ∈ H) : InjOn (Fi u) (Om u) := fun _ hx _ hy h => mm_inj hu hx hy (OnePoint.coe_injective h)

/-- An arc inside a simple arc with the same ends is the whole arc. -/
theorem arc_all {Y : Curve} (hY : Y.Simple) {φ : ℝ → Sph} {r₀ r₁ : ℝ} (h01 : r₀ ≤ r₁) (hc : ContinuousOn φ (Icc r₀ r₁)) (h0 : φ r₀ = Y.start)
    (h1 : φ r₁ = Y.finish) (hs : φ '' Icc r₀ r₁ ⊆ Y.trace) : Y.trace = φ '' Icc r₀ r₁ := by
  refine Subset.antisymm ?_ hs
  have hi : InjOn Y.run (Icc 0 1) := hY
  have h2 := (N54_1Fin.inverse_cont isCompact_Icc (N17_2Window.continuous_run Y).continuousOn hi).comp hc (fun x hx => hs ⟨x, hx, rfl⟩)
  have e0 : (Function.invFunOn Y.run (Icc 0 1) ∘ φ) r₀ = 0 := by
    show Function.invFunOn Y.run (Icc 0 1) (φ r₀) = 0
    rw [h0]; exact hi.leftInvOn_invFunOn N47_2Fin.mem0
  have e1 : (Function.invFunOn Y.run (Icc 0 1) ∘ φ) r₁ = 1 := by
    show Function.invFunOn Y.run (Icc 0 1) (φ r₁) = 1
    rw [h1]; exact hi.leftInvOn_invFunOn N47_2Fin.mem1
  have h3 := intermediate_value_Icc h01 h2
  rw [e0, e1] at h3
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨x, hx, e⟩ := h3 ht
  refine ⟨x, hx, ?_⟩
  have h4 : Function.invFunOn Y.run (Icc 0 1) (φ x) = t := e
  rw [← h4]; exact (Function.invFunOn_eq (hs ⟨x, hx, rfl⟩)).symm

theorem lt_mid {L ϑ : ℝ → ℂ} {x : ℝ} {σ : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1) (h : lineArc ϑ σ = lineArc L (il x)) : ∃ r, il r = σ ∧ ϑ r = L x := by
  have h1 := N29_5Fin.mem_Ioo_of_Diam hσ (h ▸ N29_5Fin.lineArc_mem (il_mem x))
  refine ⟨N29_5Fin.lt σ, N29_8Geo.il_lt h1, N29_5Fin.pk_injective ?_⟩
  rw [pk_line, pk_line, N29_8Geo.il_lt h1, h]

namespace Grm
variable (G : Grm u Z X a c m b T T' κ)
include G

theorem onOm {ζ : ℂ} (h : ζ.re ≤ b - 1) : ζ ∈ Om u := G.om ζ (by linarith)

/-- The points of the line in the closed chamber. -/
theorem mid_in (E : Erl Z C T l e) (hf : Z.fits C f) (M : Mid a c ϑ) : ∃ r₀ r₁, r₀ < r₁ ∧ ϑ r₀ = a.pos (κ .right (l .right)) ∧
    ϑ r₁ = a.pos (κ .right (e .right)) ∧ (∀ r, r ∈ Icc r₀ r₁ ↔ pk (ϑ r) ∈ closure (InteractingSLE.WangWu.jordanIn (N29_5Fin.loop a.pos c.pos
      (il (κ .right (l .right))) (il (κ .right (e .right))) (il (κ .left (l .left))) (il (κ .left (e .left)))))) := by
  have H := G.pr
  obtain ⟨j, hj, hd⟩ := G.lens E hf
  have hC := (G.cel E hf hj hd).cell
  obtain ⟨σ₀, σ₁, h0, h1, h2, h3, h4⟩ := hC.exists_times H.la M.lk H.lc M.ak M.kc
  obtain ⟨r₀, rfl, g0⟩ := lt_mid h0 h3
  obtain ⟨r₁, rfl, g1⟩ := lt_mid h1 h4
  refine ⟨r₀, r₁, il_mono.lt_iff_lt.1 h2, g0, g1, fun r => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · rw [pk_line]
    exact hC.times_mem H.la M.lk H.lc M.ak M.kc h0 h1 h2 h3 h4 ⟨il_mono.monotone hr.1, il_mono.monotone hr.2⟩
  · rw [pk_line] at hr
    have h5 := hC.mem_times H.la M.lk H.lc M.ak M.kc h0 h1 h2 h3 h4 (Ioo_subset_Icc_self (il_mem r)) hr
    exact ⟨il_mono.le_iff_le.1 h5.1, il_mono.le_iff_le.1 h5.2⟩

/-- **The line in a chamber.** -/
theorem chord (E : Erl Z C T l e) (hf : Z.fits C f) (M : Mid a c ϑ) {Y : Curve} (hY : Y.Simple) (y0 : Y.start = C.leave) (y1 : Y.finish = C.enter)
    (h : ∀ w ∈ H, ∀ r, Lc u f w = ϑ r → f (pt w) ∈ Y.trace) : ∃ r₀ r₁, r₀ < r₁ ∧ ϑ r₀ = a.pos (κ .right (l .right)) ∧
      ϑ r₁ = a.pos (κ .right (e .right)) ∧ (∀ r, r ∈ Icc r₀ r₁ ↔ pk (ϑ r) ∈ closure (InteractingSLE.WangWu.jordanIn (N29_5Fin.loop a.pos c.pos
        (il (κ .right (l .right))) (il (κ .right (e .right))) (il (κ .left (l .left))) (il (κ .left (e .left)))))) ∧
      Y.trace = (fun r => Fi u (ϑ r)) '' Icc r₀ r₁ := by
  have H := G.pr
  obtain ⟨r₀, r₁, h1, h2, h3, h4⟩ := G.mid_in E hf M
  refine ⟨r₀, r₁, h1, h2, h3, h4, ?_⟩
  obtain ⟨j, hj, hd⟩ := G.lens E hf
  have hC := G.cel E hf hj hd
  have tI : ∀ {s : Side} {t : ℝ}, t ∈ Icc (l s) (e s) → t ∈ Ioo 0 T' := fun ht => G.sub' (sub E ht)
  have le : ∀ s, l s ∈ Icc (l s) (e s) ∧ e s ∈ Icc (l s) (e s) := fun s => ⟨⟨le_rfl, (E.le s).le⟩, ⟨(E.le s).le, le_rfl⟩⟩
  -- the free points
  have k1 : ∀ r ∈ Icc r₀ r₁, ϑ r ∉ range a.pos → ϑ r ∉ range c.pos → ∃ w ∈ IGBlueprint.H, Lc u f w = ϑ r := fun r hr n1 n2 => by
    have h5 := (h4 r).1 hr
    rw [InteractingSLE.WangWu.closure_jordanIn (hC.cell.jordan H.la H.lc)] at h5
    rcases h5 with h5 | ⟨y, hy, e⟩ | ⟨y, hy, e⟩
    · have h6 : packed (ϑ r) ∈ j.room := by rw [hC.room]; exact ⟨_, h5, rfl⟩
      obtain ⟨v, hv, ev⟩ := h6
      have h7 : v = ϑ r := N29_5Fin.pk_injective (OnePoint.coe_injective ev)
      rw [h7, hd] at hv; exact hv
    · exact absurd (congrArg pt e.symm) (ne_line n1 (hC.cell.sIcc hy))
    · exact absurd (congrArg pt e.symm) (ne_line n2 (hC.cell.tIcc hy))
  have k2 : ∀ r ∈ Icc r₀ r₁, ϑ r ∉ range a.pos → ϑ r ∉ range c.pos → (ϑ r).re ≤ b - 1 ∧ Fi u (ϑ r) ∈ Y.trace := fun r hr n1 n2 => by
    obtain ⟨w, hw, e⟩ := k1 r hr n1 n2
    have h5 := h w hw r e
    obtain ⟨g1, g2, -⟩ := G.chr E.disk hf hw
    refine ⟨e ▸ G.ear' E hf hw, ?_⟩
    rw [g2, ← (mm_lg G.hu g1).2] at h5
    show pt (Mm u (ϑ r)) ∈ _
    rw [← e]; exact h5
  -- they are dense
  have k3 : ∀ r ∈ Icc r₀ r₁, r ∈ closure {r ∈ Ioo r₀ r₁ | ϑ r ∉ range a.pos ∧ ϑ r ∉ range c.pos} := fun r hr => by
    have h5 : Ioo r₀ r₁ ⊆ closure {r ∈ Ioo r₀ r₁ | ϑ r ∉ range a.pos ∧ ϑ r ∉ range c.pos} := fun x hx => by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨y, hy, n⟩ := M.fr x (min (x + ε) r₁) (lt_min (by linarith) hx.2)
      refine ⟨y, ⟨⟨hx.1.trans hy.1, hy.2.trans_le (min_le_right _ _)⟩, n⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, min_le_left (x + ε) r₁]
    have h6 := closure_mono h5
    rw [closure_closure, closure_Ioo h1.ne] at h6
    exact h6 hr
  have k4 : ∀ r ∈ Icc r₀ r₁, (ϑ r).re ≤ b - 1 := fun r hr => by
    have h5 : IsClosed {r | (ϑ r).re ≤ b - 1} := isClosed_le (Complex.continuous_re.comp M.lk.cont) continuous_const
    exact closure_minimal (fun x hx => (k2 x (Ioo_subset_Icc_self hx.1) hx.2.1 hx.2.2).1) h5 (k3 r hr)
  have hcφ : ContinuousOn (fun r => Fi u (ϑ r)) (Icc r₀ r₁) := (fi_cont G.hu).comp M.lk.cont.continuousOn fun r hr => G.onOm (k4 r hr)
  refine arc_all hY h1.le hcφ ?_ ?_ ?_
  · show pt (Mm u (ϑ r₀)) = _
    rw [h2, y0, ← E.rl .right]; exact ((G.run .right _ (tI (le _).1)).2).symm
  · show pt (Mm u (ϑ r₁)) = _
    rw [h3, y1, ← E.re .right]; exact ((G.run .right _ (tI (le _).2)).2).symm
  · rintro _ ⟨r, hr, rfl⟩
    have h5 : ContinuousWithinAt (fun r => Fi u (ϑ r)) {r ∈ Ioo r₀ r₁ | ϑ r ∉ range a.pos ∧ ϑ r ∉ range c.pos} r :=
      (hcφ r hr).mono fun x hx => Ioo_subset_Icc_self hx.1
    have h6 := h5.mem_closure_image (k3 r hr)
    refine closure_minimal ?_ (N9_8.isClosed_trace Y) h6
    rintro _ ⟨x, hx, rfl⟩
    exact (k2 x (Ioo_subset_Icc_self hx.1) hx.2.1 hx.2.2).2

end Grm

end IGBlueprint.Lib.N69_1Fin
