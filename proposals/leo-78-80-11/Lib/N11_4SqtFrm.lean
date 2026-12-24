import IGBlueprint.Lib.N11_4ShaFre

/-! # Node 11.4, the middle of a walk: the word of a state has no idle mark off the path so far

`firm_launch`: at the start of a stroke, for the word `tidy`; `firm_fresh`: for the first stroke at a boxed end, which is under way: the marks which the path back
has swallowed lie on the path, and every other mark is the image of a mark of the word `tidy`. -/

set_option autoImplicit false
open Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqt
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sha
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N11_4Sdo (Stk)

variable {k : ℝ} {s : Side} {w : Wall} {h : HField} {c : Cursor} {φ : SphereMap}

theorem ray_ne {t : Side} {v : ℝ} (hv : v ∈ t.ray) : v ≠ 0 := by
  rintro rfl
  exact absurd (show 0 < t.sign * (0 : ℝ) from hv) (by simp)

/-- At a mark of a word `tidy` the reading jumps. -/
theorem firm_tidy (ho : c.w.ordered) {t : Side} {v : ℝ} (hv : v ∈ t.ray) (hm : v ∈ (tidy c.w).marks) :
    ¬ ∀ᶠ r in 𝓝 v, c.w.cum t |r| = c.w.cum t |v| := by
  intro H
  obtain ⟨t', h3, h4⟩ := tidy_jump ho hm (ray_ne hv)
  have e : t' = t := by
    have h1 : 0 < t.sign * v := hv
    have h2 : 0 < t'.sign * v := h3
    cases t <;> cases t' <;> simp only [Side.sign] at h1 h2 <;> first | rfl | (exfalso; linarith)
  subst e
  exact h4 (no_jump h3 H)

theorem near_abs {F : ℝ → Prop} {v : ℝ} (H : ∀ᶠ r in 𝓝 |v|, F r) : ∀ᶠ r in 𝓝 v, F |r| :=
  continuous_abs.continuousAt.eventually H

theorem firm_launch (ho : c.w.ordered) {t : Side} {v : ℝ} (hv : v ∈ t.ray) (hm : v ∈ (tidyData φ c).w.marks) :
    ¬ ∀ᶠ r in 𝓝 |v|, (tidyData φ c).w.cum t r = (tidyData φ c).w.cum t |v| := fun H =>
  firm_tidy ho hv hm (by
    filter_upwards [near_abs H] with r h
    exact (tidy_cum ho t _).symm.trans (h.trans (tidy_cum ho t _)))

theorem firm_fresh {z' : Curve} {d : ChordData} {a : Stage} {t₀ : ℝ≥0} (Q : Stk k s w h c φ z' d a t₀) {P : Set Sph}
    (p1 : z'.trace ⊆ P) {t : Side} {v : ℝ} (hv : v ∈ t.ray) (hm : v ∈ d.w.marks) (line : Continuous fun r : ℝ => d.f (realPt r)) (hP : d.f (realPt v) ∉ P) :
    ¬ ∀ᶠ r in 𝓝 |v|, d.w.cum t r = d.w.cum t |v| := by
  intro H
  have C := Q.cut
  have ho := Q.st.ord
  have E := Q.st.trav.emb
  have gi : InjOn (tidyData φ c).f (closure half) := Q.inj.comp E.inj E.maps
  have h0 := ray_ne hv
  have hz : d.f (realPt v) ∉ z'.trace := fun h => hP (p1 h)
  have hm' : v ∈ (a.reword (tidy c.w) t₀).marks := C.dw ▸ hm
  rcases N11_4GateGeom.bank_marks (tidy_ordered ho) C.stage C.word C.pos hm' h0 with h1 | ⟨m₀, hm₀, h1⟩
  · exact hz (by rw [C.tr, C.df]; exact mem_image_of_mem _ h1)
  obtain ⟨x₀, hx₀, e1, e2, e3⟩ := Q.old hv hz
  have e4 : d.f (realPt v) = φ (c.chart (realPt m₀)) := by rw [C.df, h1]; rfl
  obtain rfl : x₀ = m₀ := realPt_inj (gi (realPt_mem _) (realPt_mem _) (e1.symm.trans e4))
  refine firm_tidy ho hx₀ hm₀ ?_
  have h2 := e3 (fun p => ∀ x' ∈ t.ray, p = φ (c.chart (realPt x')) → c.w.cum t |x'| = c.w.cum t |x₀|) (by
    filter_upwards [near_abs H, line.continuousAt.eventually ((N9_8.isClosed_trace z').isOpen_compl.mem_nhds hz), ray_nhds hv] with r h1 h2 h3 x' hx' e
    obtain ⟨x₁, -, e5, e6, -⟩ := Q.old h3 h2
    have h4 : x₁ = x' := realPt_inj (gi (realPt_mem _) (realPt_mem _) (e5.symm.trans e))
    rw [← h4, ← e6, h1, e2])
  filter_upwards [h2, ray_nhds hx₀] with r h1 h2 using h1 r h2 rfl

/-! ### The states of the walk -/

section
open IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdm (Pt)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd)
open IGBlueprint.Lib.N11_4Sdj (Before)
open IGBlueprint.Lib.N11_4Sdo (DrawnV chart_v)

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {n : ℕ} {B Dm : ℝ} {u : Curve × Curve} {m : Curve} {z : Pt}

/-- **A stroke touches the line at no idle mark after its start.** -/
theorem live_firm (H : N11_4Sch.Site Φ Dm) (hmid : x ∈ Φ.mids false) (hy : Before Φ y) (b : Bd Φ w φ n B x y) (Z : Live Φ w φ x y u m z) {σ : Curve}
    (hs : N11_4Sdm.Stroke Φ z σ) : N11_4Sdm.Firm z.d σ := by
  obtain ⟨⟨e1, e2, e3, e4⟩, W, hl, -, M⟩ := Z
  obtain ⟨zx, zy, μ, zu, zm, d⟩ := z
  subst e1 e2 e3 e4
  intro t v hv hm hσ hne
  have hx : Middle zx := hmid.1
  have L := lane_of hx b.bed
  rcases M with ⟨rfl, hbx, hc, c, z', b', U⟩ | ⟨rfl, -, F, c, R, hr, e, rfl⟩
  · obtain ⟨h, S⟩ := N11_4Sdg.runs_st H.hk b.bed.valid U.runs
    have V := wall_of H.geo H.hp hx b.bed
    have D : DrawnV (frs Φ) zx zy (way zu zm) d w h φ (φ '' half) c z' b' :=
      ⟨⟨L.chart, L.inj, L.sub, L.comp, L.base, L.goal, L.banks⟩, ⟨V.on, V.off⟩, S, U.stroke⟩
    have CV := chart_v (Φ := frs Φ) H.hk.1 D
    obtain ⟨a, t₀, Q⟩ := D.stk (Φ := frs Φ) H.hk.1
    have tr := (D.trace (Φ := frs Φ) H.hk.1).1
    refine firm_fresh Q (P := (way zu zm).trace) (by rw [tr]; exact subset_union_right) hv hm (N11_4Rmt.line_cont CV.good.2.1) fun h1 => hne ?_
    have eP : (⟨zx, zy, .fresh, zu, zm, d⟩ : Pt).P = way zu zm := by
      show (way zu zm).through {d.launch} = _
      rw [CV.tip]; exact N11_4Ssn.thr_finish W.simple
    exact (hs.meet ⟨hσ, by rw [eP]; exact h1⟩).trans hs.start
  · obtain ⟨h, S⟩ := N11_4Sdg.runs_st H.hk b.bed.valid R
    exact firm_launch S.ord hv hm

end

end IGBlueprint.Lib.N11_4Sqt
