import IGBlueprint.Lib.N11_4RnhVew
import IGBlueprint.Lib.N11_4RnoSid

/-! # Node 11.4: the limits of the inverse chart (`ShoreStep`)

`Loc.seen`: if the points of the inverse chart tend to a point which is neither the end of the path nor infinity while the points of the chart leave the
half-plane, then the limit in the chart is seen. So at a point which is not seen, and at infinity, only two limit points are possible, and
the inverse chart converges. At a free seen point `r` the component fills a half ball; the path is off it, so it would run along the line: `Loc.miss`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function MeasureTheory
open scoped NNReal ENNReal
open QuantumZipper (fwdHull fwdMap fwdMapInv)
open InteractingSLE (IsLoewnerTrace ofReal_mem_Hbar)

namespace IGBlueprint.Lib.N11_4Rnh

open IGBlueprint
open IGBlueprint.Lib.N11_4Rno
open IGBlueprint.Lib.N11_1Rep
open IGBlueprint.Lib.N11_1FinGeo (pt_inj pt_open)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)

variable {w : Word} {a : Stage} {T τ : ℝ≥0∞} {O : Set ℂ} {Y : ℂ → ℂ} {l : ℂ → ℝ} {v c : ℝ≥0 → ℝ}

/-- One component off the record, with its chart. -/
structure Loc (w : Word) (a : Stage) (T : ℝ≥0∞) (O : Set ℂ) (Y : ℂ → ℂ) (τ : ℝ≥0∞) (l : ℂ → ℝ) (v c : ℝ≥0 → ℝ) : Prop where
  fine : Fine w a
  le : T ≤ a.life
  comp : ∃ z ∈ off (cutE a T), O = connectedComponentIn (off (cutE a T)) z
  last : Last a T O τ
  frame : IGBlueprint.Lib.N11_1Rep.Frame a O τ Y l v c

namespace Loc

variable (h : Loc w a T O Y τ l v c)

include h

theorem sub_off : O ⊆ off (cutE a T) := by
  obtain ⟨z, -, rfl⟩ := h.comp; exact connectedComponentIn_subset _ _

theorem sub_H : O ⊆ H := fun _ hz => (h.sub_off hz).1

theorem is_open : IsOpen O := by
  obtain ⟨z, -, rfl⟩ := h.comp; exact (isOpen_off _).connectedComponentIn

theorem sub_of_conn {K : Set ℂ} (hK : IsPreconnected K) (h1 : K ⊆ off (cutE a T)) (h2 : (K ∩ O).Nonempty) : K ⊆ O := by
  obtain ⟨z, -, rfl⟩ := h.comp
  obtain ⟨y, hy, hyO⟩ := h2
  rw [connectedComponentIn_eq hyO]
  exact hK.subset_connectedComponentIn hy h1

theorem run {η : ℝ → ℂ} (h1 : IsLoewnerTrace a.toDrive.realDriver η) (h2 : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → η t = a.η t)
    (h3 : a.life = ⊤ → Tendsto (fun t => ‖η t‖) atTop atTop) {z : ℂ} (hz : z ∈ O) : Run a.toDrive.realDriver η τ z := by
  refine ⟨driver_cont h.fine, driver_zero h.fine, h1, h.last.pos, fun s hs => ⟨h.sub_H hz, fun hh => disjoint_left.1 (h.last.off s hs) hz hh⟩, ?_⟩
  rcases eq_or_ne τ ⊤ with h4 | h4
  · exact Or.inl ⟨h4, h3 (top_unique ((h4.symm.le.trans h.last.le).trans h.le))⟩
  · obtain ⟨t, ht⟩ := (⟨_, ENNReal.coe_toNNReal h4⟩ : ∃ S : ℝ≥0, (S : ℝ≥0∞) = τ)
    have h5 : (t : ℝ≥0∞) ≤ T := ht.trans_le h.last.le
    exact Or.inr ⟨t, ht.symm, by rw [h2 t (h5.trans h.le)]; exact ((mem_off h.fine h.le z).1 (h.sub_off hz)).2 t h5⟩

/-- **A connected set off the path up to the last time which meets the component lies in it.** The later path does not enter the hull of the last time. -/
theorem sub_of_early {K : Set ℂ} (hK : IsPreconnected K) (hKH : K ⊆ H) (h1 : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ τ → a.η t ∉ K) (h2 : (K ∩ O).Nonempty) : K ⊆ O := by
  refine h.sub_of_conn hK (fun z hz => (mem_off h.fine h.le z).2 ⟨hKH hz, fun t ht e => ?_⟩) h2
  by_cases h3 : (t : ℝ≥0∞) ≤ τ
  · exact h1 t h3 (e ▸ hz)
  rcases h.last.last with h4 | ⟨t₀, rfl, h4⟩
  · exact h3 (h4 ▸ ht)
  obtain ⟨η, g1, g2, g3⟩ := global_trace h.fine
  obtain ⟨y, hy, hyO⟩ := h2
  have hrun := h.run g1 g2 g3 hyO
  have hle : (t₀ : ℝ≥0∞) ≤ a.life := h.last.le.trans h.le
  have g4 : K ⊆ QuantumZipper.H \ η '' Icc 0 (t₀ : ℝ) := by
    refine fun u hu => ⟨hKH hu, ?_⟩
    rintro ⟨r, hr, rfl⟩
    have h5 : (r.toNNReal : ℝ≥0) ≤ t₀ := Real.toNNReal_le_iff_le_coe.2 hr.2
    have h6 := g2 r.toNNReal ((ENNReal.coe_le_coe.2 h5).trans hle)
    rw [Real.coe_toNNReal _ hr.1] at h6
    exact h1 _ (ENNReal.coe_le_coe.2 h5) (h6 ▸ hu)
  have g5 : z ∈ fwdHull a.toDrive.realDriver t₀ := by
    by_contra hn
    exact swallow_conn g1 hK t₀.coe_nonneg g4 hz hy hn (h4 hyO)
  have hcl : IsClosed (η '' Icc 0 (t₀ : ℝ)) := (isCompact_Icc.image_of_continuousOn (g1.2.1.mono fun _ h => h.1)).isClosed
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (QuantumZipper.isOpen_H.sdiff hcl) z (g4 hz)
  have h7 := hrun.trace_closure (t := t) (s := t₀) (ENNReal.coe_le_coe.1 (not_le.1 h3).le)
  rw [g2 t (ht.trans h.le), e] at h7
  obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1 h7 _ isOpen_ball (mem_ball_self hδ)
  exact swallow_conn g1 (convex_ball z δ).isPreconnected t₀.coe_nonneg hb hu (mem_ball_self hδ) hu'.2 g5

/-- The path has an end at the last time, which is a point of the record. -/
theorem exists_end : ∃ e : Sph, e ∈ (cutE a T).trace ∧ Tendsto (fun t : ℝ≥0 => pt (a.η t)) (tail τ) (𝓝 e) ∧ ∀ t : ℝ≥0, τ = t → e = pt (a.η t) := by
  rcases eq_or_ne τ ⊤ with h4 | h4
  · have hT : T = ⊤ := top_unique (h4.symm.le.trans h.last.le)
    have hl : a.life = ⊤ := top_unique (hT.symm.le.trans h.le)
    refine ⟨pole, (pole_mem_cut h.fine h.le).2 hT, (h.fine.traced.generated.2.2.2 hl).mono_left ?_, fun t ht => absurd (ht.symm.trans h4) ENNReal.coe_ne_top⟩
    exact tendsto_atTop.2 fun t => tail_ge (h4 ▸ ENNReal.coe_lt_top)
  · obtain ⟨t, ht⟩ := (⟨_, ENNReal.coe_toNNReal h4⟩ : ∃ S : ℝ≥0, (S : ℝ≥0∞) = τ)
    refine ⟨pt (a.η t), (pt_mem_cut h.fine h.le _).2 ⟨t, ht.trans_le h.last.le, rfl⟩, ?_, fun t' ht' => ?_⟩
    · have h5 : Continuous fun t => pt (a.η t) := pt_open.continuous.comp (N4_3Start.eta_continuous h.fine.traced.generated)
      rw [← ht]
      exact (h5.tendsto t).mono_left ((tail_coe t).trans nhdsWithin_le_nhds)
    · rw [ENNReal.coe_injective (ht.trans ht')]

theorem inv_mem {ζ : ℂ} (hζ : ζ ∈ H) : invFunOn Y O ζ ∈ O ∧ Y (invFunOn Y O ζ) = ζ :=
  ⟨invFunOn_mem (h.frame.bij.surjOn hζ), invFunOn_eq (h.frame.bij.surjOn hζ)⟩

theorem inv_cont : ContinuousOn (invFunOn Y O) H := by
  have := (N11_1FinGeo.inv_diff h.is_open h.frame.diff h.frame.bij.injOn).continuousOn
  rwa [h.frame.bij.image_eq] at this

/-- The maps of the time `s` are inverse to each other on the component. -/
theorem inv_centered {s : ℝ≥0} (hs : (s : ℝ≥0∞) < τ) {z : ℂ} (hz : z ∈ O) : Inv a s (a.toDrive.centered s z) = z ∧ a.toDrive.centered s z ∈ H := by
  have h1 : z ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver s := ⟨h.sub_H hz, fun hh => disjoint_left.1 (h.last.off s hs) hz hh⟩
  exact ⟨QuantumZipper.RS.fwdMapInv_fwdMap (driver_cont h.fine) (driver_zero h.fine) s.coe_nonneg h1,
    QuantumZipper.FwdHolo.mapsTo_fwdMap (driver_cont h.fine) s.coe_nonneg h1⟩

/-- **A limit point which is neither the end of the path nor infinity is seen.** -/
theorem seen {e : Sph} (he : Tendsto (fun t : ℝ≥0 => pt (a.η t)) (tail τ) (𝓝 e)) (he' : ∀ t : ℝ≥0, τ = t → e = pt (a.η t))
    {𝒱 : Ultrafilter ℂ} (hV : ∀ᶠ ζ in (𝒱 : Filter ℂ), ζ ∈ H) (hV' : ∀ z ∈ H, ¬ (𝒱 : Filter ℂ) ≤ 𝓝 z) {p : ℂ}
    (hp : Tendsto (fun ζ => pt (invFunOn Y O ζ)) 𝒱 (𝓝 (pt p))) (hpe : pt p ≠ e) :
    ∃ (s : ℝ≥0) (x q : ℝ), 0 < s ∧ (s : ℝ≥0∞) < τ ∧ View a O Y s x q ∧ (𝒱 : Filter ℂ) ≤ 𝓝 (x : ℂ) := by
  have hW := driver_cont h.fine
  have h0 := driver_zero h.fine
  obtain ⟨η, g1, g2, g3⟩ := global_trace h.fine
  -- a time after which the path stays away from `p`
  obtain ⟨U, U', hU, hU', hpU, heU, hd⟩ := t2_separation hpe
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hU.preimage pt_open.continuous) p hpU
  obtain ⟨t₀, ht₀, h1⟩ := tail_basis h.last.pos (he.eventually (hU'.mem_nhds heU))
  obtain ⟨t₁, ht₁, ht₁'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h.last.pos
  set s := max t₀ t₁ with hsd
  have hs0 : 0 < s := (ENNReal.coe_pos.1 ht₁).trans_le (le_max_right _ _)
  have hs : (s : ℝ≥0∞) < τ := by
    rcases max_choice t₀ t₁ with e | e <;> rw [hsd, e] <;> assumption
  have haway : ∀ t : ℝ≥0, s ≤ t → (t : ℝ≥0∞) ≤ τ → a.η t ∉ ball p δ := fun t h2 h3 h4 => by
    refine disjoint_left.1 hd (hb h4) ?_
    rcases h3.eq_or_lt with h5 | h5
    · exact he' t h5.symm ▸ heU
    · exact h1 ⟨(le_max_left _ _).trans h2, h5⟩
  -- the limit at the time `s`
  have hz : Tendsto (invFunOn Y O) 𝒱 (𝓝 p) := pt_open.isInducing.tendsto_nhds_iff.2 hp
  have hzO : ∀ᶠ ζ in (𝒱 : Filter ℂ), invFunOn Y O ζ ∈ O := hV.mono fun ζ hζ => (h.inv_mem hζ).1
  set g : ℂ → ℂ := fun ζ => a.toDrive.centered s (invFunOn Y O ζ) with hg
  have hgH : ∀ᶠ ζ in (𝒱 : Filter ℂ), g ζ ∈ H := hzO.mono fun ζ hζ => (h.inv_centered hs hζ).2
  obtain ⟨C, hC, hC'⟩ := InteractingSLE.WangWu.exists_norm_fwdMap_sub_le hW h0 s.coe_nonneg
  have hbd : ∀ᶠ ζ in (𝒱 : Filter ℂ), g ζ ∈ closedBall p (C + 1) := by
    filter_upwards [hzO, hz.eventually (ball_mem_nhds p one_pos)] with ζ h2 h3
    have h4 := hC' _ ⟨h.sub_H h2, fun hh => disjoint_left.1 (h.last.off s hs) h2 hh⟩
    rw [mem_closedBall]
    refine (dist_triangle _ (invFunOn Y O ζ) _).trans (add_le_add ?_ (mem_ball.1 h3).le)
    rw [dist_eq_norm]; exact h4
  obtain ⟨q, -, hq⟩ := (isCompact_closedBall p (C + 1)).ultrafilter_le_nhds (𝒱.map g) (le_principal_iff.2 hbd)
  have hgq : Tendsto g 𝒱 (𝓝[H] q) := tendsto_nhdsWithin_iff.2 ⟨hq, hgH⟩
  have hqb : q ∈ QuantumZipper.Hbar := InteractingSLE.isClosed_Hbar.mem_of_tendsto (tendsto_nhds_of_tendsto_nhdsWithin hgq) (hgH.mono fun _ h => QuantumZipper.H_subset_Hbar h)
  have hInv : Tendsto (Inv a s) (𝓝[H] q) (𝓝 p) := by
    have h2 := (g1.hasBdryLimits hW h0 s.coe_nonneg).tendsto hqb
    have h3 : Tendsto (fun ζ => Inv a s (g ζ)) 𝒱 (𝓝 (extendFrom QuantumZipper.H (fwdMapInv a.toDrive.realDriver s) q)) := h2.comp hgq
    have h4 := tendsto_nhds_unique (h3.congr' (hzO.mono fun ζ hζ => (h.inv_centered hs hζ).1)) hz
    rw [h4] at h2; exact h2
  -- a half ball at `q` goes to the component
  obtain ⟨r, hr, hrb⟩ := Metric.mem_nhdsWithin_iff.1 (hInv (ball_mem_nhds p hδ))
  have hInvH : ∀ ζ ∈ H, Inv a s ζ ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver s := fun ζ hζ =>
    QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW h0 s.coe_nonneg hζ
  have hInvc : ContinuousOn (Inv a s) H := (InteractingSLE.isConformalBijection_fwdMapInv hW h0 s.coe_nonneg).1.continuousOn
  have hKO : Inv a s '' (ball q r ∩ H) ⊆ O := by
    refine h.sub_of_early (((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _ (hInvc.mono inter_subset_right)) ?_ ?_ ?_
    · rintro _ ⟨ζ, hζ, rfl⟩; exact (hInvH ζ hζ.2).1
    · rintro t ht ⟨ζ, hζ, e⟩
      rcases le_total s t with h2 | h2
      · exact haway t h2 ht (e ▸ hrb hζ)
      · obtain ⟨z₀, hz₀, hz₀'⟩ := h.comp
        have hrun := h.run g1 g2 g3 (hz₀' ▸ mem_connectedComponentIn hz₀)
        refine hrun.trace_mem h2 ?_
        rw [g2 t (ht.trans (h.last.le.trans h.le)), ← e]
        exact hInvH ζ hζ.2
    · obtain ⟨ζ, h2, h3, h4⟩ := (hzO.and (hgH.and ((tendsto_nhds_of_tendsto_nhdsWithin hgq).eventually (ball_mem_nhds q hr)))).exists
      exact ⟨invFunOn Y O ζ, ⟨g ζ, ⟨h4, h3⟩, (h.inv_centered hs h2).1⟩, h2⟩
  rcases (show 0 ≤ q.im from hqb).eq_or_lt with hqi | hqi
  · obtain ⟨q', rfl⟩ : ∃ q' : ℝ, q = q' := ⟨q.re, Complex.ext (by simp) (by simp [← hqi])⟩
    have hq0 : q' ≠ 0 := by
      rintro rfl
      have h2 : Tendsto (Inv a s) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 (η s)) := by
        rw [Complex.ofReal_zero]; exact g1.tendsto_fwdMapInv_tip hW h0 s.coe_nonneg
      have : (𝓝[H] ((0 : ℝ) : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot 0
      have h3 := tendsto_nhds_unique hInv h2
      rw [g2 s ((hs.le.trans h.last.le).trans h.le)] at h3
      exact haway s le_rfl hs.le (h3 ▸ mem_ball_self hδ)
    obtain ⟨x, hx⟩ := view_of_sub h.fine h.sub_H h.last.pos h.last.off h.frame hs hr hq0 fun ζ hζ => hKO ⟨ζ, hζ, rfl⟩
    refine ⟨s, x, q', hs0, hs, hx, ?_⟩
    have h2 : Tendsto (fun ζ => Y (Inv a s (g ζ))) 𝒱 (𝓝 (x : ℂ)) := hx.forth.comp hgq
    exact tendsto_id'.1 (h2.congr' (by
      filter_upwards [hV] with ζ hζ
      rw [(h.inv_centered hs (h.inv_mem hζ).1).1, (h.inv_mem hζ).2]; rfl))
  · exfalso
    have : (𝓝[H] q).NeBot := by
      rw [show (𝓝[H] q) = 𝓝 q from (QuantumZipper.isOpen_H.nhdsWithin_eq hqi)]; infer_instance
    have h2 : Inv a s q = p := tendsto_nhds_unique (hInvc q hqi) hInv
    have h3 : p ∈ O := h2 ▸ hKO ⟨q, ⟨mem_ball_self hr, hqi⟩, rfl⟩
    refine hV' (Y p) (h.frame.bij.mapsTo h3) ?_
    have h4 := ((h.frame.diff.continuousOn.continuousAt (h.is_open.mem_nhds h3)).tendsto).comp hz
    exact tendsto_id'.1 (h4.congr' (hV.mono fun ζ hζ => (h.inv_mem hζ).2))

theorem land (x : ℝ) : ∃ g : Sph, Tendsto (fun ζ => pt (invFunOn Y O ζ)) (𝓝[H] (x : ℂ)) (𝓝 g) ∧
    ((∀ r : ℝ, g = realPt r → realPt r ∈ (cutE a T).trace) ∨ ∃ (s : ℝ≥0) (q : ℝ), 0 < s ∧ (s : ℝ≥0∞) < τ ∧ View a O Y s x q) := by
  by_cases hs : ∃ (s : ℝ≥0) (q : ℝ), 0 < s ∧ (s : ℝ≥0∞) < τ ∧ View a O Y s x q
  · obtain ⟨s, q, h1, h2, h3⟩ := hs
    obtain ⟨η, g1, -, -⟩ := global_trace h.fine
    have h4 := (g1.hasBdryLimits (driver_cont h.fine) (driver_zero h.fine) s.coe_nonneg).tendsto (ofReal_mem_Hbar q)
    refine ⟨pt (extendFrom QuantumZipper.H (fwdMapInv a.toDrive.realDriver s) q), ?_, Or.inr ⟨s, q, h1, h2, h3⟩⟩
    have h5 : Tendsto (fun ζ => a.toDrive.centered s (invFunOn Y O ζ)) (𝓝[H] (x : ℂ)) (𝓝[H] (q : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨h3.back, eventually_nhdsWithin_of_forall fun ζ hζ => (h.inv_centered h2 (h.inv_mem hζ).1).2⟩
    refine (pt_open.continuous.tendsto _).comp ((h4.comp h5).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ζ hζ using (h.inv_centered h2 (h.inv_mem hζ).1).1
  · obtain ⟨e, h1, h2, h3⟩ := h.exists_end
    obtain ⟨g, hg, hg'⟩ := lim_of_finite (x := x) one_pos (h.inv_cont.mono inter_subset_right) (F := {e, pole}) (by simp) fun 𝒱 h𝒱 y hy => by
      by_contra hn
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
      obtain ⟨p, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hn.2
      have h4 : (𝒱 : Filter ℂ) ≤ 𝓝 (x : ℂ) := h𝒱.trans nhdsWithin_le_nhds
      obtain ⟨s, x', q, h5, h6, h7, h8⟩ := h.seen h2 h3 (h𝒱 self_mem_nhdsWithin) (fun z hz hz' => by
        have h9 : (x : ℂ) = z := tendsto_nhds_unique (f := id) h4 hz'
        exact (show 0 < z.im from hz).ne' (by rw [← h9]; simp)) hy hn.1
      have h9 : (x : ℂ) = x' := tendsto_nhds_unique (f := id) h4 h8
      exact hs ⟨s, q, h5, h6, Complex.ofReal_injective h9 ▸ h7⟩
    refine ⟨g, hg', Or.inl fun r hr => ?_⟩
    rcases hg with rfl | hg
    · exact hr ▸ h1
    · exact absurd (hr.symm.trans hg) (OnePoint.coe_ne_infty _)

theorem top : ∃ g : Sph, Tendsto (fun ζ => pt (invFunOn Y O ζ)) (cocompact ℂ ⊓ 𝓟 H) (𝓝 g) := by
  obtain ⟨e, h1, h2, h3⟩ := h.exists_end
  have hup : ∀ ξ ∈ H, -ξ⁻¹ ∈ H := fun ξ hξ => by
    have h4 : 0 < ξ.im := hξ
    have h5 : ξ ≠ 0 := fun h => by rw [h] at h4; exact lt_irrefl _ h4
    show 0 < (-ξ⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos h4 (Complex.normSq_pos.2 h5)
  have hcc : ∀ ξ ∈ H, ContinuousAt (fun ξ : ℂ => -ξ⁻¹) ξ := fun ξ hξ =>
    (continuousAt_inv₀ fun h => lt_irrefl (0 : ℝ) (by have h4 : 0 < ξ.im := hξ; rwa [h] at h4)).neg
  obtain ⟨g, -, hg⟩ := lim_of_finite (x := 0) one_pos (ψ := fun ξ => invFunOn Y O (-ξ⁻¹))
    ((h.inv_cont.comp (fun ξ hξ => (hcc ξ hξ).continuousWithinAt) hup).mono inter_subset_right) (F := {e, pole}) (by simp) fun 𝒱 h𝒱 y hy => by
      by_contra hn
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
      obtain ⟨p, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hn.2
      have h4 : (𝒱 : Filter ℂ) ≤ 𝓝[≠] (0 : ℂ) := by
        refine h𝒱.trans ?_
        rw [Complex.ofReal_zero]
        exact nhdsWithin_mono _ fun z hz e => lt_irrefl (0 : ℝ) (by have h4 : 0 < z.im := hz; rwa [show z = 0 from e] at h4)
      have h5 : Tendsto (fun ξ : ℂ => -ξ⁻¹) 𝒱 (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact]
        exact tendsto_neg_cobounded.comp (tendsto_inv₀_nhdsNE_zero.mono_left h4)
      have h6 : ∀ z : ℂ, ¬ ((𝒱.map fun ξ => -ξ⁻¹ : Ultrafilter ℂ) : Filter ℂ) ≤ 𝓝 z := fun z hz =>
        ((𝒱.map fun ξ => -ξ⁻¹ : Ultrafilter ℂ)).neBot.ne (le_bot_iff.1 ((le_inf hz h5).trans (disjoint_nhds_cocompact z).le_bot))
      obtain ⟨s, x', q, -, -, -, h8⟩ := h.seen (𝒱 := 𝒱.map fun ξ => -ξ⁻¹) h2 h3
        (show ∀ᶠ ξ in (𝒱 : Filter ℂ), -ξ⁻¹ ∈ H from mem_of_superset (h𝒱 self_mem_nhdsWithin) hup) (fun z _ => h6 z) (p := p) hy hn.1
      exact h6 _ h8
  refine ⟨g, ?_⟩
  have h4 : Tendsto (fun ζ : ℂ => -ζ⁻¹) (cocompact ℂ ⊓ 𝓟 H) (𝓝[H] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_inf_principal.2 (Eventually.of_forall hup)⟩
    have := (tendsto_inv₀_cobounded (α := ℂ)).neg
    rw [Metric.cobounded_eq_cocompact, neg_zero] at this
    rw [Complex.ofReal_zero]
    exact this.mono_left inf_le_left
  refine (hg.comp h4).congr fun ζ => ?_
  simp [Function.comp]

/-- **The path does not come back to a free seen point.** -/
theorem miss {s : ℝ≥0} {x q r : ℝ} {t : ℝ≥0} (hs : (s : ℝ≥0∞) < τ) (hV : View a O Y s x q) (h1 : Tendsto (Inv a s) (𝓝[H] (q : ℂ)) (𝓝 (r : ℂ)))
    (h2 : ∀ u ≤ s, a.η u ≠ (r : ℂ)) (h3 : (t : ℝ≥0∞) ≤ T) (h4 : a.η t = (r : ℂ)) : (t : ℝ≥0∞) = T := by
  by_contra hne
  have htT : (t : ℝ≥0∞) < T := lt_of_le_of_ne h3 hne
  have hW := driver_cont h.fine
  have h0 := driver_zero h.fine
  obtain ⟨η, g1, g2, -⟩ := global_trace h.fine
  have hsl : (s : ℝ≥0∞) ≤ a.life := (hs.le.trans h.last.le).trans h.le
  have hn : (r : ℂ) ∉ η '' Icc 0 (s : ℝ) := by
    rintro ⟨u, hu, e⟩
    have h5 : (u.toNNReal : ℝ≥0) ≤ s := Real.toNNReal_le_iff_le_coe.2 hu.2
    have h6 := g2 u.toNNReal ((ENNReal.coe_le_coe.2 h5).trans hsl)
    rw [Real.coe_toNNReal _ hu.1, e] at h6
    exact h2 _ h5 h6.symm
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact h2 0 zero_le (by rw [h.fine.traced.generated.1.1, Complex.ofReal_zero])
  have : (𝓝[H] (q : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot q
  have hInvH : ∀ᶠ ζ in 𝓝[H] (q : ℂ), Inv a s ζ ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver s := eventually_nhdsWithin_of_forall fun ζ hζ =>
    QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW h0 s.coe_nonneg hζ
  obtain ⟨u, hu⟩ := InteractingSLE.GB7a.exists_isForwardSol_of_mem_closure hW h0 (toLT g1 (s + 1)) s.coe_nonneg (lt_add_one _) hr0 hn
    (mem_closure_of_tendsto h1 hInvH)
  have hF := InteractingSLE.tendsto_fwdMap_of_isForwardSol hW s.coe_nonneg hu
  have huq : u s = q := by
    have h5 : Tendsto (Inv a s) (𝓝[H] (q : ℂ)) (𝓝[QuantumZipper.H] (r : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨h1, hInvH.mono fun _ h => h.1⟩
    refine tendsto_nhds_unique (hF.comp h5) ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    exact (QuantumZipper.RS.fwdMap_fwdMapInv hW h0 s.coe_nonneg hζ).symm
  rw [huq] at hF
  -- the component fills a half ball at `r`
  have hcl : IsClosed (η '' Icc 0 (s : ℝ)) := (isCompact_Icc.image_of_continuousOn (g1.2.1.mono fun _ h => h.1)).isClosed
  obtain ⟨ε, hε, hεb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hn
  obtain ⟨ζ₀, h6, h7⟩ := (hInvH.and (h1.eventually (ball_mem_nhds _ hε))).exists
  have hoffh : ∀ z ∈ ball (r : ℂ) ε ∩ QuantumZipper.H, z ∉ fwdHull a.toDrive.realDriver s := fun z hz =>
    swallow_conn g1 ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected s.coe_nonneg (fun y hy => ⟨hy.2, hεb hy.1⟩) ⟨h7, h6.1⟩ hz h6.2
  obtain ⟨ρ, hρ, hρO⟩ := hV.sub
  have hfill : ∀ᶠ z in 𝓝[QuantumZipper.H] (r : ℂ), z ∈ O := by
    filter_upwards [hF.eventually (ball_mem_nhds _ hρ), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (r : ℂ) hε)] with z h8 h9 h10
    have h11 := hoffh z ⟨h10, h9⟩
    have h12 := hρO _ ⟨h8, QuantumZipper.FwdHolo.mapsTo_fwdMap hW s.coe_nonneg ⟨h9, h11⟩⟩
    rwa [show Inv a s (fwdMap a.toDrive.realDriver s z) = z from QuantumZipper.RS.fwdMapInv_fwdMap hW h0 s.coe_nonneg ⟨h9, h11⟩] at h12
  obtain ⟨ε', hε', hO⟩ := Metric.mem_nhdsWithin_iff.1 hfill
  -- so the path runs along the line for an interval of times
  have hc := N4_3Start.eta_continuous h.fine.traced.generated
  obtain ⟨t₂, h8, h9⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htT
  have h10 : ∀ᶠ u in 𝓝 t, a.η u ∈ ball (r : ℂ) ε' ∧ u < t₂ := by
    refine Filter.Eventually.and ?_ (Iio_mem_nhds (ENNReal.coe_lt_coe.1 h8))
    have := hc.tendsto t
    rw [h4] at this
    exact this (ball_mem_nhds _ hε')
  obtain ⟨t₃, h11, h12⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (mem_nhdsWithin_of_mem_nhds h10)
  have h13 := InteractingSLE.Lemma25.volume_Icc_notMem_H (toLT g1 (t₃ + 1)) hW h0 (lt_add_one (t₃ : ℝ))
  have h14 : volume (Icc (t : ℝ) t₃) = 0 := by
    refine measure_mono_null (fun u hu => ?_) h13
    have hu0 : 0 ≤ u := t.coe_nonneg.trans hu.1
    refine ⟨⟨hu0, hu.2⟩, fun hH => ?_⟩
    obtain ⟨h15, h16⟩ := h12 (show u.toNNReal ∈ Icc t t₃ from ⟨NNReal.le_toNNReal_of_coe_le hu.1, Real.toNNReal_le_iff_le_coe.2 hu.2⟩)
    have h17 : (u.toNNReal : ℝ≥0∞) ≤ T := (ENNReal.coe_le_coe.2 (show u.toNNReal ≤ t₂ from le_of_lt h16)).trans h9.le
    have h18 := g2 u.toNNReal (h17.trans h.le)
    rw [Real.coe_toNNReal _ hu0] at h18
    rw [h18] at hH
    exact ((mem_off h.fine h.le _).1 (h.sub_off (hO ⟨h15, hH⟩))).2 _ h17 rfl
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h14
  have : (t : ℝ) < t₃ := NNReal.coe_lt_coe.2 h11
  linarith

theorem shore : Shore a T O Y τ :=
  ⟨h.land, h.top, fun _ _ _ _ _ hs hV h1 h2 h3 h4 => Or.inl (h.miss hs hV h1 h2 h3 h4)⟩

end Loc

/-- **The limits at all points of the chart.** Neither `StandStep` nor `FlowStep` is used. -/
theorem shoreStep : ShoreStep := fun _ _ _ _ _ _ _ _ _ _ _ ha _ hT hO hL hF => (Loc.mk ha hT hO hL hF).shore

end IGBlueprint.Lib.N11_4Rnh
