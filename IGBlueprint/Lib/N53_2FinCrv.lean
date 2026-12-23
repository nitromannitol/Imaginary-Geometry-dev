import IGBlueprint.OuterArcs
import IGBlueprint.Lib.N53_2FinExt
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N36_2FinWidDck

/-!
# Node 53.2: the curves of the outer view

`packed_fun`, `line_deck`, `between_fun`: a packed line, its translates and its pieces, written with `lineArc`. `arc_fun`: a monotone change of parameter
between two boundary functions. `rev_fun`: the reversed curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc pk packed_par firstTime_run unpack_pk lineArc_continuousOn lineArc_zero lineArc_one lineArc_mid)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N36_2Fin (dk dk_pk dk_vertex arc_deck)
open IGBlueprint.Lib.N62_7Fin (ofFun_reparam ofFun_congr Clk exists_clocked map_ofFun)

variable {e : Passage} {M : ℝ → ℂ}

/-- The packed points with the two ends. -/
def Pts : Set Sph := {x | x = pt (-1) ∨ x = pt 1 ∨ ∃ z, x = pt (pk z)}

theorem pd_dk (j : ℤ) {x : Sph} (h : x ∈ Pts) : packedDeck j x = dk j x := by
  unfold packedDeck
  rcases h with rfl | rfl | ⟨z, rfl⟩
  · rw [ite_eq_left (show pt (-1) ∈ ({pt (-1), pt 1} : Set Sph) from Or.inl rfl), (dk_vertex j).1]
  · rw [ite_eq_left (show pt 1 ∈ ({pt (-1), pt 1} : Set Sph) from Or.inr rfl), (dk_vertex j).2]
  · rw [ite_eq_right, unpack_pk, dk_pk]; · rfl
    rintro (h | h)
    · exact N29_5Fin.neg_one_notMem_Diam (OnePoint.coe_injective h ▸ N29_5Fin.pk_mem z)
    · exact N29_5Fin.one_notMem_Diam (OnePoint.coe_injective (mem_singleton_iff.1 h) ▸ N29_5Fin.pk_mem z)

theorem arc_pts (M : ℝ → ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : pt (lineArc M t) ∈ Pts := by
  rcases N29_5Fin.Icc_cases ht with rfl | rfl | h
  · rw [lineArc_zero]; exact .inl rfl
  · rw [lineArc_one]; exact .inr (.inl rfl)
  · rw [lineArc_mid h]; exact .inr (.inr ⟨_, rfl⟩)

theorem arc_cont (hM : ProperLine M) : ContinuousOn (fun t => pt (lineArc M t)) (Icc 0 1) :=
  OnePoint.continuous_coe.comp_continuousOn (lineArc_continuousOn hM)

theorem packed_fun (h : ProperLine e.pos) : e.packedLine = Curve.ofFun fun t => pt (lineArc e.pos t) := by
  refine ofFun_congr (arc_cont h) fun u _ => ?_
  show pt (lineArc e.pos u) = _
  unfold lineArc
  split_ifs <;> rfl

/-- The translate of a passage. -/
def sh (e : Passage) (j : ℤ) : Passage := {e with pos := deck j ∘ e.pos}

theorem line_deck (h : ProperLine e.pos) (j : ℤ) : e.packedLine.map (packedDeck j) = (sh e j).packedLine := by
  have hs : ProperLine (sh e j).pos := N29_2.properLine_deck h j
  have key : ∀ t ∈ Icc (0 : ℝ) 1, packedDeck j (pt (lineArc e.pos t)) = pt (lineArc (sh e j).pos t) := fun t ht => by
    rw [pd_dk j (arc_pts _ ht)]; exact (arc_deck (f := e.pos) (g := (sh e j).pos) rfl t).symm
  rw [packed_fun h, packed_fun hs, map_ofFun (arc_cont h) ((arc_cont hs).congr key)]
  exact ofFun_congr (arc_cont hs) fun u hu => (key u hu).symm

/-- **A piece of a packed line.** -/
theorem between_fun (h : ProperLine e.pos) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    e.packedLine.between (pt (lineArc e.pos s)) (pt (lineArc e.pos t)) = Curve.ofFun fun u => pt (lineArc e.pos (s + u * (t - s))) := by
  obtain ⟨φ, hφ⟩ := packed_par h
  have e1 : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → e.packedLine.firstTime {pt (lineArc e.pos s)} = φ s :=
    fun {s} hs => by rw [← hφ.run s hs]; exact firstTime_run hφ.simple (hφ.mem s hs)
  have hI : ∀ u ∈ Icc (0 : ℝ) 1, s + u * (t - s) ∈ Icc s t := fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs.1 ht.2
  have hg : ContinuousOn (fun u : ℝ => e.packedLine.run (φ s + (φ t - φ s) * u)) (Icc 0 1) :=
    ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn
  have e2 : e.packedLine.between (pt (lineArc e.pos s)) (pt (lineArc e.pos t)) = Curve.ofFun fun u => e.packedLine.run (φ s + (φ t - φ s) * u) := by
    unfold Curve.between; rw [e1 hs, e1 ht]; rfl
  rw [e2]
  symm
  rcases hst.eq_or_lt with rfl | hlt
  · refine ofFun_congr hg fun u _ => ?_
    simp only [sub_self, zero_mul, mul_zero, add_zero]; exact hφ.run s hs
  have hd : 0 < φ t - φ s := sub_pos.2 (hφ.mono hs ht hlt)
  have hd' : 0 < t - s := sub_pos.2 hlt
  refine ofFun_reparam (φ := fun u => (φ (s + u * (t - s)) - φ s) / (φ t - φ s)) hg ⟨fun u hu v hv huv => ?_, fun u hu => ?_, fun v hv => ?_⟩
    fun u hu => ?_
  · refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) hd.le
    exact hφ.mono.monotoneOn (hsub (hI u hu)) (hsub (hI v hv)) (by nlinarith)
  · have h1 := hφ.mono.monotoneOn hs (hsub (hI u hu)) (hI u hu).1
    have h2 := hφ.mono.monotoneOn (hsub (hI u hu)) ht (hI u hu).2
    exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  · have h1 : φ s + (φ t - φ s) * v ∈ Icc (φ s) (φ t) := ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
    obtain ⟨r, hr, hr'⟩ := hφ.surj _ ⟨(hφ.mem s hs).1.trans h1.1, h1.2.trans (hφ.mem t ht).2⟩
    have h2 : s ≤ r := (hφ.mono.le_iff_le hs hr).1 (hr' ▸ h1.1)
    have h3 : r ≤ t := (hφ.mono.le_iff_le hr ht).1 (hr' ▸ h1.2)
    refine ⟨(r - s) / (t - s), ⟨div_nonneg (by linarith) hd'.le, (div_le_one hd').2 (by linarith)⟩, ?_⟩
    show (φ (s + (r - s) / (t - s) * (t - s)) - φ s) / (φ t - φ s) = v
    rw [div_mul_cancel₀ _ hd'.ne', add_sub_cancel, hr', add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne']
  · rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    exact hφ.run _ (hsub (hI u hu))

/-- **A monotone change of parameter.** -/
theorem arc_fun {i r : ℝ → Sph} (hi : Continuous i) {c : ℝ → ℝ} {μ σ X β : ℝ} (hμ : μ ≤ σ) (hc : ContinuousOn c (Icc μ σ))
    (hm : MonotoneOn c (Icc μ σ) ∨ AntitoneOn c (Icc μ σ)) (h0 : c μ = X) (h1 : c σ = β) (h : ∀ q ∈ Icc μ σ, i (c q) = r q) :
    Curve.ofFun (fun u => r (μ + u * (σ - μ))) = Curve.ofFun fun u => i (X + u * (β - X)) := by
  have hg : ContinuousOn (fun u : ℝ => i (X + u * (β - X))) (Icc 0 1) := (hi.comp (by fun_prop)).continuousOn
  have hI : ∀ u ∈ Icc (0 : ℝ) 1, μ + u * (σ - μ) ∈ Icc μ σ := fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hl : μ ∈ Icc μ σ := ⟨le_rfl, hμ⟩
  have hr : σ ∈ Icc μ σ := ⟨hμ, le_rfl⟩
  by_cases hX : β = X
  · refine ofFun_congr hg fun u hu => ?_
    have h2 : c (μ + u * (σ - μ)) = X := by
      have h3 := hI u hu
      rcases hm with hm | hm
      · exact le_antisymm ((hm h3 hr h3.2).trans (h1.trans hX).le) (h0 ▸ hm hl h3 h3.1)
      · exact le_antisymm (h0 ▸ hm hl h3 h3.1) ((h1.trans hX).ge.trans (hm h3 hr h3.2))
    simp only [hX, sub_self, mul_zero, add_zero]
    rw [← h _ (hI u hu), h2]
  have hd : β - X ≠ 0 := sub_ne_zero.2 hX
  have hmono : MonotoneOn (fun q => (c q - X) / (β - X)) (Icc μ σ) := by
    rcases hm with hm | hm
    · have hp : 0 < β - X := lt_of_le_of_ne (sub_nonneg.2 (h0 ▸ h1 ▸ hm hl hr hμ)) (Ne.symm hd)
      exact fun x hx y hy hxy => div_le_div_of_nonneg_right (sub_le_sub_right (hm hx hy hxy) _) hp.le
    · have hp : β - X < 0 := lt_of_le_of_ne (sub_nonpos.2 (h0 ▸ h1 ▸ hm hl hr hμ)) hd
      exact fun x hx y hy hxy => div_le_div_of_nonpos_of_le hp.le (sub_le_sub_right (hm hx hy hxy) _)
  have hk0 : (c μ - X) / (β - X) = 0 := by rw [h0, sub_self, zero_div]
  have hk1 : (c σ - X) / (β - X) = 1 := by rw [h1, div_self hd]
  refine ofFun_reparam (φ := fun u => (c (μ + u * (σ - μ)) - X) / (β - X)) hg ⟨fun u hu v hv huv => ?_, fun u hu => ?_, fun v hv => ?_⟩ fun u hu => ?_
  · exact hmono (hI u hu) (hI v hv) (by nlinarith)
  · exact ⟨hk0 ▸ hmono hl (hI u hu) (hI u hu).1, hk1 ▸ hmono (hI u hu) hr (hI u hu).2⟩
  · have hcc : ContinuousOn (fun q => (c q - X) / (β - X)) (Icc μ σ) := (hc.sub continuousOn_const).div_const _
    have h2 := intermediate_value_Icc hμ hcc
    simp only [hk0, hk1] at h2
    obtain ⟨q, hq, rfl⟩ := h2 hv
    have hne : 0 < σ - μ := by
      refine sub_pos.2 (lt_of_le_of_ne hμ fun h3 => hX ?_)
      rw [← h1, ← h0, h3]
    refine ⟨(q - μ) / (σ - μ), ⟨div_nonneg (by linarith [hq.1]) hne.le, (div_le_one hne).2 (by linarith [hq.2])⟩, ?_⟩
    show (c (μ + (q - μ) / (σ - μ) * (σ - μ)) - X) / (β - X) = (c q - X) / (β - X)
    rw [div_mul_cancel₀ _ hne.ne', add_sub_cancel]
  · rw [div_mul_cancel₀ _ hd, add_sub_cancel]
    exact h _ (hI u hu)

/-- **The reversed curve.** -/
theorem rev_fun {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) : (Curve.ofFun F).rev = Curve.ofFun fun u => F (1 - u) := by
  obtain ⟨φ, h⟩ := exists_clocked hF
  have hI : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → 1 - u ∈ Icc (0 : ℝ) 1 := fun hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  show (Curve.ofFun F).part 1 0 = _
  symm
  refine ofFun_reparam (g := fun s => (Curve.ofFun F).run (1 + (0 - 1) * s)) (φ := fun u => 1 - φ (1 - u))
    ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn ⟨fun u hu v hv huv => ?_, fun u hu => ?_, fun v hv => ?_⟩ fun u hu => ?_
  · have := h.mono (hI hv) (hI hu) (by linarith)
    show 1 - _ ≤ 1 - _; linarith
  · exact hI (h.maps (hI hu))
  · obtain ⟨u, hu, hu'⟩ := h.surj (hI hv)
    exact ⟨1 - u, hI hu, by show 1 - φ (1 - (1 - u)) = v; rw [sub_sub_cancel, hu', sub_sub_cancel]⟩
  · show (Curve.ofFun F).run (1 + (0 - 1) * (1 - φ (1 - u))) = _
    rw [show 1 + (0 - 1) * (1 - φ (1 - u)) = φ (1 - u) by ring]
    exact h.run _ (hI hu)

end IGBlueprint.Lib.N53_2Fin
