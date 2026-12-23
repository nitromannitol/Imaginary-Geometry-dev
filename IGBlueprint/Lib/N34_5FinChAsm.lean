import IGBlueprint.Lib.N34_5FinChDefs
import IGBlueprint.Lib.N34_5FinSamLvl
import IGBlueprint.Lib.N34_5FinSamLif

/-!
# Node 34.5, step `ChainStep`: assembly

`chainStep_of`: the step from the parts of `N34_5FinChDefs`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)

variable {γ : ℝ → ℂ} {b : ℝ} {A : ℝ → ℝ} {U : ℝ → Window}

theorem srv_anti {t t' : ℝ} (h : t ≤ t') : Srv γ t' ⊆ Srv γ t :=
  connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono (Iic_subset_Iic.2 h)))

theorem Clk.anti (C : Clk γ b A U) {a a' : ℝ} (h : a ≤ a') : points (U a') ⊆ points (U a) := by
  obtain ⟨t, ht, rfl⟩ : a ∈ A '' Iio b := by rw [C.onto]; trivial
  obtain ⟨t', ht', rfl⟩ : a' ∈ A '' Iio b := by rw [C.onto]; trivial
  rcases le_total t t' with h1 | h1
  · rw [C.dom _ ht, C.dom _ ht']; exact srv_anti h1
  · rw [le_antisymm h (C.mono ht' ht h1)]

/-- The levels of a dense set of times are dense. -/
theorem Clk.dense (C : Clk γ b A U) {ι : Type} {T : ι → ℝ} (hd : Iio b ⊆ closure (range T)) :
    DenseRange fun i => A (T i) := by
  intro a
  obtain ⟨t, ht, rfl⟩ : a ∈ A '' Iio b := by rw [C.onto]; trivial
  refine mem_closure_iff_nhds.2 fun V hV => ?_
  obtain ⟨x, hx, i, rfl⟩ := mem_closure_iff_nhds.1 (hd ht) _ ((C.cont.continuousAt (Iio_mem_nhds ht)).preimage_mem_nhds hV)
  exact ⟨_, hx, i, rfl⟩

theorem cis_turn (x : ℝ) (m : ℤ) : cis (x + m * fullTurn) = cis x := by
  unfold cis fullTurn
  rw [← Complex.exp_periodic.int_mul m (x * Complex.I)]
  congr 1
  push_cast
  ring

theorem cpt_turn (x : ℝ) (m : ℤ) : cpt (x + m * fullTurn) = cpt x := congrArg pt (cis_turn x m)

theorem Walled.turn {f : ℂ → ℂ} {G : ℂ → Sph} {x y : ℝ → ℂ} {w v : ℝ} (h : Walled f G x y w v) (m : ℤ) :
    Walled f G x y (w + m * fullTurn) (v + m * fullTurn) := by
  have hc : ∀ {p q : ℝ}, MapsTo (fun a : ℝ => a - m * fullTurn) (Ioo (p + m * fullTurn) (q + m * fullTurn)) (Ioo p q) := by
    intro p q a ha
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have he : w + m * fullTurn - 2 * π = w - 2 * π + m * fullTurn := by ring
  have hs : ∀ a : ℝ, cis (a - m * fullTurn) = cis a := fun a => by rw [← cis_turn (a - m * fullTurn) m, sub_add_cancel]
  have hi : Continuous fun a : ℝ => a - m * fullTurn := by fun_prop
  refine ⟨h.cont, h.val, ⟨by linarith [h.gap.1], by linarith [h.gap.2]⟩, ?_, ?_, h.miss⟩
  · obtain ⟨τ, h1, h2, h3⟩ := h.right
    rw [he]
    exact ⟨fun a => τ (a - m * fullTurn), h1.comp hi.continuousOn hc, fun a ha a' ha' hl => h2 (hc ha) (hc ha') (by linarith),
      fun a ha => by rw [← hs a]; exact h3 _ (hc ha)⟩
  · obtain ⟨τ, h1, h2, h3⟩ := h.left
    exact ⟨fun a => τ (a - m * fullTurn), h1.comp hi.continuousOn hc, fun a ha a' ha' hl => h2 (hc ha) (hc ha') (by linarith),
      fun a ha => by rw [← hs a]; exact h3 _ (hc ha)⟩

theorem Frame.sphere {g : SphereMap} {u : ℂ} {f : ℂ → ℂ} {G : ℂ → Sph} {w v : ℝ} {T : SphereMap} (_ : Frame g u f G w v T) :
    ‖cis w‖ = 1 := norm_cis w

/-- **The contour before the target has a radial chain**, from the parts. -/
theorem chainStep_of (r1 : RadStep) (r2 : DiamStep) (r3 : DriveStep) (r4 : GrowStep) (r5 : AngleStep) (r6 : ColStep) (r7 : FrameStep)
    (r8 : RuleStep) (r9 : LensStep) (r10 : WallStep) (r11 : LiftStep) (r12 : LateStep) : ChainStep := by
  intro k u q L R c hk hS hG
  obtain ⟨E, E', W, F, hL, hR⟩ := hG.world
  obtain ⟨hc, hbot, -⟩ := F.area.1
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = cen c u := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = c.through u := ⟨_, rfl⟩
  have hI : Inc γ b := by
    rw [hγ, hb]
    refine ⟨hc.sub continuous_const, ?_, fun t => ?_⟩
    · have h1 : Tendsto c.η atBot (Bornology.cobounded ℂ) := by
        have h2 := (N24_5.tendsto_cobounded_of_pt (f := c.η ∘ Neg.neg) (hbot.comp tendsto_neg_atTop_atBot)).comp tendsto_neg_atBot_atTop
        refine h2.congr fun t => ?_
        show c.η (- -t) = _
        rw [neg_neg]
      exact (tendsto_sub_const_cobounded u).comp h1
    · show c.η t - u = 0 ↔ _
      rw [sub_eq_zero]
      exact ⟨F.once u hS.mem t, fun h => h ▸ F.thru.val u hS.mem⟩
  obtain ⟨A, U, C⟩ := r1 γ b hI
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → SphereMap, Φ = fun a => Classical.epsilon (normalizedDisk (U a) a) := ⟨_, rfl⟩
  have hN : ∀ a, normalizedDisk (U a) a (Φ a) := fun a => by rw [hΦ]; exact Classical.epsilon_spec (C.chart a)
  -- the marks
  have hm : ∀ i : {i // c.through (q i) < b}, ∃ G w v T, Frame ((lns k (L i) (R i) (q i) u).chartAt (q i)) u
      (localCoord (Φ (A (c.through (q i))))) G w v T ∧
      EqOn (translate u ∘ Φ (A (c.through (q i))) ∘ T) ((lns k (L i) (R i) (q i) u).chartAt (q i)) half := by
    rintro ⟨i, hi⟩
    obtain ⟨-, -, h3, h4⟩ := r9 k u q L R c hk hS hG i (hb ▸ hi)
    refine r7 _ _ _ _ u _ h3 (hN _) fun z => ?_
    rw [C.dom _ hi, hγ]
    exact h4 z
  choose G w₀ v₀ T hF hE using hm
  have him : ∀ i : {i // c.through (q i) < b}, localCoord (Φ (A (c.through (q i)))) '' D = Srv (cen c u) (c.through (q i)) := by
    rintro ⟨i, hi⟩
    rw [← hγ, ← C.dom _ hi]
    refine Subset.antisymm (image_subset_iff.2 fun z hz => (chart_val (hN _) hz).1) fun z hz => ?_
    obtain ⟨_, ⟨ω, hω, rfl⟩, h1⟩ := (hN (A (c.through (q i)))).1.2.2.1.surjOn (mem_image_of_mem pt hz)
    exact ⟨ω, hω, by unfold localCoord; simp only [Function.comp_apply]; rw [h1]; rfl⟩
  have hB : ∀ i : {i // c.through (q i) < b}, ∃ σ β, Lifted γ b (c.through (q i)) (G i) (cis (w₀ i)) σ β := fun i => by
    have h1 := r11 k u q L R c hk hS hG i (hb ▸ i.2) _ _ _ _ _ (hF i) (him i)
    rwa [← hγ, ← hb] at h1
  choose σ β hβ using hB
  have hW : ∀ i : {i // c.through (q i) < b}, Walled (localCoord (Φ (A (c.through (q i))))) (G i) (fun t => pth E (q i) t - u)
      (fun t => pth E' (q i) t - u) (w₀ i) (v₀ i) := fun i =>
    r10 k u q L R c E E' hk hS hG W F hL hR i (hb ▸ i.2) _ _ _ _ _ (hF i) (him i)
  -- the driving function
  have hd : DenseRange fun i : {i // c.through (q i) < b} => A (c.through (q i)) := by
    refine C.dense (T := fun i : {i // c.through (q i) < b} => c.through (q i)) fun t ht => ?_
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    obtain ⟨x, hx, _, ⟨i, rfl⟩, rfl⟩ := mem_closure_iff_nhds.1 (F.thru.dense t) _ (inter_mem hV (Iio_mem_nhds ht))
    exact ⟨_, hx.1, ⟨i, hx.2⟩, rfl⟩
  have hgr := r4 r2 γ b A U Φ (fun i : {i // c.through (q i) < b} => c.through (q i)) G (fun i => cis (w₀ i)) σ β hI C hN
    (fun i => i.2) (fun i => norm_cis _) (fun i => (hF i).cont) (fun i => (hF i).val) hβ
  obtain ⟨w, hwc, hw0, hwW, hwT⟩ := r3 U Φ (fun i : {i // c.through (q i) < b} => A (c.through (q i))) (fun i => cis (w₀ i)) hd
    (fun a a' h => C.anti h) hN (fun i => norm_cis _) hgr
  have hn : ∀ i : {i // c.through (q i) < b}, ∃ m : ℤ, w (A (c.through (q i))) = w₀ i + m * fullTurn := fun i =>
    cis_int (hwW i).symm
  choose m hm using hn
  -- the second lift
  have hW' : ∀ i : {i // c.through (q i) < b}, Walled (localCoord (Φ (A (c.through (q i))))) (G i) (fun t => pth E (q i) t - u)
      (fun t => pth E' (q i) t - u) (w (A (c.through (q i)))) (v₀ i + m i * fullTurn) := fun i => by
    rw [hm i]; exact (hW i).turn (m i)
  have hO := r6 w (fun a => localCoord (Φ a)) (fun i : {i // c.through (q i) < b} => A (c.through (q i)))
    (fun i => v₀ i + m i * fullTurn) G (fun i t => pth E (q i) t - u) (fun i t => pth E' (q i) t - u) hwc
    (r8 k E E' _ W (fun i : {i // c.through (q i) < b} => q i) (fun i => mem_range_self _) u)
    (fun a => ⟨chart_diff (hN a), chart_inj (hN a)⟩) hwT hW'
  obtain ⟨V, hV, hV1, hV2⟩ := r5 w _ _ hwc hd (fun i => (hW' i).gap) hO
  have hft : (2 : ℝ) * π = fullTurn := by unfold fullTurn; ring
  -- the chain
  refine ⟨⟨Iio b, γ, A, U, w, V⟩, ⟨by rw [hb], fun t _ => by rw [hγ]; rfl, ⟨isOpen_Iio, fun t ht s hs => mem_Iio.2 (lt_of_le_of_lt (mem_Iic.1 hs) ht),
    hI.cont.continuousOn, ?_, C.cont, C.mono, C.onto, fun t ht => ⟨fun h => ht.ne ((hI.zero t).1 h), C.dom t ht⟩⟩, hV1, hV2,
    fun s => Classical.epsilon_spec (C.chart s), ?_⟩, hw0, ?_, ?_⟩
  · exact (N24_5Ray.tendsto_pt_cobounded).comp hI.bot
  · intro s t hst z hz
    have h1 := hwT s t hst z hz
    rw [hΦ] at h1
    refine h1.trans ?_
    congr 2
    funext r
    show w (s + r) = w (s + r) + ((0 : ℤ) : ℝ) * fullTurn
    rw [Int.cast_zero, zero_mul, add_zero]
  · intro hK t ht t' ht' hlt
    obtain ⟨_, h1, _, ⟨i, rfl⟩, rfl⟩ := F.thru.dense.inter_open_nonempty (Ioo t t') isOpen_Ioo (nonempty_Ioo.2 hlt)
    obtain ⟨_, h2, _, ⟨j, rfl⟩, rfl⟩ := F.thru.dense.inter_open_nonempty (Ioo (c.through (q i)) t') isOpen_Ioo (nonempty_Ioo.2 h1.2)
    have hj : c.through (q j) < b := h2.2.trans ht'
    have hi : c.through (q i) < b := h1.2.trans ht'
    refine lt_of_le_of_lt (C.mono ht hi h1.1.le) (lt_of_lt_of_le ?_ (C.mono hj ht' h2.2.le))
    refine lt_of_le_of_ne (C.mono hi hj h2.1.le) fun h => ?_
    have h3 := r12 k u q L R c hk hS hG hK i j h2.1 (hb ▸ hj)
    rw [← hγ, ← C.dom _ hi, h, C.dom _ hj] at h3
    refine connectedComponentIn_subset _ _ h3 ⟨_, self_mem_Iic, ?_⟩
    rw [hγ]
    show c.η _ - u = _
    rw [F.thru.val _ (mem_range_self j)]
  · intro i hi
    obtain ⟨h1, h2, -, -⟩ := r9 k u q L R c hk hS hG i hi
    have hi' : c.through (q i) < b := by rw [hb]; exact hi
    refine ⟨h1, h2, ?_, T ⟨i, hi'⟩, ?_, ?_⟩
    · have h3 := (hW' ⟨i, hi'⟩).gap
      have h4 := hV ⟨i, hi'⟩
      show w (A (c.through (q i))) - V (A (c.through (q i))) ∈ _
      rw [h4]
      exact ⟨by linarith [h3.2], by linarith [h3.1, hft]⟩
    · show StripChart _ _ (cpt (w (A (c.through (q i))))) (cpt (V (A (c.through (q i)))))
      rw [hV ⟨i, hi'⟩, hm ⟨i, hi'⟩, cpt_turn, cpt_turn]
      exact (hF ⟨i, hi'⟩).strip
    · have h5 := hE ⟨i, hi'⟩
      rw [hΦ] at h5
      exact h5

end IGBlueprint.Lib.N34_5Fin
