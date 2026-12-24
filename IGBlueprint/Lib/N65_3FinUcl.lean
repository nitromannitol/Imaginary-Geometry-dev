import IGBlueprint.Lib.N65_3FinBiS

/-!
# Node 65.3, `RunStep`: the clocks at the joint

`last_time`: on the opposite bank the joint is the end of the bank of the next level (`beforeFoot d .left = 1`), so the times just before the joint are behind the joint of the
next level. `new_clock`: the new part in the clock of the bank. `crosses_germ`: a listed ray which has a common arc with the bank at the joint crosses there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Lib.N65_4Fin (Facts Split Two val_half)
open IGBlueprint.Fusion (parentArm)
open IGBlueprint.Fusion (rootedArm beforeFoot)

variable {d : Fusion} {s : Side} {p q : ℝ} {χ κ ψ : ℝ → ℝ}

/-- **On the opposite bank the joint is the last time of the bank of the next level.** -/
theorem last_time (S : Split d s p q χ κ ψ) (h : Two d) (he : (Fusion.side d).orient s = .left) : q = 1 := by
  have hb : beforeFoot d ((Fusion.side d).orient s) = 1 := by rw [he]; rfl
  have hlo : Facts (N65_4Fin.low d) := h.next
  have e1 : rootedArm d ((Fusion.side d).orient s) = (joined (N65_4Fin.low d) s).map (Fusion.side d).toRight := by
    show (N65_2Fin.intrinsic d ((Fusion.side d).orient ((Fusion.side d).orient s))).map _ = _
    rw [h.eq, orient_orient]
  obtain ⟨j1, -, -, -, -⟩ := N65_4Fin.joined_bank hlo.pos hlo.glue hlo.rooted s
  obtain ⟨φ', hφ', -⟩ := hlo.clock s
  obtain ⟨ρ, hρ⟩ := Trk.of_map j1 (F := (Fusion.side d).toRight) (N63_6Fin.cont_toRight _).continuousOn fun x _ y _ e' => by
    rw [← N65_4Fin.right_right (Fusion.side d) x, e', N65_4Fin.right_right]
  rw [← e1] at hρ
  have hcov := S.cov
  rw [hb] at hcov
  have hT := (hρ.comp hcov).congr (G := coverOut Complex.I) fun r _ => by
    show coverOut Complex.I ((Fusion.side d).toRight ((Fusion.side d).toRight _)) = _
    rw [N65_4Fin.right_right]
  exact (hφ'.time ⟨zero_le_one, le_rfl⟩ S.new.hv (N65_4Fin.trk_part hT hφ'.cont)).trans hφ'.one

/-- **The new part in the clock of the bank.** -/
theorem new_clock (h : Facts d) (S : Split d s p q χ κ ψ) :
    ∃ χ₁, Trk (coverOut d.u) (newPart d ((Fusion.side d).orient s)) 0 1 (parentArm d s) 0 p χ₁ := by
  obtain ⟨φ, t₀, hφ, hφs, ht₀, hp, hspot⟩ := S.mark
  have hf := fits h.pos h.glue h.rooted ((Fusion.side d).orient s)
  have ne : ∀ {c : Curve}, c.Simple → c.start ≠ c.finish := fun hc e' => zero_ne_one (hc N47_2Fin.mem0 N47_2Fin.mem1 e')
  have hJ := (N65_4Fin.joined_bank h.pos h.glue h.rooted s).1
  obtain ⟨p₀, hp₀, χ₂, ψ₀, k1, k2⟩ := Trk.of_join (hf.fin.trans hf.start.symm) (ne hf.new) (ne hf.simple) hJ
  have e2 : t₀ = p₀ := by
    refine hJ (Ioo_subset_Icc_self ht₀) (Ioo_subset_Icc_self hp₀) (hspot.trans ?_)
    exact (k1.runR.trans hf.fin).symm
  subst e2
  have k := k1.comp (N65_4Fin.pic_trk hφ hφs le_rfl ht₀.1 ht₀.2.le)
  rw [hφ.zero, hp] at k
  exact ⟨_, k.congr fun _ _ => rfl⟩

/-- **A listed ray with a common arc with the bank at the joint crosses there.** -/
theorem crosses_germ (hu : d.u ∈ H) {e : Side} (hF : Fits d e) {χ₁ : ℝ → ℝ} (k1 : Trk (coverOut d.u) (newPart d e) 0 1 (parentArm d (col d e)) 0 p χ₁)
    (k2 : Trk (coverOut d.u) (rest d e) 0 1 (parentArm d (col d e)) p 1 ψ) (hin : (parentArm d (col d e)).run p ∈ half) {i : ℕ} (hi : planeList i ∈ H)
    (hf : N28_2Fin.Fine (around hWin (planeList i)) (halfRay (dual d.K) (col d e).θ (originalSteps d) (planeList i) (originalField d))) {τ : ℝ}
    (hτ : τ ∈ Lv (dual d.K) (col d e).θ (originalSteps d) (planeList i) (originalField d))
    (hg : Germ (fun x => value ((parentArm d (col d e)).run x)) (Xr (dual d.K) (col d e).θ (originalSteps d) (planeList i) (originalField d)) p τ) :
    Crosses d e := by
  set X := parentArm d (col d e) with hX
  have hloc : (lray d (col d e) i).localArc τ := (N28_2Fin.Fine.isPath (p := .flow (dual d.K) 0 0) (θ := (col d e).θ) (j := 0) hf).arc τ hτ
  obtain ⟨ε, hε, σ, rfl, hσ⟩ := hg
  -- near the joint the ray is regular and the bank is in the open half-plane
  have hpI : p ∈ Icc (p - ε) (p + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ, hI, -⟩ := id hloc
  have h1 : ∀ᶠ x in 𝓝 p, x ∈ Icc (p - ε) (p + ε) := Icc_mem_nhds (by linarith) (by linarith)
  have h2 : ∀ᶠ x in 𝓝 p, σ x ∈ (lray d (col d e) i).I :=
    ((hσ.cont.continuousAt h1).eventually (Icc_mem_nhds (by linarith) (by linarith))).mono fun x hx => hI hx
  have h3 : ∀ᶠ x in 𝓝 p, X.run x ∈ half := (N65_4Fin.run_cts X).continuousAt.eventually (N17_2Far.isOpen_half.mem_nhds hin)
  obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
  have key : ∀ x, |x - p| < η → x ∈ Icc (p - ε) (p + ε) ∧ pt ((lray d (col d e) i).pos (σ x)) = X.run x := fun x hx => by
    obtain ⟨a1, a2, a3⟩ := h4 (y := x) (by rwa [Real.dist_eq])
    refine ⟨a1, ?_⟩
    have h5 : (lray d (col d e) i).pos (σ x) = Xr (dual d.K) (col d e).θ (originalSteps d) (planeList i) (originalField d) (σ x) := N43_1Fin.ray_pos_eq hf a2
    rw [h5, hσ.pos x a1]
    exact (val_half a3).1
  refine crosses_of hu hF hi hloc ?_ ?_
  · -- the new part
    obtain ⟨r, hr, hr1⟩ : ∃ r ∈ Ioo (0 : ℝ) p, p - η < r := by
      obtain ⟨r, h5, h6⟩ := exists_between (show max 0 (p - η) < p from max_lt k1.lt' (by linarith))
      exact ⟨r, ⟨(le_max_left _ _).trans_lt h5, h6⟩, (le_max_right _ _).trans_lt h5⟩
    obtain ⟨x₀, hx₀, rfl⟩ := k1.surjO hr
    have hm : ∀ z ∈ Icc x₀ 1, z ∈ Icc (0 : ℝ) 1 := fun z hz => ⟨hx₀.1.le.trans hz.1, hz.2⟩
    have hk : ∀ z ∈ Icc x₀ 1, |χ₁ z - p| < η := fun z hz => by
      have h5 := (k1.le_iff (hm x₀ ⟨le_rfl, hx₀.2.le⟩) (hm z hz)).2 hz.1
      have h6 := (k1.maps (hm z hz)).2
      rw [abs_lt]; constructor <;> linarith
    refine ⟨x₀, ⟨hx₀.1.le, hx₀.2⟩, σ ∘ χ₁, hσ.cont.comp (k1.cont.mono hm) fun z hz => (key _ (hk z hz)).1,
      fun a ha b hb hab => hσ.mono (key _ (hk a ha)).1 (key _ (hk b hb)).1 (k1.mono (hm a ha) (hm b hb) hab), by rw [Function.comp, k1.right], fun z hz => ?_⟩
    exact (key _ (hk z hz)).2.trans (k1.run z (hm z hz))
  · -- the old part
    obtain ⟨r, hr, hr1⟩ : ∃ r ∈ Ioo p 1, r < p + η := by
      obtain ⟨r, h5, h6⟩ := exists_between (show p < min 1 (p + η) from lt_min k2.lt' (by linarith))
      exact ⟨r, ⟨h5, h6.trans_le (min_le_left _ _)⟩, h6.trans_le (min_le_right _ _)⟩
    obtain ⟨x₀, hx₀, rfl⟩ := k2.surjO hr
    have hm : ∀ z ∈ Icc 0 x₀, z ∈ Icc (0 : ℝ) 1 := fun z hz => ⟨hz.1, hz.2.trans hx₀.2.le⟩
    have hk : ∀ z ∈ Icc 0 x₀, |ψ z - p| < η := fun z hz => by
      have h5 := (k2.le_iff (hm z hz) (hm x₀ ⟨hx₀.1.le, le_rfl⟩)).2 hz.2
      have h6 := (k2.maps (hm z hz)).1
      rw [abs_lt]; constructor <;> linarith
    refine ⟨x₀, ⟨hx₀.1, hx₀.2.le⟩, σ ∘ ψ, hσ.cont.comp (k2.cont.mono hm) fun z hz => (key _ (hk z hz)).1,
      fun a ha b hb hab => hσ.mono (key _ (hk a ha)).1 (key _ (hk b hb)).1 (k2.mono (hm a ha) (hm b hb) hab), by rw [Function.comp, k2.left], fun z hz => ?_⟩
    exact (key _ (hk z hz)).2.trans (k2.run z (hm z hz))

end IGBlueprint.Lib.N65_3Fin
