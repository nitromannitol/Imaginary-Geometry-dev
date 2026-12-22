import IGBlueprint.Arrivals
import IGBlueprint.Traversals
import IGBlueprint.Lib.N27_1_ReceiverAngle
import IGBlueprint.Lib.N27_1_EarlierReading

/-! 27.1: the terminal limits of the log arguments. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem ReadTerminalLog {b : Passage} {s : ℝ} (hs : s ∈ b.I) (hdown : ∀ t ∈ b.I, Iic t ⊆ b.I)
    (hl : liftedSecants b.I b.pos b.arg)
    {x' : ℝ} {c : ℝ → ℂ} (hcs : c s = 0) (hcc : ContinuousOn c (b.I ∩ Ici s))
    (hcH : ∀ r ∈ b.I ∩ Ioi s, c r ∈ IGBlueprint.H)
    {V : ℂ → ℂ} (hV : ContinuousOn V (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)))
    (he : ∀ r ∈ b.I ∩ Ici s, b.pos r = V (c r))
    {T : ℂ × ℂ → ℝ} (hT : ContinuousOn T ((insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) ×ˢ (insert (x' : ℂ) IGBlueprint.H)) ∧
      ∀ z ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), ∀ w ∈ (insert (x' : ℂ) IGBlueprint.H), z ≠ w →
        ArgOf (T (z,w)) ((V w - V z) / (w-z)))
    (hlaunch : ∀ t ∈ b.I ∩ Ioi s, b.arg s t = (c t).arg + T (0,c t))
    {l : Filter ℝ} (htail : ∀ u ∈ b.I, b.I ∩ Ioi u ∈ l)
    (hc : Tendsto c l (𝓝 (x' : ℂ)))
    {ε : ℤ} (hside : (0 < x' ∧ ε = 0) ∨ (x' < 0 ∧ ε = 1)) :
    ∀ u ∈ b.I ∩ Ioi s, Tendsto (b.arg u) l
      (𝓝 (((x' : ℂ) - c u).arg + T (c u,x') + (ε : ℝ)*fullTurn)) := by
  intro u hu
  have hx' : x' ≠ 0 := by
    rcases hside with h | h
    exacts [h.1.ne', h.1.ne]
  have hcIcc : ContinuousOn c (Icc s u) :=
    hcc.mono fun r hr => ⟨hdown u hu.1 hr.2, hr.1⟩
  have hHc : ∀ r ∈ Ioc s u, c r ∈ IGBlueprint.H :=
    fun r hr => hcH r ⟨hdown u hu.1 hr.2, hr.1⟩
  have hcuH : c u ∈ IGBlueprint.H := hcH u hu
  have hcu : 0 < (c u).im := hcuH
  have hRA := hc.eventually (ReceiverAngle hu.2 hcIcc hcs hHc hx' hside)
  have hev : ∀ᶠ t in l,
      (c t - c u).arg + (ε : ℝ) * (2 * π) + T (c u, c t) = b.arg u t := by
    filter_upwards [hRA, htail u hu.1] with t h ht
    have hct : c t ∈ IGBlueprint.H := hcH t ⟨ht.1, mem_Ioi.2 (lt_trans (mem_Ioi.1 hu.2) (mem_Ioi.1 ht.2))⟩
    obtain ⟨d, hd, hds, hda, hdu⟩ := h hct
    rw [EarlierReading hs hdown hl hcs hcc hcH hV he hT hlaunch hu.1 hu.2 ht.1 ht.2 hd hds hda,
      hdu]
  have hslit : (x' : ℂ) - c u ∈ Complex.slitPlane := by
    refine Or.inr ?_
    rw [Complex.sub_im, Complex.ofReal_im, zero_sub]
    exact neg_ne_zero.2 hcu.ne'
  have h1 : Tendsto (fun t => (c t - c u).arg) l (𝓝 (((x' : ℂ) - c u).arg)) :=
    (Complex.continuousAt_arg hslit).tendsto.comp (hc.sub tendsto_const_nhds)
  have hmemJ : (c u, (x' : ℂ)) ∈ insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H) ×ˢ
      insert (x' : ℂ) IGBlueprint.H := ⟨Or.inr (Or.inr hcuH), Or.inl rfl⟩
  have h2 : Tendsto (fun t => T (c u, c t)) l (𝓝 (T (c u, (x' : ℂ)))) := by
    refine (hT.1 _ hmemJ).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_const_nhds.prodMk_nhds hc, ?_⟩)
    filter_upwards [htail u hu.1] with t ht
    exact ⟨Or.inr (Or.inr hcuH), Or.inr (hcH t ⟨ht.1, mem_Ioi.2 (lt_trans (mem_Ioi.1 hu.2) (mem_Ioi.1 ht.2))⟩)⟩
  have h := ((h1.add (tendsto_const_nhds (x := (ε : ℝ) * (2 * π)))).add h2).congr' hev
  rw [show ((x' : ℂ) - c u).arg + T (c u, (x' : ℂ)) + (ε : ℝ) * fullTurn
      = ((x' : ℂ) - c u).arg + (ε : ℝ) * (2 * π) + T (c u, (x' : ℂ)) by
    unfold fullTurn; ring]
  exact h

end IGBlueprint.Lib.N27_1
