import IGBlueprint.Lib.N1_1CapPass
import IGBlueprint.Lib.N1_1DilClock
import IGBlueprint.Lib.N1_1Key

/-! The physical gap restarts at its actual value after undoing the chart dilation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff
open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal
  InteractingSLE.YuanCharacterisation

variable {E : Set Curve} {Φ : Curve → ℝ≥0∞} {a : Curve} {f : SphereMap} {t : ℝ≥0}

theorem pre_of_capacity_pair (hg : ∀ c ∈ E, GoodD c)
    (he : ∀ c ∈ E, ∀ v ∈ unitInterval, Φ (c.part 0 v) = capU c v)
    (ht : 0 < t) {d : Curve} (hp : (a,d) ∈ goodPairs (passStop Φ t) E) :
    Pre a := by
  obtain ⟨hc,hl,ha,-⟩ := goodPairs_spec (capacity_cutAt hg he ht) hp
  obtain ⟨τ,hτ,hcτ,-⟩ := capacity_cutAt hg he ht _ hc hl
  have hgc := hg _ hc
  exact (show _ = a from hcτ.symm.trans ha) ▸ pre_part hgc.1.1 hgc.1.2.2 hτ.1.le hτ.2

theorem gap_on_physical_tail (hg : ∀ c ∈ E, GoodD c)
    (he : ∀ c ∈ E, ∀ v ∈ unitInterval, Φ (c.part 0 v) = capU c v)
    (ht : 0 < t) {x v α b : ℝ} (hx : 0 ≤ x) (hα : 0 < α)
    (hfab : ∀ w : ℂ, 0 ≤ w.im → f (pt w) = pt (invExt (Kx a) (α * w + b)))
    {U : Region} (hf : ChordChart f U a.finish pole)
    (hfv : f (realPt v) = realPt (sSup (insert x (a.realTrace ∩ Ici 0))))
    (hmaps : MapsTo (f ∘ realPt) (Ioi v) (realPt '' Ioi (sSup (insert x (a.realTrace ∩ Ici 0)))))
    {d : Curve} (hd : GoodD d) (hp : (a,d.map f) ∈ goodPairs (passStop Φ t) E) :
    let c := N1_1J.joinC (a,d.map f)
    gapR E x c t = α * v ∧ ∀ s : ℝ, 0 ≤ s →
      gapR E x c (t + α^2 * s) = α * gapR univ v d s := by
  intro c
  obtain ⟨hc,hl,ha,htail⟩ := goodPairs_spec (capacity_cutAt hg he ht) hp
  obtain ⟨τ,hτ,hcτ,hL,-⟩ := capacity_cutAt hg he ht _ hc hl
  have hgc := hg c hc
  have hτI : τ ∈ unitInterval := ⟨hτ.1.le,hτ.2.le⟩
  have ha' : a = c.part 0 τ := ha.symm.trans hcτ
  have htail' : c.part τ 1 = d.map f := by
    rw [← after_part c hτI hL, ← hcτ]
    exact htail
  rw [ha'] at hfab hf hfv hmaps
  have hpass : passT Φ t c = τ := by
    have h := congrArg Lc (show c.part 0 (passT Φ t c) = c.part 0 τ from hcτ)
    rw [Lc_part c (passT_mem c),Lc_part c hτI] at h
    exact mul_right_cancel₀ hL.ne' h
  obtain ⟨hW,hv⟩ := tail_stage (mem_univ c) (mem_univ d) hgc hd hτ.1 hτ.2 hα hfab
    hf.2.2 hf.1.2 htail' hx hfv hmaps
  have hcap : capClock (cf c) (τ / (1-τ)) = t := by
    rw [← hpass]; exact (capacity_pass hg he hc t).2.1
  rw [hcap] at hW hv
  rw [gapR_congr hc (mem_univ c)]
  refine ⟨(div_eq_iff hα.ne').mp hv.symm |>.trans (mul_comm _ _),fun s hs => ?_⟩
  have htailGap := gapR_tail (x := x) t.coe_nonneg hα hW hs
  rw [← hv] at htailGap
  exact ((div_eq_iff hα.ne').mp htailGap.symm).trans (mul_comm _ _)

end IGBlueprint.Lib.N1_1.GapCutoff
