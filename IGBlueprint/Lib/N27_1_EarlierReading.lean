import IGBlueprint.Arrivals
import IGBlueprint.Traversals
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N5_3LiftEdge

/-! 27.1: the secants from a later base time. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem EarlierReading {b : Passage} {s : ℝ} (hs : s ∈ b.I) (hdown : ∀ t ∈ b.I, Iic t ⊆ b.I)
    (hl : liftedSecants b.I b.pos b.arg)
    {x' : ℝ} {c : ℝ → ℂ} (hcs : c s = 0) (hcc : ContinuousOn c (b.I ∩ Ici s))
    (hcH : ∀ r ∈ b.I ∩ Ioi s, c r ∈ IGBlueprint.H)
    {V : ℂ → ℂ} (hV : ContinuousOn V (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)))
    (he : ∀ r ∈ b.I ∩ Ici s, b.pos r = V (c r))
    {T : ℂ × ℂ → ℝ} (hT : ContinuousOn T ((insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) ×ˢ (insert (x' : ℂ) IGBlueprint.H)) ∧
      ∀ z ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), ∀ w ∈ (insert (x' : ℂ) IGBlueprint.H), z ≠ w →
        ArgOf (T (z,w)) ((V w - V z) / (w-z)))
    (hlaunch : ∀ t ∈ b.I ∩ Ioi s, b.arg s t = (c t).arg + T (0,c t))
    {u t : ℝ} (hu : u ∈ b.I) (hsu : s < u) (ht : t ∈ b.I) (hut : u < t)
    {d : ℝ → ℝ} (hd : ContinuousOn d (Icc s u)) (hd0 : d s = (c t).arg)
    (hda : ∀ r ∈ Icc s u, ArgOf (d r) (c t - c r)) :
    b.arg u t = d u + T (c u,c t) := by
  have hIcc : ∀ r ∈ Icc s u, r ∈ b.I ∩ Ici s := fun r hr => ⟨hdown u hu hr.2, hr.1⟩
  have hcJ : MapsTo c (Icc s u) (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with h | h
    · exact Or.inl (by rw [← h, hcs])
    · exact Or.inr (Or.inr (hcH r ⟨(hIcc r hr).1, h⟩))
  have hctK : c t ∈ insert (x' : ℂ) IGBlueprint.H := Or.inr (hcH t ⟨ht, hsu.trans hut⟩)
  have hmem : ∀ r ∈ Icc s u, (r, t) ∈ secantDomain b.I := fun r hr =>
    ⟨(hIcc r hr).1, ht, lt_of_le_of_lt hr.2 hut⟩
  have h1 : ContinuousOn (fun r => b.arg r t) (Icc s u) :=
    hl.1.comp (continuousOn_id.prodMk continuousOn_const) hmem
  have h2 : ContinuousOn (fun r => d r + T (c r, c t)) (Icc s u) :=
    hd.add (hT.1.comp ((hcc.mono hIcc).prodMk continuousOn_const) fun r hr => ⟨hcJ hr, hctK⟩)
  have h1' : ∀ r ∈ Icc s u, ArgOf (b.arg r t) (b.pos t - b.pos r) :=
    fun r hr => hl.2 (r, t) (hmem r hr)
  have h2' : ∀ r ∈ Icc s u, ArgOf (d r + T (c r, c t)) (b.pos t - b.pos r) := by
    intro r hr
    have hne : c t - c r ≠ 0 := (hda r hr).1
    have hne' : c r ≠ c t := fun e => hne (sub_eq_zero.2 e.symm)
    have h := N4_5X.argOf_mul (hda r hr) (hT.2 (c r) (hcJ hr) (c t) hctK hne')
    rw [mul_div_cancel₀ _ hne] at h
    rwa [he t ⟨ht, (hsu.trans hut).le⟩, he r (hIcc r hr)]
  have hbase : b.arg s t = d s + T (c s, c t) := by
    rw [hd0, hcs]
    exact hlaunch t ⟨ht, hsu.trans hut⟩
  exact N5_3LiftBase.arg_lifts_eqOn (f := fun r => b.pos t - b.pos r) isPreconnected_Icc h1 h2 h1'
    h2' (z₀ := s) (left_mem_Icc.2 hsu.le) hbase (right_mem_Icc.2 hsu.le)

end IGBlueprint.Lib.N27_1
