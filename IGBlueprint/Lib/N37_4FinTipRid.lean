import IGBlueprint.Lib.N37_4FinTipEnd
import IGBlueprint.Lib.N37_4FinTipCor
import IGBlueprint.Lib.N37_4FinTipBrs
import IGBlueprint.Lib.N28_2P3Rid
import IGBlueprint.Lib.N10_9FinSites

/-!
# Node 37.4: the clock of the partner

`path_inv`: the time of a chord as a function of the parameter of its path. `exists_pclk`: if the ray `e` after the time of the index `i`, read in the
chart of `i`, is the path of the chord `a` up to the edge of the inner cap, then `a` runs in the chart through the ray, with a clock.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (kcap)
open IGBlueprint.Lib.N10_8Fin (Full)
open IGBlueprint.Lib.N28_2P2 (Inlay)
open IGBlueprint.Lib.N28_2P3 (seen Hb rides_seg)

variable {w : Word} {a : Stage}

/-- **The time of a chord as a function of the parameter of its path.** -/
theorem path_inv (h : Full w a) : ∃ l : ℝ → ℝ, ContinuousOn l (Ico 0 1) ∧ StrictMonoOn l (Ico 0 1) ∧ l 0 = 0 ∧
    ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ l x ∧ a.path.run x = pt (a.η (l x).toNNReal) := by
  obtain ⟨v, hv, h1, h2⟩ := N10_9Fin.stage_clock h
  have hlt : ∀ t, (v t : ℝ) < 1 := fun t => lt_of_lt_of_le (Subtype.coe_lt_coe.2 (hv (lt_add_one t))) (v (t + 1)).2.2
  choose g hg using fun x : Ico (0 : ℝ) 1 => h2 ⟨x, x.2.1, x.2.2.le⟩ x.2.2
  have hgm : StrictMono g := fun x y hxy => hv.lt_iff_lt.1 (by rw [hg x, hg y]; exact Subtype.coe_lt_coe.1 hxy)
  have hgs : Function.Surjective g := fun t => ⟨⟨v t, (v t).2.1, hlt t⟩, hv.injective (by rw [hg])⟩
  have hgc : Continuous g := hgm.monotone.continuous_of_surjective hgs
  have e : ∀ x (hx : x ∈ Ico (0 : ℝ) 1), (if hx : x ∈ Ico (0 : ℝ) 1 then (g ⟨x, hx⟩ : ℝ) else 0) = g ⟨x, hx⟩ := fun x hx => dite_eq_left hx
  refine ⟨fun x => if hx : x ∈ Ico (0 : ℝ) 1 then g ⟨x, hx⟩ else 0, ?_, fun x hx y hy hxy => ?_, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (NNReal.continuous_coe.comp hgc).congr fun x => (e x x.2).symm
  · show dite _ _ _ < dite _ _ _
    rw [e x hx, e y hy]; exact NNReal.coe_lt_coe.2 (hgm hxy)
  · show dite _ _ _ = _
    rw [e 0 ⟨le_rfl, one_pos⟩]
    obtain ⟨x, hx⟩ := hgs 0
    have := hgm.monotone (show (⟨0, le_rfl, one_pos⟩ : Ico (0 : ℝ) 1) ≤ x from x.2.1)
    rw [hx] at this
    exact_mod_cast le_antisymm this bot_le
  · show 0 ≤ dite _ _ _ ∧ _ = pt (a.η (Real.toNNReal (dite _ _ _)))
    rw [e x hx, Real.toNNReal_coe, ← h1, hg]
    exact ⟨NNReal.coe_nonneg _, rfl⟩

variable {q ρ : ℝ} {e : PlaneRay} {i : Chx} {T S : ℝ} {V : Set ℂ}

/-- **The clock of the partner.** -/
theorem exists_pclk (hF : Full w a) (hb : Core a.path) (hi : i.Ok) (hf : Fit ρ e V i) (hg : e.geometricTo S) (hsT : (i.s : ℝ) < T) (hTS : T < S)
    (hr : ∀ u ∈ Ioc (i.s : ℝ) T, ∃ z ∈ kcap i.h i.a₁, e.η u = i.χ ρ e z) (he : i.tl ρ e S = a.path.through i.N₀.inner.edge.trace)
    (hfin : (i.tl ρ e S).finish ∈ i.N₀.inner.edge.trace) : ∃ T' ≤ S, ∃ σ : ℝ → ℝ, PClk ρ e i T T' a (σ T).toNNReal σ := by
  have hN := hi.valid₀
  have h2 : 0 < (i.a₂ : ℝ) := hi.h₁.trans hi.h₂
  have hK := N24_3Fin.hull_trace hg (hsT.trans hTS).le
  have hinj := hf.χ_inj hi hK
  obtain ⟨β, hI⟩ := hi.inlay
  have hseen : seen (i.χ ρ e '' H) (e.trace i.s) (i.o ρ e) = i.m '' H := by
    ext z
    constructor
    · rintro ⟨h1, y, hy, h3⟩
      have h4 : i.g y = z := N27_3Fin.phys_injOn hK Fit.z_pos (hf.g_hp hi hy) h1 h3
      exact ⟨y, hy, by rw [← h4, Chx.g_up hy]⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hf.hp hi ⟨y, hy, rfl⟩, y, hy, ?_⟩
      show N27_1Fin.phys _ _ (i.g y) = _
      rw [Chx.g_up hy]
  obtain ⟨T', hT', -, ⟨c, hc1, hc2, hc3, hc4, hc5⟩, hin, hlast⟩ := rides_seg (S := S) (T := S) (τ := i.s) (D := i.χ ρ e '' H) (N := i.N₀)
    (G := i.g) (χ := i.χ ρ e) (β := β) (c := i.m Complex.I) (o := i.o ρ e) (m := 0) (s := .left) hg le_rfl (hsT.trans hTS) Fit.z_pos rfl hN
    (by norm_num) (by rw [hseen]; exact hI) (fun z _ => rfl) hfin
  change ContinuousOn c (Icc i.s T') at hc1
  have hin' : ∀ r ∈ Icc (0 : ℝ) 1, value ((i.tl ρ e S).run r) ∈ closure (points i.N₀.inner.inside) := hin
  have hc5' : ∀ t ∈ Icc (i.s : ℝ) T', e.η t = i.χ ρ e (value ((i.tl ρ e S).run (c t))) := hc5
  -- the path of the chord
  set Q := a.path.firstTime i.N₀.inner.edge.trace with hQ
  have hQI : Q ∈ Icc (0 : ℝ) 1 := N37_3.firstTime_mem _ _
  have hrun : ∀ r ∈ Icc (0 : ℝ) 1, (i.tl ρ e S).run r = a.path.run (Q * r) := fun r hr => by rw [he]; exact N1_1.part_run _ hQI hr
  obtain ⟨-, -, -, -, -, z₁, hz₁, hz₁'⟩ := core_set hb hN
  rw [← he] at hz₁'
  have hrQ : (i.tl ρ e S).finish = a.path.run Q := by
    show (i.tl ρ e S).run 1 = _
    rw [hrun 1 ⟨zero_le_one, le_rfl⟩, mul_one]
  have hQ1 : Q < 1 := hQI.2.lt_of_ne fun h => by
    rw [hz₁', h, show a.path.run 1 = pole from hb.chord.2.1] at hrQ
    exact OnePoint.coe_ne_infty _ hrQ
  have hQ0 : 0 < Q := hQI.1.lt_of_ne fun h => by
    rw [hz₁', ← h, show a.path.run 0 = pt 0 from hb.chord.1] at hrQ
    have h3 : z₁ = 0 := OnePoint.coe_injective hrQ
    have h4 : 0 < z₁.im := hz₁
    rw [h3] at h4; simp at h4
  obtain ⟨l, l1, l2, l3, l4⟩ := path_inv hF
  have hcI : ∀ y ∈ Icc (i.s : ℝ) T', c y ∈ Icc (0 : ℝ) 1 := fun y hy => by
    have hs : (i.s : ℝ) ∈ Icc (i.s : ℝ) T' := ⟨le_rfl, hT'.1.le⟩
    have hT : T' ∈ Icc (i.s : ℝ) T' := ⟨hT'.1.le, le_rfl⟩
    exact ⟨hc3 ▸ hc2.monotoneOn hs hy hy.1, hc4 ▸ hc2.monotoneOn hy hT hy.2⟩
  have hcQ : ∀ y ∈ Icc (i.s : ℝ) T', Q * c y ∈ Ico (0 : ℝ) 1 := fun y hy =>
    ⟨mul_nonneg hQ0.le (hcI y hy).1, lt_of_le_of_lt (by nlinarith [(hcI y hy).2]) hQ1⟩
  have hval : ∀ y ∈ Icc (i.s : ℝ) T', (i.tl ρ e S).run (c y) = pt (a.η (l (Q * c y)).toNNReal) := fun y hy => by
    rw [hrun _ (hcI y hy)]; exact (l4 _ (hcQ y hy)).2
  have hup : ∀ y ∈ Ioc (i.s : ℝ) T', a.η (l (Q * c y)).toNNReal ∈ H := fun y hy => by
    have hy' : y ∈ Icc (i.s : ℝ) T' := ⟨hy.1.le, hy.2⟩
    have h3 : (i.tl ρ e S).run (c y) ∈ (a.path.through i.N₀.inner.edge.trace).trace := by rw [← he]; exact ⟨_, hcI y hy', rfl⟩
    have h4 := (core_set hb hN).2.2.2.1 ⟨_, h3, rfl⟩
    rw [hval y hy'] at h4
    refine h4.resolve_left fun h5 => ?_
    have h6 : a.path.run (Q * c y) = pt 0 := by rw [(l4 _ (hcQ y hy')).2]; exact congrArg pt h5
    have h7 : Q * c y = 0 := hb.simple ⟨(hcQ y hy').1, (hcQ y hy').2.le⟩ ⟨le_rfl, zero_le_one⟩ (h6.trans hb.chord.1.symm)
    have h8 : 0 < c y := by rw [← hc3]; exact hc2 ⟨le_rfl, hT'.1.le⟩ hy' hy.1
    exact (mul_pos hQ0 h8).ne' h7
  have hcl : ∀ y ∈ Icc (i.s : ℝ) T', a.η (l (Q * c y)).toNNReal ∈ closure (kcap i.h i.a₂) := fun y hy => by
    have h3 := hin' _ (hcI y hy)
    rw [hval y hy] at h3
    rw [← kc_pts hi.hh h2]; exact h3
  have hride : ∀ y ∈ Ioc (i.s : ℝ) T', e.η y = i.χ ρ e (a.η (l (Q * c y)).toNNReal) := fun y hy => by
    have hy' : y ∈ Icc (i.s : ℝ) T' := ⟨hy.1.le, hy.2⟩
    rw [hc5' y hy', hval y hy']; rfl
  have hlast' : pt (a.η (l (Q * c T')).toNNReal) ∈ i.N₀.inner.edge.trace := by
    rw [← hval T' ⟨hT'.1.le, le_rfl⟩, hc4]; exact hfin
  have hfirst : ∀ y ∈ Ioc (i.s : ℝ) T', y ≤ T → a.η (l (Q * c y)).toNNReal ∈ kcap i.h i.a₁ := fun y hy hyT => by
    obtain ⟨z, hz, h3⟩ := hr y ⟨hy.1, hyT⟩
    rw [hride y hy] at h3
    rw [hinj (hup y hy) hz.1 h3]; exact hz
  have hTT : T < T' := by
    by_contra hn
    have h3 := hfirst T' ⟨hT'.1, le_rfl⟩ (not_lt.1 hn)
    have h4 : a.η (l (Q * c T')).toNNReal ∈ points i.N₀.inner.inside := by
      show _ ∈ points (kc i.h i.a₂).inside
      rw [kc_pts hi.hh h2]; exact N27_3Fin.kcap_le le_rfl hi.h₁.le hi.h₂.le h3
    have h5 : pt (a.η (l (Q * c T')).toNNReal) ∈ frontier (onSphere i.N₀.inner.inside) := by
      rw [N4_1.frontier_of_valid hN.1]; exact Or.inl hlast'
    have h6 : IsOpen (onSphere i.N₀.inner.inside) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (TopologicalSpace.Opens.isOpen _)
    rw [h6.frontier_eq] at h5
    exact h5.2 ⟨_, h4, rfl⟩
  have hmem : MapsTo (fun y => Q * c y) (Icc (i.s : ℝ) T') (Ico 0 1) := hcQ
  refine ⟨T', hT'.2, fun y => l (Q * c y), hTT, l1.comp (continuousOn_const.mul hc1) hmem, fun x hx y hy hxy => ?_, ?_, ?_, ?_, fun y hy => ?_, fun y hy => ?_, hlast'⟩
  · exact l2 (hcQ x hx) (hcQ y hy) (mul_lt_mul_of_pos_left (hc2 hx hy hxy) hQ0)
  · show l (Q * c i.s) = 0
    rw [hc3, mul_zero, l3]
  · exact (Real.coe_toNNReal _ (l4 _ (hcQ T ⟨hsT.le, hTT.le⟩)).1).symm
  · rw [hF.life]; exact ENNReal.ofReal_lt_top
  · exact ⟨⟨hcl y ⟨hy.1.le, hy.2⟩, hup y hy⟩, hride y hy⟩
  · exact hfirst y ⟨hy.1, hy.2.trans hTT.le⟩ hy.2

end IGBlueprint.Lib.N37_4Fin
