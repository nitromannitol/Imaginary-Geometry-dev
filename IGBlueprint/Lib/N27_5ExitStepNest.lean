import IGBlueprint.Lib.N27_5ExitArc
import IGBlueprint.Lib.N27_5ExitIndex
import IGBlueprint.Lib.N27_1OpeningWord
import IGBlueprint.Lib.N27_1CapSelect

/-!
# The nest along a simple stretch of an exit ray

At a cut with no force point at the tip one of the finitely many openings is unforced, and the
pull-back of a simple stretch of the ray lies in the nest of some admissible index, whose exit
clock passes any earlier time of the stretch.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib N37_3Mu N6_3Nest N20_0

/-- At a cut with no force point at the tip there is an unforced opening among the finitely many
choices, its word is ready and it has no mark near the tip. -/
theorem exit_opening_at {k : ℝ} {p : Seed} (hp : p.good) {e : PlaneRay} {c : ℝ}
    (hX : e.X c ∈ Ioo 0 fullTurn) :
    ∃ b : Bool × Bool × Bool,
      (exitOpening (e.U c) (e.V c) p.ρ b).valid ∧
      (exitOpening (e.U c) (e.V c) p.ρ b).unforced ∧
      (exitOpening (e.U c) (e.V c) p.ρ b).word.ready ∧
      ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo (-r) r, t ≠ 0 →
        t ∉ (exitOpening (e.U c) (e.V c) p.ρ b).word.marks ∧
        (exitOpening (e.U c) (e.V c) p.ρ b).word.heights k t =
          if t < 0 then -lam k else lam k := by
  have hgap (i : (e.lifted p.ρ c).Idx) : (e.lifted p.ρ c).gap i = fullTurn - e.X c := by
    obtain rfl : i = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change -(e.U c + e.X c) + 2 * π * ((1 : ℤ) : ℝ) - (-e.U c) = _
    unfold fullTurn
    push_cast
    ring
  have hGap (i : (e.lifted p.ρ c).Idx) : (e.lifted p.ρ c).gap i ∈ Ioo 0 fullTurn := by
    rw [hgap]
    exact ⟨by linarith [hX.2], by linarith [hX.1]⟩
  have hLegal : (e.lifted p.ρ c).legal := by
    refine ⟨⟨fun i j _ => le_of_eq ((hgap i).trans (hgap j).symm),
      fun i => Ioo_subset_Icc_self (hGap i)⟩, ?_⟩
    intro y hy
    change -2 < (∑ i : Fin 1, if (e.lifted p.ρ c).gap i ≤ y then (e.lifted p.ρ c).ρ i else 0) ∧
      -2 < (∑ i : Fin 1, if y ≤ (e.lifted p.ρ c).gap i then (e.lifted p.ρ c).ρ i else 0)
    simp only [Fin.sum_univ_one, show (e.lifted p.ρ c).ρ (0 : Fin 1) = p.ρ from rfl]
    have := hp.2
    split_ifs <;> constructor <;> linarith
  obtain ⟨b, hv, hu⟩ := exists_exit_bits (U := e.U c) (V := e.V c) (ρ := p.ρ) hLegal
  have hz : 0 < (exitOpening (e.U c) (e.V c) p.ρ b).z.im := by
    have h8 : 8 * (exitOpening (e.U c) (e.V c) p.ρ b).R <
        (exitOpening (e.U c) (e.V c) p.ρ b).z.im := hv.2.2.1
    have hR : 0 < (exitOpening (e.U c) (e.V c) p.ρ b).R := hv.2.1
    linarith
  have hg (i : (exitOpening (e.U c) (e.V c) p.ρ b).a.Idx) :
      (exitOpening (e.U c) (e.V c) p.ρ b).a.gap i ∈ Ioo 0 fullTurn := hGap i
  exact ⟨b, hv, hu,
    N27_1.OpeningWord.word_ready_lifted _ hv hz (e := e) (ρ := p.ρ) (s := c) hp.2 rfl,
    (N25_6.separated_opening_unforced hv (hg (0 : Fin 1))).2.2 k⟩

/-- Along a simple stretch of the ray there is a nest of an admissible index which contains the
pull-back of the stretch up to any earlier time, and leaves through its inner edge later. -/
theorem exit_step_nest {k : ℝ} {p : Seed} (hp : p.good) {V : Window} {e x : PlaneRay}
    (hc : x ∈ planeCont) (hstop : x.stoppedAt V) (hadm : x.admissibleTo (x.exitTime V))
    {c w : ℝ} (hcw : c < w) (hwT : w < x.exitTime V)
    (hU : e.U c = x.U c) (hinv : e.inv c = x.inv c)
    (he : reciprocalDisk (e.trace c) c (e.inv c)) (hX : e.X c ∈ Ioo 0 fullTurn)
    (hinj : InjOn x.η (Icc c w)) (hdis : Disjoint (x.η '' Ioc c w) (x.trace c))
    {s : ℝ} (hs : s ∈ Ioo c w) :
    ∃ (i : ExitIdx)
      (h : ExitHyp k (exitOpening (e.U c) (e.V c) p.ρ i.1) i.2.1 i.2.2 (localCoord (e.inv c)) V)
      (τ : ℝ) (γ : ℝ → ℂ),
      (γ = fun t => (exitOpening (e.U c) (e.V c) p.ρ i.1).inv ((x.inward c).tip t.toNNReal)) ∧
      τ = (((exitOpening (e.U c) (e.V c) p.ρ i.1).exitClock (exitNest h) (x.inward c) : ℝ≥0) : ℝ) ∧
      s - c < τ ∧ γ 0 = 0 ∧ ContinuousOn γ (Icc 0 (w - c)) ∧ InjOn γ (Icc 0 (w - c)) ∧
      (∀ t ∈ Ioc 0 (w - c), γ t ∈ H) ∧
      (∀ t ∈ Icc 0 (w - c),
        exitChart e c (exitOpening (e.U c) (e.V c) p.ρ i.1) (γ t) = x.η (c + t)) ∧
      (∀ t ∈ Icc 0 τ, γ t ∈ closure (points (exitNest h).inner.inside)) ∧
      (∀ t ∈ Icc 0 (s - c), pt (γ t) ∉ (exitNest h).inner.edge.trace) ∧
      pt (γ τ) ∈ (exitNest h).inner.edge.trace ∧
      ContinuousOn (fun z : ℝ => pt (γ (τ * z))) unitInterval := by
  obtain ⟨b, hv, hunf, hready, r, hr, hm⟩ := exit_opening_at (k := k) hp hX
  set o := exitOpening (e.U c) (e.V c) p.ρ b with hodef
  have hz : 0 < o.z.im := by
    have h8 : 8 * o.R < o.z.im := hv.2.2.1
    have hR : 0 < o.R := hv.2.1
    linarith
  have h0 : cis (x.w c) = o.f 0 := by
    rw [exit_opening_zero hv]
    change cis (-fracTurn (x.U c)) = cis (-e.U c)
    rw [hU]
    exact N29_1.cis_neg_fracTurn (x.U c)
  have hgeo : x.geometricTo (x.exitTime V) := hadm.1
  obtain ⟨hγc, hγi, hγ0, hγH, hγf⟩ :=
    exit_arc_path hc hgeo hcw hwT.le hinj hdis hv h0
  set γ := fun t : ℝ => o.inv ((x.inward c).tip t.toNNReal) with hγdef
  set G : ℂ → Sph := fun ζ => e.inv c (pt (o.f ζ)) with hG
  set K : Set ℂ := {ζ : ℂ | 0 ≤ ζ.im} with hK
  have hGc : ContinuousOn G K := fun ζ hζ =>
    N27_1.CapSelect.continuousWithinAt_read he.1.2 hz (K := K) (fun _ h => h) hζ
  have hA : IsOpen (pt '' points V) := OnePoint.isOpen_image_coe.2 V.2
  obtain ⟨W0, hW0o, hW0⟩ := continuousOn_iff'.1 hGc _ hA
  set O : Set ℂ := W0 ∩ ({ζ : ℂ | |ζ.re| < r} ∪ {ζ : ℂ | 0 < ζ.im}) with hOdef
  have hOo : IsOpen O :=
    hW0o.inter ((isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_im))
  have hγO : ∀ t ∈ Icc 0 (w - c), γ t ∈ O := by
    intro t ht
    have hpos : γ t = 0 ∨ 0 < (γ t).im := by
      rcases ht.1.lt_or_eq with h | h
      · exact Or.inr (hγH t ⟨h, ht.2⟩)
      · left
        rw [← h]
        exact hγ0
    have hGK : γ t ∈ K := by
      rcases hpos with h | h
      · change 0 ≤ (γ t).im
        rw [h]
        simp
      · exact le_of_lt h
    have hGA : G (γ t) ∈ pt '' points V := by
      have h1 : x.inv c (pt (o.f (γ t))) = pt (x.η (c + t)) := (hγf t ht).2
      change e.inv c (pt (o.f (γ t))) ∈ _
      rw [hinv, h1]
      exact mem_image_of_mem _ (hstop.2.1 _ (by linarith [ht.2]))
    have h2 : γ t ∈ G ⁻¹' (pt '' points V) ∩ K := ⟨hGA, hGK⟩
    rw [hW0] at h2
    refine ⟨h2.1, ?_⟩
    rcases hpos with h | h
    · left
      change |(γ t).re| < r
      rw [h]
      simpa using hr
    · exact Or.inr h
  have hsc : 0 ≤ s - c := by linarith [hs.1]
  have hsw : s - c < w - c := by linarith [hs.2]
  obtain ⟨F, n, -, -, heps, hrho, hmid, hdiff, hcl, hinjF, hmaps, hzero, hreal, hmono, hder,
      hO, hlift, harg, -, hout⟩ :=
    exists_arc_nest hγc hγi hγ0 hγH hsc hsw hOo hγO
  have hcap : (famCap n).valid :=
    (tNest_valid (k := (n.2.2.2 : ℝ)) heps hrho hmid).2.2.1
  have hclK : ∀ z ∈ closure (points (famCap n).inside), famQ F z ∈ K := by
    intro z hzc
    have h1 : 0 < z.im ∨ z.im = 0 ∧ z.re ∈ (famCap n).flat := by
      refine N37_3Mu.closure_pt (B := famCap n) hcap ?_
      exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hzc)
    rcases h1 with h1 | ⟨h1, h2⟩
    · exact le_of_lt (show 0 < (famQ F z).im from hmaps h1)
    · have e1 : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h1])
      change 0 ≤ (famQ F z).im
      rw [e1, hreal _ h2]
  have hGO : ∀ z ∈ closure (points (famCap n).inside), G (famQ F z) ∈ pt '' points V := by
    intro z hzc
    have h2 : famQ F z ∈ W0 ∩ K := ⟨(hO z hzc).1, hclK z hzc⟩
    rw [← hW0] at h2
    exact h2.1
  have hex : ExitHyp k o F n (localCoord (e.inv c)) V := by
    refine
      { valid := hv, unforced := hunf, ready := hready, eps := heps, rho := hrho, mid := hmid
        diff := hdiff, cl := hcl, inj := hinjF, maps := hmaps, zero := hzero, real := hreal
        mono := hmono, der := hder, lift := hlift, arg0 := harg, avoid := ?_, inside := ?_
        marks := ?_ }
    · intro z hzc hzz
      have h1 := hGO z hzc
      have h2 : G (famQ F z) = pole := by
        have h3 : o.f o.z = 0 := by
          unfold Opening.f
          rw [sub_self, mul_zero, zero_div]
        change e.inv c (pt (o.f (famQ F z))) = pole
        rw [hzz, h3]
        exact he.2.1
      rw [h2] at h1
      exact OnePoint.infty_notMem_image_coe h1
    · intro z hzc
      obtain ⟨y, hy, hpy⟩ := hGO z hzc
      have h1 : localCoord (e.inv c) (o.f (famQ F z)) = y := by
        change value (G (famQ F z)) = y
        rw [← hpy]
        rfl
      rw [h1]
      exact hy
    · refine ⟨r, hr, fun t ht => ?_, hm⟩
      have htc : (t : ℂ) ∈ closure (points (famCap n).inside) :=
        N4_1.cap_real_mem_closure hcap ht
      rcases (hO _ htc).2 with h1 | h1
      · exact abs_lt.1 h1
      · exact absurd (show 0 < (famQ F t).im from h1) (by rw [hreal t ht]; exact lt_irrefl 0)
  obtain ⟨hu, -, -, -, -, -, hin, hfit⟩ := exitNest_spec hex
  have hfit' : MapsTo (localCoord (x.inv c) ∘ o.f)
      (closure (points (exitNest hex).outer.inside)) (points V) := by
    rw [← hinv]
    exact hfit
  obtain ⟨-, -, hτin, hτc, hτall⟩ :=
    exit_arc_clock hc hgeo hstop (c := c) (by linarith) hu h0 hfit'
  set τ := o.exitClock (exitNest hex) (x.inward c) with hτdef
  have hγτ : γ (τ : ℝ) = o.inv ((x.inward c).tip τ) := by
    simp only [hγdef, Real.toNNReal_coe]
  have hout' : ∀ t ∈ Icc 0 (s - c), pt (γ t) ∉ (exitNest hex).inner.edge.trace := by
    intro t ht
    rw [hin]
    exact hout t ht
  have hτs : s - c < (τ : ℝ) := by
    by_contra hle
    refine hout' (τ : ℝ) ⟨τ.coe_nonneg, not_lt.1 hle⟩ ?_
    rw [hγτ]
    exact hτin
  refine ⟨(b, F, n), hex, (τ : ℝ), γ, rfl, rfl, hτs, hγ0, hγc, hγi, hγH, fun t ht => ?_,
    fun t ht => ?_, hout', ?_, hτc⟩
  · change value (e.inv c (pt (o.f (γ t)))) = x.η (c + t)
    rw [hinv, (hγf t ht).2]
    rfl
  · have h1 : t.toNNReal ≤ τ := Real.toNNReal_le_iff_le_coe.2 ht.2
    exact (hτall _ h1).1
  · rw [hγτ]
    exact hτin

end IGBlueprint.Lib.N27_5
