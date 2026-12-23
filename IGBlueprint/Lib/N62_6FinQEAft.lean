import IGBlueprint.Lib.N62_6FinQEUnb
import IGBlueprint.Lib.N62_6FinDefsC

/-!
# Node 62.6, east: a line right after a landing

`after_landing`: the line `V` lands at the real point `y > 0` at the time `s`, and its visits of the right half-line are unbounded. Then lines from rational points right behind
`y` meet `V` right after `s`, close to `y`: either the visits of `V` accumulate at `s`, or `y` is the entry of a pocket and `CornerStep` gives such lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good contacts contact_order shore gap_left height_base left_contacts height_abs shore_cases)
open IGBlueprint.Lib.N3_2 (heightOf height_real)

/-- The conclusion of `CornerStep` for one curve `c` and the lines `D v'`. -/
def CornerAt (c : Curve) (v : ℝ) (D : ℚ → Curve) : Prop :=
  ∀ p : Pocket, p.ofChord c → p.side = .right → p.last < 1 → ∀ U ∈ 𝓝 (c.run p.first),
    ∃ v' : ℚ, realPt (v'-v) ∈ p.base ∧ ∃ r ∈ Ioo p.first p.last, ∃ t ∈ Ioo (0 : ℝ) 1,
      (D v').run t = c.run r ∧ c.run '' Icc p.first r ⊆ U ∧ (D v').run '' Icc 0 t ⊆ U

theorem height_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : heightOf (realPt x) < heightOf (realPt y) ↔ x < y := by
  constructor
  · intro h
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with e | h1
    · rw [e] at h; exact lt_irrefl _ h
    · exact lt_asymm h (height_abs (by rwa [abs_of_pos hx, abs_of_pos hy]))
  · intro h; exact height_abs (by rwa [abs_of_pos hx, abs_of_pos hy])

variable {V : Curve} {v s y : ℝ} {D : ℚ → Curve}

theorem mem_contact {c : Curve} {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h : c.run t = realPt x) (hx : 0 < x) : t ∈ contacts .right c :=
  ⟨ht, by show c.run t ∈ shore .right; rw [h]; exact subset_closure ⟨x, show 0 < (1:ℝ) * x by linarith, rfl⟩⟩

/-- **A line right after a landing.** -/
theorem after_landing (hV : Good V) (hs : s ∈ Ioo (0:ℝ) 1) (hy : 0 < y) (hsy : V.run s = realPt y) (far : ∀ R : ℝ, ∃ x > R, realPt x ∈ V.trace)
    (pr : ∀ v' : ℚ, Pair v v' V (D v')) (co : CornerAt V v D) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {U : Set Sph} (hU : U ∈ 𝓝 (V.run s)) :
    ∃ v' : ℚ, y < v' - v ∧ (v':ℝ) - v < y + δ ∧ Caught V (D v') s ε U := by
  have hsc : s ∈ contacts .right V := mem_contact ⟨hs.1.le, hs.2.le⟩ hsy hy
  by_cases acc : ∀ ε > 0, ∃ r ∈ Ioo s (s+ε), r ∈ contacts .right V
  · -- the visits accumulate
    obtain ⟨s₂, hs₂, hs₂c, H⟩ := caught hV hs.2 hsc acc (mem_nhdsWithin_of_mem_nhds hU) hε
    have h1 : heightOf (realPt y) < heightOf (V.run s₂) := hsy ▸ contact_order hV hsc hs₂c hs₂.1
    obtain ⟨a, ha, h2⟩ : ∃ a > y, ∀ x ∈ Ioo y a, heightOf (realPt x) < heightOf (V.run s₂) := by
      have h3 := (height_near (f := id) (y := y) continuousAt_id).1 h1
      obtain ⟨l, u, hlu, h4⟩ := mem_nhds_iff_exists_Ioo_subset.1 h3
      exact ⟨u, hlu.2, fun x hx => h4 ⟨hlu.1.trans hx.1, hx.2⟩⟩
    obtain ⟨v', hv1, hv2⟩ := exists_rat_btwn (show v + y < v + min a (y + δ) by linarith [lt_min ha (show y < y + δ by linarith)])
    have b1 : y < v' - v := by linarith
    have b2 := min_le_left a (y + δ)
    have b3 := min_le_right a (y + δ)
    have P := pr v'
    refine ⟨v', b1, by linarith, H (v' - v) (D v') (show 0 < (1:ℝ) * _ by linarith) (P.off fun e => ?_) (hsy ▸ (height_lt hy (hy.trans b1)).2 b1)
      (h2 _ ⟨b1, by linarith⟩) P.start P.upper P.simple P.meets P.agrees⟩
    rw [e] at b1; linarith
  · -- the entry of a pocket
    push Not at acc
    obtain ⟨ε₀, hε₀, hgap⟩ := acc
    -- a later visit
    obtain ⟨x₀, hx₀, s₀, hs₀, hs₀x⟩ := far y
    have hs₀c : s₀ ∈ contacts .right V := mem_contact hs₀ hs₀x (hy.trans hx₀)
    have hss₀ : s < s₀ := by
      refine ((contact_order hV).lt_iff_lt hsc hs₀c).1 ?_
      show heightOf (V.run s) < heightOf (V.run s₀)
      rw [hsy, hs₀x]; exact (height_lt hy (hy.trans hx₀)).2 hx₀
    have hs₀1 : s₀ < 1 := lt_of_le_of_ne hs₀.2 fun e => by
      rw [e, show V.run 1 = pole from hV.2.2.1] at hs₀x
      exact OnePoint.coe_ne_infty _ hs₀x.symm
    -- a point between which is not visited
    obtain ⟨x, hx1, hx2, hxV⟩ : ∃ x, y < x ∧ x < x₀ ∧ realPt x ∉ V.trace := by
      obtain ⟨v', hv1, hv2⟩ := exists_rat_btwn (show v + y < v + x₀ by linarith)
      exact ⟨v' - v, by linarith, by linarith, (pr v').off fun e => by rw [e] at hv1; linarith⟩
    have hx0 := hy.trans hx1
    -- all points right behind `y` are off the trace up to `s + ε₀`; take the pocket of a point close to `y`
    obtain ⟨p, hp, hps, hpf, hpl⟩ : ∃ p : Pocket, p.ofChord V ∧ p.side = .right ∧ p.first = s ∧ p.last < 1 := by
      -- the first visit after `s`
      have hK : IsCompact (contacts .right V ∩ Icc (s+ε₀/2) 1) := (N5_3Fin.contacts_compact _ _).inter_right isClosed_Icc
      have hge : ∀ r ∈ contacts .right V, s < r → s + ε₀/2 ≤ r := fun r hr h => by
        by_contra hn
        exact hgap r ⟨h, by linarith [not_le.1 hn]⟩ hr
      obtain ⟨s₂, hs₂, hmin⟩ := hK.exists_isLeast ⟨s₀, hs₀c, hge _ hs₀c hss₀, hs₀.2⟩
      have hs₂0 : s₂ ≤ s₀ := hmin ⟨hs₀c, hge _ hs₀c hss₀, hs₀.2⟩
      have hss₂ : s < s₂ := by linarith [hs₂.2.1]
      have h1 : heightOf (realPt y) < heightOf (V.run s₂) := hsy ▸ contact_order hV hsc hs₂.1 hss₂
      obtain ⟨l, u, hlu, h4⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((height_near (f := id) (y := y) continuousAt_id).1 h1)
      obtain ⟨v', hv1, hv2⟩ := exists_rat_btwn (show v + y < v + u by linarith [hlu.2])
      have b1 : y < v' - v := by linarith
      obtain ⟨p, hp, hps, h5, h6, h7⟩ := pocket_between (x := v' - v) hV hsc hs₂.1 (show 0 < (1:ℝ) * _ by linarith) ((pr v').off fun e => by rw [e] at b1; linarith)
        (hsy ▸ (height_lt hy (hy.trans b1)).2 b1) (h4 ⟨hlu.1.trans b1, by linarith⟩)
      refine ⟨p, hp, hps, ?_, h6.trans_lt (hs₂0.trans_lt hs₀1)⟩
      by_contra hne
      have h8 : s < p.first := lt_of_le_of_ne h5 (Ne.symm hne)
      have h9 := (left_contacts hp hps).1
      have := hmin ⟨h9, hge _ h9 h8, h9.1.2⟩
      exact absurd (hp.2.1.trans_le h6) (not_lt.2 this)
    -- the neighbourhood
    set ε' := min ε (1 - s) with hε'
    have hε'0 : 0 < ε' := lt_min hε (by linarith [hs.2])
    have hK : IsClosed (V.run '' Icc (s+ε') 1) := (isCompact_Icc.image (run_c V)).isClosed
    have hKs : V.run s ∉ V.run '' Icc (s+ε') 1 := by
      rintro ⟨r, hr, e⟩
      have := hV.1 ⟨by linarith [hr.1, hs.1], hr.2⟩ ⟨hs.1.le, hs.2.le⟩ e
      linarith [hr.1]
    have hN : ∀ᶠ q in 𝓝 (V.run s), ∀ x : ℝ, q = realPt x → x < y + δ := by
      rw [hsy]
      have h1 : pt '' {z : ℂ | z.re < y + δ} ∈ 𝓝 (realPt y) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
        ⟨(y:ℂ), by show ((y:ℝ):ℂ).re < y + δ; rw [Complex.ofReal_re]; linarith, rfl⟩
      filter_upwards [h1] with q hq x hx
      obtain ⟨z, hz, e⟩ := hq
      have : z = (x:ℂ) := OnePoint.coe_injective (e.trans hx)
      rw [this] at hz; exact hz
    have hU' : U ∩ (V.run '' Icc (s+ε') 1)ᶜ ∩ {q | ∀ x : ℝ, q = realPt x → x < y + δ} ∈ 𝓝 (V.run p.first) := by
      rw [hpf]; exact inter_mem (inter_mem hU (hK.isOpen_compl.mem_nhds hKs)) hN
    obtain ⟨v', hv', r, hr, t, ht, e, h1, h2⟩ := co p hp hps hpl _ hU'
    have P := pr v'
    have h3 : heightOf (realPt (v'-v)) ∈ Ioo (heightOf (V.run p.first)) (heightOf (V.run p.last)) := height_base hV hp hps ▸ mem_image_of_mem _ hv'
    have h4 : 0 < (v':ℝ) - v := by
      obtain ⟨x, hx, e⟩ := hps ▸ hp.2.2.2.2.2.1 hv'
      have : x = v' - v := Complex.ofReal_injective (OnePoint.coe_injective e)
      rw [← this]; have hx : 0 < (1:ℝ) * x := hx
      linarith
    have h5 : y < v' - v := (height_lt hy h4).1 (by have := h3.1; rwa [hpf, hsy] at this)
    rw [hpf] at hr h1
    have hr1 : r < s + ε' := by
      by_contra hn
      exact (h1 ⟨r, ⟨hr.1.le, le_rfl⟩, rfl⟩).1.2 ⟨r, ⟨not_lt.1 hn, (hr.2.trans hpl).le⟩, rfl⟩
    refine ⟨v', h5, (h2 ⟨0, ⟨le_rfl, ht.1.le⟩, rfl⟩).2 _ P.start, r, ⟨hr.1, hr1.trans_le (by linarith [min_le_left ε (1-s)])⟩, hr.2.trans hpl, t, ⟨ht.1.le, ht.2⟩,
      fun q hq => (h2 hq).1.1, P.agrees r ⟨hs.1.le.trans hr.1.le, hr.2.trans hpl⟩ t ⟨ht.1.le, ht.2⟩ e.symm⟩

end IGBlueprint.Lib.N62_6Fin
