import ForceRead
import IGBlueprint.Lib.N48_3FinClk

/-!
# `XSide` from the sidedness of the boundary values

`XSides` (proved here): a height `y` of the inner edge in `Xset` whose value is a point of the grown piece moved by `m` turns,
before its tip, is approached by `Φ` from above line 1 moved by `m` turns if `m ≤ 0`, and from below it if `1 ≤ m`.
`XOnePrime` (open): two heights of `Xset` read at one point and approached from the same side of every translate of the piece
through that point are equal.  Together they give `XSide` for a finite line 1 (`xsideFin_of`), and with `forceRead` they give
`ForceOnPiece`.
-/

set_option autoImplicit false

noncomputable section
namespace IGBlueprint.Root79XCover

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open Set Filter Topology Complex Metric IGBlueprint.Lib.N79_1RingEdge IGBlueprint.Lib.N29_1
open scoped Real Classical

/-- `Φ` maps the points of the open strip of `J` near the height `y` of the inner edge into `S`. -/
def NearIn (J : AnnularCut) (Φ : ℂ → ℂ) (y : ℝ) (S : Set ℂ) : Prop :=
  ∀ᶠ w in 𝓝[J.openStrip] ((y : ℂ) * Complex.I), Φ w ∈ S

/-- **Sidedness of the boundary values.** -/
def XSides : Prop :=
  ∀ (I J : AnnularCut) (A B : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → A.Prefix B →
    ∀ G : Curve, I.ordered (B, G) → LineFinite B → ∀ y : ℝ, (y : ℂ) * Complex.I ∈ Xset I J Φ B →
      ∀ m : ℤ, ∀ u ∈ Ico (0 : ℝ) 1, value ((A.part 0 T).run u) + m * τ = Φc (y * Complex.I) →
        (m ≤ 0 → NearIn J Φ y ((I.extendedLine B).translate m).above) ∧
        (1 ≤ m → NearIn J Φ y ((I.extendedLine B).translate m).below)

/-- **One prime end per side.**  Two heights of `Xset` read at one point of a translate of the grown piece, approached from
the same side of every translate of line 1 which carries that point on a part of the piece before its tip, are equal. -/
def XOnePrime : Prop :=
  ∀ (I J : AnnularCut) (A B : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → A.Prefix B →
    ∀ G : Curve, I.ordered (B, G) → LineFinite B → ∀ y y' : ℝ, (y : ℂ) * Complex.I ∈ Xset I J Φ B →
      (y' : ℂ) * Complex.I ∈ Xset I J Φ B → Φc (y * Complex.I) = Φc (y' * Complex.I) →
      ∀ n : ℤ, ∀ u ∈ Icc (0 : ℝ) 1, value ((A.part 0 T).run u) + n * τ = Φc (y * Complex.I) →
        (∀ m : ℤ, ∀ v ∈ Ico (0 : ℝ) 1, value ((A.part 0 T).run v) + m * τ = Φc (y * Complex.I) →
          (m ≤ 0 → NearIn J Φ y ((I.extendedLine B).translate m).above ∧
              NearIn J Φ y' ((I.extendedLine B).translate m).above) ∧
          (1 ≤ m → NearIn J Φ y ((I.extendedLine B).translate m).below ∧
              NearIn J Φ y' ((I.extendedLine B).translate m).below)) →
        y = y'

/-- `XSide` for a finite line 1. -/
def XSideFin : Prop :=
  ∀ (I J : AnnularCut) (A B : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → A.Prefix B →
    ∀ G : Curve, I.ordered (B, G) → LineFinite B → ∀ y y' : ℝ, (y : ℂ) * Complex.I ∈ Xset I J Φ B →
      (y' : ℂ) * Complex.I ∈ Xset I J Φ B → Φc (y * Complex.I) = Φc (y' * Complex.I) →
      ∀ n : ℤ, ∀ u ∈ Icc (0 : ℝ) 1, value ((A.part 0 T).run u) + n * τ = Φc (y * Complex.I) → y = y'

theorem xsideFin_of (h1 : XSides) (h2 : XOnePrime) : XSideFin := by
  intro I J A B T Φ Φc g hc hB G ho hf y y' hy hy' e n u hu h
  refine h2 I J A B T Φ Φc g hc hB G ho hf y y' hy hy' e n u hu h fun m v hv hm => ?_
  have a := h1 I J A B T Φ Φc g hc hB G ho hf y hy m v hv hm
  have b := h1 I J A B T Φ Φc g hc hB G ho hf y' hy' m v hv (hm.trans e)
  exact ⟨fun k => ⟨a.1 k, b.1 k⟩, fun k => ⟨a.2 k, b.2 k⟩⟩

theorem xsides : XSides := by
  intro I J A B T Φ Φc g hc hB G ho hf y hy m u hu e
  have hI := g.markI
  have hJ := g.markJ
  have mI : 0 < I.modulus := hI.2.2.2.1
  have mJ : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨-, αi, αpt, -, αre, -, -, hstub, -, -⟩ := line_facts I J A T hI g.line g.time g.stub
  have hb := ho.1 false
  simp only [Bool.false_eq_true, if_false] at hb
  obtain ⟨bsimple, bstart, bfinish, btrace, -⟩ := hb
  have pa : ProperLine (I.extendedLine B).pos := properLine_ext hI bsimple bstart bfinish btrace hf
  set a := I.extendedLine B with ha
  set f : ℝ → ℂ := a.pos with hfd
  -- the piece in the parameter of line 1
  obtain ⟨t, ht, htA⟩ := hB
  have Tmem : T ∈ Icc (0 : ℝ) 1 := ⟨g.time.1.le, g.time.2.le⟩
  set σ : ℝ := t * T with hσ
  have prun : ∀ v ∈ Icc (0 : ℝ) 1, (A.part 0 T).run v = B.run (σ * v) := by
    intro v hv
    have Tv : T * v ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg Tmem.1 hv.1, mul_le_one₀ Tmem.2 hv.1 hv.2⟩
    rw [IGBlueprint.Lib.N48_3Fin.part_run A Tmem hv, ← htA, IGBlueprint.Lib.N48_3Fin.part_run B ht Tv, hσ, mul_assoc]
  have σ0 : 0 < σ := by
    refine lt_of_le_of_ne (mul_nonneg ht.1 Tmem.1) fun h => ?_
    have e1 : (A.part 0 T).run 1 = (A.part 0 T).run 0 := by
      rw [prun 1 (right_mem_Icc.2 zero_le_one), prun 0 (left_mem_Icc.2 zero_le_one), ← h]; simp
    have := αi (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) (congrArg value e1)
    exact one_ne_zero this
  have σ1 : σ ≤ 1 := mul_le_one₀ ht.2 Tmem.1 Tmem.2
  have fmid : ∀ s ∈ Icc (0 : ℝ) 1, f s = value (B.run s) := by
    intro s hs
    show (if s < 0 then value B.start + s else if s ≤ 1 then value (B.run s) else value B.finish + (s - 1 : ℝ)) = _
    rw [if_neg (not_lt.2 hs.1), if_pos hs.2]
  have vs : (value B.start).re = 0 := by
    rw [bstart]
    show (((I.driver : ℝ) : ℂ) * Complex.I).re = 0
    simp
  have vf : (value B.finish).re = I.modulus := by
    obtain ⟨z, hz, e1⟩ := bfinish
    have : value B.finish = z := by rw [← e1]; rfl
    rw [this]; exact hz
  set z0 : ℂ := value ((A.part 0 T).run u) with hz0
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
  have σu : σ * u ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg σ0.le hu.1, mul_le_one₀ σ1 hu.1 hu.2.le⟩
  have z0f : z0 = f (σ * u) := by rw [fmid _ σu, hz0, prun u huI]
  -- a neighbourhood of the point in which line 1 is the piece
  set W : Set ℂ := {q | q.re < I.modulus} ∩ (f '' Icc σ 1)ᶜ with hW
  have Wo : IsOpen W := by
    refine (isOpen_lt Complex.continuous_re continuous_const).inter ?_
    exact (isCompact_Icc.image pa.cont).isClosed.isOpen_compl
  have z0W : z0 ∈ W := by
    refine ⟨(αre u huI).2, ?_⟩
    rintro ⟨s, hs, es⟩
    have : s = σ * u := pa.inj (es.trans z0f)
    have : σ * u < σ * 1 := mul_lt_mul_of_pos_left hu.2 σ0
    linarith [hs.1]
  -- the half disk
  have lim : Tendsto (fun w => Φ w - m * τ) (𝓝[J.openStrip] ((y : ℂ) * Complex.I)) (𝓝 z0) := by
    have hyc : (y : ℂ) * Complex.I ∈ closedStrip J.modulus := hy.1
    have := (closes_lim hc hyc).sub_const (m * τ)
    rwa [← e, add_sub_cancel_right] at this
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhdsWithin_iff.1 (lim (Wo.mem_nhds z0W))
  set H : Set ℂ := ball ((y : ℂ) * Complex.I) r ∩ J.openStrip with hH
  have Hc : IsPreconnected H :=
    ((convex_ball _ _).inter (IGBlueprint.Lib.N79_2.convex_strip J.modulus)).isPreconnected
  have HcΦ : IsPreconnected (Φ '' H) := Hc.image Φ (g.reads.1.mono inter_subset_right)
  have pm : ProperLine (a.translate m).pos := IGBlueprint.Lib.N29_2.properLine_deck pa m
  have tr : ∀ (k : ℤ) (s : ℝ), (a.translate k).pos s = f s + k * τ := by
    intro k s
    show deck k (a.pos s) = a.pos s + k * τ
    simp only [deck]
    simp [τ, fullTurn]
    ring
  have avoid : Φ '' H ⊆ (range (a.translate m).pos)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ ⟨s, es⟩
    have hwW : Φ w - m * τ ∈ W := hr hw
    rw [tr] at es
    have q : Φ w - m * τ = f s := by rw [← es]; ring
    have hmap := g.reads.2.1 w hw.2
    have re1 : (f s).re ∈ Ioo 0 I.modulus := by
      have e1 : (f s).re = (Φ w).re := by
        rw [← q, sub_re]
        have : ((m : ℂ) * τ).re = 0 := by simp [τ]
        rw [this, sub_zero]
      rw [e1]; exact hmap.1
    have s0 : 0 ≤ s := by
      by_contra h
      have s0' := not_le.1 h
      have : f s = value B.start + s := by
        show (if s < 0 then value B.start + s else if s ≤ 1 then value (B.run s)
          else value B.finish + (s - 1 : ℝ)) = _
        rw [if_pos s0']
      rw [this, add_re, vs, ofReal_re] at re1
      linarith [re1.1]
    have s1 : s ≤ 1 := by
      by_contra h
      have s1' := not_le.1 h
      have : f s = value B.finish + (s - 1 : ℝ) := by
        show (if s < 0 then value B.start + s else if s ≤ 1 then value (B.run s)
          else value B.finish + (s - 1 : ℝ)) = _
        rw [if_neg (by linarith), if_neg (not_le.2 s1')]
      rw [this, add_re, vf, ofReal_re] at re1
      linarith [re1.2]
    have sσ : s < σ := by
      by_contra h
      exact (q ▸ hwW).2 ⟨s, ⟨not_lt.1 h, s1⟩, rfl⟩
    set v : ℝ := s / σ with hv
    have vI : v ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg s0 σ0.le, (div_le_one σ0).2 sσ.le⟩
    have fv : f s = value ((A.part 0 T).run v) := by
      rw [prun v vI, fmid s ⟨s0, s1⟩, hv, mul_div_cancel₀ _ σ0.ne']
    have Φe : Φ w = value ((A.part 0 T).run v) + m * τ := by rw [← fv, ← es]
    have mem : J.logPoint w ∈ J.stub.trace := by
      rw [← hmap.2, Φe, (strip_facts I hI).per, hstub]
      exact Or.inr ⟨v, vI, rfl⟩
    have reg : J.logPoint w ∈ J.region := (strip_facts J hJ).mem w hw.2
    exact reg.2 fun h => connectedComponentIn_subset _ _ h mem
  obtain ⟨pU, pD, pdisj, pcov, -⟩ := pm.sides
  have one : Φ '' H ⊆ upSet (a.translate m).pos ∨ Φ '' H ⊆ downSet (a.translate m).pos :=
    HcΦ.subset_or_subset pU pD pdisj (by rw [pcov]; exact avoid)
  -- the point of `Xset`
  obtain ⟨w, ⟨wJ, wb⟩, wd⟩ := Metric.mem_closure_iff.1 hy.2 r r0
  have wH : w ∈ H := ⟨mem_ball'.2 wd, wJ⟩
  have wup : Φ w ∈ upSet (a.translate 0).pos := by
    have e0 : (a.translate 0).pos = a.pos := by
      funext s; rw [tr]; simp [hfd]
    rw [e0]; exact wb.1
  have wdn : Φ w ∈ downSet (a.translate 1).pos := wb.2
  have ord : ∀ j : ℤ, downSet (a.translate j).pos ⊆ downSet (a.translate (j + 1)).pos ∧
      upSet (a.translate (j + 1)).pos ⊆ upSet (a.translate j).pos := by
    intro j
    obtain ⟨low0, low1, -, -⟩ := ho.2.2 j
    exact ⟨low0.1.trans low1.1, low1.2.1.trans low0.2.1⟩
  have dmono : Monotone fun j : ℤ => downSet (a.translate j).pos := monotone_int_of_le_succ fun j => (ord j).1
  have umono : Antitone fun j : ℤ => upSet (a.translate j).pos := antitone_int_of_succ_le fun j => (ord j).2
  have near : ∀ S : Set ℂ, Φ '' H ⊆ S → NearIn J Φ y S := by
    intro S hS
    refine Filter.mem_of_superset (inter_mem_nhdsWithin J.openStrip (ball_mem_nhds _ r0)) fun z hz => ?_
    exact hS ⟨z, ⟨hz.2, hz.1⟩, rfl⟩
  constructor
  · intro m0
    refine near _ (one.resolve_right fun h => ?_)
    exact disjoint_left.1 (IGBlueprint.Lib.N29_2.properLine_deck pa 0 |>.sides.2.2.1) wup
      (dmono m0 (h ⟨w, wH, rfl⟩))
  · intro m1
    refine near _ (one.resolve_left fun h => ?_)
    exact disjoint_left.1 (IGBlueprint.Lib.N29_2.properLine_deck pa 1 |>.sides.2.2.1)
      (umono m1 (h ⟨w, wH, rfl⟩)) wdn

/-- `Φc` is injective on `Xset`, from `XSide` for a finite line 1. -/
theorem injX_fin {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (hs : XSideFin) (g : Grown I J A T Φ)
    (hc : Closes I J Φ Φc) {B G : Curve} (hB : A.Prefix B) (ho : I.ordered (B, G)) (hf : LineFinite B) :
    InjOn Φc (Xset I J Φ B) := by
  have mI : 0 < I.modulus := g.markI.2.2.2.1
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  have RD := read_facts I J Φ g.markI g.markJ g.outer g.reads.1 g.reads.2.1
  have kind : ∀ w ∈ closedStrip J.modulus, (w.re = 0 ∧ (Φc w).re < I.modulus) ∨
      (w ∈ J.openStrip ∧ (Φc w).re < I.modulus) ∨ (w.re = J.modulus ∧ (Φc w).re = I.modulus) := by
    intro w hw
    rcases hw.2.lt_or_eq with h | h
    · have : (Φc w).re < I.modulus :=
        lt_of_le_of_ne (hc.maps w hw).2 fun e => h.ne ((hc.edge w hw).2 e)
      rcases hw.1.lt_or_eq with h0 | h0
      · exact Or.inr (Or.inl ⟨⟨h0, h⟩, this⟩)
      · exact Or.inl ⟨h0.symm, this⟩
    · exact Or.inr (Or.inr ⟨h, (hc.edge w hw).1 h⟩)
  have axis : ∀ w : ℂ, w.re = 0 → ((w.im : ℝ) : ℂ) * Complex.I = w := by
    intro w h
    apply Complex.ext <;> simp [h]
  intro w hw w' hw' e
  have mix : ∀ u v : ℂ, u.re = 0 → v ∈ J.openStrip → Φc u = Φc v → False := by
    intro u v hu hv h
    have := base_notimg g hc u.im
    rw [axis u hu, h, hc.eq hv] at this
    exact this ⟨v, hv, rfl⟩
  rcases kind w hw.1 with ⟨a0, a1⟩ | ⟨a0, a1⟩ | ⟨a0, a1⟩ <;>
    rcases kind w' hw'.1 with ⟨b0, b1⟩ | ⟨b0, b1⟩ | ⟨b0, b1⟩
  · have eq : Φc ((w.im : ℂ) * Complex.I) = Φc ((w'.im : ℂ) * Complex.I) := by rw [axis w a0, axis w' b0, e]
    have : w.im = w'.im := by
      by_cases hline : ∃ n : ℤ, ∃ u ∈ Icc (0 : ℝ) 1, value ((A.part 0 T).run u) + n * τ = Φc ((w.im : ℂ) * Complex.I)
      · obtain ⟨n, u, hu, h⟩ := hline
        exact hs I J A B T Φ Φc g hc hB G ho hf _ _ (by rw [axis w a0]; exact hw) (by rw [axis w' b0]; exact hw') eq n u hu h
      · exact (base_inj g hc).2 _ _ eq fun n u hu h => hline ⟨n, u, hu, h⟩
    rw [← axis w a0, ← axis w' b0, this]
  · exact (mix w w' a0 b0 e).elim
  · rw [e] at a1; exact absurd b1 a1.ne
  · exact (mix w' w b0 a0 e.symm).elim
  · exact RD.injOn a0 b0 (by rw [← hc.eq a0, ← hc.eq b0, e])
  · rw [e] at a1; exact absurd b1 a1.ne
  · rw [← e] at b1; exact absurd a1 b1.ne
  · rw [← e] at b1; exact absurd a1 b1.ne
  · exact edge_inj g hc a0 b0 e

/-- **`ForceOnPiece` from the one open piece.** -/
theorem forceOnPiece_of_onePrime (h : XOnePrime) : ForceOnPiece := by
  intro I J A B G T Φ Φc g hc hsec hB ho hf w hw e hline
  exact injX_fin (xsideFin_of xsides h) g hc hB ho hf hw (forceRead I J A B G T Φ Φc g hc hsec hB ho hf hline) e

end IGBlueprint.Root79XCover

#print axioms IGBlueprint.Root79XCover.xsides
#print axioms IGBlueprint.Root79XCover.forceOnPiece_of_onePrime
