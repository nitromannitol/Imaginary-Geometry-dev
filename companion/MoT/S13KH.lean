import MoT.S13KA
import MoT.S13KE
import MoT.S13KG
import MoT.S13OB
import MoT.S12E1E
import MoT.S13C1

/-!
# 13.K, part H: the piece on the left of a chord which touches neither ray

* `ray_chart`: the chart of the piece is a `RayChart` of `side c .left`.
* `one_list`: the list with this one piece is a list of the left sector; so the sector is the surface of its field.
* `good_piece`: if the cut matches, the field of the piece has the chart with left length one, and the point `-1` of this chart is the point of
  the ambient ray with ambient length one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S13K

open MoT.Anc MoT.S05M4

variable {γ : ℝ} {c : Curve} {p : Piece}

/-- The pieces on the left of `c`. -/
abbrev LeftPiece (c : Curve) (p : Piece) : Prop := IsPiece half (walls (sideOf .left) fun _ : Fin 1 => c) p

theorem exists_left (hc : Nice c) : ∃ p, LeftPiece c p := by
  obtain ⟨q, hq, hs, -⟩ := hc.one .left
  obtain ⟨p, hp, -⟩ := S13C1.pocket_piece_times hc.good hq
  exact ⟨p, by rwa [hs] at hp⟩

/-- A left piece fills the left side; its bank is the whole left ray. -/
theorem left_data (hc : Nice c) (hp : LeftPiece c p) : p.U = part c .left ∧ p.a .left = 0 ∧ p.b .left = 1 := by
  obtain ⟨q, hq, hs, e, ha, hb⟩ := S13C1.piece_pocket_times hc.good hp
  obtain ⟨q', hq', hs', h0, h1, -⟩ := hc.one .left
  obtain ⟨-, h2, h3⟩ := S12G.same_pocket hc.good hq hq' (hc.uniq q q' hq hq' (hs.trans hs'.symm))
  have ha' : p.a (Side.left).opp = 0 := by rw [← ha, h2, h0]
  have hb' : p.b (Side.left).opp = 1 := by rw [← hb, h3, h1]
  have hp' : S12E1.PieceOf ⟨0, c, 0, 0⟩ .left p := hp
  obtain ⟨m1, m2⟩ := S12E1.piece_marks hp'
  obtain ⟨t1, t2, t3⟩ := S12E1.mem_times (t := .left) hp'
  have hsm := S13C0.ray_simple .left
  refine ⟨?_, ?_, ?_⟩
  · rw [← e, ← hs, hc.part_eq hq]
  · rw [ha'] at m1
    refine hsm ⟨t1, t2.le.trans t3⟩ ⟨le_rfl, zero_le_one⟩ ?_
    rw [S12E1.ray_zero, ← m1]; exact hc.good.2.1
  · rw [hb'] at m2
    refine hsm ⟨t1.trans t2.le, t3⟩ ⟨zero_le_one, le_rfl⟩ ?_
    rw [S12E1.ray_one, ← m2]; exact hc.good.2.2.1

/-- The chart on the left ray. -/
theorem left_ray (hc : Nice c) (hp : LeftPiece c p) : ∃ G : ℝ → ℝ, (∀ x > 0, 0 < G x) ∧ StrictMonoOn G (Ioi 0) ∧ (∀ y > 0, ∃ x > 0, G x = y) ∧
    ∀ x > 0, p.F (realPt (-x)) = realPt (-(G x)) := by
  obtain ⟨G, h1, h2, -, h3⟩ := S13O.outer_ray hp
  have h4 : ∀ x > 0, p.F (realPt (-x)) = realPt (-(G x)) := fun x hx => by simpa [Side.sign] using h3 x hx
  refine ⟨G, h1, h2, fun y hy => ?_, h4⟩
  obtain ⟨-, ha, hb⟩ := left_data hc hp
  obtain ⟨-, -, -, -, -, -, hu, hr⟩ := hp.2 .left
  rw [S13O.outer_wall] at hr
  have h5 : realPt (-y) ∈ (rayCurve .left).run '' Ioo 0 1 := by
    rw [S12E1.ray_open]; exact ⟨-y, by show 0 < (-1 : ℝ) * -y; linarith, rfl⟩
  obtain ⟨t, ht, e⟩ := h5
  rw [← ha, ← hb, ← hu] at ht
  obtain ⟨x, hx, rfl⟩ := ht
  refine ⟨x, hx, ?_⟩
  have h6 := S13O.realPt_inj ((h3 x hx).symm.trans ((hr x hx).trans e))
  simp only [Side.sign] at h6
  linarith

theorem pole_notMem_part (c : Curve) (s : Side) : pole ∉ part c s := fun h => S13C1.pole_notMem_half (part_sub c s h).1

/-- **The chart of a left piece.** -/
theorem ray_chart (hc : Nice c) (hp : LeftPiece c p) : RayChart (side c .left) (localCoord p.F) := by
  obtain ⟨hU, -, -⟩ := left_data hc hp
  have hpole : pole ∉ p.U := hU ▸ pole_notMem_part c .left
  obtain ⟨e1, e2, e3⟩ := S13C0.chart_fin (hp.2 .left).1 hpole
  obtain ⟨G, g1, g2, g3, g4⟩ := left_ray hc hp
  have g5 : ∀ x : ℝ, x < 0 → p.F (pt x) = pt ((-(G (-x)) : ℝ) : ℂ) := fun x hx => by
    have := g4 (-x) (by linarith); rwa [neg_neg] at this
  have g6 : ∀ x : ℝ, x < 0 → localCoord p.F x = ((-(G (-x)) : ℝ) : ℂ) := fun x hx => congrArg value (g5 x hx)
  refine ⟨e2, by rw [side, ← hU]; exact e3, (side_sub c .left).trans sdiff_subset, ?_, ⟨?_, ?_, ?_⟩, fun x y hxy hy => ?_⟩
  · have h1 : ContinuousOn (fun z : ℂ => p.F (pt z)) (H ∪ negRay) := by
      refine (hp.2 .left).1.1.2.comp OnePoint.continuous_coe.continuousOn ?_
      rintro z (hz | hz)
      · exact subset_closure ⟨z, hz, rfl⟩
      · rw [negRay_eq hz]; exact Lib.N9_8.realPt_mem_closure_half _
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 (h1.congr ?_)
    rintro z (hz | hz)
    · exact (e1 z hz).symm
    · obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, x < 0 ∧ z = x := ⟨z.re, hz.2, negRay_eq hz⟩
      show pt (localCoord p.F x) = p.F (pt x)
      rw [g6 x hx, g5 x hx]
  · intro z hz
    rw [negRay_eq hz, g6 _ hz.2]
    exact ofReal_mem_negRay (neg_neg_of_pos (g1 _ (by linarith [hz.2])))
  · intro z hz w hw e
    rw [negRay_eq hz, negRay_eq hw, g6 _ hz.2, g6 _ hw.2] at e
    have h2 : G (-z.re) = G (-w.re) := neg_injective (Complex.ofReal_injective e)
    have h3 := g2.injOn (show -z.re ∈ Ioi (0:ℝ) by simpa using hz.2) (show -w.re ∈ Ioi (0:ℝ) by simpa using hw.2) h2
    rw [negRay_eq hz, negRay_eq hw, neg_injective h3]
  · intro z hz
    obtain ⟨x, hx, e⟩ := g3 (-z.re) (by linarith [hz.2])
    refine ⟨((-x : ℝ) : ℂ), ofReal_mem_negRay (by linarith), ?_⟩
    rw [g6 _ (by linarith), neg_neg, e, neg_neg]
    exact (negRay_eq hz).symm
  · rw [g6 x (hxy.trans hy), g6 y hy, Complex.ofReal_re, Complex.ofReal_re]
    exact neg_lt_neg (g2 (show 0 < -y by linarith) (show 0 < -x by linarith) (by linarith))

theorem RayChart.conf {S : Set ℂ} {ψ : ℂ → ℂ} (h : RayChart S ψ) : Conf ψ hWin hWin := by
  have e : points hWin = H := rfl
  exact ⟨h.diff, h.bij.injOn, fun z hz => h.sub (h.bij.mapsTo hz)⟩

/-- The list with one piece. -/
def oneList (γ : ℝ) (p : Piece) (h : HField) : CutData := ⟨fun _ => 0, fun _ => p, RawChain.single (chg γ hWin (localCoord p.F) h)⟩

/-- **The left sector is the surface of the field of the piece.** -/
theorem one_list (hc : Nice c) (hp : LeftPiece c p) (h : HField) :
    (oneList γ p h).Of γ half (walls (sideOf .left)) (RawChain.single (h, fun _ : Fin 1 => c)) := by
  have h0 : ∀ m, ((oneList γ p h).out m).isSome → m = 0 := fun m hm => by
    obtain ⟨⟨l, g⟩, e⟩ := Option.isSome_iff_exists.1 hm
    exact (S13C0.single_eq e).1
  refine ⟨fun m l' g e => ?_, fun m m' hm hm' _ _ => (h0 m hm).trans (h0 m' hm').symm, fun i l h' c' e p' hp' => ?_, fun m m' hm hm' => ?_⟩
  · obtain ⟨-, rfl⟩ := S13C0.single_eq e
    exact ⟨0, h, fun _ => c, rfl, hp, rfl⟩
  · obtain ⟨rfl, e'⟩ := S13C0.single_eq e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    exact ⟨0, rfl, rfl, (left_data hc hp).1.trans (left_data hc hp').1.symm⟩
  · obtain rfl := h0 m hm
    obtain rfl := h0 m' hm'
    simp

theorem left_eq (γ : ℝ) (h : HField) (b : ℝ) : left γ h b = qLen γ h {v | -v ∈ Ioc 0 b} := by
  have hm : Measurable fun x : ℝ => (Side.left).sign * x := measurable_const_mul _
  rw [left, bankLen, Measure.restrict_apply measurableSet_Ioc, Measure.map_apply hm (measurableSet_Ioc.inter measurableSet_Ioi)]
  congr 1
  ext v
  simp only [mem_preimage, mem_inter_iff, mem_Ioc, mem_Ioi, mem_ofPred_eq, Side.sign, neg_mul, one_mul]
  tauto

/-- **The field of the left piece**, when the cut matches. -/
theorem good_piece (hc : Nice c) {h : HField} (hr : ∃ x, IsRoot (left γ h) 1 x)
    (hM : ∀ d, IsCut γ (RawChain.single (h, fun _ : Fin 1 => c)) d → Matches γ (RawChain.single (h, fun _ : Fin 1 => c)) d) :
    ∃ g, Gd γ g ∧ sector γ 0 (RawChain.single (h, fun _ : Fin 1 => c)) = plainBeads γ (RawChain.single g) ∧
      ∃ ψ, RayChart (side c .left) ψ ∧ ψ (-1) = ((-(place γ h) : ℝ) : ℂ) ∧ gauged γ g = chg γ hWin ψ h := by
  obtain ⟨p, hp⟩ := exists_left hc
  have hw : ∀ i : Fin 2, S13C0.GoodWalls (walls i fun _ : Fin 1 => c) := fun i => S13C0.goodWalls_chord (c := fun _ => c) hc.good.1 (S13C1.outwards hc.good) i
  have hS := fun i : Fin 2 => S13C0.sector_chain (γ := γ) (S13C0.labelled_single (h, fun _ : Fin 1 => c)) i fun j l h' c' e => by
    obtain ⟨-, e'⟩ := S13C0.single_eq e
    obtain ⟨-, rfl⟩ := Prod.mk.inj e'
    exact hw i
  obtain ⟨d', hd'⟩ := (hS 1).1
  have hlen : ∀ {p : Piece}, LeftPiece c p → ∀ a, left γ (chg γ hWin (localCoord p.F) h) a = qLen γ h (outerImage p.F .left (Ioc 0 a)) := by
    intro p hp a
    have hcut : IsCut γ (RawChain.single (h, fun _ : Fin 1 => c)) (fun s => s.select (oneList γ p h) d') := by
      intro s
      cases s
      · exact one_list hc hp h
      · exact hd'
    exact (hM _ hcut).outer .left 0 0 _ rfl 0 h (fun _ => c) rfl (Ioc 0 a) (fun x hx => hx.1) measurableSet_Ioc
  obtain ⟨G, g1, g2, g3, g4⟩ := left_ray hc hp
  have hG : ∀ a, 0 < a → left γ (chg γ hWin (localCoord p.F) h) a = left γ h (G a) := fun a ha => by
    rw [hlen hp, left_eq]
    congr 1
    ext v
    constructor
    · rintro ⟨x, hx, e⟩
      have e' : p.F (realPt (-x)) = realPt v := by simpa [Side.sign] using e
      rw [g4 x hx.1] at e'
      obtain rfl := S13O.realPt_inj e'
      show - -(G x) ∈ Ioc 0 (G a)
      rw [neg_neg]
      exact ⟨g1 x hx.1, g2.monotoneOn hx.1 ha hx.2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hx, e⟩ := g3 (-v) h1
      refine ⟨x, ⟨hx, (g2.le_iff_le hx ha).1 (e ▸ h2)⟩, ?_⟩
      have := g4 x hx
      rw [e, neg_neg] at this
      simpa [Side.sign] using this
  obtain ⟨x₀, hx₀⟩ := hr
  obtain ⟨α, hα, e0⟩ := g3 x₀ hx₀.pos
  have hroot : IsRoot (left γ (chg γ hWin (localCoord p.F) h)) 1 α := by
    refine ⟨hα, by rw [hG α hα, e0, hx₀.eq], fun q hq => ?_, fun q hq e => ?_⟩
    · rw [hG q hq, ← hx₀.lt _ (g1 q hq), ← e0]
      exact (g2.lt_iff_lt hα hq).symm
    · rw [hG q hq] at e
      exact g2.injOn hq hα ((hx₀.only _ (g1 q hq) e).trans e0.symm)
  have hdil : ∀ {s : ℝ}, 0 < s → LeftPiece c (S12E1.dil s p) := fun hs =>
    S12E1.piece_dil (x := ⟨0, c, 0, 0⟩) (s := .left) hs hp
  have hfd : ∀ {s : ℝ}, 0 < s → chg γ hWin (localCoord (S12E1.dil s p).F) h = chg γ hWin (mulChart s) (chg γ hWin (localCoord p.F) h) :=
    fun hs => S12E1.field_dil (x := ⟨0, c, 0, 0⟩) (s := .left) hs hp h
  refine ⟨chg γ hWin (localCoord p.F) h, ⟨⟨α, hroot⟩, fun s hs a _ => ?_⟩, (hS 0).2 _ (one_list hc hp h), localCoord (S12E1.dil α p).F,
    ray_chart hc (hdil hα), ?_, ?_⟩
  · rw [← hfd hs, hlen (hdil hs), hlen hp]
    congr 1
    ext v
    have e1 : ∀ x : ℝ, (S12E1.dil s p).F (realPt ((Side.left).sign * x)) = p.F (realPt ((Side.left).sign * (s * x))) := fun x => by
      show p.F (dilation s (realPt _)) = _
      rw [S12E1.dil_real]; congr 2; ring
    constructor
    · rintro ⟨x, hx, e⟩
      exact ⟨s * x, ⟨mul_pos hs hx.1, mul_le_mul_of_nonneg_left hx.2 hs.le⟩, by rw [← e1]; exact e⟩
    · rintro ⟨x, hx, e⟩
      refine ⟨x / s, ⟨div_pos hx.1 hs, (div_le_iff₀ hs).2 (by rw [mul_comm]; exact hx.2)⟩, ?_⟩
      rw [e1, mul_div_cancel₀ x hs.ne']; exact e
  · have h1 : (S12E1.dil α p).F (realPt (-1)) = realPt (-(G α)) := by
      show p.F (dilation α (realPt (-1))) = _
      rw [S12E1.dil_real, show α * -1 = -α by ring]
      exact g4 α hα
    rw [place_eq hx₀, ← e0]
    have h2 : ((-1 : ℝ) : ℂ) = -1 := by simp
    rw [← h2]
    exact congrArg value h1
  · rw [gauged_eq hroot, hfd hα]

end MoT.S13K
