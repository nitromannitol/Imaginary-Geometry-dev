import IGBlueprint.Lib.N48_3FinCelDet
import IGBlueprint.Lib.N48_3FinCelCht
import IGBlueprint.Lib.N48_3FinCelFld
import IGBlueprint.Lib.N48_2FinEnv
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N19_2Geo

/-!
# Node 48.3, the last clause: the plane scene of a detached component

`Swc`: the scene of 48.2 (`Sc`) with the opposite contour and the chord of the reversed curve. `Swc.pk`: a mark `q a` in the disk, off the
piece and not in the domain of the piece, gives the picture `Pk`. `Swc.win_eq`: the component is the disk of the mark `m` for the opposite contour.
`Swc.block`: its chart carries the traversal of this disk to the block of the curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N36_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N48_4Fin (Blk Cho Door)
open IGBlueprint.Lib.N34_5Fin (Geo Sites wls)
open IGBlueprint.Lib.N48_2Fin (Sc Dm lb lb_spec Ex Ps Jc inv_H Cut prj_eq prj_diff exch_pt exch_exch)

local notation "I" => unitInterval

/-- The scene of 48.2 with the opposite contour `c'` and the chord `b` of the reversed curve. -/
structure Swc (k : ℝ) (q : ℕ → ℂ) (u : ℂ) (L R L' R' : ℕ → Ray) (c c' : Contour) (i m : ℕ) (l : Lens) (B b : Curve) (Q : ℝ → ℝ) (ℓ : ℂ) : Prop
    extends Sc k q u L R c i m l B ℓ where
  wide : 2 < k
  zero : q i = 0
  geo' : Geo k q L' R' c'
  opn : ∀ a, points (c'.openSide (q a) .right) = points (c.openSide (q a) .left)
  opn' : points (c'.openSide (q i) .left) = points (c.openSide (q i) .right)
  walls' : ∃ (A A' : PlaneRay) (N : ℤ), Nice A ∧ Nice A' ∧ wls (L i) (R i) = (A.sequence, (A'.addIndex N).sequence) ∧
    wls (L' i) (R' i) = (A'.sequence, (A.addIndex (-N - 1)).sequence)
  side : c.side (q i) .right = (c'.side (q i) .left).rev
  bk : B = ((l.traversalOf (q i) (c.side (q i) .right)).map exchange).rev
  cho : Cho B b Q

namespace Swc
variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R L' R' : ℕ → Ray} {c c' : Contour} {i m a : ℕ} {l l' : Lens} {B b : Curve} {Q : ℝ → ℝ} {ℓ : ℂ}
variable (S : Swc k q u L R L' R' c c' i m l B b Q ℓ)
include S

theorem cut_off (ha : q a ∈ points (l.window (q i)) ∩ points (c.openSide (q m) .left)) :
    lb l (q i) (q a) ∈ H ∧ l.chartAt (q i) (exchange (pt (lb l (q i) (q a)))) = pt (q a) ∧ pt (lb l (q i) (q a)) ∉ (B.byLabel ℓ).trace := by
  obtain ⟨h1, h2⟩ := lb_spec S.ext ha.1
  refine ⟨h1, h2, (S.toSc.off_iff h1).2 ?_⟩
  rw [exch_pt (N43_5Fin.ne_zero_of_H h1), S.at_pt (inv_H h1)] at h2
  rw [OnePoint.coe_injective h2]; exact ha.2

theorem det_dom (ha : q a ∈ points (l.window (q i)) ∩ points (c.openSide (q m) .left)) :
    (B.byLabel ℓ).detachedAt (lb l (q i) (q a)) ↔ q a ∉ Dm l (q i) (B.byLabel ℓ) := by
  obtain ⟨h1, h2, h3⟩ := S.cut_off ha
  rw [det_iff S.cut h1 h3]
  refine not_congr ⟨fun h => ?_, ?_⟩
  · obtain ⟨w, hw, e⟩ := S.cut.conf.2.surjOn h
    refine ⟨w, hw, OnePoint.coe_injective ?_⟩
    refine (S.at_ps hw).symm.trans (Eq.trans ?_ h2)
    rw [← e, exch_pt (N43_5Fin.ne_zero_of_H (N48_2Fin.Fc_mem S.cut hw))]; rfl
  · rintro ⟨w, hw, e⟩
    have e1 := S.at_ps hw
    rw [e, ← h2, exch_pt (N43_5Fin.ne_zero_of_H h1)] at e1
    have e2 := OnePoint.coe_injective (S.ext.1.2.2.1.injOn ⟨_, S.jc_mem hw, rfl⟩ ⟨_, inv_H h1, rfl⟩ e1)
    have e3 : N48_2Fin.Fc (B.byLabel ℓ) w = lb l (q i) (q a) := inv_injective (neg_injective e2)
    rw [← e3]; exact S.cut.conf.2.mapsTo hw

/-- **The picture of a detached component.** -/
theorem pk (ha : q a ∈ points (l.window (q i)) ∩ points (c.openSide (q m) .left)) (hd : q a ∉ Dm l (q i) (B.byLabel ℓ)) :
    ∃ θ l₀, l₀.chartAt 0 = l.chartAt (q i) ∧ l₀.window 0 = l.window (q i) ∧ Pk c' l₀ B b θ Q (q m) (q a) ℓ (lb l (q i) (q a)) := by
  obtain ⟨A, A', N, nA, nA', w1, w2⟩ := S.walls'
  have h1 := S.walls
  rw [w1, show N = (N + 1) - 1 by ring] at h1
  have h2 := left_of_right nA' nA h1
  rw [show -(N + 1) = -N - 1 by ring, ← w2] at h2
  obtain ⟨θ, hθ⟩ := past_disk S.sites S.geo' S.wide S.zero h2
  have ec : (dl l (1 - (N + 1))).chartAt 0 = l.chartAt (q i) := by rw [S.zero]; exact chartAt_dl _ _ _
  have ew : (dl l (1 - (N + 1))).window 0 = l.window (q i) := by rw [S.zero]; exact N48_1Fin.window_dl _ _ _
  obtain ⟨a1, a2, a3⟩ := S.cut_off ha
  refine ⟨θ, _, ec, ew, hθ, ?_, S.cho, fun t ht => ?_, S.lab, a1, by rw [ec]; exact S.atq, by rw [ec]; exact a2, (S.det_dom ha).2 hd⟩
  · have e1 := S.side
    have e2 := S.bk
    rw [S.zero] at e1 e2
    rw [e2, e1, N48_1Fin.rev_exchange]
    show (((dl l (1 - (N + 1))).traversalOf 0 (c'.side 0 .left).rev).rev).map exchange = _
    rw [N48_1Fin.traversal_dl]
  · obtain ⟨_, _, _, F, _, _⟩ := S.geo'.world
    exact F.once _ (mem_range_self m) t ht

theorem later (ha : q a ∈ points (c.openSide (q m) .left)) : c'.through (q m) < c'.through (q a) :=
  (S.geo'.prj_act (site S.sites a) m).2 (by rw [S.opn]; exact ha)

/-- **The component is a disk of the opposite contour.** -/
theorem win_eq (hl : l'.atWalls k (wls (L' m) (R' m)) .right) (ha : q a ∈ points (l'.window (q m))) :
    points (l'.window (q m)) = rm c' (q a) (c'.through (q m)) := by
  obtain ⟨x, hx, e⟩ := S.geo'.prj_comp m hl
  rw [e] at ha ⊢
  rw [connectedComponentIn_eq ha, right_eq S.geo' S.sites m]; rfl

/-- The chart of the detached component. -/
abbrev Tm (l l' : Lens) (z z' : ℂ) : SphereMap := Tc (l.chartAt z ∘ exchange) (l'.chartAt z')

/-- **The chart of a detached component and the block of the curve.** -/
theorem block (hl : l'.atWalls k (wls (L' m) (R' m)) .right) (ha' : q a ∈ points (l'.window (q m)))
    (ha : q a ∈ points (l.window (q i)) ∩ points (c.openSide (q m) .left)) (hd : q a ∉ Dm l (q i) (B.byLabel ℓ))
    (hs : ∀ s s' : I, s < s' → ∃ r, s < r ∧ r < s' ∧ (l'.traversalOf (q m) (c'.side (q m) .right)).run r ∈ half) :
    points (l'.window (q m)) ⊆ points (l.window (q i)) ∧
    ChordChart (Tm l l' (q i) (q m)) ((B.byLabel ℓ).offCell (lb l (q i) (q a))) (B.inBlock ((B.byLabel ℓ).offCell (lb l (q i) (q a)))).start
      (B.inBlock ((B.byLabel ℓ).offCell (lb l (q i) (q a)))).finish ∧
    B.inBlock ((B.byLabel ℓ).offCell (lb l (q i) (q a))) = (l'.traversalOf (q m) (c'.side (q m) .right)).map (Tm l l' (q i) (q m)) ∧
    (∀ p ∈ half, value (l.chartAt (q i) (exchange p)) ∈ points (l'.window (q m)) ↔ p ∈ (B.byLabel ℓ).offCell (lb l (q i) (q a))) ∧
    DifferentiableOn ℂ (localCoord (Tm l l' (q i) (q m))) H ∧ InjOn (localCoord (Tm l l' (q i) (q m))) H ∧
    MapsTo (localCoord (Tm l l' (q i) (q m))) H H ∧
    ∀ w ∈ H, prj l (q i) (-(localCoord (Tm l l' (q i) (q m)) w)⁻¹) = prj l' (q m) w := by
  obtain ⟨θ, l₀, ec, ew, P⟩ := S.pk ha hd
  have hw := S.win_eq hl ha'
  have hg := (disk_data S.geo' hl).1
  obtain ⟨σ, K⟩ := link S.geo' hl
  have hb := P.blk
  have hsub : points (l'.window (q m)) ⊆ points (l.window (q i)) := by rw [hw, ← ew]; exact P.sub
  have hU : (B.byLabel ℓ).offCell (lb l (q i) (q a)) ⊆ half := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hUD : ∀ p ∈ half, value ((l.chartAt (q i) ∘ exchange) p) ∈ points (l'.window (q m)) ↔ p ∈ (B.byLabel ℓ).offCell (lb l (q i) (q a)) :=
    fun p hp => by rw [hw, ← P.iff hp, ec]; rfl
  have hUr : IsRegion ((B.byLabel ℓ).offCell (lb l (q i) (q a))) := by
    have h1 : IsOpen (half \ (B.byLabel ℓ).trace) := N1_2.isRegion_half.1.sdiff (N19_2.isCompact_trace _).isClosed
    exact ⟨h1.connectedComponentIn, isConnected_connectedComponentIn_iff.2 P.det.1⟩
  rw [ec, ew] at hb
  have hx := tc_ext (F := l.chartAt (q i)) S.ext hb hg hsub hU hUr hUD
  obtain ⟨d1, d2, d3⟩ := tc_crd (F := l.chartAt (q i)) S.ext hb hg hsub
  have hlast : ∀ t, c'.η t ∈ points (l'.window (q m)) → t ≤ c'.through 0 := fun t ht => by
    have h1 := hsub ht
    have h2 : c'.η t ∈ points (c.openSide (q i) .right) := by
      obtain ⟨x, -, e⟩ := S.geo.prj_comp i S.walls
      rw [e] at h1
      exact connectedComponentIn_subset _ _ h1
    rw [← S.opn', N48_2Fin.left_eq S.geo' S.sites i, S.zero] at h2
    by_contra hn
    exact h2 ⟨t, (not_le.1 hn).le, rfl⟩
  have hfirst : ∀ t, c'.η t ∈ points (l'.window (q m)) → c'.through (q m) ≤ t := fun t ht => by
    rw [hw] at ht
    by_contra hn
    exact connectedComponentIn_subset _ _ ht ⟨t, (not_le.1 hn).le, rfl⟩
  obtain ⟨t, t1, t2, t3, t4, t5⟩ := tc_times hb hg hsub hU hUD K hlast hfirst
  have hT := (tc_basic hb hg hsub).1
  obtain ⟨e1, -, -⟩ := tc_block hT K.trace.subset t1 t2 t3 t4 t5 hs
  refine ⟨hsub, ⟨hx, ?_, ?_⟩, e1, hUD, d1, d2, fun w hw => (d3 w hw).1, fun w hw => ?_⟩
  · rw [e1, N6_4Fin.start_map_on K.trace.subset hT, K.start]
  · rw [e1, N6_4Fin.finish_map_on K.trace.subset hT, K.finish]
  · have h3 := (d3 w hw).2.2
    rwa [prj_eq S.walls.1.1 (inv_H (d3 w hw).1), prj_eq hl.1.1 hw] at h3

end Swc
end IGBlueprint.Lib.N48_3Fin
