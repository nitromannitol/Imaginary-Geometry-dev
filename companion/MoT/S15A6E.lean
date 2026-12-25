import MoT.S15A6D
import MoT.AncBTest2
import MoT.S06O2R
import MoT.Anc6EDef
import MoT.S08BD
import MoT.S13C0

/-!
# 15.A62, part E: the contact chain is the list of the excursions in reverse order

`contact_chain`: for every chord `a`, contact time `T > 0` and field `g`, the chain `contactChain γ x η[0,T] g`, `x = η(T)`, lists the excursions
of the path before `T` in reverse order, each with its field in a strip chart as in Corollary 8.2.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal

namespace MoT.S15A6

open MoT.Anc MoT.Sk15 MoT.Anc8 MoT.S08A MoT.S08G

variable {a : Stage} {T : ℝ≥0} {p : Piece} {k : ArcGap a T} {γ : ℝ}

/-- The strip chart of the excursion which the piece `p` gives. -/
def stripChart (x : ℝ) (p : Piece) (z : ℂ) : ℂ := fromContact x (localCoord p.F (Complex.exp z))

theorem conf_exp' : Conf Complex.exp quantumStrip hWin := S06O2.conf_exp

theorem conf_log' : Conf Complex.log hWin quantumStrip where
  diff z hz := (Complex.differentiableAt_log (Or.inr (ne_of_gt hz))).differentiableWithinAt
  inj z hz w hw e := by
    have h0 : ∀ z ∈ points hWin, z ≠ 0 := fun z hz e => by
      have h1 : 0 < z.im := hz
      simp [e] at h1
    rw [← Complex.exp_log (h0 z hz), ← Complex.exp_log (h0 w hw), e]
  maps z hz := log_mem_S hz

theorem piece_fin (_h : Chord a) (_h0 : 0 < T) (_hT : T ∈ zeros a) (hp : IsPiece half (armWalls a T) p) :
    (∀ z ∈ H, p.F (pt z) = pt (localCoord p.F z)) ∧ Conf (localCoord p.F) hWin hWin ∧ BijOn (localCoord p.F) H (pt ⁻¹' p.U) := by
  have hsub : p.U ⊆ half := by
    obtain ⟨z, -, e⟩ := piece_comp hp
    rw [e]; exact fun w hw => (connectedComponentIn_subset _ _ hw).1
  have hpole : pole ∉ p.U := fun hm => by
    obtain ⟨z, -, e⟩ := hsub hm
    exact OnePoint.coe_ne_infty z e
  obtain ⟨h1, h2, h3⟩ := S13C0.chart_fin (hp.2 .left).1 hpole
  exact ⟨h1, ⟨h2, h3.injOn, fun z hz => S13C0.pt_mem.1 (hsub (h3.mapsTo hz))⟩, h3⟩

theorem strip_conf (h : Chord a) (h0 : 0 < T) (hT : T ∈ zeros a) (hp : IsPiece half (armWalls a T) p) :
    Conf (stripChart (a.η T).re p) quantumStrip hWin where
  diff := ((conf_from (tip_pos h h0 hT)).diff.comp (piece_fin h h0 hT hp).2.1.diff (piece_fin h h0 hT hp).2.1.maps).comp conf_exp'.diff conf_exp'.maps
  inj := ((conf_from (tip_pos h h0 hT)).inj.comp (piece_fin h h0 hT hp).2.1.inj (piece_fin h h0 hT hp).2.1.maps).comp conf_exp'.inj conf_exp'.maps
  maps := ((conf_from (tip_pos h h0 hT)).maps.comp (piece_fin h h0 hT hp).2.1.maps).comp conf_exp'.maps

/-- The chart, seen after `J_x`. -/
theorem turn_strip (h : Chord a) (h0 : 0 < T) (hT : T ∈ zeros a) (hp : IsPiece half (armWalls a T) p) {z : ℂ} (hz : z ∈ S) :
    turn (a.η T).re (pt (stripChart (a.η T).re p z)) = p.F (pt (Complex.exp z)) := by
  obtain ⟨h1, h2, -⟩ := piece_fin h h0 hT hp
  have h3 : 0 < (localCoord p.F (Complex.exp z)).im := h2.maps (conf_exp'.maps hz)
  refine (turn_from (tip_pos h h0 hT) fun e => ?_).trans (h1 _ (conf_exp'.maps hz)).symm
  rw [e] at h3; simp at h3

theorem strip_bij (h : Chord a) (h0 : 0 < T) (hT : T ∈ zeros a) (hp : IsPiece half (armWalls a T) p) (hk : Match p k) :
    BijOn (stripChart (a.η T).re p) S k.inside := by
  have hx := tip_pos h h0 hT
  obtain ⟨h1, h2, h3⟩ := piece_fin h h0 hT hp
  refine ⟨fun z hz => ?_, (strip_conf h h0 hT hp).inj, fun w hw => ?_⟩
  · have h4 : p.F (pt (Complex.exp z)) ∈ p.U := by
      rw [h1 _ (conf_exp'.maps hz)]; exact h3.mapsTo (conf_exp'.maps hz)
    rw [← turn_strip h h0 hT hp hz, hk.dom, (turn_bij hx).1.mem_set_image, pt_inj.mem_set_image] at h4
    exact h4
  · have h4 : turn (a.η T).re (pt w) ∈ p.U := hk.dom ▸ mem_image_of_mem _ (mem_image_of_mem _ hw)
    have hw0 : w ≠ 0 := fun e => by
      have h5 : 0 < w.im := inside_sub h k hw
      simp [e] at h5
    rw [turn_pt hx hw0] at h4
    obtain ⟨ζ, hζ, e⟩ := h3.surjOn (show 1 - ((a.η T).re : ℂ) / w ∈ pt ⁻¹' p.U from h4)
    have hζ' : 0 < ζ.im := hζ
    refine ⟨Complex.log ζ, log_mem_S hζ', ?_⟩
    unfold stripChart
    rw [Complex.exp_log (fun e => by simp [e] at hζ'), e, from_turn hx]

theorem strip_lim (h : Chord a) (h0 : 0 < T) (hT : T ∈ zeros a) (hp : IsPiece half (armWalls a T) p) {l : Filter ℂ} (hl : S ∈ l) {e : Sph}
    (he : e ∈ closure half) (hle : Tendsto (fun z => pt (Complex.exp z)) l (𝓝 e)) {r : ℝ} (hr : p.F e = turn (a.η T).re (pt r)) :
    Tendsto (stripChart (a.η T).re p) l (𝓝 (r : ℂ)) := by
  have hx := tip_pos h h0 hT
  have h1 : Tendsto (fun z => p.F (pt (Complex.exp z))) l (𝓝 (p.F e)) :=
    ((hp.2 .left).1.1.2 e he).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hle, mem_of_superset hl fun z hz => subset_closure ⟨_, conf_exp'.maps hz, rfl⟩⟩)
  rw [hr] at h1
  have h2 := ((turnH hx).symm.continuous.tendsto _).comp h1
  rw [show turn (a.η T).re (pt r) = turnH hx (pt r) from rfl, (turnH hx).symm_apply_apply] at h2
  have h3 : Tendsto (fun z => pt (stripChart (a.η T).re p z)) l (𝓝 (pt r)) := by
    refine h2.congr' (mem_of_superset hl fun z hz => ?_)
    show (turnH hx).symm (p.F (pt (Complex.exp z))) = _
    rw [← turn_strip h h0 hT hp hz]
    exact (turnH hx).symm_apply_apply _
  exact (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 h3

theorem strip_arc (h : Chord a) (h0 : 0 < T) (hT : T ∈ zeros a) (hp : IsPiece half (armWalls a T) p) (hk : Match p k) :
    ∃ x y, ArcChart k (stripChart (a.η T).re p) x y := by
  refine S08B.chart_of_map h k (strip_conf h h0 hT hp).diff (strip_bij h h0 hT hp hk) ?_ ?_
  · refine strip_lim h h0 hT hp mem_endNeg (N9_8.realPt_mem_closure_half 0) ?_ hk.zero
    exact (OnePoint.continuous_coe.tendsto _).comp (by simpa using exp_neg_tendsto)
  · refine strip_lim h h0 hT hp mem_endPos N1_1.pole_mem_closure_half ?_ hk.top
    refine tendsto_comap_iff.1 (?_ : Tendsto Complex.exp endPos (comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (OnePoint.infty))))
    rw [OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.1 exp_pos_tendsto

/-- The field of the piece is the field of the excursion in the strip chart. -/
theorem piece_field (h : Chord a) (h0 : 0 < T) (hT : T ∈ zeros a) (hp : IsPiece half (armWalls a T) p) (g : HField) :
    chg γ hWin (localCoord p.F) (chg γ hWin (fromContact (a.η T).re) g) = chartField γ g (stripChart (a.η T).re p) := by
  have h1 := (piece_fin h h0 hT hp).2.1
  rw [chg_comp γ (conf_from (tip_pos h h0 hT)) h1, chartField, Anc6.ofStrip, chg_comp γ (strip_conf h h0 hT hp) conf_log']
  refine S13C0.chg_congr g fun z hz => ?_
  have h2 : 0 < z.im := hz
  show _ = fromContact _ (localCoord p.F (Complex.exp (Complex.log z)))
  rw [Complex.exp_log fun e => by simp [e] at h2]
  rfl

theorem chartField_shift {F : ℂ → ℂ} (hF : Conf F quantumStrip hWin) (g : HField) (c : ℝ) :
    chartField γ (shift g c) F = shift (chartField γ g F) c := by
  unfold chartField Anc6.ofStrip
  rw [chg_shift hF, chg_shift conf_log']

/-- **The contact chain lists the excursions in reverse order.** -/
theorem contact_chain (h : Chord a) (h0 : 0 < T) (hT : T ∈ zeros a) (g : HField) :
    ∃ (F : ArcGap a T → ℂ → ℂ) (x y : ArcGap a T → ℝ → ℝ), (∀ k, ArcChart k (F k) (x k) (y k)) ∧
      ∃ C, Anc6.Lists ArcGap.before (fun k => Bead.of γ (chartField γ g (F k))) C ∧
        contactChain γ (a.η T).re (a.segment T) g = Chain.mk C := by
  have hc := arm_good h h0 hT
  obtain ⟨⟨d, hd⟩, hsec⟩ := S13C0.sector_chain (γ := γ) (S13C0.labelled_single
      (chg γ hWin (fromContact (a.η T).re) g, fun _ : Fin 1 => armOf (a.η T).re (a.segment T))) 0 fun j l g' c e => by
    obtain ⟨-, e'⟩ := S13C0.single_eq e
    obtain ⟨-, rfl⟩ := Prod.mk.inj e'
    exact S13C0.goodWalls_chord (c := fun _ => armOf (a.η T).re (a.segment T)) hc.1 (fun s => S12G.order_contacts hc s) 0
  have hidx : ∀ m : {m // (d.out m).isSome}, d.idx m = 0 ∧ IsPiece half (armWalls a T) (d.piece m) ∧
      ((d.out m).get m.2).2 = chartField γ g (stripChart (a.η T).re (d.piece m)) := fun m => by
    obtain ⟨⟨l, g'⟩, hg⟩ := Option.isSome_iff_exists.1 m.2
    obtain ⟨l', g'', c, e1, e2, e3⟩ := hd.1 _ _ _ hg
    obtain ⟨e4, e5⟩ := S13C0.single_eq e1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e5
    refine ⟨e4, e2, ?_⟩
    rw [← piece_field h h0 hT e2, ← e3]
    simp [hg]
  have hm := fun m : {m // (d.out m).isSome} => piece_gap h h0 hT (hidx m).2.1
  choose e he using hm
  have hei : Function.Injective e := fun m m' h' => by
    refine Subtype.ext (hd.2.1 _ _ m.2 m'.2 ((hidx m).1.trans (hidx m').1.symm) ?_)
    rw [(he m).dom, (he m').dom, h']
  have hes : Function.Surjective e := fun k => by
    obtain ⟨p, hp, hU⟩ := gap_piece h h0 hT k
    obtain ⟨m, h1, -, h3⟩ := hd.2.2.1 0 0 (chg γ hWin (fromContact (a.η T).re) g) (fun _ => armOf (a.η T).re (a.segment T))
      (by simp [RawChain.single]) p hp
    obtain ⟨k', hk'⟩ := piece_gap h h0 hT hp
    refine ⟨⟨m, h1⟩, ?_⟩
    have e1 := match_unique h h0 hT (he ⟨m, h1⟩) hk' h3
    rw [e1]
    have e2 := hk'.dom.symm.trans hU
    rw [(turn_bij (tip_pos h h0 hT)).1.image_injective.eq_iff, pt_inj.image_injective.eq_iff] at e2
    exact inside_inj h e2
  let E := Equiv.ofBijective e ⟨hei, hes⟩
  have hch := fun k : ArcGap a T => strip_arc h h0 hT (hidx (E.symm k)).2.1 (he (E.symm k))
  have hEe : ∀ k, e (E.symm k) = k := fun k => E.apply_symm_apply k
  have hch' : ∀ k : ArcGap a T, ∃ x y, ArcChart k (stripChart (a.η T).re (d.piece (E.symm k))) x y := fun k => by
    have := hch k
    rw [hEe] at this
    exact this
  choose x y hxy using hch'
  refine ⟨_, x, y, hxy, d.out.map (Bead.of γ), ?_, ?_⟩
  · have hs : ∀ m, (d.out.map (Bead.of γ) m).isSome ↔ (d.out m).isSome := fun m => by simp [RawChain.map]
    have hv : ∀ (m : ℕ) (h1 : (d.out.map (Bead.of γ) m).isSome) (h2 : (d.out m).isSome),
        (d.out.map (Bead.of γ) m).get h1 = (((d.out m).get h2).1, Bead.of γ ((d.out m).get h2).2) := fun m h1 h2 => by
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h2
      simp [RawChain.map, hq]
    refine ⟨(Equiv.subtypeEquivRight hs).trans E, fun n => ?_, fun n m => ?_⟩
    · have hn := (hs n.1).1 n.2
      rw [hv n.1 n.2 hn]
      show Bead.of γ _ = Bead.of γ (chartField γ g (stripChart (a.η T).re (d.piece (E.symm (E ⟨n.1, hn⟩)))))
      rw [E.symm_apply_apply, (hidx ⟨n.1, hn⟩).2.2]
    · have hn := (hs n.1).1 n.2
      have hm := (hs m.1).1 m.2
      rw [hv n.1 n.2 hn, hv m.1 m.2 hm]
      show ((d.out n.1).get hn).1 < ((d.out m.1).get hm).1 ↔ ArcGap.before (e ⟨n.1, hn⟩) (e ⟨m.1, hm⟩)
      rw [← lab_eq hn, ← lab_eq hm, hd.2.2.2 _ _ hn hm, (hidx ⟨n.1, hn⟩).1, (hidx ⟨m.1, hm⟩).1,
        ← piece_order h h0 hT (hidx ⟨n.1, hn⟩).2.1 (hidx ⟨m.1, hm⟩).2.1 (he _) (he _)]
      simp
  · exact hsec d hd

end MoT.S15A6
