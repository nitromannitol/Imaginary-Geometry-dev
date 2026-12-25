import IGBlueprint.Lib.N14_2Slit
import MoT.S12E1B
import MoT.S13C0

/-!
# 12-E1, part E: the same chains give lists of pieces with the same fields, in the same order
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0

namespace MoT.S12E1

variable {γ : ℝ} {R R' : Measure ℂ → HField} {x y : Weld} {s : Side} {p q : Piece}

/-- The piece in the chart `F (a z)`. -/
def dil (a : ℝ) (p : Piece) : Piece := { p with F := p.F ∘ dilation a, u := fun s r => p.u s (a * r) }

theorem dil_real (a r : ℝ) : dilation a (realPt r) = realPt (a * r) := by
  show pt ((a : ℂ) * (r : ℂ)) = pt ((a * r : ℝ) : ℂ)
  rw [Complex.ofReal_mul]

theorem chart_dil {a : ℝ} (ha : 0 < a) {F : SphereMap} {U : Region} {v w : Sph} (h : ChordChart F U v w) :
    ChordChart (F ∘ dilation a) U v w := by
  obtain ⟨⟨⟨h1, h2, hb, hc, hd⟩, hcl⟩, e0, e1⟩ := h
  have hU : dilation a '' half = half := Lib.PocketExist.image_dil_half ha
  have hB : BijOn (dilation a) half half := by
    have := (Lib.N14_2.dilationHomeo ha).injective.injOn (s := half) |>.bijOn_image
    rwa [show (Lib.N14_2.dilationHomeo ha) '' half = half from hU] at this
  have hcont : Continuous (dilation a) := (Lib.N14_2.dilationHomeo ha).continuous
  have hM : MapsTo (dilation a) (closure half) (closure half) := hB.mapsTo.closure hcont
  refine ⟨⟨⟨h1, h2, hb.comp hB, hc.comp hcont.continuousOn hB.mapsTo, fun z hz hne => ?_⟩,
    hcl.comp hcont.continuousOn hM⟩, ?_, ?_⟩
  · have h3 : DifferentiableAt ℂ (localCoord F) ((a : ℂ) * z) := hd _ (hB.mapsTo hz) hne
    exact h3.comp z (differentiableAt_id.const_mul (a : ℂ))
  · rw [← e0]; show F (pt ((a : ℂ) * 0)) = _; rw [mul_zero]
  · exact e1

theorem piece_dil {a : ℝ} (ha : 0 < a) (hp : PieceOf x s p) : PieceOf x s (dil a p) := by
  refine ⟨hp.1, fun t => ⟨chart_dil ha (hp.2 t).1, ?_⟩⟩
  obtain ⟨h0, h1, h2, hc, hm, hi, hf⟩ := (hp.2 t).2
  have hmul : MapsTo (fun r : ℝ => a * r) (Ioi 0) (Ioi 0) := fun r hr => mul_pos ha hr
  refine ⟨h0, h1, h2, hc.comp (by fun_prop) hmul, fun r hr r' hr' h => hm (hmul hr) (hmul hr')
    (mul_lt_mul_of_pos_left h ha), ?_, fun r hr => ?_⟩
  · show (fun r => p.u t (a * r)) '' Ioi 0 = Ioo (p.a t) (p.b t)
    rw [← hi]
    refine Subset.antisymm (by rintro _ ⟨r, hr, rfl⟩; exact ⟨_, hmul hr, rfl⟩) ?_
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨a⁻¹ * r, mul_pos (inv_pos.2 ha) hr, ?_⟩
    show p.u t (a * (a⁻¹ * r)) = _
    rw [mul_inv_cancel_left₀ ha.ne']
  · show p.F (dilation a (realPt (t.sign * r))) = _
    rw [dil_real, show a * (t.sign * r) = t.sign * (a * r) by ring]
    exact hf _ (hmul hr)

theorem half_sub : half ⊆ onSphere hWin := Subset.rfl

/-- The field of a piece in the dilated chart. -/
theorem field_dil {a : ℝ} (ha : 0 < a) (hp : PieceOf x s p) (h : HField) :
    chg γ hWin (localCoord (dil a p).F) h = chg γ hWin (mulChart a) (chg γ hWin (localCoord p.F) h) := by
  have hsub : p.U ⊆ half := by
    obtain ⟨z, -, e⟩ := hp.1
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hU : pole ∉ p.U := fun hx => by
    obtain ⟨z, -, e⟩ := hsub hx
    exact OnePoint.coe_ne_infty z e
  obtain ⟨-, d1, b1⟩ := chart_fin (hp.2 .left).1 hU
  have hc : Conf (localCoord p.F) hWin hWin := ⟨d1, b1.injOn, fun z hz => by
    obtain ⟨w, hw, e⟩ := hsub (b1.mapsTo hz)
    exact OnePoint.coe_injective e ▸ hw⟩
  rw [chg_comp γ hc (conf_mul_half ha)]
  rfl

/-- The order of the pieces on the ray and on the chord is the same. -/
theorem piece_order (hx : Weldable γ R x) (hp : PieceOf x s p) (hq : PieceOf x s q) (t : Side) :
    p.a t < q.a t ↔ p.a s.opp < q.a s.opp := by
  have hm : ∀ {p : Piece} {t : Side}, PieceOf x s p → p.a t ∈ Icc (0 : ℝ) 1 := fun h =>
    ⟨(mem_times h).1, (mem_times h).2.1.le.trans (mem_times h).2.2⟩
  have h := contact_lt hx (hm hp) (hm hq) (hm hp) (hm hq) (piece_marks hp).1 (piece_marks hq).1
  rcases eq_or_ne t s with rfl | hne
  · exact h.symm
  · have : t = s.opp := by cases s <;> cases t <;> simp_all [Side.opp]
    rw [this]

/-- **The same chains: lists of the pieces with the same fields and the same order.** -/
theorem match_lists (hx : Weldable γ R x) (hy : Weldable γ R' y) (h : x.sides γ = y.sides γ) (s : Side) :
    ∃ (J : Set ℕ) (p q : ℕ → Piece),
      (∀ m ∈ J, PieceOf x s (p m) ∧ PieceOf y s (q m) ∧
        chg γ hWin (localCoord (p m).F) x.h = chg γ hWin (localCoord (q m).F) y.h) ∧
      (∀ p', PieceOf x s p' → ∃ m ∈ J, (p m).U = p'.U) ∧ (∀ q', PieceOf y s q' → ∃ m ∈ J, (q m).U = q'.U) ∧
      InjOn (fun m => (p m).U) J ∧ InjOn (fun m => (q m).U) J ∧
      ∀ m ∈ J, ∀ m' ∈ J, (p m).a s.opp < (p m').a s.opp ↔ (q m).a s.opp < (q m').a s.opp := by
  -- what a list of one side says
  have info : ∀ {R : Measure ℂ → HField} {x : Weld}, Weldable γ R x → ∀ {d : CutData},
      d.Of γ half (walls (sideOf s)) x.raw →
      (∀ m l g, d.out m = some (l, g) → d.idx m = 0 ∧ PieceOf x s (d.piece m) ∧
        g = chg γ hWin (localCoord (d.piece m).F) x.h) ∧
      (∀ p', PieceOf x s p' → ∃ m, (d.out m).isSome ∧ (d.piece m).U = p'.U) := by
    intro R x hx d hd
    refine ⟨fun m l g hm => ?_, fun p' hp' => ?_⟩
    · obtain ⟨l', h', c, h1, h2, h3⟩ := hd.1 _ _ _ hm
      obtain ⟨i0, e⟩ := single_eq h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨i0, h2, h3⟩
    · obtain ⟨m, hm, -, e⟩ := hd.2.2.1 0 0 x.h (fun _ => x.c) rfl p' hp'
      exact ⟨m, hm, e⟩
  obtain ⟨⟨d, hd⟩, hd1, -⟩ := weld_chain hx
  obtain ⟨⟨d', hd'⟩, hd1', -⟩ := weld_chain hy
  have hch : plainBeads γ (d s).out = plainBeads γ (d' s).out := by
    have := (hd1 d hd).symm.trans (h.trans (hd1' d' hd'))
    cases s
    exacts [congrArg Prod.fst this, congrArg Prod.snd this]
  obtain ⟨i1, i2⟩ := info hx (hd s)
  obtain ⟨i1', i2'⟩ := info hy (hd' s)
  have hs : ∀ (r : RawChain HField) (m : ℕ), (r.map (Bead.of γ) m).isSome ↔ (r m).isSome := fun r m => by
    simp [RawChain.map]
  have hv : ∀ (r : RawChain HField) (m : ℕ) (hm : (r.map (Bead.of γ) m).isSome), ∃ l g, r m = some (l, g) ∧
      (r.map (Bead.of γ) m).get hm = (l, Bead.of γ g) ∧ lab r m = l := fun r m hm => by
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 ((hs r m).1 hm)
    exact ⟨l, g, hg, by simp [RawChain.map, hg], by simp [lab, hg]⟩
  obtain ⟨e, he1, he2⟩ := Quotient.exact hch
  -- the dilation between the charts of two corresponding pieces
  have hdil : ∀ m : {m // ((d s).out.map (Bead.of γ) m).isSome}, ∃ a : ℝ, 0 < a ∧ PieceOf x s ((d s).piece m) ∧
      PieceOf y s ((d' s).piece (e m)) ∧ chg γ hWin (localCoord ((d' s).piece (e m)).F) y.h =
        chg γ hWin (mulChart a) (chg γ hWin (localCoord ((d s).piece m).F) x.h) := by
    intro m
    obtain ⟨l, g, hg, h1, -⟩ := hv _ m.1 m.2
    obtain ⟨l', g', hg', h1', -⟩ := hv _ (e m).1 (e m).2
    have h2 := he1 m
    rw [h1, h1'] at h2
    obtain ⟨a, ha, h3⟩ := (DBead.mk_eq_iff γ _ _).1 h2
    obtain ⟨-, h4, rfl⟩ := i1 _ _ _ hg
    obtain ⟨-, h4', rfl⟩ := i1' _ _ _ hg'
    exact ⟨a, ha, h4, h4', congrArg Prod.fst h3⟩
  choose a ha hp hq hf using hdil
  have ord : ∀ {R : Measure ℂ → HField} {x : Weld}, Weldable γ R x → ∀ {d : CutData},
      d.Of γ half (walls (sideOf s)) x.raw → ∀ m m', (d.out m).isSome → (d.out m').isSome →
      (lab d.out m < lab d.out m' ↔ (d.piece m).a s.opp < (d.piece m').a s.opp) := by
    intro R x hx d hd m m' hm hm'
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨⟨l', g'⟩, hg'⟩ := Option.isSome_iff_exists.1 hm'
    obtain ⟨z, h1, -⟩ := (info hx hd).1 _ _ _ hg
    obtain ⟨z', h1', -⟩ := (info hx hd).1 _ _ _ hg'
    rw [hd.2.2.2 m m' hm hm', z, z', ← piece_order hx h1 h1' .left]
    simp
  let J : Set ℕ := {m | ((d s).out.map (Bead.of γ) m).isSome}
  let P : ℕ → Piece := fun m => if hm : m ∈ J then dil (a ⟨m, hm⟩) ((d s).piece m) else default
  let Q : ℕ → Piece := fun m => if hm : m ∈ J then (d' s).piece (e ⟨m, hm⟩) else default
  have hP : ∀ m (hm : m ∈ J), P m = dil (a ⟨m, hm⟩) ((d s).piece m) := fun m hm => dite_eq_left hm
  have hQ : ∀ m (hm : m ∈ J), Q m = (d' s).piece (e ⟨m, hm⟩) := fun m hm => dite_eq_left hm
  refine ⟨J, P, Q, fun m hm => ?_, fun p' hp' => ?_, fun q' hq' => ?_, fun m hm m' hm' hU => ?_,
    fun m hm m' hm' hU => ?_, fun m hm m' hm' => ?_⟩
  · rw [hP m hm, hQ m hm]
    exact ⟨piece_dil (ha _) (hp ⟨m, hm⟩), hq _, (field_dil (ha _) (hp ⟨m, hm⟩) x.h).trans (hf ⟨m, hm⟩).symm⟩
  · obtain ⟨m, hm, hU⟩ := i2 p' hp'
    have hm' : m ∈ J := (hs _ m).2 hm
    exact ⟨m, hm', by rw [hP m hm']; exact hU⟩
  · obtain ⟨n, hn, hU⟩ := i2' q' hq'
    have hn' := (hs _ n).2 hn
    refine ⟨(e.symm ⟨n, hn'⟩).1, (e.symm ⟨n, hn'⟩).2, ?_⟩
    rw [hQ _ (e.symm ⟨n, hn'⟩).2]
    simpa using hU
  · have hU' : ((d s).piece m).U = ((d s).piece m').U := by
      have h1 : (P m).U = (P m').U := hU
      rw [hP m hm, hP m' hm'] at h1; exact h1
    have hz : ∀ m ∈ J, (d s).idx m = 0 := fun m hm => by
      obtain ⟨l, g, hg, -⟩ := hv _ m hm
      exact (i1 _ _ _ hg).1
    exact (hd s).2.1 m m' ((hs _ m).1 hm) ((hs _ m').1 hm') ((hz m hm).trans (hz m' hm').symm) hU'
  · have hU' : ((d' s).piece (e ⟨m, hm⟩)).U = ((d' s).piece (e ⟨m', hm'⟩)).U := by
      have h1 : (Q m).U = (Q m').U := hU
      rw [hQ m hm, hQ m' hm'] at h1; exact h1
    have hz : ∀ n, (((d' s).out.map (Bead.of γ)) n).isSome → (d' s).idx n = 0 := fun n hn => by
      obtain ⟨l, g, hg, -⟩ := hv _ n hn
      exact (i1' _ _ _ hg).1
    have h2 := (hd' s).2.1 _ _ ((hs _ _).1 (e ⟨m, hm⟩).2) ((hs _ _).1 (e ⟨m', hm'⟩).2)
      ((hz _ (e ⟨m, hm⟩).2).trans (hz _ (e ⟨m', hm'⟩).2).symm) hU'
    exact congrArg Subtype.val (e.injective (Subtype.ext h2))
  · rw [hP m hm, hP m' hm', hQ m hm, hQ m' hm']
    show ((d s).piece m).a s.opp < ((d s).piece m').a s.opp ↔ _
    rw [← ord hx (hd s) m m' ((hs _ m).1 hm) ((hs _ m').1 hm'),
      ← ord hy (hd' s) _ _ ((hs _ _).1 (e ⟨m, hm⟩).2) ((hs _ _).1 (e ⟨m', hm'⟩).2)]
    have h2 := he2 ⟨m, hm⟩ ⟨m', hm'⟩
    obtain ⟨l1, g1, -, k1, j1⟩ := hv _ m hm
    obtain ⟨l2, g2, -, k2, j2⟩ := hv _ m' hm'
    obtain ⟨l3, g3, -, k3, j3⟩ := hv _ _ (e ⟨m, hm⟩).2
    obtain ⟨l4, g4, -, k4, j4⟩ := hv _ _ (e ⟨m', hm'⟩).2
    rw [k1, k2, k3, k4] at h2
    rw [j1, j2, j3, j4]; exact h2

end MoT.S12E1
