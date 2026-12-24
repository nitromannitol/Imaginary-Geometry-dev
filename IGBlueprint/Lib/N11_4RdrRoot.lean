import IGBlueprint.Lib.N11_4RdrArv
import IGBlueprint.Lib.N11_4RdrKer
import IGBlueprint.Lib.N11_4RdrPack
import IGBlueprint.Lib.N11_4Rdd2Rec
import IGBlueprint.Lib.N11_4Rdd2Five

/-! # Node 11.4: `ArrPart` from its parts

`arrPartS_of_steps`, `arrPart_of_steps`: the arrival of the redrawn chord from the arrival comparison (`ArrivalAt`), the room lemma and the five parts of
`N11_4RdrDefs`. The reference law is the law of the arrivals of the ALTERNATIVE chord, which is a function of the key (the shields and the path
near the top); its mass is at least `1/M` (`arrive`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdr
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_3Fin

theorem key_of {k : ℝ} {p : Profile} {J₀ J₁ : Junction} {D₀ D₁ : ℝ} {w : Walks} {u m : Curve} (h : Fine k p J₀ J₁ D₀ D₁ w u m) :
    (chd k p J₀ J₁ D₀ D₁ w u m).key J₁ .redraw = keyOf J₁ D₁ w m := Prod.ext rfl h.slit

/-- The key of a point, for the walks of the test. -/
theorem keyB_rec {p : Profile} {L D : ℝ} {A : Scheme} (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) (C : Copy A) (hD : 40 * L < D)
    (J₁ : Junction) (D₁ : ℝ) {w : Walks} (hw : w ∈ C.wTest p L D) (m : Curve) :
    keyB J₁ D₁ (recEnds C p L D w, m) = keyOf J₁ D₁ w m := by
  show keyOf J₁ D₁ (restoreWalks (w.record (C.wCut p L D)) (w.ends (C.wCut p L D))) m = _
  rw [restore_walks hL hA C hD w hw]

/-- What is found for one copy at one height. -/
structure Found {A : Scheme} (Q : ArrData) (C : Copy A) (p : Profile) (k L D : ℝ) (J₀ J₁ : Junction) (D₀ D₁ M : ℝ) (ρ : ℕ → ℝ) : Prop where
  holds : N11_4Rdl.ArrHoldsOn (N11_4Rdl.liveS C p k L D) Q C p k L D J₀ J₁ D₀ D₁ M
  near : ∀ j : ℕ, p.clearEnds (D - 2*ρ j) → ArrNear Q C p L D J₀ D₀ (ρ j) (3 * (1/((j:ℝ)+1)))

theorem arrNear_anti {A : Scheme} {Q : ArrData} {C : Copy A} {p : Profile} {L D : ℝ} {J₀ : Junction} {D₀ R R' ε ε' : ℝ} (hR : R ≤ R')
    (hε : ε ≤ ε') (h : ArrNear Q C p L D J₀ D₀ R ε) : ArrNear Q C p L D J₀ D₀ R' ε' := by
  intro S S' b u m m' hx hy hm
  obtain ⟨h1, h2⟩ := h S S' b u m m' hx hy (matchEnds_anti hR hm)
  exact ⟨h1, h2.mono fun c hc => hc.trans hε⟩

theorem clear_anti {p : Profile} {a b : ℝ} (h : a ≤ b) (hc : p.clearEnds a) : p.clearEnds b :=
  ⟨hc.1.trans_le h, fun s i => (hc.2 s i).trans_le h⟩

/-- **The measure part of the assembly**: a kernel, an analytic good set with comparable laws, and relations which carry the key. -/
theorem found_of {A : Scheme} {C : Copy A} {p : Profile} {k L D : ℝ} {J₀ J₁ : Junction} {D₀ D₁ : ℝ}
    (hv : (box₀ J₀).box.valid) {κ : Kernel ((Rec × Curve) × Curve) Curve} [IsFiniteKernel κ] {G : Set ((Rec × Curve) × Curve)} (hG : Ana G)
    (hrec : MeasurableSet (recEnds C p L D '' C.wTest p L D))
    (full : ∀ w ∈ N11_4Rdl.liveS C p k L D, ∀ᵐ u ∂frLaw k p J₀ D₀ w, ∀ᵐ m ∂midLaw k p J₀ J₁ D₀ D₁ w u, ((recEnds C p L D w, u), m) ∈ G)
    {e : Kernel ChordData Curve} [IsFiniteKernel e] (he : ∀ d, e d univ ≤ 1) {alt : Key → ChordData} (ha : Measurable alt)
    {M₀ q M : ℝ} (hM₀ : 0 < M₀) (hM : M₀ ≤ M) (hq : 1/M ≤ q)
    (hkey : ∀ w ∈ C.wTest p L D, ∀ m, keyB J₁ D₁ (recEnds C p L D w, m) = keyOf J₁ D₁ w m)
    (law : ∀ w ∈ C.wTest p L D, ∀ u m, ((recEnds C p L D w, u), m) ∈ G →
      κ ((recEnds C p L D w, u), m) = arrLaw k p J₀ J₁ D₀ D₁ w u m ∧ q ≤ (e (alt (keyOf J₁ D₁ w m))).real univ ∧
        Near M₀ (arrLaw k p J₀ J₁ D₀ D₁ w u m) (e (alt (keyOf J₁ D₁ w m))))
    {ρ : ℕ → ℝ} (rel' : ∀ j : ℕ, p.clearEnds (D - 2*ρ j) → ∀ w ∈ C.wTest p L D, ∀ w' ∈ C.wTest p L D, ∀ u m m',
      ((recEnds C p L D w, u), m) ∈ G → ((recEnds C p L D w', u), m') ∈ G → (recEnds C p L D w).2 = (recEnds C p L D w').2 →
      C.matchEnds p L D (ρ j) ((recEnds C p L D w).1, glue J₀ D₀ ((box₀ J₀).box.crossing u, m))
        ((recEnds C p L D w').1, glue J₀ D₀ ((box₀ J₀).box.crossing u, m')) →
      keyOf J₁ D₁ w m = keyOf J₁ D₁ w' m' ∧
        Near (1/((j:ℝ)+1)) (arrLaw k p J₀ J₁ D₀ D₁ w u m) (arrLaw k p J₀ J₁ D₀ D₁ w' u m')) :
    ∃ Q : ArrData, Found Q C p k L D J₀ J₁ D₀ D₁ M ρ := by
  let key : (Rec × Curve) × Curve → Key := fun z => keyB J₁ D₁ (z.1.1, z.2)
  have mkey : Measurable key := (meas_keyB J₁ D₁).comp (measurable_fst.fst.prodMk measurable_snd)
  let G' : Set ((Rec × Curve) × Curve) := G ∩ (fun z => z.1.1) ⁻¹' (recEnds C p L D '' C.wTest p L D)
  have aG : Ana G' := hG.inter (measurable_fst.fst hrec).ana
  let r : ℕ → Set (((Rec × Curve) × Curve) × ((Rec × Curve) × Curve)) := fun j =>
    {x | p.clearEnds (D - 2*ρ j) ∧ x ∈ rel C p L D J₀ D₀ (ρ j)}
  have ar : ∀ j, Ana (r j) := fun j => by
    by_cases hc : p.clearEnds (D - 2*ρ j)
    · simpa [r, hc] using ana_rel C p L D hv D₀ (ρ j)
    · simpa [r, hc] using (MeasurableSet.empty (α := ((Rec × Curve) × Curve) × ((Rec × Curve) × Curve))).ana
  have both : ∀ j, ∀ x ∈ G', ∀ y ∈ G', (x, y) ∈ r j → key x = key y ∧ Near (1/((j:ℝ)+1)) (κ x) (κ y) := by
    rintro j ⟨⟨a, u⟩, m⟩ ⟨hx, w, hw, hwa⟩ ⟨⟨a', u'⟩, m'⟩ ⟨hy, w', hw', hwa'⟩ ⟨hc, ⟨h1, h2⟩, h3⟩
    obtain rfl : recEnds C p L D w = a := hwa
    obtain rfl : recEnds C p L D w' = a' := hwa'
    obtain rfl : u = u' := h2
    obtain ⟨b1, b2⟩ := rel' j hc w hw w' hw' u m m' hx hy h1 h3
    refine ⟨?_, ?_⟩
    · show keyB J₁ D₁ (_, m) = keyB J₁ D₁ (_, m')
      rw [hkey w hw, hkey w' hw', b1]
    · rw [(law w hw u m hx).1, (law w' hw' u m' hy).1]
      exact b2
  obtain ⟨g, T, mg, bg, mT, hGT, hlaw, hnear⟩ := pack mkey (e.comap alt ha) κ hM₀ aG (by
      rintro ⟨⟨a, u⟩, m⟩ ⟨hx, w, hw, hwa⟩
      obtain rfl : recEnds C p L D w = a := hwa
      obtain ⟨b1, -, b3⟩ := law w hw u m hx
      rw [b1]
      show Near M₀ _ (e (alt (keyB J₁ D₁ (_, m))))
      rw [hkey w hw]
      exact b3) ar (ε := fun j => 1/((j:ℝ)+1)) (fun j => by positivity) (fun j x hx y hy h => (both j x hx y hy h).1)
    fun j x hx y hy h => (both j x hx y hy h).2
  have mE : Measurable fun z : Rec × (Curve × Curve) => alt (keyB J₁ D₁ (z.1, z.2.2)) :=
    ha.comp ((meas_keyB J₁ D₁).comp (measurable_fst.prodMk measurable_snd.snd))
  refine ⟨⟨e.comap _ mE, g, T, inferInstance, mg, mT⟩, ⟨fun z => (bg z).trans hM, fun z => he _, fun w hw => ?_⟩, fun j hc => ?_⟩
  · filter_upwards [full w hw] with u hu
    filter_upwards [hu] with m hm
    obtain ⟨b1, b2, -⟩ := law w hw.1 u m hm
    have hz : ((recEnds C p L D w, u), m) ∈ G' := ⟨hm, w, hw.1, rfl⟩
    refine ⟨hGT hz, ?_, ?_⟩
    · show 1/M ≤ (e (alt (keyB J₁ D₁ (_, m)))).real univ
      rw [hkey w hw.1]
      exact hq.trans b2
    · rw [← b1]
      exact hlaw _ hz
  · intro S S' b u m m' hx hy hm
    obtain ⟨b1, b2⟩ := hnear j _ hx _ hy ⟨hc, ⟨rfl, rfl⟩, hm⟩
    exact ⟨congrArg (fun z => e (alt z)) b1, b2⟩

/-- **`ArrPartS` from the arrival comparison, the room lemma and the five open parts.** -/
theorem arrPartS_of_steps (hred : N11_4Arv.ArrivalAt .redraw) (hfree : N11_4Arv.ArrivalAt .free) (hroom : Rom.RoomStmt)
    (h1 : NearStep) (h2 : MatchStep) {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid)
    (h3 : OkStep k p) (h4 : GoodStep k p) (h5 : CarryStep k p) : N11_4Rdl.ArrPartS N11_4Gek.AdmUsedK k p := by
  have hr : ∀ s, -2 < wt k p s := fun s => by
    cases s
    exacts [Crl.redrawWeight_gt hk hp .left, Crl.redrawWeight_gt hk hp .right]
  filter_upwards [h3, h4, h5, recPart (Adm := N11_4Gek.AdmUsedK) (fun h => h.used.1.redraw) p, eventually_ge_atTop (64:ℝ)]
    with L h3 h4 h5 h6 hL A hA J₀ J₁ hB
  obtain ⟨d3, h3⟩ := h3 A hA J₀ J₁ hB
  obtain ⟨d4, h4⟩ := h4 A hA J₀ J₁ hB
  obtain ⟨d5, Rc, hRc, h5⟩ := h5 A hA J₀ J₁ hB
  obtain ⟨d6, h6⟩ := h6 A hA
  obtain ⟨N, B, δ, H, M₀, q, alt, place, W⟩ := arrive hred hfree hroom hk hp hL hA hB
  have hv : (box₀ J₀).box.valid := (box_valid hB.ends.ok₀ (κ := .free) trivial).1
  have hT := W.valid.2.2.1
  obtain ⟨e, fe, e1, e2⟩ := complete_kernel hk hT
  -- the depths
  choose R hR0 hR using fun j : ℕ => h1 k δ B H hk W.posδ W.posB W.posH N (wt k p) hr _ W.valid (1/((j:ℝ)+1)) (by positivity)
  choose R' hR'0 hR' using fun j : ℕ => h2 J₁ hB.ends.ok₁ hB.used₁ (wt k p) hr 1 (wB k p) N B δ H W.posB W.posδ W.posH (R j) (hR0 j)
  let ρ : ℕ → ℝ := fun j => R' j + Rc
  let M := max M₀ (1/q)
  have hM : 0 < M := W.posM.trans_le (le_max_left _ _)
  have hq : 1/M ≤ q := by
    rw [one_div]
    exact inv_le_of_inv_le₀ W.posq (by rw [← one_div]; exact le_max_right _ _)
  let Dm := max (max d3 d4) (max (max d5 d6) (40*L+1))
  have key : ∀ (C : Copy A) (D : ℝ), ∃ Q : ArrData, ∀ D₀ D₁, Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → Found Q C p k L D J₀ J₁ D₀ D₁ M ρ := by
    intro C D
    by_cases ht : Dm ≤ D ∧ ∃ D₀ D₁, Tied p L J₀ J₁ C D D₀ D₁
    swap
    · exact ⟨⟨0, 0, univ, inferInstance, measurable_const, MeasurableSet.univ⟩, fun D₀ D₁ hD h => (ht ⟨hD, D₀, D₁, h⟩).elim⟩
    obtain ⟨hD, D₀, D₁, ht⟩ := ht
    obtain ⟨⟨c3, c4⟩, ⟨c5, c6⟩, c7⟩ : (d3 ≤ D ∧ d4 ≤ D) ∧ (d5 ≤ D ∧ d6 ≤ D) ∧ 40*L+1 ≤ D := by
      simpa only [Dm, max_le_iff] using hD
    obtain ⟨κ, G, fκ, aG, full, hG⟩ := h4 C D D₀ D₁ c4 ht
    have fine : ∀ w ∈ C.wTest p L D, ∀ u m, ((recEnds C p L D w, u), m) ∈ G → Fine k p J₀ J₁ D₀ D₁ w u m :=
      fun w hw u m hm => h3 C D D₀ D₁ c3 ht w u m (hG w u m hm hw).1
    have hval : ∀ e, (A e).valid p e L := hA.used.1.redraw.1
    obtain ⟨Q, hQ⟩ := found_of (k := k) (M := M) (q := q) hv aG (h6 C ht.compat D c6 ht.clear) full e1 W.meas W.posM (le_max_left _ _) hq
      (fun w hw m => keyB_rec (by linarith) hval C (by linarith) J₁ D₁ hw m) (fun w hw u m hm => by
        have F := fine w hw u m hm
        obtain ⟨X, x1, x2, x3, x4, x5, x6, x7⟩ := W.comp _ F.ok
        rw [key_of F] at x3
        rw [← x3, e2 _ x4]
        rw [x2] at x6
        exact ⟨(hG w u m hm hw).2, x7, x6⟩) (ρ := ρ) (fun j hc w hw w' hw' u m m' hm hm' hb hmt => by
        have F := fine w hw u m hm
        have F' := fine w' hw' u m' hm'
        obtain ⟨y1, y2, y3⟩ := h5 C D D₀ D₁ c5 ht (R' j) (hR'0 j).le hc w w' u m m' (hG w u m hm hw).1 (hG w' u m' hm' hw').1 hb hmt
        obtain ⟨X, x1, x2, x3, x4, x5, -⟩ := W.comp _ F.ok
        obtain ⟨X', x1', x2', x3', x4', x5', -⟩ := W.comp _ F'.ok
        rw [key_of F] at x3 x5
        rw [key_of F'] at x3' x5'
        have ea : X.alt.d = X'.alt.d := by rw [x3, x3', y3]
        have eb : ∀ i, EqOn (X.before.place i) (X'.before.place i) withRails := fun i => (x5 i).trans (by rw [y3]; exact (x5' i).symm)
        have n1 := hR' j _ _ F.ok F'.ok F.whole F'.whole rfl y1 y2 X X' x1 x1' x2 x2' ea eb
        have n2 := hR j X X' x1 x1' ea eb n1
        rw [x2, x2'] at n2
        exact ⟨y3, n2⟩)
    refine ⟨Q, fun D₀' D₁' _ ht' => ?_⟩
    obtain rfl : D₀ = D₀' := ht.unique ht'
    obtain rfl : D₁ = D₁' := by
      have : h₁ J₁ D₁ = h₁ J₁ D₁' := ht.hgt₁.symm.trans ht'.hgt₁
      unfold h₁ at this
      linarith
    exact hQ
  choose Q hQ using key
  refine ⟨M, Dm, Q, hM, fun C D D₀ D₁ hD ht => (hQ C D D₀ D₁ hD ht).holds, fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε/3 by positivity)
  filter_upwards [eventually_ge_atTop (ρ j)] with R₁ hR₁ C D D₀ D₁ hD ht hc
  exact arrNear_anti hR₁ (by linarith) ((hQ C D D₀ D₁ hD ht).near j (clear_anti (by linarith) hc))

/-- **`ArrPart` from the arrival comparison, the room lemma and the five open parts.** -/
theorem arrPart_of_steps (hred : N11_4Arv.ArrivalAt .redraw) (hfree : N11_4Arv.ArrivalAt .free) (hroom : Rom.RoomStmt)
    (h1 : NearStep) (h2 : MatchStep) {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid)
    (h3 : OkStep k p) (h4 : GoodStep k p) (h5 : CarryStep k p) : ArrPart N11_4Gek.AdmUsedK k p :=
  (arrPartS_of_steps hred hfree hroom h1 h2 hk hp h3 h4 h5).arr

/-- **The part `ArrPart` in the words of `redrawForK_of_five`.** -/
theorem arrPart_of_open (hloc : ArrivalLocalStmt) (hroom : Rom.RoomStmt) (h1 : NearStep) (h2 : MatchStep)
    (h3 : ∀ k p, ordinary k → p.valid → p.one = none → OkStep k p) (h4 : ∀ k p, ordinary k → p.valid → p.one = none → GoodStep k p)
    (h5 : ∀ k p, ordinary k → p.valid → p.one = none → CarryStep k p) :
    ∀ k p, ordinary k → p.valid → p.one = none → ArrPart N11_4Gek.AdmUsedK k p := fun k p hk hp hw =>
  arrPart_of_steps (fun J hJ => hloc J hJ .redraw) (fun J hJ => hloc J hJ .free) hroom h1 h2 hk hp (h3 k p hk hp hw) (h4 k p hk hp hw)
    (h5 k p hk hp hw)

end IGBlueprint.Lib.N11_4Rdr
