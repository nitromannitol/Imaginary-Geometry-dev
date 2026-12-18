import IGBlueprint.Lib.N23_1PeriodExtend
import IGBlueprint.Lib.N23_1Comb
import InteractingSLE.Spec.Sec7.Lemma77Lens
import InteractingSLE.Spec.Sec5.Prop51TgtCut

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N23_1
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.Sec6 (arcJoin)
open InteractingSLE.Sec5.Prop51Tgt (realArc isArcFrom_realArc)

/-- One period follows the arc up to its last right contact, then
the untouched real interval to the next original seed. -/
def rightSpine (γ : ℝ → ℂ) (u a : ℝ) : ℝ → ℂ := periodExtend (arcJoin γ (realArc a (u+2*π)))

/-- Integral translates of the actual terminal slit. -/
def deckArc (γ : ℝ → ℂ) (j : ℤ) (t : ℝ) : ℂ := γ t+(2*π*(j : ℝ) : ℝ)

/-- The real segment interpolating between increasing endpoints has
the expected set of real values. -/
theorem arc_realArc_of_lt {a b : ℝ} (hab : a < b) : arc (realArc a b) = Complex.ofReal '' Icc a b := by
  ext z
  constructor
  · rintro ⟨r,hr,rfl⟩
    refine ⟨a+r*(b-a),⟨?_,?_⟩,rfl⟩
    · linarith [mul_nonneg hr.1 (sub_nonneg.2 hab.le)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 hab.le)]
  · rintro ⟨x,hx,rfl⟩
    let r := (x-a)/(b-a)
    have hr : r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hab.le),
      (div_le_one (sub_pos.2 hab)).2 (by linarith [hx.2])⟩
    refine ⟨r,hr,?_⟩
    change ((a+r*(b-a) : ℝ) : ℂ) = x
    congr 1
    dsimp [r]
    field_simp [sub_ne_zero.2 hab.ne']
    ring

/-- The small-cap ordered-contact spine is a simple proper periodic
line, and its terminal lifted slits attach to distinct points of
that line with disjoint open parts. -/
theorem rightSpine_geometry {γ η : ℝ → ℂ} {u a : ℝ} {p : ℂ} (hua : u < a)
    (hγ : IsArcFrom γ (u : ℂ) (a : ℂ)) (hη : IsArcFrom η (a : ℂ) p)
    (hγcap : ∀ t ∈ Icc (0 : ℝ) 1, |(γ t).re-u| < π/4)
    (hηcap : ∀ t ∈ Icc (0 : ℝ) 1, |(η t).re-u| < π/4)
    (hγreal : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).im = 0 → (γ t).re ∈ Icc u a)
    (hηH : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < (η t).im)
    (hdisj : Disjoint (arc γ) (η '' Ioc 0 1)) :
    let B := rightSpine γ u a
    Continuous B ∧ Function.Injective B ∧
    (∀ b : ℝ, ¬ IsBounded (B '' Iio b)) ∧ (∀ b : ℝ, ¬ IsBounded (B '' Ioi b)) ∧
    (∀ j : ℤ, deckArc η j 0 = B ((j : ℝ)+1/2)) ∧
    (∀ j : ℤ, Disjoint (deckArc η j '' Ioc 0 1) (range B)) ∧
    (Pairwise fun j k : ℤ => Disjoint (deckArc η j '' Icc 0 1) (deckArc η k '' Icc 0 1)) ∧
    range B = ⋃ j : ℤ, arc (deckArc γ j) ∪ Complex.ofReal '' Icc (a+2*π*j) (u+2*π*(j+1)) := by
  let f := arcJoin γ (realArc a (u+2*π))
  let B := periodExtend f
  have hp := Real.pi_pos
  have haCap : |a-u| < π/4 := by simpa only [hγ.2.2.2,Complex.ofReal_re] using hγcap 1 (by norm_num)
  have ha2 : a < u+2*π := by linarith [(abs_lt.1 haCap).2]
  have hσ := isArcFrom_realArc ha2.ne
  have hσimg := arc_realArc_of_lt ha2
  have hf : IsArcFrom f (u : ℂ) (u+2*π : ℝ) := by
    apply InteractingSLE.Sec7.isArcFrom_arcJoin hγ hσ
    intro z hz
    obtain ⟨b,hb,hbz⟩ := hσimg ▸ hz.2
    obtain ⟨t,ht,rfl⟩ := hz.1
    have hre := hγreal t ht (by rw [←hbz,Complex.ofReal_im])
    have he : (γ t).re = b := by rw [←hbz,Complex.ofReal_re]
    have hba : b = a := by linarith [hb.1,hre.2]
    rw [hba] at hbz
    exact hbz.symm
  have hfi : arc f = arc γ ∪ Complex.ofReal '' Icc a (u+2*π) :=
    (InteractingSLE.Sec7.arc_arcJoin hγ hσ).trans (congrArg (arc γ ∪ ·) hσimg)
  have hper : f 1 = f 0+(2*π : ℝ) := by rw [hf.2.2.1,hf.2.2.2,Complex.ofReal_add]
  have hhalf (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
      (|(f r).re-u| < π/4 ∧ ((f r).im = 0 → u ≤ (f r).re)) ∨
      ((f r).im = 0 ∧ a ≤ (f r).re ∧ (f r).re < u+2*π) := by
    have hmem : f r ∈ arc f := ⟨r,⟨hr.1,hr.2.le⟩,rfl⟩
    rw [hfi] at hmem
    rcases hmem with ⟨t,ht,he⟩ | ⟨b,hb,he⟩
    · rw [←he]
      exact Or.inl ⟨hγcap t ht,fun h => (hγreal t ht h).1⟩
    · have hne : b ≠ u+2*π := by
        intro h
        apply hr.2.ne
        exact hf.2.1 ⟨hr.1,hr.2.le⟩ (by norm_num) (by rw [←he,h,hf.2.2.2])
      rw [←he,Complex.ofReal_im,Complex.ofReal_re]
      exact Or.inr ⟨rfl,hb.1,lt_of_le_of_ne hb.2 hne⟩
  have hsep' (j k : ℤ) (hjk : j < k) (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1)
      (v : ℝ) (hv : v ∈ Ico (0 : ℝ) 1) : f r+(2*π*(j : ℝ) : ℝ) ≠ f v+(2*π*(k : ℝ) : ℝ) := by
    intro he
    have hjk' : (j : ℝ)+1 ≤ k := by exact_mod_cast hjk
    have hsep : 2*π*(j : ℝ)+2*π ≤ 2*π*(k : ℝ) := by
      nlinarith [mul_nonneg hp.le (sub_nonneg.2 hjk')]
    have hre := congrArg Complex.re he
    have him := congrArg Complex.im he
    simp only [Complex.add_re,Complex.ofReal_re] at hre
    simp only [Complex.add_im,Complex.ofReal_im,add_zero] at him
    rcases hhalf r hr with ⟨h1,h2⟩ | ⟨h1,h2,h3⟩ <;> rcases hhalf v hv with ⟨h4,h5⟩ | ⟨h4,h5,h6⟩
    · linarith [(abs_lt.1 h1).2,(abs_lt.1 h4).1]
    · linarith [(abs_lt.1 h1).2]
    · linarith [h5 (him ▸ h1)]
    · linarith
  have hsep (j k : ℤ) (hn : j ≠ k) (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1)
      (v : ℝ) (hv : v ∈ Ico (0 : ℝ) 1) : f r+(2*π*(j : ℝ) : ℝ) ≠ f v+(2*π*(k : ℝ) : ℝ) := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact hsep' j k h r hr v hv
    · exact (hsep' k j h v hv r hr).symm
  have hBun := periodExtend_unbounded hper
  have hBroot (j : ℤ) : deckArc η j 0 = B ((j : ℝ)+1/2) := by
    change η 0+(2*π*(j : ℝ) : ℝ) = periodExtend f ((j : ℝ)+1/2)
    rw [periodExtend_on hper j (by norm_num),hη.2.2.1]
    change _ = arcJoin γ (realArc a (u+2*π)) (1/2)+(2*π*(j : ℝ) : ℝ)
    simp [arcJoin,hγ.2.2.2]
  have hBimg : range B = ⋃ j : ℤ, arc (deckArc γ j) ∪ Complex.ofReal '' Icc (a+2*π*j) (u+2*π*(j+1)) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      let j := ⌊x⌋
      let r := Int.fract x
      have hr : r ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
      have hmem : f r ∈ arc f := ⟨r,hr,rfl⟩
      rw [hfi] at hmem
      apply mem_iUnion.2
      refine ⟨j,?_⟩
      rcases hmem with ⟨t,ht,he⟩ | ⟨v,hv,he⟩
      · exact Or.inl ⟨t,ht,congrArg (fun z : ℂ => z+(2*π*(j : ℝ) : ℝ)) he⟩
      · refine Or.inr ⟨v+2*π*j,⟨by linarith [hv.1],by push_cast; linarith [hv.2]⟩,?_⟩
        change _ = f r+(2*π*(j : ℝ) : ℝ)
        rw [←he,Complex.ofReal_add]
    · rintro hz
      obtain ⟨j,hzj⟩ := mem_iUnion.1 hz
      rcases hzj with ⟨t,ht,rfl⟩ | ⟨v,hv,rfl⟩
      · have hm : γ t ∈ arc f := by rw [hfi]; exact Or.inl ⟨t,ht,rfl⟩
        obtain ⟨r,hr,he⟩ := hm
        exact ⟨(j : ℝ)+r,by rw [show B _ = _ from periodExtend_on hper j hr,he]; rfl⟩
      · have hm : ((v-2*π*j : ℝ) : ℂ) ∈ arc f := by
          rw [hfi]
          exact Or.inr ⟨v-2*π*j,⟨by linarith [hv.1],by push_cast at hv; linarith [hv.2]⟩,rfl⟩
        obtain ⟨r,hr,he⟩ := hm
        refine ⟨(j : ℝ)+r,?_⟩
        rw [show B _ = _ from periodExtend_on hper j hr,he,←Complex.ofReal_add]
        congr 1
        ring
  have hcapDisjoint (j k : ℤ) (hj : j ≠ k) {z w : ℂ}
      (hz : |z.re-u| < π/4) (hw : |w.re-u| < π/4) :
      z+(2*π*(j : ℝ) : ℝ) ≠ w+(2*π*(k : ℝ) : ℝ) := by
    intro he
    have hre := congrArg Complex.re he
    simp only [Complex.add_re,Complex.ofReal_re] at hre
    rcases lt_or_gt_of_ne hj with h | h
    · have h' : (j : ℝ)+1 ≤ k := by exact_mod_cast h
      nlinarith [(abs_lt.1 hz).2,(abs_lt.1 hw).1,mul_nonneg hp.le (sub_nonneg.2 h')]
    · have h' : (k : ℝ)+1 ≤ j := by exact_mod_cast h
      nlinarith [(abs_lt.1 hz).1,(abs_lt.1 hw).2,mul_nonneg hp.le (sub_nonneg.2 h')]
  refine ⟨continuous_periodExtend hf.1 hper,injective_periodExtend hf.2.1 hsep,(fun b => (hBun b).1),(fun b => (hBun b).2),hBroot,?_,?_,hBimg⟩
  · intro j
    refine Set.disjoint_left.2 ?_
    rintro z ⟨t,ht,rfl⟩ hz
    change deckArc η j t ∈ range B at hz
    rw [hBimg] at hz
    obtain ⟨k,hk⟩ := mem_iUnion.1 hz
    rcases hk with ⟨s,hs,he⟩ | ⟨b,hb,he⟩
    · by_cases hjk : k = j
      · subst k
        have h : γ s+(2*π*(j : ℝ) : ℝ) = η t+(2*π*(j : ℝ) : ℝ) := he
        have hh := add_right_cancel h
        exact Set.disjoint_left.1 hdisj ⟨s,hs,rfl⟩ ⟨t,ht,hh.symm⟩
      · exact hcapDisjoint k j hjk (hγcap s hs) (hηcap t ⟨ht.1.le,ht.2⟩) he
    · have hh := congrArg Complex.im he
      simp only [deckArc,Complex.ofReal_im,Complex.add_im,add_zero] at hh
      linarith [hηH t ht]
  · intro j k hj
    refine Set.disjoint_left.2 ?_
    rintro z ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    exact hcapDisjoint k j hj.symm (hηcap t ht) (hηcap s hs) he

end IGBlueprint.Lib.N23_1
