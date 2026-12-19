module

public import HTTrees.Section8RowsFnBalanced

@[expose] public section

namespace HTTrees.Section8

open HTTrees.Separation

inductive BracketTag where
  | j2F0 | j2F1 | j2F2 | j2F3
  | j7F0 | j7F1 | j7F2 | j7F3
  | j7C0 | j7C1 | j7C2 | j7C3 | j7T

def BracketTag.sys : BracketTag → System
  | .j2F0 | .j2F1 | .j2F2 | .j2F3 => .j2
  | _ => .j7

def BracketTag.wt : BracketTag → Weight
  | .j2F0 => weight fun j => (0,0,j,0)
  | .j2F1 => weight fun j => (0,j,-j,0)
  | .j2F2 => weight fun j => (0,1-j,0,0)
  | .j2F3 => weight fun j => (1,-1-j,j,0)
  | .j7F0 => weight fun j => (0,0,0,j)
  | .j7F1 => weight fun j => (0,0,j,-j)
  | .j7F2 => weight fun j => (0,0,1,-j)
  | .j7F3 => weight fun j => (0,1,-1-j,j)
  | .j7C0 => crossWeight (weight fun j => (0,0,0,j))
  | .j7C1 => crossWeight (weight fun j => (0,0,j,-j))
  | .j7C2 => crossWeight (weight fun j => (0,0,1,-j))
  | .j7C3 => crossWeight (weight fun j => (0,1,-1-j,j))
  | .j7T => wtT

def bracketCacheCheck (tag : BracketTag) (pair : ℕ × Array Int) : Bool :=
  pair.2 == (rowOf tag.sys (bracketFnBalanced tag.sys tag.wt pair.1)).entries

def bracketCachedFn (tag : BracketTag) (T : PrefixMemoTree) (k : ℕ) : ℕ→Int :=
  let default := bracketFnBalanced tag.sys tag.wt k
  match T.lookup k with
  | none => default
  | some p => fun j => if j<tag.sys.width then p[j]?.getD 0 else default j

theorem bracketCachedFn_eq {tag : BracketTag} {T : PrefixMemoTree}
    (h : T.flatten.all (bracketCacheCheck tag)=true) (k : ℕ) :
    bracketCachedFn tag T k = bracketFnBalanced tag.sys tag.wt k := by
  unfold bracketCachedFn
  cases hL : T.lookup k with
  | none => rfl
  | some p =>
    have H := PrefixMemoTree.lookup_mem hL
    have E : p=(rowOf tag.sys (bracketFnBalanced tag.sys tag.wt k)).entries :=
      beq_iff_eq.mp (List.all_eq_true.mp h _ H)
    funext j
    by_cases hj : j<tag.sys.width
    · simp only [if_pos hj,E]
      exact rowOf_get _ hj
    · simp only [if_neg hj]

#print axioms bracketCachedFn_eq
end HTTrees.Section8
