import LeanVerify.Transitions
namespace LeanVerify
def ballotSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= ballotMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
